import imbrie.SBDefs
import imbrie.PrefixInventory

/-! # SB · through-site inventory of the prefix families (helpers for I-2, I-3)

`SB_workorder.md` batch I. A family of sectors (`SFam`) has the bound `FB F X B` if every finite
part of it has through-site amplitude `≤ X B^d` at degree `d` (`atSite` of `Prefix.Inventory`).
Rotations (`rot`, with coefficients `|c m| ≤ 1/m!`) multiply the base by `e^{12C}`
(`layer_inventory` on the list of the finitely many seeds involved, `exp(rate C d) ≤ e^{12Cd}`);
series nodes are bounded by `run_all_fresh`. Results:

* `tail_fb`: the words of the tail after stage `k` are short and `≤ 2 δ_* base(k)^d`
  (`c_{k+1} = c_k/8 + 1`, `c_0 = 0`);
* `prun_fb`: the pending families after stage `k` (union `ufam`) are short and
  `≤ (1+C) δ_* base(k)^d` (soft letters `≤ δ_* base(0)^d`; a residual's amplitude is `≤ (1+C)`
  times its off part, `residual_filter`; `c_{k+1} = (c_k + 1 + C)/8`);
* `fb_right`, `fb_pend`: the bounds read on the index types `OrdIdx` and `PendIdx`;
  `env_tail`, `env_pend`: the constants against the envelope `env` of `SBStart`. -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX.SB.InvAux

open ImbrieModel
open ImbrieModel.Prefix (Regular Generator Term layer scale children correction)
open ImbrieModel.Prefix.Inventory
open Birth.Stage (Numerics Cutoff)

variable {L : ℕ}

/-! ## Families with a through-site bound -/

/-- Every finite part of the family has through-site amplitude `≤ X B^d` at degree `d`. -/
def FB (F : SFam L) (X B : ℝ) : Prop :=
  ∀ (T : Finset F.idx) (d : ℕ) (z : ℤ), ∑ i ∈ T, atSite d z (F.term i) ≤ X * B ^ d

/-- Every member of the family is short. -/
def FShort (F : SFam L) : Prop := ∀ i, Short (F.term i)

/-- `G` is a subfamily of `F` (an injective reindexing preserving the members). -/
def Emb (G F : SFam L) : Prop :=
  ∃ e : G.idx → F.idx, Function.Injective e ∧ ∀ i, G.term i = F.term (e i)

theorem emb_refl (F : SFam L) : Emb F F := ⟨id, Function.injective_id, fun _ => rfl⟩

theorem emb_trans {H G F : SFam L} (a : Emb H G) (b : Emb G F) : Emb H F := by
  obtain ⟨e1, i1, t1⟩ := a
  obtain ⟨e2, i2, t2⟩ := b
  exact ⟨e2 ∘ e1, i2.comp i1, fun i => (t1 i).trans (t2 _)⟩

theorem emb_add {G F G' F' : SFam L} (a : Emb G F) (b : Emb G' F') : Emb (G.add G') (F.add F') := by
  obtain ⟨e1, i1, t1⟩ := a
  obtain ⟨e2, i2, t2⟩ := b
  refine ⟨Sum.map e1 e2, i1.sumMap i2, ?_⟩
  rintro (i | i)
  · exact t1 i
  · exact t2 i

theorem emb_empty (F : SFam L) : Emb (SFam.empty L) F :=
  ⟨fun e => Empty.elim e, fun a => Empty.elim a, fun a => Empty.elim a⟩

theorem emb_inr (F G : SFam L) : Emb G (F.add G) := ⟨Sum.inr, Sum.inr_injective, fun _ => rfl⟩

theorem emb_assoc (F G H : SFam L) : Emb (F.add (G.add H)) ((F.add G).add H) := by
  refine ⟨(Equiv.sumAssoc F.idx G.idx H.idx).symm, Equiv.injective _, ?_⟩
  rintro (a | b | c) <;> rfl

theorem atSite_zero {b : Bool} (z : ℤ) (x : Term L b) : atSite 0 z x = 0 := by
  unfold atSite
  simp only [eq_false (fun h : x.degree = 0 => x.positive.ne' h), false_and, ↓reduceIte]

theorem atSite_scale (d : ℕ) (z : ℤ) (c : ℝ) (x : Regular L) :
    atSite d z (scale c x) ≤ |c| * atSite d z x := by
  unfold atSite
  change (if x.degree = d ∧ x.visit.Mem z then amp (scale c x) else 0) ≤
    |c| * (if x.degree = d ∧ x.visit.Mem z then amp x else 0)
  split_ifs
  · exact amp_scale c x
  · simp

theorem fb_of_emb {G F : SFam L} {X B : ℝ} (e : Emb G F) (hF : FB F X B) : FB G X B := by
  obtain ⟨e, he, ht⟩ := e
  intro T d z
  calc ∑ i ∈ T, atSite d z (G.term i) = ∑ i ∈ T, atSite d z (F.term (e i)) :=
        Finset.sum_congr rfl fun i _ => by rw [ht]
    _ = ∑ j ∈ T.map ⟨e, he⟩, atSite d z (F.term j) :=
        (Finset.sum_map T ⟨e, he⟩ (fun j => atSite d z (F.term j))).symm
    _ ≤ _ := hF _ d z

theorem fshort_of_emb {G F : SFam L} (e : Emb G F) (hF : FShort F) : FShort G := by
  obtain ⟨e, _, ht⟩ := e
  intro i
  rw [ht]
  exact hF _

theorem fb_add {F G : SFam L} {X Y B : ℝ} (hF : FB F X B) (hG : FB G Y B) : FB (F.add G) (X + Y) B := by
  intro T d z
  have e := Finset.sum_sum_eq_sum_toLeft_add_sum_toRight (T : Finset (F.idx ⊕ G.idx))
    (fun i => atSite d z ((F.add G).term i))
  refine (le_of_eq e).trans ?_
  rw [add_mul]
  exact add_le_add (hF _ d z) (hG _ d z)

theorem fshort_add {F G : SFam L} (hF : FShort F) (hG : FShort G) : FShort (F.add G) := by
  rintro (i | i)
  · exact hF i
  · exact hG i

theorem fb_mono {F : SFam L} {X B X' B' : ℝ} (hF : FB F X B) (hX : 0 ≤ X')
    (h : ∀ d : ℕ, 1 ≤ d → X * B ^ d ≤ X' * B' ^ d) : FB F X' B' := by
  intro T d z
  rcases d with _ | d
  · simp only [atSite_zero, Finset.sum_const_zero, pow_zero, mul_one]
    exact hX
  · exact (hF T _ z).trans (h _ (by omega))

theorem fb_empty (X B : ℝ) (hX : 0 ≤ X) (hB : 0 ≤ B) : FB (SFam.empty L) X B := by
  intro T d z
  have : T = ∅ := Finset.eq_empty_of_forall_notMem fun x => Empty.elim x
  rw [this, Finset.sum_empty]
  positivity

/-! ## Lists -/

theorem inv_get {b : Bool} (xs : List (Term L b)) (d : ℕ) (z : ℤ) :
    inv xs d z = ∑ l : Fin xs.length, atSite d z (xs.get l) := by
  rw [inv_tally]
  unfold tally
  conv_lhs => rw [← List.ofFn_get xs]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem inv_perm {b : Bool} {xs ys : List (Term L b)} (h : xs.Perm ys) (d : ℕ) (z : ℤ) :
    inv xs d z = inv ys d z := by
  rw [inv_tally, inv_tally]
  exact (h.map _).sum_eq

theorem inv_finset {ι : Type*} (I : Finset ι) (f : ι → Regular L) (d : ℕ) (z : ℤ) :
    inv (I.toList.map f) d z = ∑ i ∈ I, atSite d z (f i) := by
  rw [inv_tally]
  unfold tally
  rw [List.map_map]
  exact Finset.sum_map_toList I _

theorem layer_nil (gs : List (Generator L)) (m : ℕ) : layer gs [] m = [] := by
  induction m with
  | zero => rfl
  | succ m ih => simp [layer, ih, children]

theorem layer_append_perm (gs : List (Generator L)) (xs ys : List (Regular L)) (m : ℕ) :
    (layer gs (xs ++ ys) m).Perm (layer gs xs m ++ layer gs ys m) := by
  induction m with
  | zero => exact List.Perm.refl _
  | succ m ih =>
    have h1 : ∀ g ∈ gs, (children g (layer gs (xs ++ ys) m)).Perm
        (children g (layer gs xs m) ++ children g (layer gs ys m)) := by
      intro g _
      unfold children
      rw [← List.flatMap_append]
      exact ih.flatMap_right _
    exact (List.Perm.flatMap_left gs h1).trans (List.flatMap_append_perm gs _ _).symm

theorem inv_layer_list (gs : List (Generator L)) (xs : List (Regular L)) (m d : ℕ) (z : ℤ) :
    inv (layer gs xs m) d z = (xs.map fun x => inv (layer gs [x] m) d z).sum := by
  induction xs with
  | nil => simp [layer_nil, inv]
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl, inv_perm (layer_append_perm gs [x] xs m), inv_append, ih]
    simp

/-! ## Series and rotations -/

theorem fb_series (w : ℕ → List (Regular L)) {X B : ℝ}
    (h : ∀ d z (S : Finset ℕ), ∑ k ∈ S, inv (w k) d z ≤ X * B ^ d) : FB (SFam.series w) X B := by
  intro T0 d z
  let T : Finset (Σ k : ℕ, Fin (w k).length) := T0
  change ∑ i ∈ T, atSite d z ((w i.1).get i.2) ≤ _
  have sub : T ⊆ (T.image Sigma.fst).sigma (fun k => (univ : Finset (Fin (w k).length))) := by
    intro x hx
    simp only [Finset.mem_sigma, mem_univ, and_true]
    exact Finset.mem_image_of_mem _ hx
  calc ∑ i ∈ T, atSite d z ((w i.1).get i.2)
      ≤ ∑ i ∈ (T.image Sigma.fst).sigma (fun k => (univ : Finset (Fin (w k).length))),
          atSite d z ((w i.1).get i.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => site_nonneg _ _ _)
    _ = ∑ k ∈ T.image Sigma.fst, inv (w k) d z := by
        rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun k _ => (inv_get _ d z).symm
    _ ≤ _ := h d z _

theorem fshort_series (w : ℕ → List (Regular L)) (h : ∀ k, ∀ x ∈ w k, Short x) :
    FShort (SFam.series w) := fun i => h i.1 _ (List.get_mem _ _)

/-- A rotation with general coefficients `c m` (`|c m| ≤ 1/m!`). -/
def rot (c : ℕ → ℝ) (gs : List (Generator L)) (F : SFam L) : SFam L :=
  ⟨Σ i : F.idx, Σ m : ℕ, Fin (layer gs [F.term i] m).length,
    fun x => scale (c x.2.1) ((layer gs [F.term x.1] x.2.1).get x.2.2)⟩

theorem fshort_rot (c : ℕ → ℝ) (gs : List (Generator L)) {F : SFam L} (sg : ∀ g ∈ gs, Short g)
    (hF : FShort F) : FShort (rot c gs F) := fun x => by
  show Short (scale (c x.2.1) ((layer gs [F.term x.1] x.2.1).get x.2.2))
  exact short_layer gs [F.term x.1] sg (fun y hy => by rw [List.mem_singleton.mp hy]; exact hF _)
    x.2.1 ((layer gs [F.term x.1] x.2.1).get x.2.2) (List.get_mem _ _)

theorem emb_rot_add (c : ℕ → ℝ) (gs : List (Generator L)) (F G : SFam L) :
    Emb ((rot c gs F).add (rot c gs G)) (rot c gs (F.add G)) := by
  refine ⟨(Equiv.sumSigmaDistrib (fun i : F.idx ⊕ G.idx =>
    Σ m : ℕ, Fin (layer gs [(F.add G).term i] m).length)).symm, Equiv.injective _, ?_⟩
  rintro (⟨i, m, l⟩ | ⟨i, m, l⟩) <;> rfl

theorem fb_rot (c : ℕ → ℝ) (hc : ∀ m, |c m| ≤ (m.factorial : ℝ)⁻¹) (gs : List (Generator L))
    (j : ℕ) (F : SFam L) {C B X : ℝ} (c0 : 0 ≤ C) (b0 : 0 ≤ B) (x0 : 0 ≤ X)
    (gd : ∀ g ∈ gs, g.degree = j) (sg : ∀ g ∈ gs, Short g) (sF : FShort F)
    (G : ∀ i, inv gs j i ≤ C * B ^ j) (V : FB F X B) :
    FB (rot c gs F) X (Real.exp (12 * C) * B) := by
  intro T0 d z
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [atSite_zero, Finset.sum_const_zero, pow_zero, mul_one]
    exact x0
  let T : Finset (Σ i : F.idx, Σ m : ℕ, Fin (layer gs [F.term i] m).length) := T0
  change ∑ x ∈ T, atSite d z (scale (c x.2.1) ((layer gs [F.term x.1] x.2.1).get x.2.2)) ≤ _
  let getM : (Σ i : F.idx, Σ m : ℕ, Fin (layer gs [F.term i] m).length) → ℕ := fun x => x.2.1
  let I := T.image Sigma.fst
  let M := T.image getM
  have sub : T ⊆ I.sigma (fun i => M.sigma
      (fun m => (univ : Finset (Fin (layer gs [F.term i] m).length)))) := by
    intro x hx
    simp only [Finset.mem_sigma, mem_univ, and_true]
    exact ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem getM hx⟩
  let xs := I.toList.map F.term
  have Vx : ∀ d i, inv xs d i ≤ X * B ^ d := fun d' i' => by
    rw [inv_finset]; exact V I d' i'
  have sx : ∀ x ∈ xs, Short x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact sF i
  have Lay := fun m => layer_inventory gs xs j c0 b0 x0 gd sg sx G Vx m d z
  have r0 : 0 ≤ rate C d := by unfold rate; positivity
  have XB : 0 ≤ X * B ^ d := by positivity
  calc ∑ x ∈ T, atSite d z (scale (c x.2.1) ((layer gs [F.term x.1] x.2.1).get x.2.2))
      ≤ ∑ x ∈ I.sigma (fun i => M.sigma
          (fun m => (univ : Finset (Fin (layer gs [F.term i] m).length)))),
          atSite d z (scale (c x.2.1) ((layer gs [F.term x.1] x.2.1).get x.2.2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => site_nonneg _ _ _)
    _ = ∑ i ∈ I, ∑ m ∈ M, ∑ l : Fin (layer gs [F.term i] m).length,
          atSite d z (scale (c m) ((layer gs [F.term i] m).get l)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_sigma]
    _ ≤ ∑ i ∈ I, ∑ m ∈ M, |c m| * inv (layer gs [F.term i] m) d z := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m _ => ?_
        rw [inv_get, Finset.mul_sum]
        exact Finset.sum_le_sum fun l _ => atSite_scale _ _ _ _
    _ = ∑ m ∈ M, |c m| * inv (layer gs xs m) d z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum, inv_layer_list, List.map_map]
        congr 1
        exact (Finset.sum_map_toList I _).symm
    _ ≤ ∑ m ∈ M, rate C d ^ m / (m.factorial : ℝ) * (X * B ^ d) := by
        refine Finset.sum_le_sum fun m _ => ?_
        calc |c m| * inv (layer gs xs m) d z ≤ (m.factorial : ℝ)⁻¹ * (rate C d ^ m * (X * B ^ d)) :=
              mul_le_mul (hc m) (Lay m) (inv_nonneg _ _ _) (by positivity)
          _ = _ := by ring
    _ ≤ Real.exp (rate C d) * (X * B ^ d) := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ XB
        have hM : M ⊆ range (M.sup id + 1) := fun m hm =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
        exact (Finset.sum_le_sum_of_subset_of_nonneg hM (fun _ _ _ => by positivity)).trans
          (Real.sum_le_exp_of_nonneg r0 _)
    _ ≤ Real.exp (12 * C) ^ d * (X * B ^ d) := by
        apply mul_le_mul_of_nonneg_right _ XB
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have D : (1 : ℝ) ≤ d := by exact_mod_cast hd
        unfold rate
        have h4 : 4 * (2 * (d : ℝ) + 1) ≤ 12 * (d : ℝ) := by linarith
        calc 4 * (2 * (d : ℝ) + 1) * C ≤ (12 * (d : ℝ)) * C := mul_le_mul_of_nonneg_right h4 c0
          _ = (d : ℝ) * (12 * C) := by ring
    _ = X * (Real.exp (12 * C) * B) ^ d := by rw [mul_pow]; ring

/-! ## Unions of pending families -/

/-- The union of the families of a list of origins. -/
def ufam : List (POrig L) → SFam L
  | [] => SFam.empty L
  | p :: ps => p.fam.add (ufam ps)

theorem emb_ufam_append (A B : List (POrig L)) : Emb (ufam (A ++ B)) ((ufam A).add (ufam B)) := by
  induction A with
  | nil => exact emb_inr _ _
  | cons p A ih => exact emb_trans (emb_add (emb_refl p.fam) ih) (emb_assoc _ _ _)

theorem emb_ufam_rotate (gs : List (Generator L)) (A : List (POrig L)) :
    Emb (ufam (A.map fun p => { p with fam := p.fam.rotate gs })) ((ufam A).rotate gs) := by
  induction A with
  | nil => exact emb_empty _
  | cons p A ih =>
    exact emb_trans (emb_add (emb_refl (p.fam.rotate gs)) ih)
      (emb_rot_add (fun m => (m.factorial : ℝ)⁻¹) gs p.fam (ufam A))

/-- The singleton origins of a list of sectors. -/
def single (ys : List (Regular L)) : List (POrig L) :=
  ys.map fun y => (⟨0, y, SFam.ofList [y]⟩ : POrig L)

theorem single_le (ys : List (Regular L)) (T : Finset (ufam (single ys)).idx) (d : ℕ) (z : ℤ) :
    ∑ i ∈ T, atSite d z ((ufam (single ys)).term i) ≤ inv ys d z := by
  induction ys with
  | nil =>
    have : T = ∅ := Finset.eq_empty_of_forall_notMem fun x => Empty.elim x
    rw [this, Finset.sum_empty]
    rfl
  | cons y ys ih =>
    let T' : Finset (Fin [y].length ⊕ (ufam (single ys)).idx) := T
    have e := Finset.sum_sum_eq_sum_toLeft_add_sum_toRight T'
      (fun i => atSite d z (((SFam.ofList [y]).add (ufam (single ys))).term i))
    refine (le_of_eq e).trans ?_
    rw [show y :: ys = [y] ++ ys from rfl, inv_append]
    refine add_le_add ?_ (ih _)
    calc ∑ x ∈ T'.toLeft, atSite d z ([y].get x)
        ≤ ∑ x : Fin [y].length, atSite d z ([y].get x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T'.toLeft)
            (fun i _ _ => site_nonneg _ _ _)
      _ = inv [y] d z := (inv_get _ d z).symm

theorem fb_single (ys : List (Regular L)) {X B : ℝ} (h : ∀ d z, inv ys d z ≤ X * B ^ d) :
    FB (ufam (single ys)) X B := fun T d z => (single_le ys T d z).trans (h d z)

theorem fshort_single (ys : List (Regular L)) (h : ∀ y ∈ ys, Short y) : FShort (ufam (single ys)) := by
  induction ys with
  | nil => exact fun i => Empty.elim i
  | cons y ys ih =>
    rintro (i | i)
    · show Short ([y].get i)
      rw [List.mem_singleton.mp (List.get_mem [y] i)]
      exact h y (by simp)
    · exact ih (fun x hx => h x (by simp [hx])) i

theorem emb_integral (c : ℕ → ℝ) (gs : List (Generator L)) (y : Regular L)
    (hc : c = fun m => ((m + 1).factorial : ℝ)⁻¹) :
    Emb (SFam.integral gs y) (rot c gs (SFam.ofList [y])) := by
  subst hc
  exact ⟨fun x => ⟨(⟨0, by simp⟩ : Fin 1), x⟩, fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2,
    fun _ => rfl⟩

theorem emb_ufam_integral (gs : List (Generator L)) (r : Regular L → Regular L) (j : ℕ)
    (xs : List (Regular L)) :
    Emb (ufam (xs.map fun x => (⟨j, r x, SFam.integral gs (r x)⟩ : POrig L)))
      (rot (fun m => ((m + 1).factorial : ℝ)⁻¹) gs (ufam (single (xs.map r)))) := by
  induction xs with
  | nil => exact emb_empty _
  | cons x xs ih =>
    exact emb_trans (emb_add (emb_integral _ gs (r x) rfl) ih) (emb_rot_add _ gs _ _)

/-- The union indexed as `PendIdx`: origin position, member. -/
def uemb : (ps : List (POrig L)) → (Σ r : Fin ps.length, (ps.get r).fam.idx) → (ufam ps).idx
  | [], ⟨r, _⟩ => r.elim0
  | _ :: _, ⟨⟨0, _⟩, i⟩ => Sum.inl i
  | _ :: ps, ⟨⟨k + 1, hk⟩, i⟩ => Sum.inr (uemb ps ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, i⟩)

theorem uemb_term : (ps : List (POrig L)) → (x : Σ r : Fin ps.length, (ps.get r).fam.idx) →
    (ufam ps).term (uemb ps x) = (ps.get x.1).fam.term x.2
  | [], ⟨r, _⟩ => r.elim0
  | _ :: _, ⟨⟨0, _⟩, _⟩ => rfl
  | _ :: ps, ⟨⟨k + 1, _⟩, i⟩ => uemb_term ps ⟨⟨k, _⟩, i⟩

theorem uemb_inj : (ps : List (POrig L)) → Function.Injective (uemb ps)
  | [], ⟨r, _⟩, _, _ => r.elim0
  | _ :: _, ⟨⟨0, _⟩, i⟩, ⟨⟨0, _⟩, i'⟩, h => by
    cases Sum.inl.inj h; rfl
  | _ :: _, ⟨⟨0, _⟩, _⟩, ⟨⟨_ + 1, _⟩, _⟩, h => by simp [uemb] at h
  | _ :: _, ⟨⟨_ + 1, _⟩, _⟩, ⟨⟨0, _⟩, _⟩, h => by simp [uemb] at h
  | _ :: ps, ⟨⟨k + 1, _⟩, i⟩, ⟨⟨k' + 1, _⟩, i'⟩, h => by
    have := uemb_inj ps (Sum.inr.inj h)
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp this
    have e : k = k' := congrArg Fin.val h1
    subst e
    cases h2
    rfl

/-- The pending bound read on the `PendIdx`-shaped index. -/
theorem fb_pend {ps : List (POrig L)} {X B : ℝ} (hF : FB (ufam ps) X B)
    (Q : (r : Fin ps.length) → (ps.get r).fam.idx → Prop)
    (t : Finset (Σ r : Fin ps.length, {i : (ps.get r).fam.idx // Q r i})) (d : ℕ) (z : ℤ) :
    ∑ x ∈ t, atSite d z ((ps.get x.1).fam.term x.2.1) ≤ X * B ^ d := by
  let e : (Σ r : Fin ps.length, {i : (ps.get r).fam.idx // Q r i}) → (ufam ps).idx :=
    fun x => uemb ps ⟨x.1, x.2.1⟩
  have he : Function.Injective e := by
    have : Function.Injective (Sigma.map (β₁ := fun r => {i : (ps.get r).fam.idx // Q r i})
        (β₂ := fun r => (ps.get r).fam.idx) id (fun _ i => i.1)) :=
      Function.injective_id.sigma_map (fun _ => Subtype.val_injective)
    exact (uemb_inj ps).comp this
  calc ∑ x ∈ t, atSite d z ((ps.get x.1).fam.term x.2.1)
      = ∑ x ∈ t, atSite d z ((ufam ps).term (e x)) :=
        Finset.sum_congr rfl fun x _ => by rw [uemb_term]
    _ = ∑ j ∈ t.map ⟨e, he⟩, atSite d z ((ufam ps).term j) :=
        (Finset.sum_map t ⟨e, he⟩ (fun j => atSite d z ((ufam ps).term j))).symm
    _ ≤ _ := hF _ d z

/-- The tail bound read on the right summand of a sum family. -/
theorem fb_right {F G : SFam L} {X B : ℝ} (hG : FB G X B) (Q : F.idx ⊕ G.idx → Prop)
    (s : Finset {i : F.idx ⊕ G.idx // Q i}) (hs : ∀ i ∈ s, Sum.isLeft i.1 = false) (d : ℕ) (z : ℤ) :
    ∑ i ∈ s, atSite d z ((F.add G).term i.1) ≤ X * B ^ d := by
  let S : Finset (F.idx ⊕ G.idx) := s.map (Function.Embedding.subtype Q)
  have e0 := Finset.sum_map s (Function.Embedding.subtype Q) (fun j => atSite d z ((F.add G).term j))
  have e1 := Finset.sum_sum_eq_sum_toLeft_add_sum_toRight S (fun j => atSite d z ((F.add G).term j))
  refine (le_of_eq (e0.symm.trans e1)).trans ?_
  have e : S.toLeft = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    rw [Finset.mem_toLeft] at ha
    obtain ⟨i, hi, hia⟩ := Finset.mem_map.mp ha
    have := hs i hi
    simp only [Function.Embedding.subtype_apply] at hia
    rw [hia] at this
    simp at this
  rw [e, Finset.sum_empty, zero_add]
  exact hG _ d z

/-! ## The prefix: stage by stage -/

section Run
open Birth.Geometry (Ival)
variable {χ : Cutoff} {n : Numerics} {mask : ℤ → Bool} {ω : Disorder} {C : ℝ}

theorem growth_pos (C : ℝ) : 0 < growth C := by unfold growth; positivity

theorem base_nonneg (h : Conditions χ n mask ω C) (k : ℕ) (γ : ℝ) : 0 ≤ base C k γ (δstar n) :=
  mul_nonneg (pow_nonneg (growth_pos C).le _) (div_nonneg (abs_nonneg _) h.positive.le)

theorem base_succ (k : ℕ) (γ δ : ℝ) : base C (k + 1) γ δ = growth C * base C k γ δ := by
  unfold base; ring

/-- One stage of growth absorbs the factor `2` and the exponential of a rotation. -/
theorem eight_step (a B : ℝ) (ha : 0 ≤ a) (hB : 0 ≤ B) (d : ℕ) (hd : 1 ≤ d) :
    2 * a * (Real.exp (12 * C) * B) ^ d ≤ a * (growth C * B) ^ d := by
  have e : growth C * B = 8 * (Real.exp (12 * C) * B) := by unfold growth; ring
  rw [e, mul_pow (8 : ℝ) (Real.exp (12 * C) * B) d]
  have h8 : (2 : ℝ) ≤ 8 ^ d :=
    le_trans (by norm_num) (pow_le_pow_right₀ (show (1 : ℝ) ≤ 8 by norm_num) hd)
  have h0 : 0 ≤ a * (Real.exp (12 * C) * B) ^ d :=
    mul_nonneg ha (pow_nonneg (mul_nonneg (Real.exp_pos _).le hB) _)
  linarith [mul_le_mul_of_nonneg_right h8 h0]

theorem amp_residual (h : Conditions χ n mask ω C) (o : ℤ) (x : Regular L) :
    amp (Prefix.residual χ n ω o x) ≤ (1 + C) * amp x := by
  apply amp_le
  intro t
  rw [Prefix.residual_filter, abs_mul]
  have e : |1 - χ.χ (Prefix.gap ω o x t / Prefix.cutoff n ω o x.visit)| ≤ 1 + C :=
    (abs_sub _ _).trans (by rw [abs_one]; linarith [h.profile (Prefix.gap ω o x t / Prefix.cutoff n ω o x.visit)])
  exact mul_le_mul e (abs_row_le_amp x t) (abs_nonneg _) (by linarith [h.nonneg])

theorem leaves_inv (h : Conditions χ n mask ω C) (γ : ℝ) (o : ℤ) (L : ℕ) (d : ℕ) (z : ℤ) :
    inv (Prefix.leaves γ ω o L) d z ≤ δstar n * (|γ| / δstar n) ^ d := by
  by_cases hd : d = 1
  · subst d
    have a (i : Fin L) : amp (Prefix.leaf γ ω o i) ≤ |γ| := by
      apply amp_le
      intro s
      change |γ * transverse ω (o + i.val)| ≤ _
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (h.amplitude (o + i.val)) (abs_nonneg γ)
    rw [pow_one, show δstar n * (|γ| / δstar n) = |γ| by field_simp [h.positive.ne'], inv_tally]
    simp only [tally, Prefix.leaves, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    by_cases hz : ∃ i : Fin L, (i.val : ℤ) = z
    · obtain ⟨i, rfl⟩ := hz
      rw [Finset.sum_eq_single i]
      · simpa [atSite, Prefix.leaf, Ival.point, Ival.Mem, Ival.hi] using a i
      · intro j _ hj
        have out : ¬ (Ival.point j.val).Mem i.val := by
          intro ⟨a, b⟩
          apply hj
          apply Fin.ext
          simp only [Ival.point, Ival.hi, Nat.cast_zero, add_zero] at a b
          omega
        change (if 1 = 1 ∧ (Ival.point j.val).Mem i.val then _ else 0) = 0
        simp [out]
      · simp
    · have zero (i : Fin L) : atSite 1 z (Prefix.leaf γ ω o i) = 0 := by
        have ne : (i.val : ℤ) ≠ z := fun e => hz ⟨i, e⟩
        have out : ¬ (Ival.point i.val).Mem z := by simp [Ival.point, Ival.Mem, Ival.hi]; omega
        change (if 1 = 1 ∧ (Ival.point i.val).Mem z then _ else 0) = 0
        simp [out]
      simp [zero]
  · rw [inv_vanish]
    · exact mul_nonneg h.positive.le (pow_nonneg (div_nonneg (abs_nonneg _) h.positive.le) _)
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact Ne.symm hd

theorem fact_inv (m : ℕ) : |((m.factorial : ℝ)⁻¹)| ≤ (m.factorial : ℝ)⁻¹ :=
  (abs_of_nonneg (by positivity)).le

theorem fact_succ_inv (m : ℕ) : |(((m + 1).factorial : ℝ)⁻¹)| ≤ (m.factorial : ℝ)⁻¹ := by
  rw [abs_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ m))

/-- **The tail after stage `k`**: short, and through-site `≤ 2 δ_* base(k)^d`. -/
theorem tail_fb (h : Conditions χ n mask ω C) (N : ℕ) (γ : ℝ) (o : ℤ) (L : ℕ) : ∀ k,
    FShort (tailFam (Prefix.run χ n N mask γ ω o L k).tail) ∧
      FB (tailFam (Prefix.run χ n N mask γ ω o L k).tail) (2 * δstar n) (base C k γ (δstar n))
  | 0 => ⟨fun i => Empty.elim i,
      fb_empty _ _ (mul_nonneg (by norm_num) h.positive.le) (base_nonneg h 0 γ)⟩
  | k + 1 => by
    obtain ⟨S, V⟩ := tail_fb h N γ o L k
    have inp := run_inputs h N γ o L k
    set s := Prefix.run χ n N mask γ ω o L k with hs
    set gs := Prefix.generators χ n ω o (k + 1) s with hgs
    set w : ℕ → List (Regular L) :=
      fun m => correction gs (offSeeds s (k + 1)) (ordinarySeeds s (k + 1)) (m + N) with hw
    change FShort (((tailFam s.tail).rotate gs).add (SFam.series w)) ∧
      FB (((tailFam s.tail).rotate gs).add (SFam.series w)) (2 * δstar n) (base C (k + 1) γ (δstar n))
    have δ0 := h.positive.le
    have B0 := base_nonneg h k γ
    have wshort : ∀ m, ∀ x ∈ w m, Short x := by
      intro m x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact short_layer gs _ inp.genShort inp.offShort _ y hy
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact short_layer gs _ inp.genShort inp.ordinaryShort _ y hy
    refine ⟨fshort_add (fshort_rot (fun m => (m.factorial : ℝ)⁻¹) gs inp.genShort S)
      (fshort_series w wshort), ?_⟩
    have R := fb_rot (fun m => (m.factorial : ℝ)⁻¹) fact_inv gs (k + 1) (tailFam s.tail) h.nonneg B0
      (mul_nonneg (by norm_num) δ0) inp.grade inp.genShort S inp.genInv V
    have R' : FB ((tailFam s.tail).rotate gs) (δstar n) (base C (k + 1) γ (δstar n)) :=
      fb_mono R δ0 fun d hd => by rw [base_succ]; exact eight_step _ _ δ0 B0 d hd
    have W : FB (SFam.series w) (δstar n) (base C (k + 1) γ (δstar n)) := by
      apply fb_series
      intro d z T
      let f : ℕ → ℝ := fun p => inv (correction gs (offSeeds s (k + 1)) (ordinarySeeds s (k + 1)) p) d z
      have stop (p : ℕ) (hp : p ∉ Finset.range d) : f p = 0 := by
        apply inv_vanish
        intro x hx
        have e := Prefix.correction_floor _ _ _ 1 p (fun g _ => g.positive) x hx
        simp only [Finset.mem_range, not_lt] at hp
        omega
      have summ : Summable f := summable_of_ne_finset_zero stop
      have e : ∑ m ∈ T, inv (w m) d z = ∑ p ∈ T.map (addRightEmbedding N), f p := by
        rw [Finset.sum_map]; rfl
      rw [e]
      exact (summ.sum_le_tsum _ (fun p _ => inv_nonneg _ _ _)).trans (run_all_fresh h N γ o L k d z)
    exact fb_mono (fb_add R' W) (mul_nonneg (by norm_num) δ0) fun d _ => le_of_eq (by ring)

/-- **The pending families after stage `k`**: short, and through-site `≤ (1+C) δ_* base(k)^d`. -/
theorem prun_fb (h : Conditions χ n mask ω C) (N : ℕ) (γ : ℝ) (o : ℤ) (L : ℕ) : ∀ k,
    FShort (ufam (prun χ n N mask γ ω o L k)) ∧
      FB (ufam (prun χ n N mask γ ω o L k)) ((1 + C) * δstar n) (base C k γ (δstar n))
  | 0 => by
    have δ0 := h.positive.le
    have C1 : (1 : ℝ) ≤ 1 + C := by linarith [h.nonneg]
    change FShort (ufam (single ((Prefix.leaves γ ω o L).filter fun x => !mask (o + x.visit.lo)))) ∧
      FB (ufam (single ((Prefix.leaves γ ω o L).filter fun x => !mask (o + x.visit.lo))))
        ((1 + C) * δstar n) (base C 0 γ (δstar n))
    refine ⟨fshort_single _ fun y hy => ?_, fb_single _ fun d z => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp hy).1
      exact le_rfl
    · refine (inv_filter _ _ d z).trans ((leaves_inv h γ o L d z).trans ?_)
      have e : base C 0 γ (δstar n) = |γ| / δstar n := by unfold base; ring
      rw [e, mul_assoc]
      exact le_mul_of_one_le_left
        (mul_nonneg δ0 (pow_nonneg (div_nonneg (abs_nonneg _) δ0) _)) C1
  | k + 1 => by
    obtain ⟨S, V⟩ := prun_fb h N γ o L k
    have inp := run_inputs h N γ o L k
    have δ0 := h.positive.le
    have B0 := base_nonneg h k γ
    have a0 : 0 ≤ (1 + C) * δstar n := mul_nonneg (by linarith [h.nonneg]) δ0
    set s := Prefix.run χ n N mask γ ω o L k with hs
    set gs := Prefix.generators χ n ω o (k + 1) s with hgs
    set A := prun χ n N mask γ ω o L k with hA
    set offs := offSeeds s (k + 1) with hoffs
    set res := offs.map (Prefix.residual χ n ω o) with hres
    have E : Emb (ufam (prun χ n N mask γ ω o L (k + 1)))
        (((ufam A).rotate gs).add (rot (fun m => ((m + 1).factorial : ℝ)⁻¹) gs (ufam (single res)))) :=
      emb_trans (emb_ufam_append _ _)
        (emb_add (emb_ufam_rotate gs A) (emb_ufam_integral gs (Prefix.residual χ n ω o) (k + 1) offs))
    have rshort : ∀ y ∈ res, Short y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact inp.offShort x hx
    have R1 := fb_rot (fun m => (m.factorial : ℝ)⁻¹) fact_inv gs (k + 1) (ufam A) h.nonneg B0 a0
      inp.grade inp.genShort S inp.genInv V
    have Vres : ∀ d z, inv res d z ≤ ((1 + C) * δstar n) * base C k γ (δstar n) ^ d := by
      intro d z
      refine (inv_map offs (Prefix.residual χ n ω o) (1 + C) (fun _ => rfl) (fun _ => rfl)
        (fun x _ => amp_residual h o x) d z).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (inp.offInv d z) (by linarith [h.nonneg])
    have R2 := fb_rot (fun m => ((m + 1).factorial : ℝ)⁻¹) fact_succ_inv gs (k + 1) (ufam (single res))
      h.nonneg B0 a0 inp.grade inp.genShort (fshort_single res rshort) inp.genInv (fb_single res Vres)
    refine ⟨fshort_of_emb E (fshort_add (fshort_rot (fun m => (m.factorial : ℝ)⁻¹) gs inp.genShort S)
      (fshort_rot _ gs inp.genShort (fshort_single res rshort))), fb_of_emb E ?_⟩
    refine fb_mono (fb_add R1 R2) a0 fun d hd => ?_
    rw [base_succ, ← two_mul]
    exact eight_step _ _ a0 B0 d hd

end Run

/-! ## Reading the bounds at one anchor -/

theorem norm_le_amp {b : Bool} (x : Term L b) : ‖x.value‖ ≤ amp x :=
  GraphRotation.ConnectorGraded.TailBound.op_norm_le _ _ (abs_row_le_amp x)

theorem lo_mem (x : Regular L) (hx : ∃ y : Fin L, (y.val : ℤ) = x.visit.lo) :
    x.visit.Mem ((lo x hx).val : ℤ) := by
  have := Classical.choose_spec hx
  unfold lo
  rw [this]
  exact ⟨le_rfl, by simp [Birth.Geometry.Ival.hi]⟩

theorem growth_ge (C : ℝ) (hC : 0 ≤ C) : 1 + C ≤ 2 * growth C := by
  unfold growth
  have := Real.add_one_le_exp (12 * C)
  linarith

/-- The tail's constant against the envelope with `a ≥ K` stages of growth. -/
theorem env_tail (C : ℝ) (hC : 0 ≤ C) (δ γ : ℝ) (hδ : 0 < δ) (K a p : ℕ) (hK : K ≤ a) :
    δ * base C K γ δ ^ p ≤ δ * (growth C ^ a * |γ| / δ) ^ p := by
  have G1 : 1 ≤ growth C := by unfold growth; linarith [Real.one_le_exp (by linarith : 0 ≤ 12 * C)]
  apply mul_le_mul_of_nonneg_left _ hδ.le
  apply pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by linarith) _) (div_nonneg (abs_nonneg _) hδ.le))
  show growth C ^ K * (|γ| / δ) ≤ _
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hδ.le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ G1 hK) (abs_nonneg _)

/-- The pending constant `1 + C` against the envelope with `a ≥ K + 1` stages of growth. -/
theorem env_pend (C : ℝ) (hC : 0 ≤ C) (δ γ : ℝ) (hδ : 0 < δ) (K a p : ℕ) (hK : K + 1 ≤ a)
    (hp : 1 ≤ p) : (1 + C) * δ * base C K γ δ ^ p ≤ 2 * (δ * (growth C ^ a * |γ| / δ) ^ p) := by
  have G1 : 1 ≤ growth C := by unfold growth; linarith [Real.one_le_exp (by linarith : 0 ≤ 12 * C)]
  have b0 : 0 ≤ base C K γ δ :=
    mul_nonneg (pow_nonneg (by linarith) _) (div_nonneg (abs_nonneg _) hδ.le)
  have e1 : growth C * base C K γ δ ≤ growth C ^ a * |γ| / δ := by
    unfold base
    rw [← mul_assoc, ← pow_succ', ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hδ.le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ G1 hK) (abs_nonneg _)
  have e2 : growth C * base C K γ δ ^ p ≤ (growth C * base C K γ δ) ^ p := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ G1 (by omega)) (pow_nonneg b0 _)
  have e3 := pow_le_pow_left₀ (mul_nonneg (by linarith) b0) e1 p
  have g := growth_ge C hC
  have bp : 0 ≤ δ * base C K γ δ ^ p := mul_nonneg hδ.le (pow_nonneg b0 _)
  calc (1 + C) * δ * base C K γ δ ^ p ≤ (2 * growth C) * (δ * base C K γ δ ^ p) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right g bp
    _ = 2 * (δ * (growth C * base C K γ δ ^ p)) := by ring
    _ ≤ 2 * (δ * (growth C ^ a * |γ| / δ) ^ p) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left (e2.trans e3) hδ.le

end PX.SB.InvAux
