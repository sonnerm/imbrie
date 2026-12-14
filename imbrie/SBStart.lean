import imbrie.SBDefs
import imbrie.RPPrefix
import imbrie.SBInvAux

/-! # SB · the start state satisfies the start invariant (frozen statements, assemblies)

`SB_workorder.md`. Headline: `start_inv` — for `P`, `par` linked by RS's `Sched` (after F1,
`P.a 0 = a_pre`, `P.a 1 = a_0`), the start state `start P n ω o L par plus` with the register
`startReg P n ω o L par` satisfies `RP.StartInv` (clock 1, `GInv`, `RInv`), under the hypotheses
`Hyp` (the numerics of the prefix are those of `P`, a unit-box sample, a bound `C` on the cutoff
profile, and the `ε`-smallness (C-pre′) `8 G^{a_0} ε ≤ τ_0 ε^{κ_pre}`, `G = 8 e^{12C}`).

Batches: S (the prefix families: sums, boxes, lengths), W (the clauses of `WellFormed`), H
(`GHist`, graded finiteness), P (`PendWF`), I (the inventory, `J10`, `J10G`), R (`RInv`). -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace PX.SB

open MBL Matrix ImbrieModel PX.PW PX.RS
open Birth.Stage (Numerics Cutoff)
open ImbrieModel.Prefix.Inventory (growth δstar Short)

/-! ## The hypotheses -/

/-- **The hypotheses of the start.** `n` carries the prefix's numbers (`ε`, `κ_pre`, `τ_0`); `C`
bounds the cutoff profile. `small` is (C-pre′), an upper bound on `ε` by constants fixed before it
(`χ` through `C`, `a_0`, `τ_0`, `κ_pre`); it replaces the paper's `D_{−1} = D̃_pre` for norm-tight
weights (`SB_log.md` §4). -/
structure Hyp (P : Params) (par : PP.RegParams) (n : Numerics) (C : ℝ) (ω : Disorder) : Prop where
  valid : P.Valid
  sched : Sched P par
  eps : n.ε = P.ε
  tau_pos : 0 < n.τ0
  tau_le : n.τ0 ≤ 1
  kpre : 0 ≤ n.κpre
  cinvt : 0 ≤ P.Cinvt
  unit : AJGood.UnitBox ω
  C_nonneg : 0 ≤ C
  profile : ∀ u, |P.χ.χ u| ≤ C
  small : 8 * growth C ^ P.a 1 * P.ε ≤ δstar n

/-- The inventory envelope `δ_* (G^{a_0} |γ| / δ_*)^p` (`Prefix.Inventory.base` with one more
stage of growth than the prefix has). -/
def env (P : Params) (n : Numerics) (C : ℝ) (p : ℕ) : ℝ :=
  δstar n * (growth C ^ P.a 1 * |P.γ| / δstar n) ^ p

variable {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder} {o : ℤ}
  {L : ℕ} {plus : Config L}

/-! ## Batch S: the prefix families -/

section sbsAux
open Birth.Geometry (Ival)
open ImbrieModel.Prefix (Regular Generator Term layer scale total mass)

/-- sbs: short, with left end in the box `[0, L)`. -/
def sbs_P {L : ℕ} {b : Bool} (x : Prefix.Term L b) : Prop :=
  Short x ∧ 0 ≤ x.visit.lo ∧ x.visit.lo < L

/-- sbs: `y` descends from `x`: contains its visit, reach inequality. -/
def sbs_D {L : ℕ} (x y : Prefix.Regular L) : Prop :=
  x.visit ≤ y.visit ∧ y.visit.len + x.degree ≤ x.visit.len + y.degree

theorem sbs_hull_lo (I J : Ival) : (I.hull J).lo = min I.lo J.lo := by
  simp [Ival.hull, Ival.ofEnds]

theorem sbs_layer_P {L : ℕ} {gs : List (Prefix.Generator L)} {xs : List (Prefix.Regular L)}
    (G : ∀ g ∈ gs, sbs_P g) (X : ∀ x ∈ xs, sbs_P x) (k : ℕ) :
    ∀ y ∈ Prefix.layer gs xs k, sbs_P y := by
  induction k with
  | zero => exact X
  | succ k ih =>
    intro y hy
    obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp hy
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
    split at h
    · rename_i join
      obtain rfl := List.mem_singleton.mp h
      obtain ⟨gs1, gl0, gl1⟩ := G g hg
      obtain ⟨hs, xl0, xl1⟩ := ih x hx
      refine ⟨?_, ?_, ?_⟩
      · exact (Prefix.Inventory.hull_len _ _ join).trans (Nat.add_le_add gs1 hs)
      · show 0 ≤ (g.visit.hull x.visit).lo
        rw [sbs_hull_lo]; exact le_min gl0 xl0
      · show (g.visit.hull x.visit).lo < L
        rw [sbs_hull_lo]; exact lt_of_le_of_lt (min_le_left _ _) gl1
    · contradiction

theorem sbs_layer_D {L : ℕ} {gs : List (Prefix.Generator L)} {xs : List (Prefix.Regular L)}
    (G : ∀ g ∈ gs, Short g) (k : ℕ) :
    ∀ y ∈ Prefix.layer gs xs k, ∃ x ∈ xs, sbs_D x y := by
  induction k with
  | zero => intro y hy; exact ⟨y, hy, ⟨le_refl _, le_refl _⟩, le_refl _⟩
  | succ k ih =>
    intro y hy
    obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp hy
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
    split at h
    · rename_i join
      obtain rfl := List.mem_singleton.mp h
      obtain ⟨x0, hx0, d1, d2⟩ := ih x hx
      refine ⟨x0, hx0, ?_, ?_⟩
      · have h2 := Ival.right_le_hull g.visit x.visit
        exact ⟨h2.1.trans d1.1, d1.2.trans h2.2⟩
      · have := Prefix.Inventory.hull_len _ _ join
        have hg' := G g hg
        change (g.visit.hull x.visit).len + x0.degree ≤ x0.visit.len + (g.degree + x.degree)
        unfold Short at hg'
        omega
    · contradiction

/-- sbs: every word of the tail is `sbs_P`. -/
def sbs_T {L N : ℕ} (t : Prefix.Tail L N) : Prop := ∀ i, sbs_P ((tailFam t).term i)

theorem sbs_correction_P {L : ℕ} {gs : List (Prefix.Generator L)} {off ord : List (Prefix.Regular L)}
    (G : ∀ g ∈ gs, sbs_P g) (O : ∀ x ∈ off, sbs_P x) (R : ∀ x ∈ ord, sbs_P x) (k : ℕ) :
    ∀ x ∈ Prefix.correction gs off ord k, sbs_P x := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact sbs_layer_P G O _ y hy
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact sbs_layer_P G R _ y hy

theorem sbs_T_rotate {L N : ℕ} {gs : List (Prefix.Generator L)} {t : Prefix.Tail L N}
    (G : ∀ g ∈ gs, sbs_P g) (T : sbs_T t) : sbs_T (.rotate gs t) := by
  intro x
  have := sbs_layer_P G (fun z hz => by rw [List.mem_singleton] at hz; subst hz; exact T x.1) x.2.1
    ((Prefix.layer gs [(tailFam t).term x.1] x.2.1).get x.2.2) (List.get_mem _ _)
  exact this

theorem sbs_T_add {L N : ℕ} {t u : Prefix.Tail L N} (T : sbs_T t) (U : sbs_T u) :
    sbs_T (.add t u) := by
  intro i
  rcases i with i | i
  · exact T i
  · exact U i

theorem sbs_T_word {L N : ℕ} {gs : List (Prefix.Generator L)} {off ord : List (Prefix.Regular L)}
    (G : ∀ g ∈ gs, sbs_P g) (O : ∀ x ∈ off, sbs_P x) (R : ∀ x ∈ ord, sbs_P x) :
    sbs_T (Prefix.wordTail N gs off ord) := by
  intro i
  exact sbs_correction_P G O R _ _ (List.get_mem _ _)

/-- sbs: the run invariant. -/
def sbs_S {L N : ℕ} (s : Prefix.State L N) : Prop :=
  (∀ x ∈ s.regular, sbs_P x) ∧ (∀ x ∈ s.diagonal, sbs_P x) ∧ sbs_T s.tail

theorem sbs_advance {L N : ℕ} (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (j : ℕ)
    (s : Prefix.State L N) (h : sbs_S s) : sbs_S (Prefix.advance χ n ω o j s) := by
  obtain ⟨hr, hd, ht⟩ := h
  have chosen : ∀ x ∈ s.regular.filter (Prefix.select j), sbs_P x :=
    fun x hx => hr x (List.mem_filter.mp hx).1
  have carry : ∀ x ∈ s.regular.filter fun x => !Prefix.select j x, sbs_P x :=
    fun x hx => hr x (List.mem_filter.mp hx).1
  have O : ∀ x ∈ (s.regular.filter (Prefix.select j)).map Prefix.offPart, sbs_P x := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact chosen z hz
  have D : ∀ x ∈ s.diagonal ++ (s.regular.filter (Prefix.select j)).map Prefix.diagonalPart,
      sbs_P x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hd x h
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
      exact chosen z hz
  have G : ∀ g ∈ Prefix.generators χ n ω o j s, sbs_P g := by
    intro g hg
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hg
    exact O z hz
  have R : ∀ x ∈ (s.diagonal ++ (s.regular.filter (Prefix.select j)).map Prefix.diagonalPart) ++
      s.regular.filter (fun x => !Prefix.select j x), sbs_P x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact D x h
    · exact carry x h
  refine ⟨?_, D, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact carry x h
    · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp h
      exact sbs_correction_P G O R p x hp
  · exact sbs_T_add (sbs_T_rotate G ht) (sbs_T_word G O R)

theorem sbs_run {L : ℕ} (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (k : ℕ) : sbs_S (Prefix.run χ n N mask γ ω o L k) := by
  induction k with
  | zero =>
    refine ⟨?_, by simp [Prefix.run, Prefix.initial], by
      intro i; exact i.elim⟩
    intro x hx
    obtain ⟨hx, hm⟩ := List.mem_filter.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    refine ⟨le_rfl, ?_, ?_⟩
    · exact Int.natCast_nonneg _
    · show (i.val : ℤ) < L
      exact_mod_cast i.2
  | succ k ih => exact sbs_advance _ _ _ _ _ _ ih

theorem sbs_D_trans {L : ℕ} {x z y : Prefix.Regular L} (a : sbs_D x z) (b : sbs_D z y)
    (_hz : Short z) : sbs_D x y := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  exact ⟨⟨b1.1.trans a1.1, a1.2.trans b1.2⟩, by unfold Short at _hz; omega⟩

/-- sbs: a pending origin's invariant. -/
def sbs_Q {L : ℕ} (p : POrig L) : Prop := sbs_P p.seed ∧ ∀ i, sbs_D p.seed (p.fam.term i)

theorem sbs_pstep {L N : ℕ} (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (j : ℕ)
    (s : Prefix.State L N) (hs : sbs_S s) (ps : List (POrig L)) (h : ∀ p ∈ ps, sbs_Q p) :
    ∀ p ∈ pstep χ n ω o j s ps, sbs_Q p := by
  have O : ∀ x ∈ (s.regular.filter (Prefix.select j)).map Prefix.offPart, sbs_P x := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact hs.1 z (List.mem_filter.mp hz).1
  have G : ∀ g ∈ Prefix.generators χ n ω o j s, sbs_P g := by
    intro g hg
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hg
    exact O z hz
  intro p hp
  unfold pstep at hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨q1, q2⟩ := h q hq
    refine ⟨q1, ?_⟩
    intro i
    obtain ⟨a, m, b⟩ := i
    have mem := List.get_mem (Prefix.layer (Prefix.generators χ n ω o j s) [q.fam.term a] m) b
    obtain ⟨x0, hx0, d⟩ := sbs_layer_D (fun g hg => (G g hg).1) m _ mem
    rw [List.mem_singleton] at hx0
    subst hx0
    have hz : Short (q.fam.term a) := by
      have := q2 a
      obtain ⟨_, d2⟩ := this
      have := q1.1
      unfold Short at *
      omega
    exact sbs_D_trans (q2 a) d hz
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy' := hs.1 y (List.mem_filter.mp hy).1
    refine ⟨hy', ?_⟩
    intro i
    obtain ⟨m, b⟩ := i
    have mem := List.get_mem (Prefix.layer (Prefix.generators χ n ω o j s)
      [Prefix.residual χ n ω o (Prefix.offPart y)] m) b
    obtain ⟨x0, hx0, d⟩ := sbs_layer_D (fun g hg => (G g hg).1) m _ mem
    rw [List.mem_singleton] at hx0
    subst hx0
    exact d

theorem sbs_prun {L : ℕ} (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (k : ℕ) : ∀ p ∈ prun χ n N mask γ ω o L k, sbs_Q p := by
  induction k with
  | zero =>
    intro p hp
    unfold prun pinit at hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx, hm⟩ := List.mem_filter.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    refine ⟨⟨le_rfl, Int.natCast_nonneg _, ?_⟩, ?_⟩
    · show (i.val : ℤ) < L
      exact_mod_cast i.2
    · intro j
      obtain ⟨j, hj⟩ := j
      rcases j with _ | j
      · exact ⟨⟨le_refl _, le_refl _⟩, le_refl _⟩
      · exfalso
        have : j + 1 < 1 := hj
        omega
  | succ k ih => exact sbs_pstep _ _ _ _ _ _ (sbs_run _ _ _ _ _ _ _ _) _ ih

theorem sbs_box {L : ℕ} {b : Bool} {x : Prefix.Term L b} (h : sbs_P x) :
    ∃ y : Fin L, (y.val : ℤ) = x.visit.lo :=
  ⟨⟨x.visit.lo.toNat, by have := h.2.1; have := h.2.2; omega⟩, by have := h.2.1; simp; omega⟩

theorem sbs_ord (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
    (i : (ordFam P n ω o L).idx) : sbs_P ((ordFam P n ω o L).term i) := by
  have R := sbs_run (L := L) P.χ n (K P) (mask n ω) P.γ ω o (K P)
  rcases i with i | i
  · exact R.1 _ (List.get_mem _ _)
  · exact R.2.2 i

theorem sbs_diag (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
    (i : Fin (out P n ω o L).diagonal.length) : sbs_P ((out P n ω o L).diagonal.get i) :=
  (sbs_run (L := L) P.χ n (K P) (mask n ω) P.γ ω o (K P)).2.1 _ (List.get_mem _ _)

theorem sbs_orig (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
    (r : Fin (origs P n ω o L).length) : sbs_Q ((origs P n ω o L).get r) :=
  sbs_prun P.χ n (K P) (mask n ω) P.γ ω o (K P) _ (List.get_mem _ _)

theorem sbs_sum_get {α β : Type*} [AddCommMonoid β] (xs : List α) (g : α → β) :
    (xs.map g).sum = ∑ j : Fin xs.length, g (xs.get j) := by
  conv_lhs => rw [← List.ofFn_get xs]
  rw [List.map_ofFn, List.sum_ofFn]; rfl

theorem sbs_total_get {L : ℕ} {b : Bool} (xs : List (Term L b)) :
    total xs = ∑ j : Fin xs.length, (xs.get j).value := sbs_sum_get xs _

theorem sbs_mass_get {L : ℕ} {b : Bool} (xs : List (Term L b)) :
    Prefix.mass xs = ∑ j : Fin xs.length, ‖(xs.get j).value‖ := sbs_sum_get xs _

/-- sbs: a family is absolutely summable with the given sum. -/
def sbs_Abs {L : ℕ} (F : SFam L) (a : Op L) : Prop :=
  Summable (fun i => ‖(F.term i).value‖) ∧ HasSum (fun i => (F.term i).value) a

theorem sbs_Abs_empty (L : ℕ) : sbs_Abs (SFam.empty L) 0 :=
  haveI : Fintype (SFam.empty L).idx := inferInstanceAs (Fintype Empty)
  ⟨Summable.of_finite, by
    have := hasSum_fintype (fun i : (SFam.empty L).idx => ((SFam.empty L).term i).value)
    convert this using 1
    exact (Finset.sum_eq_zero (fun i _ => Empty.elim (i : Empty))).symm⟩

theorem sbs_Abs_add {L : ℕ} {F G : SFam L} {a b : Op L} (hF : sbs_Abs F a) (hG : sbs_Abs G b) :
    sbs_Abs (F.add G) (a + b) :=
  ⟨Summable.sum _ hF.1 hG.1, HasSum.sum hF.2 hG.2⟩

theorem sbs_Abs_ofList {L : ℕ} (x : Regular L) : sbs_Abs (SFam.ofList [x]) x.value := by
  have : Fintype (SFam.ofList [x]).idx := inferInstanceAs (Fintype (Fin _))
  refine ⟨Summable.of_finite, ?_⟩
  have := hasSum_fintype (fun j : Fin [x].length => ((SFam.ofList [x]).term j).value)
  simp [SFam.ofList] at this ⊢

/-- sbs: finite fibres. -/
theorem sbs_sigma_hasSum {L : ℕ} {ι : ℕ → Type} [∀ k, Fintype (ι k)] (f : ∀ k, ι k → Op L)
    (a : Op L) (hs : Summable (fun x : Σ k, ι k => ‖f x.1 x.2‖))
    (hv : HasSum (fun k => ∑ j, f k j) a) : HasSum (fun x : Σ k, ι k => f x.1 x.2) a := by
  refine HasSum.sigma_of_hasSum hv (fun k => ?_) hs.of_norm
  exact hasSum_fintype _

theorem sbs_Abs_series {L : ℕ} (words : ℕ → List (Regular L))
    (hm : Summable fun k => mass (words k)) (hs : Summable fun k => total (words k)) :
    sbs_Abs (SFam.series words) (∑' k, total (words k)) := by
  have hn : Summable (fun x : Σ k, Fin (words k).length => ‖((words x.1).get x.2).value‖) := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    refine hm.congr (fun k => ?_)
    rw [tsum_fintype, sbs_mass_get]
  refine ⟨hn, ?_⟩
  apply sbs_sigma_hasSum (fun k j => ((words k).get j).value) _ hn
  simp only [← sbs_total_get]
  exact hs.hasSum

/-- sbs: the exponential-series constant of a list of generators. -/
def sbs_K {L : ℕ} (gs : List (Generator L)) : ℝ :=
  ∑' m : ℕ, (2 * mass gs) ^ m / (m.factorial : ℝ)

theorem sbs_fiber_aux {L : ℕ} (gs : List (Generator L)) (x : Regular L) (c : ℕ → ℝ)
    (hc : ∀ k, |c k| ≤ (k.factorial : ℝ)⁻¹) :
    Summable (fun y : Σ m : ℕ, Fin (layer gs [x] m).length =>
      ‖(scale (c y.1) ((layer gs [x] y.1).get y.2)).value‖) ∧
    ∑' y : Σ m : ℕ, Fin (layer gs [x] m).length,
      ‖(scale (c y.1) ((layer gs [x] y.1).get y.2)).value‖ ≤ sbs_K gs * ‖x.value‖ := by
  set f : (Σ m : ℕ, Fin (layer gs [x] m).length) → ℝ :=
    fun y => ‖(scale (c y.1) ((layer gs [x] y.1).get y.2)).value‖ with hf
  have fiber (m : ℕ) : ∑' j : Fin (layer gs [x] m).length, f ⟨m, j⟩ =
      mass ((layer gs [x] m).map (scale (c m))) := by
    rw [tsum_fintype]
    have := sbs_sum_get (layer gs [x] m) (fun y => ‖(scale (c m) y).value‖)
    simp only [hf]
    rw [← this]
    simp [mass, List.map_map, Function.comp_def]
  have hx : mass [x] = ‖x.value‖ := by simp [mass]
  have bound (m : ℕ) : mass ((layer gs [x] m).map (scale (c m))) ≤
      (2 * mass gs) ^ m / (m.factorial : ℝ) * ‖x.value‖ := by
    rw [Prefix.mass_scaled]
    calc |c m| * mass (layer gs [x] m) ≤ (m.factorial : ℝ)⁻¹ * ((2 * mass gs) ^ m * mass [x]) :=
          mul_le_mul (hc m) (Prefix.layer_mass gs [x] m) (Prefix.mass_nonneg _) (by positivity)
      _ = _ := by rw [hx]; ring
  have hsum : Summable (fun m : ℕ => (2 * mass gs) ^ m / (m.factorial : ℝ) * ‖x.value‖) :=
    (Real.summable_pow_div_factorial _).mul_right _
  have hsumm : Summable (fun m : ℕ => ∑' j : Fin (layer gs [x] m).length, f ⟨m, j⟩) := by
    refine Summable.of_nonneg_of_le (fun m => tsum_nonneg fun j => norm_nonneg _) (fun m => ?_) hsum
    rw [fiber]; exact bound m
  have hS : Summable f := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨fun _ => Summable.of_finite, hsumm⟩
  refine ⟨hS, ?_⟩
  rw [hS.tsum_sigma' (fun _ => Summable.of_finite)]
  calc ∑' m, ∑' j : Fin (layer gs [x] m).length, f ⟨m, j⟩
      ≤ ∑' m : ℕ, (2 * mass gs) ^ m / (m.factorial : ℝ) * ‖x.value‖ := by
        refine Summable.tsum_le_tsum (fun m => ?_) hsumm hsum
        rw [fiber]; exact bound m
    _ = sbs_K gs * ‖x.value‖ := by rw [sbs_K, tsum_mul_right]

theorem sbs_fiber_hasSum {L : ℕ} (gs : List (Generator L)) (x : Regular L) (c : ℕ → ℝ)
    (hc : ∀ k, |c k| ≤ (k.factorial : ℝ)⁻¹) (a : Op L)
    (hv : HasSum (fun k => total ((layer gs [x] k).map (scale (c k)))) a) :
    HasSum (fun y : Σ m : ℕ, Fin (layer gs [x] m).length =>
      (scale (c y.1) ((layer gs [x] y.1).get y.2)).value) a := by
  refine sbs_sigma_hasSum (fun m j => (scale (c m) ((layer gs [x] m).get j)).value) a
    (sbs_fiber_aux gs x c hc).1 ?_
  convert hv using 2 with m
  rw [← sbs_sum_get (layer gs [x] m) (fun y => (scale (c m) y).value)]
  simp [total, List.map_map, Function.comp_def]

theorem sbs_Abs_rotate {L : ℕ} (gs : List (Generator L)) {F : SFam L} {a : Op L}
    (h : sbs_Abs F a) : sbs_Abs (F.rotate gs) (Prefix.conjugate (total gs) a) := by
  have hc : ∀ k : ℕ, |((k.factorial : ℝ)⁻¹)| ≤ (k.factorial : ℝ)⁻¹ :=
    fun k => (abs_of_nonneg (by positivity)).le
  set f : (Σ i : F.idx, Σ m : ℕ, Fin (layer gs [F.term i] m).length) → ℝ :=
    fun y => ‖((F.rotate gs).term y).value‖ with hf
  have hS : Summable f := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun i => (sbs_fiber_aux gs (F.term i) _ hc).1, ?_⟩
    refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun _ => norm_nonneg _) (fun i => ?_)
      (h.1.mul_left (sbs_K gs))
    exact (sbs_fiber_aux gs (F.term i) _ hc).2
  refine ⟨hS, ?_⟩
  have hg : HasSum (fun i => Prefix.conjugate (total gs) (F.term i).value)
      (Prefix.conjugate (total gs) a) := (h.2.mul_left _).mul_right _
  refine HasSum.sigma_of_hasSum hg (fun i => ?_) hS.of_norm
  have := sbs_fiber_hasSum gs (F.term i) _ hc (Prefix.conjugate (total gs) (F.term i).value)
    (by simpa using Prefix.full_words gs [F.term i])
  exact this

theorem sbs_Abs_integral {L : ℕ} (gs : List (Generator L)) (x : Regular L) (a : Op L)
    (hv : HasSum (fun k => total ((layer gs [x] k).map (scale (((k + 1).factorial : ℝ)⁻¹)))) a) :
    sbs_Abs (SFam.integral gs x) a := by
  have hc : ∀ k : ℕ, |(((k + 1).factorial : ℝ)⁻¹)| ≤ (k.factorial : ℝ)⁻¹ := by
    intro k
    rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))
  exact ⟨(sbs_fiber_aux gs x _ hc).1, sbs_fiber_hasSum gs x _ hc a hv⟩

theorem sbs_mass_append {L : ℕ} {b : Bool} (xs ys : List (Term L b)) :
    mass (xs ++ ys) = mass xs + mass ys := by simp [mass]

theorem sbs_correction_mass {L : ℕ} (N : ℕ) (gs : List (Generator L)) (off ord : List (Regular L)) :
    Summable fun k => mass (Prefix.correction gs off ord (k + N)) := by
  have h : Summable fun k => mass (Prefix.correction gs off ord k) := by
    have a := (summable_nat_add_iff (f := fun k : ℕ => mass ((layer gs off k).map
      (scale ((k : ℝ) / (k + 1).factorial)))) 1).mpr (Prefix.absolute_principal gs off)
    have b := (summable_nat_add_iff (f := fun k : ℕ => mass ((layer gs ord k).map
      (scale ((k.factorial : ℝ)⁻¹)))) 1).mpr (Prefix.absolute_full gs ord)
    refine (a.add b).congr (fun k => ?_)
    rw [Prefix.correction, sbs_mass_append]
  exact (summable_nat_add_iff (f := fun k => mass (Prefix.correction gs off ord k)) N).mpr h

theorem sbs_wordTail_abs {L : ℕ} (N : ℕ) (gs : List (Generator L)) (off ord : List (Regular L)) :
    sbs_Abs (tailFam (Prefix.wordTail N gs off ord)) (Prefix.wordTail N gs off ord).value := by
  have hs : Summable fun k => total (Prefix.correction gs off ord (k + N)) :=
    (summable_nat_add_iff (f := fun k => total (Prefix.correction gs off ord k)) N).mpr
      (Prefix.correction_series gs (0 : Op L) off ord).summable
  exact sbs_Abs_series _ (sbs_correction_mass N gs off ord) hs

theorem sbs_tail_abs {L : ℕ} (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (k : ℕ) :
    sbs_Abs (tailFam (Prefix.run χ n N mask γ ω o L k).tail)
      (Prefix.run χ n N mask γ ω o L k).tail.value := by
  induction k with
  | zero => exact sbs_Abs_empty L
  | succ k ih =>
    exact sbs_Abs_add (sbs_Abs_rotate _ ih) (sbs_wordTail_abs _ _ _ _)

end sbsAux

/-- **S-1** Every sector of the prefix lies in the box: `Keep` only drops zeros. -/
theorem keep_iff (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ) :
    (∀ i, Keep ((ordFam P n ω o L).term i) ↔ ((ordFam P n ω o L).term i).value ≠ 0) ∧
    (∀ i, Keep ((out P n ω o L).diagonal.get i) ↔ ((out P n ω o L).diagonal.get i).value ≠ 0) ∧
    (∀ r i, KeepP ((origs P n ω o L).get r) (((origs P n ω o L).get r).fam.term i) ↔
      (((origs P n ω o L).get r).fam.term i).value ≠ 0) := by
  refine ⟨fun i => ?_, fun i => ?_, fun r i => ?_⟩
  · exact ⟨fun h => h.1, fun h => ⟨h, sbs_box (sbs_ord P n ω o L i)⟩⟩
  · exact ⟨fun h => h.1, fun h => ⟨h, sbs_box (sbs_diag P n ω o L i)⟩⟩
  · exact ⟨fun h => h.1, fun h => ⟨h, sbs_box (sbs_orig P n ω o L r).1⟩⟩

/-- **S-2** The tail's words: absolutely summable, with sum the tail's value. -/
theorem tail_hasSum (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ) :
    Summable (fun i => ‖((tailFam (out P n ω o L).tail).term i).value‖) ∧
    HasSum (fun i => ((tailFam (out P n ω o L).tail).term i).value) (out P n ω o L).tail.value :=
  sbs_tail_abs P.χ n (K P) (mask n ω) P.γ ω o (K P)

/-- **S-3** The pending families run beside `Prefix.run`: same origins, same creation stage, the
origin record is the stored raw residual, and the family sums (absolutely) to the stored
`current`. -/
theorem prun_spec (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder)
    (o : ℤ) (L k : ℕ) :
    List.Forall₂ (fun (p : POrig L) (q : Prefix.Origin L) => p.born = q.born ∧
        p.seed.value = q.residual ∧
        Summable (fun i => ‖(p.fam.term i).value‖) ∧
        HasSum (fun i => (p.fam.term i).value) q.current)
      (prun χ n N mask γ ω o L k) (Prefix.run χ n N mask γ ω o L k).pending := by
  induction k with
  | zero =>
    show List.Forall₂ _ (pinit mask γ ω o L) (Prefix.initial N mask γ ω o L).pending
    unfold pinit Prefix.initial
    simp only
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr (fun x _ => ⟨rfl, rfl, ?_⟩)
    exact sbs_Abs_ofList x
  | succ k ih =>
    show List.Forall₂ _ (pstep χ n ω o (k + 1) (Prefix.run χ n N mask γ ω o L k)
      (prun χ n N mask γ ω o L k)) (Prefix.advance χ n ω o (k + 1)
        (Prefix.run χ n N mask γ ω o L k)).pending
    set s := Prefix.run χ n N mask γ ω o L k with hs
    unfold pstep Prefix.advance
    simp only
    refine List.rel_append ?_ ?_
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine ih.imp (fun p q h => ⟨h.1, h.2.1, ?_⟩)
      exact sbs_Abs_rotate _ h.2.2
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr (fun x _ => ⟨rfl, ?_, ?_⟩)
      · exact (Prefix.residual_value χ n ω o x)
      · exact sbs_Abs_integral _ _ _ (Prefix.fresh_words χ n ω o (k + 1) _ x)

/-- **S-4** Lengths: every record of the start is short (`|I| ≤ p`); a pending record's visit
contains its origin record's, with `|I_q| + n_o ≤ |I_o⁰| + p_q` (the reach of (P3)); origin
records are short. -/
theorem lengths (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ) :
    (∀ i, Short ((ordFam P n ω o L).term i)) ∧
    (∀ i, Short ((out P n ω o L).diagonal.get i)) ∧
    (∀ r, Short ((origs P n ω o L).get r).seed) ∧
    (∀ r i, ((origs P n ω o L).get r).seed.visit ≤ (((origs P n ω o L).get r).fam.term i).visit ∧
      (((origs P n ω o L).get r).fam.term i).visit.len + ((origs P n ω o L).get r).seed.degree ≤
        ((origs P n ω o L).get r).seed.visit.len +
          (((origs P n ω o L).get r).fam.term i).degree) :=
  ⟨fun i => (sbs_ord P n ω o L i).1, fun i => (sbs_diag P n ω o L i).1,
    fun r => (sbs_orig P n ω o L r).1.1, fun r i => (sbs_orig P n ω o L r).2 i⟩

/-! ## Batch W: `WellFormed` at clock 1 -/

theorem w_tw_pos (hΓ : 0 < P.Γ) (x : Prefix.Regular L) (hx : x.value ≠ 0) : 0 < tw P x := by
  unfold tw
  have : 0 < ‖x.value‖ := norm_pos_iff.2 hx
  positivity

theorem w_j0 (h : Hyp P par n C ω) : J0 ω o (startSt P n ω o L plus) := by
  have hΓ : 0 < P.Γ := by
    unfold Params.Γ; exact Real.rpow_pos_of_pos h.valid.ε_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · exact Prefix.regular_hermitian _
    · exact ((ordFam P n ω o L).term i.1).positive
    · exact w_tw_pos hΓ _ i.2.1
  · intro q
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Prefix.regular_hermitian _
    · exact (pendTerm P n ω o L q).positive
    · exact w_tw_pos hΓ _ q.2.2.1
    · exact subset_rfl
  · intro j
    rcases j with b | i
    · exact bareTerm_isHermitian ω o b
    · exact Prefix.regular_hermitian _
  · intro j src hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.bare src at hj
      cases hj
      exact ⟨rfl, rfl⟩
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hj
      cases hj
  · intro j p x α I0 hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
      cases hj
      exact ⟨(posTerm P n ω o L i).positive, w_tw_pos hΓ _ i.2.1⟩

theorem w_mem_buf (I : Birth.Geometry.Ival) (j : Fin L) :
    j ∈ buf I ↔ I.lo ≤ (j.val : ℤ) + 1 ∧ (j.val : ℤ) ≤ I.hi + 1 := by
  unfold buf
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem w_card_buf (I : Birth.Geometry.Ival) : (buf (L := L) I).card ≤ I.len + 2 := by
  have : (buf (L := L) I).card ≤ (Finset.range (I.len + 2)).card := by
    apply Finset.card_le_card_of_injOn (fun j : Fin L => (j.val + 1 - I.lo).toNat)
    · intro j hj
      have hj' : I.lo ≤ (j.val : ℤ) + 1 ∧ (j.val : ℤ) ≤ I.hi + 1 := by
        exact (w_mem_buf I j).1 (Finset.mem_coe.1 hj)
      simp only [Finset.coe_range, Set.mem_Iio]
      unfold Birth.Geometry.Ival.len Birth.Geometry.Ival.hi at *
      omega
    · intro a ha b hb hab
      have ha' : I.lo ≤ (a.val : ℤ) + 1 := by
        exact ((w_mem_buf I a).1 (Finset.mem_coe.1 ha)).1
      have hb' : I.lo ≤ (b.val : ℤ) + 1 := by
        exact ((w_mem_buf I b).1 (Finset.mem_coe.1 hb)).1
      apply Fin.ext
      simp only at hab
      omega
  simpa using this

theorem w_card_buf_le (P : Params) (hP : P.Valid) (x : Prefix.Regular L) (hs : Short x) :
    (buf (L := L) x.visit).card ≤ P.s * x.degree := by
  have h1 := w_card_buf (L := L) x.visit
  have h2 : 1 ≤ x.visit.len := by unfold Birth.Geometry.Ival.len; omega
  have h3 := hP.three_le_s
  have h4 : 3 * x.degree ≤ P.s * x.degree := Nat.mul_le_mul_right _ h3
  unfold Short at hs
  omega

theorem w_j3 (h : Hyp P par n C ω) : J3 P (startSt P n ω o L plus) := by
  refine ⟨?_, ?_⟩
  · intro i
    exact w_card_buf_le P h.valid _ ((lengths P n ω o L).1 i.1)
  · intro j p x α I0 hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
      cases hj
      exact w_card_buf_le P h.valid _ ((lengths P n ω o L).2.1 i.1)

theorem w_j7 (h : Hyp P par n C ω) : J7 P (startSt P n ω o L plus) := by
  intro j p x α I0 hj
  rcases j with b | i
  · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
    cases hj
  · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
    cases hj
    have hs := (lengths P n ω o L).2.1 i.1
    have h1 := w_card_buf (L := L) (posTerm P n ω o L i).visit
    have h2 : 1 ≤ (posTerm P n ω o L i).visit.len := by unfold Birth.Geometry.Ival.len; omega
    have h5 := h.valid.Cph
    change ((buf (L := L) (posTerm P n ω o L i).visit).card : ℝ) ≤ P.Cph * ((posTerm P n ω o L i).degree : ℝ)
    have hs' : (posTerm P n ω o L i).visit.len ≤ (posTerm P n ω o L i).degree := hs
    have : (buf (L := L) (posTerm P n ω o L i).visit).card ≤ 3 * (posTerm P n ω o L i).degree := by omega
    have h6 : ((buf (L := L) (posTerm P n ω o L i).visit).card : ℝ) ≤ 3 * ((posTerm P n ω o L i).degree : ℝ) := by
      exact_mod_cast this
    have h7 : (0:ℝ) ≤ ((posTerm P n ω o L i).degree : ℝ) := Nat.cast_nonneg _
    exact h6.trans (mul_le_mul_of_nonneg_right h5 h7)

theorem w_j6 (h : Hyp P par n C ω) : J6 P (startSt P n ω o L plus) := by
  have hΓ : 0 < P.Γ := by
    unfold Params.Γ; exact Real.rpow_pos_of_pos h.valid.ε_pos _
  have key : ∀ x : Prefix.Regular L, ‖x.value‖ ≤ P.M (tw P x) x.degree := by
    intro x
    unfold Params.M tw
    rw [div_mul_cancel₀ _ (pow_pos hΓ _).ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; exact key _
  · intro q; exact key _
  · intro j p x α I0 hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
      cases hj
      exact key _
  · intro j K ρ hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.table K ρ at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hj
      cases hj

theorem w_j8 (h : Hyp P par n C ω) : J8 P (startSt P n ω o L plus) := by
  have hno : ∀ j : (startSt P n ω o L plus).aIdx, ¬ ((startSt P n ω o L plus).atom j).IsTable := by
    intro j ⟨K, ρ, hj⟩
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.table K ρ at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hj
      cases hj
  refine ⟨?_, ?_⟩
  · intro j K ρ hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.table K ρ at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hj
      cases hj
  · intro c
    rw [Finset.sum_eq_zero]
    · exact mul_nonneg h.valid.Cref (Nat.cast_nonneg _)
    · intro j hj
      exact absurd (Finset.mem_filter.1 hj).2.1 (hno j)

theorem w_j1 (_h : Hyp P par n C ω) : J1 (startSt P n ω o L plus) := by
  refine ⟨?_, ?_⟩
  · intro c j _ Q
    exact Commute.one_right _
  · intro (c : Fin L) _
    refine ⟨?_, rfl⟩
    exact card_cell_single c

theorem w_booking_buf (I : Birth.Geometry.Ival) (y : Fin L) (hy : y ∈ buf I) :
    (Partition.single L).IsBooking (buf I) := by
  refine ⟨⟨y, hy⟩, ?_⟩
  intro a b c ha hb hac hcb
  have ha' := (w_mem_buf I a).1 ha
  have hb' := (w_mem_buf I b).1 hb
  have := Fin.le_def.1 hac
  have := Fin.le_def.1 hcb
  refine (w_mem_buf I c).2 ⟨?_, ?_⟩ <;> omega

theorem w_lo_mem (x : Prefix.Regular L) (hx : ∃ y : Fin L, (y.val : ℤ) = x.visit.lo) :
    lo x hx ∈ buf x.visit := by
  have hy := Classical.choose_spec hx
  refine (w_mem_buf _ _).2 ⟨?_, ?_⟩
  · unfold lo; omega
  · unfold lo Birth.Geometry.Ival.hi; have := x.visit.span.zero_le; omega

theorem w_support_buf (x : Prefix.Regular L) :
    MFI.SupportedOn ((Partition.single L).phys (buf x.visit)) x.value := by
  rw [phys_single]
  apply ImbrieModel.CrowdedRun.sector_support
  intro i hi
  exact (w_mem_buf _ _).2 hi

theorem w_j2 (_h : Hyp P par n C ω) : J2 (startSt P n ω o L plus) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hm := w_lo_mem ((ordFam P n ω o L).term i.1) i.2.2
    refine ⟨w_support_buf _, ?_, w_booking_buf _ _ hm⟩
    show lo ((ordFam P n ω o L).term i.1) i.2.2 ∈
      (Partition.single L).phys (buf ((ordFam P n ω o L).term i.1).visit)
    rw [phys_single]; exact hm
  · intro q
    have hle := ((lengths P n ω o L).2.2.2 q.1 q.2.1).1
    have hm0 := w_lo_mem ((origs P n ω o L).get q.1).seed q.2.2.2
    have hm : lo ((origs P n ω o L).get q.1).seed q.2.2.2 ∈ buf (pendTerm P n ω o L q).visit := by
      have h1 := (w_mem_buf _ _).1 hm0
      have h2 : (pendTerm P n ω o L q).visit.lo ≤ ((origs P n ω o L).get q.1).seed.visit.lo := hle.1
      have h3 : ((origs P n ω o L).get q.1).seed.visit.hi ≤ (pendTerm P n ω o L q).visit.hi := hle.2
      refine (w_mem_buf _ _).2 ⟨?_, ?_⟩ <;> omega
    have hb := w_booking_buf _ _ hm
    refine ⟨?_, ?_, hb, hb⟩
    · exact w_support_buf _
    · show lo ((origs P n ω o L).get q.1).seed q.2.2.2 ∈
        (Partition.single L).phys (buf (pendTerm P n ω o L q).visit)
      rw [phys_single]; exact hm
  · intro j p x α I0 hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
      cases hj
      have hm := w_lo_mem (posTerm P n ω o L i) i.2.2
      refine ⟨w_support_buf _, ?_, w_booking_buf _ _ hm, hm, ?_⟩
      · show lo (posTerm P n ω o L i) i.2.2 ∈
          (Partition.single L).phys (buf (posTerm P n ω o L i).visit)
        rw [phys_single]; exact hm
      · intro (c : Fin (Partition.single L).n) hc
        refine ⟨(c : Fin L), ?_⟩
        show (c : Fin L) ∈ (Partition.single L).cell c ∩ buf (posTerm P n ω o L i).visit
        rw [Partition.single_cell]
        exact Finset.mem_inter.2 ⟨Finset.mem_singleton_self _, hc⟩

theorem w_layer_floor {N : ℕ} (gs : List (Prefix.Generator L)) (xs : List (Prefix.Regular L))
    (hs : ∀ z ∈ xs, N < z.degree) (k : ℕ) : ∀ z ∈ Prefix.layer gs xs k, N < z.degree := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    intro z hz
    obtain ⟨g,_,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,hz⟩ := List.mem_flatMap.mp hz
    split at hz
    · obtain rfl := List.mem_singleton.mp hz
      exact (ih y hy).trans_le (Nat.le_add_left ..)
    · contradiction

theorem w_tailFam_floor {N : ℕ} (t : Prefix.Tail L N) : ∀ i, N < ((tailFam t).term i).degree := by
  induction t with
  | zero => intro i; exact i.elim
  | series words above conv =>
    intro i
    exact above _ _ (List.get_mem _ _)
  | rotate gs t ih =>
    intro i
    obtain ⟨i0, m, j⟩ := i
    have := w_layer_floor (N := N) gs [(tailFam t).term i0] (by simpa using ih i0) m
      ((Prefix.layer gs [(tailFam t).term i0] m).get j) (List.get_mem _ _)
    exact this
  | add t u iht ihu =>
    intro i
    rcases i with i | i
    · exact iht i
    · exact ihu i

theorem w_ord_floor (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ) :
    ∀ i, K P < ((ordFam P n ω o L).term i).degree := by
  intro i
  rcases i with i | i
  · exact Prefix.run_floor _ _ _ _ _ _ _ _ _ _ (List.get_mem _ _)
  · exact w_tailFam_floor _ i

theorem w_j4 (h : Hyp P par n C ω) : J4 P (startSt P n ω o L plus) := by
  have h1 : 2 ≤ P.a 1 := by
    have := h.valid.a_mono (show 0 < 1 by norm_num)
    have := h.valid.one_le_a0
    omega
  refine ⟨?_, ?_⟩
  · intro i
    have := w_ord_floor P n ω o L i.1
    change P.a 1 ≤ ((ordFam P n ω o L).term i.1).degree
    have hd : P.a 1 - 1 < ((ordFam P n ω o L).term i.1).degree := this
    omega
  · intro j p x α I0 hj
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
      cases hj
      have := (Prefix.run_diagonal _ _ _ _ _ _ _ _ _ _ (List.get_mem _ i.1)).2
      change ((out P n ω o L).diagonal.get i.1).degree < P.a 1
      change ((out P n ω o L).diagonal.get i.1).degree ≤ K P at this
      have hd : ((out P n ω o L).diagonal.get i.1).degree ≤ P.a 1 - 1 := this
      have h0 := h.valid.one_le_a0
      omega

theorem w_bare_far (src : Fin L ⊕ Fin (L + 1)) (I : Birth.Geometry.Ival)
    (hn : ¬ bareSites src ⊆ buf I) : ∀ j ∈ bareSites src, ¬ I.Mem j.val := by
  intro j hj hjm
  apply hn
  intro i hi
  rw [w_mem_buf]
  obtain ⟨h1, h2⟩ := hjm
  cases src with
  | inl a =>
    simp [bareSites] at hi hj
    subst hi; subst hj
    unfold Birth.Geometry.Ival.hi at *
    omega
  | inr k =>
    rw [mem_bareSites_inr] at hi hj
    unfold Birth.Geometry.Ival.hi at *
    omega

theorem w_commute_bare (src : Fin L ⊕ Fin (L + 1)) (x : Prefix.Regular L)
    (hn : ¬ bareSites src ⊆ buf x.visit) : Commute (bareTerm ω o src) x.value := by
  have hfar := w_bare_far src x.visit hn
  have hz : ∀ j ∈ bareSites src, x.flip j = 0 := fun j hj => x.inside j (hfar j hj)
  have hdiag := bareTerm_isDiag (L := L) ω o src
  have hreads : ∀ s : Config L, (bareTerm ω o src) s s = (bareTerm ω o src) (s + x.flip) (s + x.flip) := by
    intro s
    apply ImbrieModel.CrowdedRun.diagonal_reads (bareTerm_supported ω o src)
    intro i hi
    simp [hz i hi]
  rw [← Matrix.IsDiag.diagonal_diag hdiag]
  unfold Commute SemiconjBy
  ext s t
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases ht : t = s + x.flip
  · subst ht
    simp only [Matrix.diag_apply]
    rw [← hreads s]; ring
  · have : x.value s t = 0 := by simp [Prefix.Term.value, GraphRotation.op, ht]
    simp [this]

theorem w_j5 (_h : Hyp P par n C ω) : J5 (startSt P n ω o L plus) := by
  refine ⟨?_, ?_⟩
  · intro j src i hj hn
    rcases j with b | i'
    · change AtomKind.bare b = AtomKind.bare src at hj
      cases hj
      have hn' : ¬ bareSites src ⊆ (Partition.single L).phys
          (buf ((ordFam P n ω o L).term i.1).visit) := hn
      rw [phys_single] at hn'
      exact w_commute_bare src ((ordFam P n ω o L).term i.1) hn'
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hj
      cases hj
  · intro j src q hj hn
    rcases j with b | i'
    · change AtomKind.bare b = AtomKind.bare src at hj
      cases hj
      have hn' : ¬ bareSites src ⊆ (Partition.single L).phys
          (buf (pendTerm P n ω o L q).visit) := hn
      rw [phys_single] at hn'
      exact w_commute_bare src (pendTerm P n ω o L q) hn'
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hj
      cases hj

theorem w_sigma_fin {ι : Type} [Fintype ι] {β : ι → Type} (f : (Σ i, β i) → Op L) (g : ι → Op L)
    (hf : ∀ i, HasSum (fun c => f ⟨i, c⟩) (g i)) (hn : ∀ i, Summable (fun c => ‖f ⟨i, c⟩‖)) :
    HasSum f (∑ i, g i) ∧ Summable (fun x => ‖f x‖) := by
  have hs : Summable (fun x => ‖f x‖) :=
    (summable_sigma_of_nonneg (fun x => norm_nonneg _)).2 ⟨hn, Summable.of_finite⟩
  exact ⟨HasSum.sigma_of_hasSum (hasSum_fintype g) hf (Summable.of_norm hs), hs⟩

theorem w_hasSum_keep {ι : Type} (f : ι → Op L) (Kp : ι → Prop) (hK : ∀ i, Kp i ↔ f i ≠ 0) {a : Op L}
    (h : HasSum f a) : HasSum (fun i : {i // Kp i} => f i.1) a :=
  (hasSum_subtype_iff_of_support_subset (s := {i | Kp i}) (f := f)
    (fun i hi => (hK i).2 hi)).2 h

theorem w_frame (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ) (plus : Config L) :
    (startSt P n ω o L plus).frame = (out P n ω o L).U := by
  have : (startSt P n ω o L plus).S = 1 := by
    unfold State.S
    show BHComponents.gates (List.ofFn fun j : Fin L => ((Partition.single L).cell j, (1 : unitaryGroup (Config L) ℂ))) = 1
    unfold BHComponents.gates
    simp [List.map_ofFn, Function.comp_def, List.ofFn_const]
  unfold State.frame
  rw [this]
  show (1 : unitaryGroup (Config L) ℂ) * (out P n ω o L).U = _
  simp

theorem w_pend_sum (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ) :
    HasSum (fun q : PendIdx P n ω o L => (pendTerm P n ω o L q).value)
      (Prefix.pendingTotal (out P n ω o L).pending) ∧
    Summable (fun q : PendIdx P n ω o L => ‖(pendTerm P n ω o L q).value‖) := by
  have h3 := prun_spec P.χ n (K P) (mask n ω) P.γ ω o L (K P)
  rw [List.forall₂_iff_get] at h3
  obtain ⟨hlen, hrel⟩ := h3
  have hk := (keep_iff P n ω o L).2.2
  let g : Fin (origs P n ω o L).length → Op L := fun r =>
    ((out P n ω o L).pending.get (Fin.cast hlen r)).current
  have key := w_sigma_fin (ι := Fin (origs P n ω o L).length)
    (β := fun r => {i : ((origs P n ω o L).get r).fam.idx //
      KeepP ((origs P n ω o L).get r) (((origs P n ω o L).get r).fam.term i)})
    (fun q => (pendTerm P n ω o L q).value) g
    (fun r => w_hasSum_keep (fun i => (((origs P n ω o L).get r).fam.term i).value) _
      (hk r) (hrel r.1 r.2 (hlen ▸ r.2)).2.2.2)
    (fun r => ((hrel r.1 r.2 (hlen ▸ r.2)).2.2.1).subtype _)
  refine ⟨?_, key.2⟩
  have e : ∑ r, g r = Prefix.pendingTotal (out P n ω o L).pending := by
    unfold Prefix.pendingTotal
    rw [← Fin.sum_univ_fun_getElem]
    exact Fintype.sum_equiv (finCongr hlen) _ _ (fun r => rfl)
  rw [← e]
  exact key.1

theorem w_ord_sum (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ) :
    HasSum (fun i : OrdIdx P n ω o L => ((ordFam P n ω o L).term i.1).value)
      (Prefix.total (out P n ω o L).regular + (out P n ω o L).tail.value) ∧
    Summable (fun i : OrdIdx P n ω o L => ‖((ordFam P n ω o L).term i.1).value‖) := by
  have hk := (keep_iff P n ω o L).1
  obtain ⟨hs2, hh2⟩ := tail_hasSum P n ω o L
  have hl : HasSum (fun i : Fin (out P n ω o L).regular.length =>
      (((out P n ω o L).regular).get i).value) (Prefix.total (out P n ω o L).regular) := by
    have e : ∑ i : Fin (out P n ω o L).regular.length, (((out P n ω o L).regular).get i).value
        = Prefix.total (out P n ω o L).regular := by
      unfold Prefix.total
      exact Fin.sum_univ_fun_getElem (out P n ω o L).regular Prefix.Term.value
    rw [← e]
    exact hasSum_fintype _
  have hall : HasSum (fun i => ((ordFam P n ω o L).term i).value)
      (Prefix.total (out P n ω o L).regular + (out P n ω o L).tail.value) :=
    HasSum.sum hl hh2
  have hsum : Summable (fun i => ‖((ordFam P n ω o L).term i).value‖) :=
    haveI : Finite (SFam.ofList (out P n ω o L).regular).idx :=
      inferInstanceAs (Finite (Fin _))
    Summable.sum _ (Summable.of_finite) hs2
  exact ⟨w_hasSum_keep _ _ hk hall, hsum.subtype _⟩

theorem w_pos_sum (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ) :
    ∑ i : PosIdx P n ω o L, (posTerm P n ω o L i).value = Prefix.total (out P n ω o L).diagonal := by
  have hk := (keep_iff P n ω o L).2.1
  have e : ∑ i : Fin (out P n ω o L).diagonal.length, (((out P n ω o L).diagonal).get i).value
        = Prefix.total (out P n ω o L).diagonal := by
    unfold Prefix.total
    exact Fin.sum_univ_fun_getElem (out P n ω o L).diagonal Prefix.Term.value
  rw [← e]
  show ∑ i : PosIdx P n ω o L, (((out P n ω o L).diagonal).get i.1).value = _
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => Keep ((out P n ω o L).diagonal.get i))
    (by intro x; simp) (fun i => ((out P n ω o L).diagonal.get i).value)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rfl
  · symm; by_contra hne; exact hi ((hk i).2 hne)

theorem w_j9 (_h : Hyp P par n C ω) : J9 P ω o (startSt P n ω o L plus) := by
  have hex := Prefix.run_exact P.χ n (K P) (mask n ω) P.γ ω o L (K P)
  have hex' : ((out P n ω o L).U : Op L) * boxHam P.γ ω o L * star ((out P n ω o L).U : Op L) =
    bareDiagonal ω o L + Prefix.total (out P n ω o L).diagonal +
      (Prefix.total (out P n ω o L).regular + (out P n ω o L).tail.value) +
      Prefix.pendingTotal (out P n ω o L).pending := hex
  obtain ⟨ho1, ho2⟩ := w_ord_sum P n ω o L
  obtain ⟨hp1, hp2⟩ := w_pend_sum P n ω o L
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    rcases j with b | i
    · exact bareTerm_isDiag ω o b
    · exact (Prefix.run_diagonal _ _ _ _ _ _ _ _ _ _ (List.get_mem _ i.1)).1
  · exact ho2
  · exact hp2
  · have e1 : (startSt P n ω o L plus).D = bareDiagonal ω o L + Prefix.total (out P n ω o L).diagonal := by
      unfold State.D
      show ∑ j : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdx P n ω o L, (atom P n ω o L j).op = _
      rw [Fintype.sum_sum_type]
      change ∑ j : Fin L ⊕ Fin (L + 1), bareTerm ω o j +
        ∑ i : PosIdx P n ω o L, (posTerm P n ω o L i).value = _
      rw [sum_bareTerm, w_pos_sum]
    have e2 : ∑' i, ((startSt P n ω o L plus).ord.entry i).op =
        Prefix.total (out P n ω o L).regular + (out P n ω o L).tail.value := ho1.tsum_eq
    have e3 : ∑' q, ((startSt P n ω o L plus).pend.entry q).op =
        Prefix.pendingTotal (out P n ω o L).pending := hp1.tsum_eq
    rw [e1, e2, e3]
    unfold State.work
    rw [w_frame]
    rw [← hex']
    rfl

section W
variable (h : Hyp P par n C ω)
include h

/-- **W-0** (J0). -/
theorem start_j0 : J0 ω o (startSt P n ω o L plus) := w_j0 h
/-- **W-1** (J1). -/
theorem start_j1 : J1 (startSt P n ω o L plus) := w_j1 h
/-- **W-2** (J2): supports on `I^{±1}`, anchors, bookings; positive atoms with `I⁰ = I^{±1} ∩ Λ`. -/
theorem start_j2 : J2 (startSt P n ω o L plus) := w_j2 h
/-- **W-3** (J3): `|I^{±1} ∩ Λ| ≤ p + 2 ≤ s p`. -/
theorem start_j3 : J3 P (startSt P n ω o L plus) := w_j3 h
/-- **W-4** (J4) at clock 1: ordinary grades `≥ a_0`, positive grades `< a_0`. -/
theorem start_j4 : J4 P (startSt P n ω o L plus) := w_j4 h
/-- **W-5** (J5) the bare buffer. -/
theorem start_j5 : J5 (startSt P n ω o L plus) := w_j5 h
/-- **W-6** (J6): tight weights. -/
theorem start_j6 : J6 P (startSt P n ω o L plus) := w_j6 h
/-- **W-7** (J7): `|I⁰| ≤ p + 2 ≤ C_ph p`. -/
theorem start_j7 : J7 P (startSt P n ω o L plus) := w_j7 h
/-- **W-8** (J8): no table. -/
theorem start_j8 : J8 P (startSt P n ω o L plus) := w_j8 h
/-- **W-9** (J9): the replay, from `Prefix.run_exact`, S-1, S-2, S-3. -/
theorem start_j9 : J9 P ω o (startSt P n ω o L plus) := w_j9 h

end W

/-! ## Batch I helpers -/

private theorem sbi_cond (h : Hyp P par n C ω) :
    ImbrieModel.Prefix.Inventory.Conditions P.χ n (mask n ω) ω C where
  positiveThreshold := h.tau_pos
  positiveEpsilon := h.eps ▸ h.valid.ε_pos
  hard z hz := by simpa [mask, Birth.Stage.hardMask] using hz
  amplitude := h.unit.1
  nonneg := h.C_nonneg
  profile := h.profile

private theorem sbi_norm_le_amp {b : Bool} (x : Prefix.Term L b) :
    ‖x.value‖ ≤ ImbrieModel.Prefix.Inventory.amp x :=
  GraphRotation.ConnectorGraded.TailBound.op_norm_le _ _ (ImbrieModel.Prefix.Inventory.abs_row_le_amp x)

private theorem sbi_lo_mem (x : Prefix.Regular L) (hx : ∃ y : Fin L, (y.val : ℤ) = x.visit.lo) :
    x.visit.Mem ((lo x hx).val : ℤ) := by
  have := Classical.choose_spec hx
  unfold lo
  rw [this]
  exact ⟨le_rfl, by simp [Birth.Geometry.Ival.hi]⟩

private theorem sbi_filter_sum {α : Type*} (xs : List α) (f : α → Prop) [DecidablePred f] (g : α → ℝ) :
    ((xs.filter fun x => decide (f x)).map g).sum = (xs.map fun x => if f x then g x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : f x <;> simp [hx, ih]

private theorem sbi_fin_sum {α : Type*} (xs : List α) (h : α → ℝ) :
    (xs.map h).sum = ∑ i : Fin xs.length, h (xs.get i) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (n := xs.length) (fun i : Fin (xs.length+1) => h ((x::xs).get i))).symm

private theorem sbi_list_sum (xs : List (Prefix.Regular L)) (s : Finset (Fin xs.length)) (d : ℕ) (i : ℤ)
    (hs : ∀ k ∈ s, (xs.get k).degree = d ∧ (xs.get k).visit.Mem i) :
    ∑ k ∈ s, ImbrieModel.Prefix.Inventory.amp (xs.get k) ≤ ImbrieModel.Prefix.Inventory.inv xs d i := by
  have e : ImbrieModel.Prefix.Inventory.inv xs d i =
      ∑ k : Fin xs.length, if ((xs.get k).degree = d ∧ (xs.get k).visit.Mem i) then
        ImbrieModel.Prefix.Inventory.amp (xs.get k) else 0 := by
    unfold ImbrieModel.Prefix.Inventory.inv
    rw [sbi_filter_sum, sbi_fin_sum]
  rw [e]
  calc _ = ∑ k ∈ s, if ((xs.get k).degree = d ∧ (xs.get k).visit.Mem i) then
        ImbrieModel.Prefix.Inventory.amp (xs.get k) else 0 := by
        apply Finset.sum_congr rfl; intro k hk; simp only [hs k hk, and_self, ite_true]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => by
        split_ifs
        · exact ImbrieModel.Prefix.Inventory.amp_nonneg _
        · exact le_rfl)

private theorem sbi_sum_inl {α β : Type*} (S : Finset (α ⊕ β)) (hS : ∀ j ∈ S, j.isLeft)
    (F : α ⊕ β → ℝ) :
    ∃ T : Finset α, (∀ k ∈ T, Sum.inl k ∈ S) ∧ ∑ j ∈ S, F j = ∑ k ∈ T, F (Sum.inl k) := by
  refine ⟨S.preimage Sum.inl Sum.inl_injective.injOn, fun k hk => by simpa using hk, ?_⟩
  have : S = (S.preimage Sum.inl Sum.inl_injective.injOn).map Function.Embedding.inl := by
    ext j
    rcases j with k | k
    · simp
    · have := hS (Sum.inr k)
      simp
      intro h; exact absurd (hS _ h) (by simp)
  conv_lhs => rw [this]
  rw [Finset.sum_map]
  rfl

private theorem sbi_growth_ge (h : Hyp P par n C ω) : 8 ≤ growth C := by
  unfold growth
  have : 1 ≤ Real.exp (12 * C) := Real.one_le_exp (by linarith [h.C_nonneg])
  linarith

private theorem sbi_env_mono (h : Hyp P par n C ω) (p : ℕ) :
    δstar n * (ImbrieModel.Prefix.Inventory.base C (K P) P.γ (δstar n)) ^ p ≤ env P n C p := by
  have hd : 0 < δstar n := (sbi_cond h).positive
  unfold env ImbrieModel.Prefix.Inventory.base
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply pow_le_pow_left₀ (by have := sbi_growth_ge h; positivity)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply pow_le_pow_right₀ (by linarith [sbi_growth_ge h])
  unfold K; omega


private theorem sbi_gamma (h : Hyp P par n C ω) : P.γ = P.Γ * P.ε := by
  unfold Params.γ Params.Γ
  rw [← Real.rpow_add_one h.valid.ε_pos.ne']
  congr 1; ring

private theorem sbi_Gamma_pos (h : Hyp P par n C ω) : 0 < P.Γ := by
  unfold Params.Γ; exact Real.rpow_pos_of_pos h.valid.ε_pos _

private theorem sbi_delta_le_one (h : Hyp P par n C ω) : δstar n ≤ 1 := by
  unfold δstar
  have h1 : n.ε ^ n.κpre ≤ 1 := by
    apply Real.rpow_le_one (by rw [h.eps]; exact h.valid.ε_pos.le) (by rw [h.eps]; exact h.valid.ε_lt_one.le) h.kpre
  calc n.τ0 * n.ε ^ n.κpre ≤ 1 * 1 := by
        apply mul_le_mul h.tau_le h1 (Real.rpow_nonneg (by rw [h.eps]; exact h.valid.ε_pos.le) _) zero_le_one
    _ = 1 := one_mul 1

private theorem sbi_five_env (h : Hyp P par n C ω) (p : ℕ) (hp : 1 ≤ p) : 5 * env P n C p ≤ P.Γ ^ p := by
  have hd : 0 < δstar n := (sbi_cond h).positive
  have hG := sbi_Gamma_pos h
  have hsm := h.small
  have hr : growth C ^ P.a 1 * |P.γ| / δstar n ≤ P.Γ / 8 := by
    rw [sbi_gamma h, abs_of_nonneg (mul_nonneg hG.le h.valid.ε_pos.le), div_le_iff₀ hd]
    calc growth C ^ P.a 1 * (P.Γ * P.ε)
        = P.Γ / 8 * (8 * growth C ^ P.a 1 * P.ε) := by ring
      _ ≤ P.Γ / 8 * δstar n := mul_le_mul_of_nonneg_left hsm (by positivity)
  have hr0 : 0 ≤ growth C ^ P.a 1 * |P.γ| / δstar n := by
    have := sbi_growth_ge h
    positivity
  unfold env
  have h1 : (growth C ^ P.a 1 * |P.γ| / δstar n) ^ p ≤ (P.Γ / 8) ^ p := pow_le_pow_left₀ hr0 hr p
  have h2 : (P.Γ / 8) ^ p ≤ P.Γ ^ p / 8 := by
    rw [div_pow]
    have : (8:ℝ) ≤ 8 ^ p := by
      calc (8:ℝ) = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ p := pow_le_pow_right₀ (by norm_num) hp
    have hGp : 0 ≤ P.Γ ^ p := by positivity
    exact div_le_div_of_nonneg_left hGp (by norm_num) this
  have h3 := sbi_delta_le_one h
  have h4 : δstar n * (growth C ^ P.a 1 * |P.γ| / δstar n) ^ p ≤ P.Γ ^ p / 8 := by
    calc _ ≤ 1 * (P.Γ / 8) ^ p := by
          apply mul_le_mul h3 h1 (by positivity) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact h2
  have hGp : 0 ≤ P.Γ ^ p := by positivity
  linarith


/-! ## Batch I: the inventory -/

section I
variable (h : Hyp P par n C ω)
include h

/-- **I-1** The stored list and the positive atoms (`Prefix.Inventory.run_inventory`: per anchor
at most the through-site sum). -/
theorem inv_list (y : Fin L) (p : ℕ) (s : Finset (OrdIdx P n ω o L))
    (u : Finset (PosIdx P n ω o L))
    (hs : ∀ i ∈ s, isList P n ω o L i = true ∧ lo _ i.2.2 = y ∧ ((ordFam P n ω o L).term i.1).degree = p)
    (hu : ∀ i ∈ u, lo _ i.2.2 = y ∧ (posTerm P n ω o L i).degree = p) :
    ∑ i ∈ s, ‖((ordFam P n ω o L).term i.1).value‖ + ∑ i ∈ u, ‖(posTerm P n ω o L i).value‖ ≤
      env P n C p := by
  have hb := ImbrieModel.Prefix.Inventory.run_inventory (sbi_cond h) (K P) P.γ o L (K P)
  have hb' := hb p (y.val : ℤ)
  change ImbrieModel.Prefix.Inventory.inv ((out P n ω o L).diagonal ++ (out P n ω o L).regular) p
    (y.val : ℤ) ≤ _ at hb'
  rw [ImbrieModel.Prefix.Inventory.inv_append] at hb'
  rw [add_comm] at hb'
  refine le_trans ?_ (hb'.trans (sbi_env_mono h p))
  apply add_le_add
  · -- the stored list
    let F : (ordFam P n ω o L).idx → ℝ := fun j => ‖((ordFam P n ω o L).term j).value‖
    let S : Finset (ordFam P n ω o L).idx := s.map ⟨fun i => i.1, Subtype.val_injective⟩
    have hS : ∀ j ∈ S, j.isLeft := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact (hs i hi).1
    have e1 : ∑ i ∈ s, F i.1 = ∑ j ∈ S, F j :=
      (Finset.sum_map s ⟨fun i => i.1, Subtype.val_injective⟩ F).symm
    obtain ⟨T, hT, hTe⟩ := sbi_sum_inl (α := (SFam.ofList (out P n ω o L).regular).idx)
      (β := (tailFam (out P n ω o L).tail).idx) S hS F
    refine le_trans (le_of_eq (e1.trans hTe)) ?_
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sbi_list_sum (out P n ω o L).regular T p (y.val : ℤ) ?_)
    · exact sbi_norm_le_amp ((out P n ω o L).regular.get k)
    · intro k hk
      obtain ⟨i, hi, hik⟩ := Finset.mem_map.mp (show (Sum.inl k : (ordFam P n ω o L).idx) ∈ S from hT k hk)
      obtain ⟨_, hy, hd⟩ := hs i hi
      have e : (ordFam P n ω o L).term i.1 = (out P n ω o L).regular.get k := by
        have hik' : i.1 = Sum.inl k := hik
        rw [hik']; rfl
      refine ⟨e ▸ hd, ?_⟩
      have := sbi_lo_mem _ i.2.2
      rw [hy] at this
      exact e ▸ this
  · let F : (PosIdx P n ω o L) → ℝ := fun i => ‖(posTerm P n ω o L i).value‖
    let S : Finset (Fin (out P n ω o L).diagonal.length) := u.map ⟨fun i => i.1, Subtype.val_injective⟩
    have e1 : ∑ i ∈ u, F i = ∑ k ∈ S, ‖((out P n ω o L).diagonal.get k).value‖ :=
      (Finset.sum_map u ⟨fun i => i.1, Subtype.val_injective⟩
        (fun k => ‖((out P n ω o L).diagonal.get k).value‖)).symm
    refine le_trans (le_of_eq e1) ?_
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sbi_list_sum (out P n ω o L).diagonal S p (y.val : ℤ) ?_)
    · exact sbi_norm_le_amp ((out P n ω o L).diagonal.get k)
    · intro k hk
      obtain ⟨i, hi, hik⟩ := Finset.mem_map.mp hk
      obtain ⟨hy, hd⟩ := hu i hi
      have e : posTerm P n ω o L i = (out P n ω o L).diagonal.get k := by
        have hik' : i.1 = k := hik
        rw [← hik']; rfl
      refine ⟨e ▸ hd, ?_⟩
      have := sbi_lo_mem _ i.2.2
      rw [hy] at this
      exact e ▸ this

/-- **I-2** The words of the tail. -/
theorem inv_tail (y : Fin L) (p : ℕ) (s : Finset (OrdIdx P n ω o L))
    (hs : ∀ i ∈ s, isList P n ω o L i = false ∧ lo _ i.2.2 = y ∧ ((ordFam P n ω o L).term i.1).degree = p) :
    ∑ i ∈ s, ‖((ordFam P n ω o L).term i.1).value‖ ≤ 2 * env P n C p := by
  have hc := sbi_cond h
  have T := (InvAux.tail_fb hc (K P) P.γ o L (K P)).2
  calc ∑ i ∈ s, ‖((ordFam P n ω o L).term i.1).value‖
      ≤ ∑ i ∈ s, ImbrieModel.Prefix.Inventory.atSite p (y.val : ℤ) ((ordFam P n ω o L).term i.1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨_, hy, hd⟩ := hs i hi
        have hm := InvAux.lo_mem _ i.2.2
        rw [hy] at hm
        unfold ImbrieModel.Prefix.Inventory.atSite
        simp only [eq_true hd, eq_true hm, and_self, ↓reduceIte]
        exact InvAux.norm_le_amp _
    _ ≤ 2 * δstar n * ImbrieModel.Prefix.Inventory.base C (K P) P.γ (δstar n) ^ p :=
        InvAux.fb_right T _ s (fun i hi => (hs i hi).1) p y
    _ ≤ 2 * env P n C p := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact InvAux.env_tail C h.C_nonneg _ _ hc.positive _ _ p (by unfold K; omega)

/-- **I-3** The pending stock (all origins and words together). -/
theorem inv_pend (y : Fin L) (p : ℕ) (t : Finset (PendIdx P n ω o L))
    (ht : ∀ q ∈ t, (pendEntry P n ω o L q).anchor = y ∧ (pendTerm P n ω o L q).degree = p) :
    ∑ q ∈ t, ‖(pendTerm P n ω o L q).value‖ ≤ 2 * env P n C p := by
  have hc := sbi_cond h
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have e : t = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
      have := (pendTerm P n ω o L q).positive
      have := (ht q hq).2
      omega
    rw [e, Finset.sum_empty]
    unfold env
    simp only [pow_zero, mul_one]
    linarith [hc.positive]
  have Pf := (InvAux.prun_fb hc (K P) P.γ o L (K P)).2
  calc ∑ q ∈ t, ‖(pendTerm P n ω o L q).value‖
      ≤ ∑ q ∈ t, ImbrieModel.Prefix.Inventory.atSite p (y.val : ℤ)
          (((origs P n ω o L).get q.1).fam.term q.2.1) := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hy, hd⟩ := ht q hq
        have hm := InvAux.lo_mem _ q.2.2.2
        have hanch : (pendEntry P n ω o L q).anchor = lo ((origs P n ω o L).get q.1).seed q.2.2.2 := rfl
        rw [hanch] at hy
        rw [hy] at hm
        have hsub := ((lengths P n ω o L).2.2.2 q.1 q.2.1).1
        have hm' : (((origs P n ω o L).get q.1).fam.term q.2.1).visit.Mem (y.val : ℤ) :=
          ⟨hsub.1.trans hm.1, hm.2.trans hsub.2⟩
        unfold ImbrieModel.Prefix.Inventory.atSite
        have hd' : (((origs P n ω o L).get q.1).fam.term q.2.1).degree = p := hd
        simp only [eq_true hd', eq_true hm', and_self, ↓reduceIte]
        exact InvAux.norm_le_amp _
    _ ≤ (1 + C) * δstar n * ImbrieModel.Prefix.Inventory.base C (K P) P.γ (δstar n) ^ p :=
        InvAux.fb_pend Pf _ t p y
    _ ≤ 2 * env P n C p := by
        unfold env
        exact InvAux.env_pend C h.C_nonneg _ _ hc.positive _ _ p
          (by have := h.valid.a_mono (Nat.zero_lt_one); have := h.valid.one_le_a0; unfold K; omega) hp

/-- **I-4** Everything at one anchor and grade weighs at most `1` (from I-1…I-3 and (C-pre′)). -/
theorem inv_weight (y : Fin L) (p : ℕ) (s : Finset (OrdIdx P n ω o L))
    (t : Finset (PendIdx P n ω o L)) (u : Finset (PosIdx P n ω o L))
    (hs : ∀ i ∈ s, lo _ i.2.2 = y ∧ ((ordFam P n ω o L).term i.1).degree = p)
    (ht : ∀ q ∈ t, (pendEntry P n ω o L q).anchor = y ∧ (pendTerm P n ω o L q).degree = p)
    (hu : ∀ i ∈ u, lo _ i.2.2 = y ∧ (posTerm P n ω o L i).degree = p) :
    ∑ i ∈ s, tw P ((ordFam P n ω o L).term i.1) + ∑ q ∈ t, tw P (pendTerm P n ω o L q) +
      ∑ i ∈ u, tw P (posTerm P n ω o L i) ≤ 1 := by
  by_cases hp : p = 0
  · subst hp
    have e1 : s = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      have := ((ordFam P n ω o L).term i.1).positive
      have := (hs i hi).2
      omega
    have e2 : t = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      have := (pendTerm P n ω o L i).positive
      have := (ht i hi).2
      omega
    have e3 : u = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      have := (posTerm P n ω o L i).positive
      have := (hu i hi).2
      omega
    simp [e1, e2, e3]
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
  have hG := sbi_Gamma_pos h
  have hGp : 0 < P.Γ ^ p := pow_pos hG p
  have hdeg : ∀ {x : Prefix.Regular L}, x.degree = p → tw P x = ‖x.value‖ / P.Γ ^ p := by
    intro x hx; unfold tw; rw [hx]
  have A := inv_list h y p (s.filter fun i => isList P n ω o L i = true) u
    (fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
      exact ⟨h2, (hs i h1).1, (hs i h1).2⟩) hu
  have B := inv_tail h y p (s.filter fun i => ¬ isList P n ω o L i = true)
    (fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
      exact ⟨by simpa using h2, (hs i h1).1, (hs i h1).2⟩)
  have Cc := inv_pend h y p t ht
  have F := sbi_five_env h p hp1
  have tws : ∀ {ι : Type} (t : Finset ι) (f : ι → Prefix.Regular L), (∀ i ∈ t, (f i).degree = p) →
      ∑ i ∈ t, tw P (f i) = (∑ i ∈ t, ‖(f i).value‖) / P.Γ ^ p := by
    intro ι t f hf
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi => hdeg (hf i hi)
  have es := tws s (fun i => (ordFam P n ω o L).term i.1) (fun i hi => (hs i hi).2)
  have et := tws t (fun q => pendTerm P n ω o L q) (fun i hi => (ht i hi).2)
  have eu := tws u (fun q => posTerm P n ω o L q) (fun i hi => (hu i hi).2)
  have split := Finset.sum_filter_add_sum_filter_not s (fun i => isList P n ω o L i = true)
    (fun i => ‖((ordFam P n ω o L).term i.1).value‖)
  rw [es, et, eu, ← add_div, ← add_div, div_le_one hGp, ← split]
  linarith

omit h in
private theorem sbi_Dprev_one (hv : P.Valid) (hc : 0 ≤ P.Cinvt) : 1 ≤ P.Dprev 1 := by
  have h1 : (1 : ℝ) ≤ P.ashell 0 := by exact_mod_cast hv.one_le_ashell 0
  simp only [Params.Dprev, one_mul]
  apply Real.one_le_exp
  apply div_nonneg (mul_nonneg hc _) (by linarith)
  apply Real.log_nonneg
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) h1

omit h in
private theorem sbi_Nres_le_one (h : Hyp P par n C ω) (y : Fin L) (p : ℕ) :
    (startSt P n ω o L plus).Nres y p ≤ 1 := by
  refine tsum_le_of_sum_le' zero_le_one ?_
  intro t
  show ∑ q ∈ t, (pendEntry P n ω o L q).resW y p ≤ 1
  have e : ∀ q, (pendEntry P n ω o L q).resW y p =
      if (pendEntry P n ω o L q).anchor = y ∧ (pendTerm P n ω o L q).degree = p then
        tw P (pendTerm P n ω o L q) else 0 := fun q => rfl
  simp only [e]
  rw [← Finset.sum_filter]
  have := inv_weight h y p ∅ (t.filter fun q => (pendEntry P n ω o L q).anchor = y ∧ (pendTerm P n ω o L q).degree = p) ∅ (by simp) (fun q hq => (Finset.mem_filter.mp hq).2) (by simp)
  simpa only [Finset.sum_empty, zero_add, add_zero] using this

/-- **I-5** (J10) at clock 1, with `Dprev 1 ≥ 1`. -/
theorem start_j10 : J10 P (startSt P n ω o L plus) := by
  have hD := sbi_Dprev_one h.valid h.cinvt
  have hk : (startSt P n ω o L plus).k = 1 := rfl
  have hDp : ∀ p : ℕ, (1:ℝ) ≤ P.Dprev 1 ^ p := fun p => one_le_pow₀ hD
  refine ⟨?_, ?_, ?_⟩
  · intro y p s hs
    rw [hk]
    refine le_trans ?_ (hDp p)
    refine (inv_weight h y p s ∅ ∅ hs (by simp) (by simp)).trans' ?_
    simp only [sum_empty, add_zero]
    exact le_of_eq rfl
  · intro y p
    rw [hk]
    refine le_trans ?_ (hDp p)
    show ∑ j, (atom P n ω o L j).kind.posW y p ≤ 1
    rw [Fintype.sum_sum_type]
    have h0 : ∀ b : Fin L ⊕ Fin (L + 1),
        (atom P n ω o L (Sum.inl b)).kind.posW y p = 0 := fun _ => rfl
    simp only [h0, sum_const_zero, zero_add]
    have h1 : ∀ i : PosIdx P n ω o L, (atom P n ω o L (Sum.inr i)).kind.posW y p =
        if lo _ i.2.2 = y ∧ (posTerm P n ω o L i).degree = p then tw P (posTerm P n ω o L i) else 0 :=
      fun _ => rfl
    simp only [h1]
    rw [← Finset.sum_filter]
    have := inv_weight h y p ∅ ∅ (univ.filter fun i : PosIdx P n ω o L => lo _ i.2.2 = y ∧ (posTerm P n ω o L i).degree = p)
      (by simp) (by simp) (fun i hi => (Finset.mem_filter.mp hi).2)
    simpa only [Finset.sum_empty, zero_add] using this
  · intro y p
    rw [hk]
    have hc : (1:ℝ) ≤ P.Cres * (1 + (p:ℝ)) ^ 5 * P.Dprev 1 ^ p := by
      have h2 := h.valid.Cres
      have h3 : (1:ℝ) ≤ (1 + (p:ℝ)) ^ 5 := one_le_pow₀ (by linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)])
      have h4 := hDp p
      calc (1:ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ _ := by gcongr; linarith
    exact le_trans (sbi_Nres_le_one h y p) hc

/-- **I-6** (J10G) at clock 1: (ord⁺) and (res⁺) with `Dprev 1`. -/
theorem start_j10g : J10G P (start P n ω o L par plus) := by
  have hD := sbi_Dprev_one h.valid h.cinvt
  have hDp : ∀ p : ℕ, (1:ℝ) ≤ P.Dprev 1 ^ p := fun p => one_le_pow₀ hD
  refine ⟨start_j10 h, ?_, ?_⟩
  · intro y p s t hs ht
    show _ ≤ P.Dprev 1 ^ p
    refine le_trans ?_ (hDp p)
    refine (inv_weight h y p s t ∅ hs (fun q hq => ?_) (by simp)).trans' ?_
    · exact ⟨(ht q hq).1, (ht q hq).2.1⟩
    · simp only [sum_empty, add_zero]
      exact le_of_eq rfl
  · intro y p _
    show (startSt P n ω o L plus).Nres y p ≤ P.Dprev 1 ^ p
    exact le_trans (sbi_Nres_le_one h y p) (hDp p)

end I

/-- `WellFormed` at clock 1 (assembled). -/
theorem start_wf (h : Hyp P par n C ω) : WellFormed P ω o (startSt P n ω o L plus) :=
  ⟨start_j0 h, start_j1 h, start_j2 h, start_j3 h, start_j4 h, start_j5 h, start_j6 h,
    start_j7 h, start_j8 h, start_j9 h, start_j10 h⟩

/-! ## Batches H, P: history, graded finiteness, the pending clauses -/

section SBHPAux
open Birth.Geometry (Ival)
open ImbrieModel.Prefix (InBuffer)

theorem sbhp_single_phys {L : ℕ} (B : Finset (Fin (Partition.single L).n)) :
    (Partition.single L).phys B = (B : Finset (Fin L)) := by
  ext i
  rw [Partition.mem_phys]
  have h := (Partition.single L).mem_cellOf i
  rw [Partition.single_cell] at h
  have h' : i = (Partition.single L).cellOf i := Finset.mem_singleton.mp (by exact h)
  have : (Partition.single L).cellOf i = i := h'.symm
  rw [this]
  exact Iff.rfl

theorem sbhp_single_meeting {L : ℕ} (S : Finset (Fin L)) :
    (Partition.single L).meeting S = (S : Finset (Fin (Partition.single L).n)) := by
  ext c
  simp only [Partition.meeting, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Partition.single_cell]
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    have h1 : x = c := Finset.mem_singleton.mp (by exact hx.1)
    rw [← h1]; exact hx.2
  · intro h
    exact ⟨c, Finset.mem_inter.2 ⟨Finset.mem_singleton_self _, h⟩⟩

theorem sbhp_mem_buf {L : ℕ} (I : Ival) (i : Fin L) :
    i ∈ buf I ↔ I.lo ≤ (i.val : ℤ) + 1 ∧ (i.val : ℤ) ≤ I.hi + 1 := by
  unfold buf
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, InBuffer]

theorem sbhp_buf_mono {L : ℕ} {I J : Ival} (h : I ≤ J) : (buf I : Finset (Fin L)) ⊆ buf J := by
  intro i hi
  rw [sbhp_mem_buf] at hi ⊢
  obtain ⟨h1, h2⟩ := h
  omega

theorem sbhp_buf_nonempty {L : ℕ} {I : Ival} (y : Fin L) (hy : (y.val : ℤ) = I.lo) :
    y ∈ (buf I : Finset (Fin L)) := by
  rw [sbhp_mem_buf, hy]
  have : I.lo ≤ I.hi := by simp [Ival.hi]
  omega

theorem sbhp_buf_card {L : ℕ} (I : Ival) : (buf I : Finset (Fin L)).card ≤ I.len + 2 := by
  have : (buf I : Finset (Fin L)).card ≤ (Finset.Icc (I.lo - 1) (I.hi + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin L => (i.val : ℤ))
    · intro i hi
      rw [Finset.mem_coe, sbhp_mem_buf] at hi
      rw [Finset.mem_coe, Finset.mem_Icc]; dsimp only; omega
    · intro a _ b _ h
      exact Fin.ext (by simpa using h)
  refine this.trans ?_
  rw [Int.card_Icc]
  simp only [Ival.hi, Ival.len]
  omega

theorem sbhp_buf_diff {L : ℕ} {I J : Ival} (h : I ≤ J) :
    ((buf J : Finset (Fin L)) \ buf I).card ≤ J.len - I.len := by
  have : ((buf J : Finset (Fin L)) \ buf I).card ≤
      (Finset.Icc (J.lo - 1) (I.lo - 2) ∪ Finset.Icc (I.hi + 2) (J.hi + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin L => (i.val : ℤ))
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_sdiff, sbhp_mem_buf, sbhp_mem_buf] at hi
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; dsimp only; omega
    · intro a _ b _ h
      exact Fin.ext (by simpa using h)
  refine this.trans ((Finset.card_union_le _ _).trans ?_)
  rw [Int.card_Icc, Int.card_Icc]
  obtain ⟨h1, h2⟩ := h
  simp only [Ival.hi, Ival.len] at *
  omega

section Pr
open ImbrieModel.Prefix (Regular Generator layer scale)

theorem sbhp_layer_zero {L : ℕ} (gs : List (Generator L)) (xs : List (Regular L))
    (hx : ∀ y ∈ xs, y.value = 0) (m : ℕ) : ∀ z ∈ layer gs xs m, z.value = 0 := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    intro z hz
    obtain ⟨g, _, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp hz
    split at hz
    · obtain rfl := List.mem_singleton.mp hz
      rw [ImbrieModel.Prefix.bracket_value, ih y hy]
      simp [BoundedMBL.Interaction.ad_apply]
    · contradiction

theorem sbhp_scale_zero {L : ℕ} (c : ℝ) (x : Regular L) (hx : x.value = 0) :
    (scale c x).value = 0 := by
  rw [ImbrieModel.Prefix.scale_value, hx]; simp

def SbhpSZ {L : ℕ} (F : SFam L) : Prop := ∀ i, (F.term i).value = 0

theorem sbhp_rotate_zero {L : ℕ} (gs : List (Generator L)) (F : SFam L) (hF : SbhpSZ F) :
    SbhpSZ (F.rotate gs) := by
  intro x
  apply sbhp_scale_zero
  exact sbhp_layer_zero gs [F.term x.1] (by simpa using hF x.1) x.2.1 _ (List.get_mem _ _)

theorem sbhp_integral_zero {L : ℕ} (gs : List (Generator L)) (x : Regular L) (hx : x.value = 0) :
    SbhpSZ (SFam.integral gs x) := by
  intro y
  apply sbhp_scale_zero
  exact sbhp_layer_zero gs [x] (by simpa using hx) y.1 _ (List.get_mem _ _)

theorem sbhp_prun_zero (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (L k : ℕ) :
    ∀ p ∈ prun χ n N mask γ ω o L k, p.seed.value = 0 → SbhpSZ p.fam := by
  induction k with
  | zero =>
    intro p hp hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    intro i
    change ([x].get i).value = 0
    obtain ⟨i, hi⟩ := i
    have : i = 0 := by simpa using hi
    subst this
    exact hz
  | succ k ih =>
    intro p hp hz
    obtain hp | hp := List.mem_append.mp hp
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      exact sbhp_rotate_zero _ _ (ih p0 hp0 hz)
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      exact sbhp_integral_zero _ _ hz

theorem sbhp_prun_deg (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (L k : ℕ) :
    ∀ p ∈ prun χ n N mask γ ω o L k, p.seed.degree ≤ max 1 k := by
  induction k with
  | zero =>
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx, -⟩ := List.mem_filter.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact le_max_left _ _
  | succ k ih =>
    intro p hp
    obtain hp | hp := List.mem_append.mp hp
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      exact (ih p0 hp0).trans (max_le_max le_rfl (Nat.le_succ k))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨-, hs⟩ := List.mem_filter.mp hy
      simp only [ImbrieModel.Prefix.select, decide_eq_true_eq] at hs
      show y.degree ≤ max 1 (k + 1)
      omega

def SbhpFD {L : ℕ} (F : SFam L) : Prop := ∀ p, Set.Finite {i : F.idx | (F.term i).degree = p}

theorem sbhp_fd_ofList {L : ℕ} (xs : List (Regular L)) : SbhpFD (SFam.ofList xs) :=
  fun _ => by
    have : Finite (SFam.ofList xs).idx := inferInstanceAs (Finite (Fin xs.length))
    exact Set.toFinite _

theorem sbhp_fd_add {L : ℕ} {F G : SFam L} (hF : SbhpFD F) (hG : SbhpFD G) : SbhpFD (F.add G) := by
  intro p
  have : {i : (F.add G).idx | ((F.add G).term i).degree = p} ⊆
      Sum.inl '' {i | (F.term i).degree = p} ∪ Sum.inr '' {i | (G.term i).degree = p} := by
    intro i hi
    rcases i with i | i
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  exact ((( hF p).image _).union ((hG p).image _)).subset this

theorem sbhp_layer_deg {L : ℕ} (gs : List (Generator L)) (xs : List (Regular L)) (m : ℕ) :
    ∀ z ∈ layer gs xs m, ∃ y ∈ xs, y.degree + m ≤ z.degree := by
  induction m with
  | zero => intro z hz; exact ⟨z, hz, le_rfl⟩
  | succ m ih =>
    intro z hz
    obtain ⟨g, _, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp hz
    split at hz
    · obtain rfl := List.mem_singleton.mp hz
      obtain ⟨y0, hy0, h0⟩ := ih y hy
      refine ⟨y0, hy0, ?_⟩
      have := g.positive
      change _ ≤ g.degree + y.degree
      omega
    · contradiction

theorem sbhp_fd_rotate {L : ℕ} {F : SFam L} (hF : SbhpFD F) (gs : List (Generator L)) :
    SbhpFD (F.rotate gs) := by
  intro p
  have hA : Set.Finite {i : F.idx | (F.term i).degree ≤ p} := by
    have : {i : F.idx | (F.term i).degree ≤ p} ⊆ ⋃ d ∈ (Finset.range (p + 1) : Set ℕ),
        {i : F.idx | (F.term i).degree = d} := by
      intro i hi
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
      exact ⟨(F.term i).degree, by simpa [Nat.lt_succ_iff] using hi, rfl⟩
    exact (Set.Finite.biUnion (Finset.range (p + 1)).finite_toSet (fun d _ => hF d)).subset this
  have hB : Set.Finite (⋃ i ∈ {i : F.idx | (F.term i).degree ≤ p},
      ⋃ m ∈ (Finset.range (p + 1) : Set ℕ),
        Set.range (fun j : Fin (layer gs [F.term i] m).length =>
          (⟨i, m, j⟩ : (F.rotate gs).idx))) :=
    Set.Finite.biUnion hA (fun i _ => Set.Finite.biUnion (Finset.range (p + 1)).finite_toSet
      (fun m _ => Set.finite_range _))
  refine hB.subset ?_
  rintro ⟨i, m, j⟩ hx
  have hx' : (scale ((m.factorial : ℝ)⁻¹) ((layer gs [F.term i] m).get j)).degree = p := hx
  obtain ⟨y, hy, hle⟩ := sbhp_layer_deg gs [F.term i] m ((layer gs [F.term i] m).get j) (List.get_mem _ _)
  have hy' : y = F.term i := by simpa using hy
  subst hy'
  have hd : ((layer gs [F.term i] m).get j).degree = p := hx'
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
  exact ⟨i, by omega, m, by omega, j, rfl⟩

theorem sbhp_fd_integral {L : ℕ} (gs : List (Generator L)) (x : Regular L) :
    SbhpFD (SFam.integral gs x) := by
  intro p
  have hB : Set.Finite (⋃ m ∈ (Finset.range (p + 1) : Set ℕ),
        Set.range (fun j : Fin (layer gs [x] m).length =>
          (⟨m, j⟩ : (SFam.integral gs x).idx))) :=
    Set.Finite.biUnion (Finset.range (p + 1)).finite_toSet (fun m _ => Set.finite_range _)
  refine hB.subset ?_
  rintro ⟨m, j⟩ hx
  have hd : ((layer gs [x] m).get j).degree = p := hx
  obtain ⟨y, hy, hle⟩ := sbhp_layer_deg gs [x] m ((layer gs [x] m).get j) (List.get_mem _ _)
  simp only [Set.mem_iUnion, Finset.coe_range, Set.mem_Iio]
  exact ⟨m, by omega, j, rfl⟩

theorem sbhp_fd_series {L : ℕ} (w : ℕ → List (Regular L)) (h : ∀ k x, x ∈ w k → k < x.degree) :
    SbhpFD (SFam.series w) := by
  intro p
  refine (((Finset.range (p + 1)).sigma (fun k => (Finset.univ : Finset (Fin (w k).length)))).finite_toSet).subset ?_
  rintro ⟨k, j⟩ hx
  have hd : ((w k).get j).degree = p := hx
  have := h k ((w k).get j) (List.get_mem _ _)
  simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio, Finset.coe_univ,
    Set.mem_univ, and_true]
  omega

def SbhpTOK {L N : ℕ} : ImbrieModel.Prefix.Tail L N → Prop
  | .zero => True
  | .series words _ _ => ∀ k x, x ∈ words k → k < x.degree
  | .rotate _ t => SbhpTOK t
  | .add a b => SbhpTOK a ∧ SbhpTOK b

theorem sbhp_tok_wordTail {L : ℕ} (N : ℕ) (gs : List (Generator L)) (off ordinary : List (Regular L)) :
    SbhpTOK (ImbrieModel.Prefix.wordTail N gs off ordinary) := by
  unfold ImbrieModel.Prefix.wordTail
  intro k x hx
  have h := ImbrieModel.Prefix.correction_floor gs off ordinary 1 (k + N) (fun g _ => g.positive) x hx
  omega

theorem sbhp_tok_run (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (L k : ℕ) : SbhpTOK (Prefix.run χ n N mask γ ω o L k).tail := by
  induction k with
  | zero => exact trivial
  | succ k ih => exact ⟨ih, sbhp_tok_wordTail _ _ _ _⟩

theorem sbhp_fd_tailFam {L N : ℕ} (t : ImbrieModel.Prefix.Tail L N) (ht : SbhpTOK t) :
    SbhpFD (tailFam t) := by
  induction t with
  | zero => intro p; exact Set.finite_empty.subset (fun i _ => nomatch (show Empty from i))
  | series words above conv => exact sbhp_fd_series words ht
  | rotate gs t ih => exact sbhp_fd_rotate (ih ht) gs
  | add a b iha ihb => exact sbhp_fd_add (iha ht.1) (ihb ht.2)

theorem sbhp_fd_prun (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (L k : ℕ) : ∀ p ∈ prun χ n N mask γ ω o L k, SbhpFD p.fam := by
  induction k with
  | zero =>
    intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact sbhp_fd_ofList _
  | succ k ih =>
    intro p hp
    obtain hp | hp := List.mem_append.mp hp
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      exact sbhp_fd_rotate (ih p0 hp0) _
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      exact sbhp_fd_integral _ _

end Pr

theorem sbhp_buf_interval {L : ℕ} (I : Ival) : PKOutputs.IsInterval (buf I : Finset (Fin L)) := by
  intro x y z hx hy hxz hzy
  rw [sbhp_mem_buf] at hx hy ⊢
  have h1 : (x.val : ℤ) ≤ z.val := by exact_mod_cast hxz
  have h2 : (z.val : ℤ) ≤ y.val := by exact_mod_cast hzy
  omega

theorem sbhp_len_mono {I J : Ival} (h : I ≤ J) : I.len ≤ J.len := by
  obtain ⟨h1, h2⟩ := h
  simp only [Ival.hi, Ival.len] at *
  omega

theorem sbhp_ivOf {L : ℕ} (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S) :
    (ivOf S).lo ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ (ivOf S).hi := by
  have hne : S.Nonempty := ⟨i, hi⟩
  unfold ivOf
  simp only [hne, ↓reduceDIte]
  show ((S.min' hne : Fin L).val : ℤ) ≤ i.val ∧ (i.val : ℤ) ≤ ((S.max' hne : Fin L).val : ℤ)
  have h1 : S.min' hne ≤ i := S.min'_le _ hi
  have h2 : i ≤ S.max' hne := S.le_max' _ hi
  constructor
  · exact_mod_cast Fin.le_def.1 h1
  · exact_mod_cast Fin.le_def.1 h2

theorem sbhp_fd_ord (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ) :
    SbhpFD (ordFam P n ω o L) :=
  sbhp_fd_add (sbhp_fd_ofList _) (sbhp_fd_tailFam _ (sbhp_tok_run _ _ _ _ _ _ _ _ _))

end SBHPAux

section HP
variable (h : Hyp P par n C ω)
include h

/-- **H-1** `GHist`: per-grade finiteness of the pending stock, `I⁰` intervals, the empty raw
ledger is `Good` (`N⁺`, `N^R` are defined as the sums it asks for). -/
theorem start_ghist : GHist P ω o (startSt P n ω o L plus) := by
  refine ⟨fun p => ?_, fun j p x α I0 hj => ?_, ?_⟩
  · let f : PendIdx P n ω o L → Σ r : Fin (origs P n ω o L).length,
        ((origs P n ω o L).get r).fam.idx := fun q => ⟨q.1, q.2.1⟩
    have hf : Function.Injective f := by
      rintro ⟨r, i, hi⟩ ⟨r', i', hi'⟩ he
      simp only [f, Sigma.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have := eq_of_heq he
      subst this
      rfl
    have hB : Set.Finite {x : Σ r : Fin (origs P n ω o L).length, ((origs P n ω o L).get r).fam.idx |
        (((origs P n ω o L).get x.1).fam.term x.2).degree = p} := by
      have : {x : Σ r : Fin (origs P n ω o L).length, ((origs P n ω o L).get r).fam.idx |
          (((origs P n ω o L).get x.1).fam.term x.2).degree = p} ⊆
          ⋃ r : Fin (origs P n ω o L).length, Sigma.mk r ''
            {i | (((origs P n ω o L).get r).fam.term i).degree = p} := by
        rintro ⟨r, i⟩ hx
        exact Set.mem_iUnion.2 ⟨r, ⟨i, hx, rfl⟩⟩
      refine Set.Finite.subset ?_ this
      exact Set.finite_iUnion (fun r => (sbhp_fd_prun P.χ n (K P) (mask n ω) P.γ ω o L (K P) _
        (List.get_mem _ _) p).image _)
    exact hB.preimage hf.injOn
  · rcases j with b | i
    · change AtomKind.bare b = AtomKind.pos p x α I0 at hj
      cases hj
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at hj
      cases hj
      exact sbhp_buf_interval _
  · refine ⟨⟨Empty, inferInstance, fun e => e.elim, fun e => e.elim⟩, ?_⟩
    constructor
    · intro r; exact r.elim
    · intro j K ρ hj
      rcases j with b | i
      · change AtomKind.bare b = AtomKind.table K ρ at hj; cases hj
      · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hj; cases hj
    · intro r; exact r.elim
    · intro r; exact r.elim
    · intro j j' src hj hj'
      rcases j with b | i <;> rcases j' with b' | i'
      · change AtomKind.bare b = AtomKind.bare src at hj
        change AtomKind.bare b' = AtomKind.bare src at hj'
        cases hj; cases hj'; rfl
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hj'; cases hj'
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hj; cases hj
      · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hj; cases hj
    · intro j r; exact r.elim
    · intro r; exact r.elim
    · intro r; exact r.elim
    · intro y p
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact le_of_eq rfl
    · intro y p
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      exact le_of_eq rfl
/-- **H-2** Graded finiteness of the ordinary ledger. -/
theorem start_gf : (startSt P n ω o L plus).GradedFinite := by
  intro p
  exact ((sbhp_fd_ord P n ω o L p).preimage (Subtype.val_injective.injOn))
/-- **P-1** (P2): `I_o` a nonempty interval inside `I(ext_q)`, anchor in `I_o`. -/
theorem start_p2 : P2 (start P n ω o L par plus) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · obtain ⟨r, i, hk⟩ := q
    obtain ⟨y, hy⟩ := hk.2
    exact ⟨sbhp_buf_interval _, ⟨y, sbhp_buf_nonempty y hy⟩⟩
  · obtain ⟨r, i, hk⟩ := q
    have h4 := (lengths P n ω o L).2.2.2 r i
    show (buf ((origs P n ω o L).get r).seed.visit : Finset (Fin L)) ⊆
      (Partition.single L).phys (buf (((origs P n ω o L).get r).fam.term i).visit)
    rw [sbhp_single_phys]
    exact sbhp_buf_mono h4.1
  · obtain ⟨r, i, hk⟩ := q
    show (lo ((origs P n ω o L).get r).seed hk.2 : Fin L) ∈
      (buf ((origs P n ω o L).get r).seed.visit : Finset (Fin L))
    apply sbhp_buf_nonempty
    exact Classical.choose_spec hk.2
/-- **P-2** (P3): `1 ≤ n_o ≤ p_q`, `|ext_q ∖ Σ(I_o)| + s n_o ≤ s p_q` (S-4). -/
theorem start_p3 : P3 P (start P n ω o L par plus) := by
  have hs : 3 ≤ P.s := h.valid.three_le_s
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · obtain ⟨r, i, hk⟩ := q
    exact ((origs P n ω o L).get r).seed.positive
  · obtain ⟨r, i, hk⟩ := q
    have h4 := (lengths P n ω o L).2.2.2 r i
    have := sbhp_len_mono h4.1
    show ((origs P n ω o L).get r).seed.degree ≤ (((origs P n ω o L).get r).fam.term i).degree
    omega
  · obtain ⟨r, i, hk⟩ := q
    have h4 := (lengths P n ω o L).2.2.2 r i
    have hl := sbhp_len_mono h4.1
    have hd := sbhp_buf_diff (L := L) h4.1
    show ((buf (((origs P n ω o L).get r).fam.term i).visit : Finset (Fin L)) \
        (Partition.single L).meeting (buf ((origs P n ω o L).get r).seed.visit)).card +
      P.s * ((origs P n ω o L).get r).seed.degree ≤
      P.s * (((origs P n ω o L).get r).fam.term i).degree
    rw [sbhp_single_meeting]
    have h5 : ((buf (((origs P n ω o L).get r).fam.term i).visit : Finset (Fin L)) \
        (buf ((origs P n ω o L).get r).seed.visit)).card +
        ((origs P n ω o L).get r).seed.degree ≤ (((origs P n ω o L).get r).fam.term i).degree := by
      omega
    calc _ ≤ P.s * ((buf (((origs P n ω o L).get r).fam.term i).visit : Finset (Fin L)) \
        (buf ((origs P n ω o L).get r).seed.visit)).card + P.s * ((origs P n ω o L).get r).seed.degree := by
          have := Nat.le_mul_of_pos_left ((buf (((origs P n ω o L).get r).fam.term i).visit : Finset (Fin L)) \
        (buf ((origs P n ω o L).get r).seed.visit)).card (by omega : 0 < P.s)
          omega
      _ = P.s * (_ + _) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h5
/-- **P-3** `RegBound`: `|I_o| ≤ n_o + 2 ≤ 10 s n_o`. -/
theorem start_regBound : RegBound P (start P n ω o L par plus) := by
  intro r
  have hs : 3 ≤ P.s := h.valid.three_le_s
  have h3 := (lengths P n ω o L).2.2.1 r
  have hp := ((origs P n ω o L).get r).seed.positive
  show ((Partition.single L).meeting (buf ((origs P n ω o L).get r).seed.visit)).card ≤
    10 * P.s * ((origs P n ω o L).get r).seed.degree
  rw [sbhp_single_meeting]
  refine le_trans (sbhp_buf_card (L := L) ((origs P n ω o L).get r).seed.visit) ?_
  have h3' : ((origs P n ω o L).get r).seed.visit.len ≤ ((origs P n ω o L).get r).seed.degree := h3
  have : 3 * ((origs P n ω o L).get r).seed.degree ≤ P.s * ((origs P n ω o L).get r).seed.degree :=
    Nat.mul_le_mul_right _ hs
  have e : 10 * P.s * ((origs P n ω o L).get r).seed.degree =
      10 * (P.s * ((origs P n ω o L).get r).seed.degree) := by ring
  rw [e]
  omega
/-- **P-4** (O): origins live; a nonzero origin lies in a waiting interval (G1 puts `(I_o, a_0)`,
G2 only enlarges). -/
theorem start_o : O (start P n ω o L par plus) := by
  refine ⟨fun q => rfl, fun r _ hnz => ?_⟩
  have hfc := first_clock par (oracle P n ω o L)
  have hs : (⟨ivOf (origOf L ((origs P n ω o L).get r)).I,
      (origOf L ((origs P n ω o L).get r)).n, (origOf L ((origs P n ω o L).get r)).nz⟩ : PP.Seed) ∈
      seeds P n ω o L := List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩
  have hm : (⟨ivOf (origOf L ((origs P n ω o L).get r)).I,
      ((origs P n ω o L).get r).seed.degree, true,
      decide (((origs P n ω o L).get r).seed.value ≠ 0)⟩ : PP.Origin) ∈
      emptyReg.origins ++ (oracle P n ω o L).seeds.map
        (fun s => (⟨s.iv, s.n, true, s.nz⟩ : PP.Origin)) :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_, hs, rfl⟩)
  have hmem : (⟨ivOf (origOf L ((origs P n ω o L).get r)).I,
      ((origs P n ω o L).get r).seed.degree, true,
      decide (((origs P n ω o L).get r).seed.value ≠ 0)⟩ : PP.Origin) ∈
      (PP.strongRegLog (cfg par 0) (oracle P n ω o L) emptyReg).1.origins :=
    gen_origins (cfg par 0) (oracle P n ω o L) emptyReg _ hm (by
      intro e he; rw [hfc.2] at he; exact absurd he (by simp))
  obtain ⟨w, hw, hsub⟩ := hfc.1.o _ hmem rfl hnz
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hw
  show ∃ k : Fin (startReg P n ω o L par).waiting.length,
    (origOf L ((origs P n ω o L).get r)).I ⊆ clip L ((startReg P n ω o L par).waiting.get k).iv
  unfold startReg
  refine ⟨k, fun i hi => ?_⟩
  rw [mem_clip]
  have := sbhp_ivOf _ i hi
  exact ⟨le_trans hsub.1 this.1, le_trans this.2 hsub.2⟩
/-- **P-5** (W) at clock 1: waiting masses `≥ a_0 > a_pre = P.a 0`. -/
theorem start_w : PW.W P (start P n ω o L par plus) := by
  intro j hj w
  have hj0 : j = 0 := by
    have : (start P n ω o L par plus).st.k = 1 := rfl
    omega
  subst hj0
  rw [h.sched.a 0]
  change par.a 0 < max _ ((startReg P n ω o L par).waiting.get w).mass
  change Fin (startReg P n ω o L par).waiting.length at w
  unfold startReg at w ⊢
  exact lt_of_lt_of_le (((first_clock par (oracle P n ω o L)).1).w _ (List.get_mem _ w))
    (le_max_right _ _)
/-- **P-6** (Of) with floor `a_0`: `n_o ≤ a_0 − 1`. -/
theorem start_ofl : OFloor (start P n ω o L par plus) (P.a (start P n ω o L par plus).st.k) := by
  intro r _
  have h2 : 2 ≤ P.a 1 := by
    have := h.valid.one_le_a0
    have := h.valid.a_mono (Nat.zero_lt_one)
    omega
  have := sbhp_prun_deg P.χ n (K P) (mask n ω) P.γ ω o L (K P) ((origs P n ω o L).get r)
    (List.get_mem _ _)
  show ((origs P n ω o L).get r).seed.degree < P.a 1
  have hK : K P = P.a 1 - 1 := rfl
  rw [hK] at this
  omega
/-- **P-7** (Z): a zero origin record has only zero descendants (none is kept). -/
theorem start_zero : ZeroO (start P n ω o L par plus) := by
  intro q hq
  obtain ⟨r, i, hk⟩ := q
  have hz : ((origs P n ω o L).get r).seed.value = 0 := by
    have : decide (((origs P n ω o L).get r).seed.value ≠ 0) = false := hq
    simpa using this
  change (((origs P n ω o L).get r).fam.term i).value = 0
  exact sbhp_prun_zero P.χ n (K P) (mask n ω) P.γ ω o L (K P) _ (List.get_mem _ _) hz i

end HP

/-- `PendWF` (assembled). -/
theorem start_pendWF (h : Hyp P par n C ω) : PendWF P (start P n ω o L par plus) :=
  ⟨start_p2 h, start_p3 h, start_regBound h, start_o h, start_w h, start_ofl h, start_zero h⟩

/-- **`GInv` at clock 1** (assembled). -/
theorem start_ginv (h : Hyp P par n C ω) : GInv P ω o (start P n ω o L par plus) :=
  ⟨start_wf h, start_ghist h, start_pendWF h, start_gf h, start_j10g h⟩

/-! ## Batch R: the register invariant -/

/-- sbr: the first-clock register, with a bound on the waiting intervals. -/
theorem sbr_first_clock (par : PP.RegParams) (o : PP.Oracle) (B : PP.Iv → Prop)
    (hB : ∀ I J, B I → B J → B (I.hull J)) (hs : ∀ s ∈ o.seeds, s.nz = true → B s.iv) :
    (PP.strongRegLog (cfg par 0) o emptyReg).1.cells = [] ∧
    (PP.strongRegLog (cfg par 0) o emptyReg).1.cores = [] ∧
    (PP.strongRegLog (cfg par 0) o emptyReg).1.origins =
      o.seeds.map (fun s => (⟨s.iv, s.n, true, s.nz⟩ : PP.Origin)) ∧
    (∀ w ∈ (PP.strongRegLog (cfg par 0) o emptyReg).1.waiting, B w.iv) ∧
    ((∃ s ∈ o.seeds, s.nz = true) →
      (PP.strongRegLog (cfg par 0) o emptyReg).1.waiting ≠ []) := by
  set c := cfg par 0 with hc
  set R0 := emptyReg.g1 c o.seeds with hR0
  have hab : par.a 0 < c.b := PP.A4a.a_lt_succ par 0
  have hP0 : PP.A4a.WFPre par 0 R0 ∧ R0.cores = [] ∧ R0.cells = [] := by
    have hcores : R0.cores = [] := rfl
    have hwait : ∀ w ∈ R0.waiting, w.req = c.b := by
      intro w hw
      simp only [hR0, PP.Reg.g1, emptyReg, List.nil_append, List.mem_map] at hw
      obtain ⟨I, _, rfl⟩ := hw
      rfl
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcores, rfl⟩
    · simp [PP.Reg.K1, hcores]
    · simp [PP.Reg.K2, hR0, PP.Reg.g1, emptyReg]
    · simp [PP.Reg.K3, hcores]
    · intro w _ P hP; simp [hcores] at hP
    · simp [PP.Reg.K5, hcores]
    · simp [PP.Reg.TagSched, hcores]
    · intro w hw
      have h1 := hwait w hw
      have h2 : w.req ≤ w.mass := le_max_right _ _
      omega
    · simp [hR0, PP.Reg.g1, emptyReg]
    · intro e he hl hnz
      simp only [hR0, PP.Reg.g1, emptyReg, List.nil_append, List.mem_map] at he
      obtain ⟨s, hs, rfl⟩ := he
      refine ⟨⟨s.iv, c.b⟩, ?_, ⟨le_rfl, le_rfl⟩⟩
      simp only [hR0, PP.Reg.g1, emptyReg, List.nil_append]
      refine List.mem_map.mpr ⟨s.iv, ?_, rfl⟩
      rw [PP.A4a.mem_dedup]
      exact Or.inr (List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, hnz⟩, rfl⟩)
  have hind : ∀ (R : PP.Reg) (x y : PP.Obj),
      (PP.A4a.WFPre par 0 R ∧ R.cores = [] ∧ R.cells = []) → R.findPair c = some (x, y) →
      (PP.A4a.WFPre par 0 (R.merge (x.iv.hull y.iv)) ∧ (R.merge (x.iv.hull y.iv)).cores = [] ∧
        (R.merge (x.iv.hull y.iv)).cells = []) := by
    intro R x y ⟨hP, hco, hce⟩ hf
    obtain ⟨hx, hy⟩ := PP.A1Fuel.findPair_mem c R x y hf
    obtain ⟨_, hw, _⟩ := PP.A1Fuel.findPair_spec c R x y hf
    refine ⟨PP.A4a.wfPre_merge par 0 R _ hP ?_ (PP.A4a.obj_wait_sub R x y hx hy hw), hco, hce⟩
    intro P hP; simp [hco] at hP
  obtain ⟨⟨R1, evs⟩, hco⟩ :=
    Option.isSome_iff_exists.mp (PP.A1Fuel.coalesce_fuel c R0 R0.opCount le_rfl)
  obtain ⟨hP1, -, -⟩ := rsB_coalesce_ind c _ hind _ R0 R1 evs hP0 hco
  have hS1 : R1.Stable c := PP.A6_coalesce_stable c _ R0 R1 evs hco
  have hW1 : PP.WFReg par 0 R1 := PP.A4a.wfReg_of_pre_stable par 0 c R1 hP1 hS1
  have hE : R1.eligible c = [] := by
    have hf : R1.waiting.filter (fun w => decide (w.mass ≤ c.a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw
      have := hW1.w w hw
      have ha : c.a = par.a 0 := rfl
      simp only [decide_eq_true_eq, not_le]
      omega
    unfold PP.Reg.eligible
    simp only [hf]
    rfl
  have hr : R1.round c o = .done R1 [] := by
    unfold PP.Reg.round
    simp [hE]
  have hres : PP.strongRegResult c o emptyReg = .done R1 ([] ++ evs ++ []) := by
    unfold PP.strongRegResult PP.fuelBound
    rw [← hR0]
    simp only [PP.runFuel, hco, hr]
  have hlog : PP.strongRegLog c o emptyReg = (R1, [] ++ evs ++ []) := by
    unfold PP.strongRegLog; rw [hres]
  rw [hlog]
  -- the extra invariant
  let Q : PP.Reg → Prop := fun R => R.cells = [] ∧ R.cores = [] ∧
    R.origins = o.seeds.map (fun s => (⟨s.iv, s.n, true, s.nz⟩ : PP.Origin)) ∧
    (∀ w ∈ R.waiting, B w.iv) ∧ ((∃ s ∈ o.seeds, s.nz = true) → R.waiting ≠ [])
  have hQ0 : Q R0 := by
    refine ⟨rfl, rfl, by simp [hR0, PP.Reg.g1, emptyReg], ?_, ?_⟩
    swap
    · rintro ⟨s, hs', hnz⟩
      refine List.ne_nil_of_mem (a := ⟨s.iv, c.b⟩) ?_
      simp only [hR0, PP.Reg.g1, emptyReg, List.nil_append]
      refine List.mem_map.mpr ⟨s.iv, ?_, rfl⟩
      rw [PP.A4a.mem_dedup]
      exact Or.inr (List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs', hnz⟩, rfl⟩)
    intro w hw
    simp only [hR0, PP.Reg.g1, emptyReg, List.nil_append, List.mem_map] at hw
    obtain ⟨I, hI, rfl⟩ := hw
    rw [PP.A4a.mem_dedup] at hI
    rcases hI with h | h
    · simp at h
    · obtain ⟨s, hs', rfl⟩ := List.mem_map.mp h
      obtain ⟨hs'', hnz⟩ := List.mem_filter.mp hs'
      exact hs s hs'' hnz
  have hQm : ∀ R x y, Q R → R.findPair c = some (x, y) → Q (R.merge (x.iv.hull y.iv)) := by
    intro R x y ⟨h1, h2, h3, h4, h5⟩ hf
    refine ⟨h1, h2, h3, ?_, fun _ => List.ne_nil_of_mem
      ((PP.API.mem_merge_waiting R _ ⟨x.iv.hull y.iv, PP.API.mergeReq R _⟩).mpr (Or.inr rfl))⟩
    obtain ⟨hx, hy⟩ := PP.A1Fuel.findPair_mem c R x y hf
    have hobj : ∀ z ∈ R.ops, B z.iv := by
      intro z hz
      simp only [PP.Reg.ops, List.mem_append, List.mem_map] at hz
      rcases hz with ⟨w, hw, rfl⟩ | ⟨P, hP, rfl⟩
      · exact h4 w hw
      · simp [PP.Reg.exposedCores, h2] at hP
    intro v hv
    rcases (PP.API.mem_merge_waiting R _ v).mp hv with ⟨hv, _⟩ | rfl
    · exact h4 v hv
    · exact hB _ _ (hobj x hx) (hobj y hy)
  have hQ1 := rsB_coalesce_ind c Q hQm _ R0 R1 evs hQ0 hco
  exact hQ1


section key
variable {L : ℕ}

theorem sbr_scale_one_ne (x : Prefix.Regular L) (h : x.value ≠ 0) :
    (Prefix.scale (1 : ℝ) x).value ≠ 0 := by
  rw [Prefix.scale_value]; simpa using h

theorem sbr_rotate_nz (gs : List (Prefix.Generator L)) (F : SFam L) (i : F.idx)
    (h : (F.term i).value ≠ 0) : ∃ j, ((SFam.rotate gs F).term j).value ≠ 0 := by
  refine ⟨⟨i, 0, ⟨0, by simp [Prefix.layer]⟩⟩, ?_⟩
  have : ((SFam.rotate gs F).term ⟨i, 0, ⟨0, by simp [Prefix.layer]⟩⟩) =
      Prefix.scale (((Nat.factorial 0 : ℕ) : ℝ)⁻¹) (F.term i) := rfl
  rw [this]; simpa using sbr_scale_one_ne _ h

theorem sbr_integral_nz (gs : List (Prefix.Generator L)) (x : Prefix.Regular L)
    (h : x.value ≠ 0) : ∃ j, ((SFam.integral gs x).term j).value ≠ 0 := by
  refine ⟨⟨0, ⟨0, by simp [Prefix.layer]⟩⟩, ?_⟩
  have : ((SFam.integral gs x).term ⟨0, ⟨0, by simp [Prefix.layer]⟩⟩) =
      Prefix.scale ((((0 + 1 : ℕ).factorial : ℕ) : ℝ)⁻¹) x := rfl
  rw [this]; simpa using sbr_scale_one_ne _ h

theorem sbr_prun_nz (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ : ℝ)
    (ω : Disorder) (o : ℤ) (L k : ℕ) :
    ∀ p ∈ prun χ n N mask γ ω o L k, p.seed.value ≠ 0 → ∃ i, (p.fam.term i).value ≠ 0 := by
  induction k with
  | zero =>
    intro p hp h
    simp only [prun, pinit, List.mem_map] at hp
    obtain ⟨x, _, rfl⟩ := hp
    exact ⟨⟨0, by simp⟩, by simpa [SFam.ofList] using h⟩
  | succ k ih =>
    intro p hp h
    simp only [prun, pstep, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨x, _, rfl⟩
    · obtain ⟨i, hi⟩ := ih q hq h
      exact sbr_rotate_nz _ _ i hi
    · exact sbr_integral_nz _ _ h

end key

theorem sbr_seed_site (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
    (p : POrig L) (hp : p ∈ origs P n ω o L) (h : p.seed.value ≠ 0) :
    (buf p.seed.visit : Finset (Fin L)).Nonempty := by
  obtain ⟨i, hi⟩ := sbr_prun_nz _ _ _ _ _ _ _ _ _ p hp h
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hp
  have := (keep_iff P n ω o L).2.2 r i
  obtain ⟨-, y, hy⟩ := this.mpr hi
  refine ⟨y, ?_⟩
  rw [buf, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold Prefix.InBuffer Birth.Geometry.Ival.hi
  have h0 : (0 : ℤ) ≤ ((((origs P n ω o L).get r).seed.visit.span : ℕ) : ℤ) := Int.natCast_nonneg _
  constructor <;> omega


theorem sbr_ivOf_bd {L : ℕ} (S : Finset (Fin L)) (h : S.Nonempty) :
    0 ≤ (ivOf S).lo ∧ (ivOf S).hi < L := by
  unfold ivOf; rw [dite_eq_left_of_eq_true (eq_true h)]
  have := (S.max' h).isLt
  exact ⟨by positivity, by simp⟩

theorem sbr_clip_ivOf {L : ℕ} (S : Finset (Fin L)) (h : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, ∀ c : Fin L, a ≤ c → c ≤ b → c ∈ S) : clip L (ivOf S) = S := by
  ext i
  rw [mem_clip]
  unfold ivOf; rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only
  constructor
  · rintro ⟨h1, h2⟩
    exact hc _ (S.min'_mem h) _ (S.max'_mem h) i (by exact_mod_cast h1) (by exact_mod_cast h2)
  · intro hi
    exact ⟨by exact_mod_cast S.min'_le _ hi, by exact_mod_cast S.le_max' _ hi⟩

theorem sbr_buf_conv (_P : Params) (I : Birth.Geometry.Ival) :
    ∀ a ∈ (buf I : Finset (Fin L)), ∀ b ∈ (buf I : Finset (Fin L)), ∀ c : Fin L, a ≤ c → c ≤ b →
      c ∈ (buf I : Finset (Fin L)) := by
  intro a ha b hb c h1 h2
  unfold buf at ha hb ⊢
  rw [Finset.mem_filter] at ha hb ⊢
  unfold Prefix.InBuffer Birth.Geometry.Ival.hi at ha hb ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have h1' : (a.val : ℤ) ≤ c.val := by exact_mod_cast h1
  have h2' : (c.val : ℤ) ≤ b.val := by exact_mod_cast h2
  have ha2 := ha.2
  have hb2 := hb.2
  omega

theorem sbr_oracle_bd (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ) :
    ∀ s ∈ (oracle P n ω o L).seeds, s.nz = true →
      (0 ≤ s.iv.lo ∧ s.iv.hi < L) := by
  intro s hs hnz
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  have hnz' : p.seed.value ≠ 0 := by
    simpa [origOf] using hnz
  exact sbr_ivOf_bd _ (sbr_seed_site P n ω o L p hp hnz')

/-- **R-1** The register after the prefix has no stored cell and no core; its origins are the
prefix seeds, live; every waiting interval contains a seed interval and lies in `[0, L)`. -/
theorem startReg_shape (P : Params) (par : PP.RegParams) (n : Numerics) (ω : Disorder) (o : ℤ)
    (L : ℕ) :
    (startReg P n ω o L par).cells = [] ∧ (startReg P n ω o L par).cores = [] ∧
    (startReg P n ω o L par).origins =
      (seeds P n ω o L).map (fun s => (⟨s.iv, s.n, true, s.nz⟩ : PP.Origin)) ∧
    ∀ w ∈ (startReg P n ω o L par).waiting, 0 ≤ w.iv.lo ∧ w.iv.hi < L := by
  unfold startReg
  obtain ⟨a, b, c, d, -⟩ := sbr_first_clock par (oracle P n ω o L) (fun I => 0 ≤ I.lo ∧ I.hi < L)
    (fun I J hI hJ => by
      simp only [PP.Iv.hull]; constructor <;> omega)
    (sbr_oracle_bd P n ω o L)
  exact ⟨a, b, c, d⟩

set_option linter.unusedVariables false in
/-- **R-2** (OCoh): a live nonzero origin of the start is a live nonzero register origin with
the same interval (`clip L (ivOf I_o) = I_o`, `I_o` a nonempty interval). -/
theorem start_ocoh (h : Hyp P par n C ω) :
    OCoh (start P n ω o L par plus).geo (startReg P n ω o L par) := by
  intro r hl hnz
  have hnz' : ((origs P n ω o L).get r).seed.value ≠ 0 := by
    have : (origOf L ((origs P n ω o L).get r)).nz = true := hnz
    simpa [origOf] using this
  have hne := sbr_seed_site P n ω o L _ (List.get_mem _ _) hnz'
  refine ⟨hne, ?_⟩
  refine ⟨⟨ivOf (origOf L ((origs P n ω o L).get r)).I,
    (origOf L ((origs P n ω o L).get r)).n, true, (origOf L ((origs P n ω o L).get r)).nz⟩,
    ?_, rfl, ?_, ?_⟩
  · rw [(startReg_shape P par n ω o L).2.2.1]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩, rfl⟩
  · simp [origOf, hnz']
  · exact (sbr_clip_ivOf _ hne (sbr_buf_conv P _)).symm

set_option linter.unusedVariables false in
/-- **R-3** (WΛ). -/
theorem start_wΛ (h : Hyp P par n C ω) : WΛ L (startReg P n ω o L par) := by
  intro w hw
  obtain ⟨h1, h2⟩ := (startReg_shape P par n ω o L).2.2.2 w hw
  have hle := w.iv.le
  refine ⟨⟨w.iv.lo.toNat, by omega⟩, ?_⟩
  rw [mem_clip]
  simp only
  omega

/-- (PCoh): no flagged cell; every singleton is a site in no stored cell (R-1). -/
theorem start_pcoh (P : Params) (par : PP.RegParams) (n : Numerics) (ω : Disorder) (o : ℤ)
    (L : ℕ) (plus : Config L) : PCoh (startSt P n ω o L plus) (startReg P n ω o L par) where
  stored := fun c hc => absurd hc (by simp [startSt])
  free := fun c _ => ⟨c, Partition.single_cell c, fun d hd => by
    rw [(startReg_shape P par n ω o L).1] at hd; simp at hd⟩

/-- (TCoh): no table among the atoms of the start. -/
theorem start_tcoh (P : Params) (par : PP.RegParams) (n : Numerics) (ω : Disorder) (o : ℤ)
    (L : ℕ) (plus : Config L) : TCoh (startSt P n ω o L plus) (startReg P n ω o L par) := by
  intro j K ρ hj
  rcases j with b | i
  · change AtomKind.bare b = AtomKind.table K ρ at hj; cases hj
  · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hj; cases hj

/-- **`RInv` at clock 1** (assembled; `WFReg par 0` is `RS.first_clock`, proved). -/
theorem start_rinv (h : Hyp P par n C ω) :
    RInv par (start P n ω o L par plus) (startReg P n ω o L par) where
  reg := (first_clock par (oracle P n ω o L)).1
  part := start_pcoh P par n ω o L plus
  table := start_tcoh P par n ω o L plus
  orig := start_ocoh h
  wait := start_wΛ h

/-! ## The headline -/

/-- **The start state satisfies the start invariant** of the rule's run (assembled). -/
theorem start_inv (h : Hyp P par n C ω) :
    RP.StartInv P ω o par (start P n ω o L par plus) (startReg P n ω o L par) where
  clock := rfl
  inv := start_ginv h
  rinv := start_rinv h

end PX.SB
