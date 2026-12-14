import imbrie.I1WPrim

/-! # QURLSmear · local Lemma G at the level of the primitives: the averaging argument

Round QA, worker QURL (goal 8, item (3) of the coordinator; on upstream `b1d5d4d`). Log: `QU_RL_log.md` §7.

The completed primitives (`I1WPrim.compPrim`) average with the weights `wt cs z ℓ` of the completed
state: a core `c` of gate `χ` contributes `χ·1_{ℓ_c = z_c} + (1 − χ)/2^{|c|}`. Proved here:
* `sum_site`, `sum_block`: a function that does not read the sites of a block `c` satisfies
  `Σ_ℓ H ℓ = 2^{|c|} Σ_ℓ 1_{ℓ_c = z_c} H ℓ` (one site by the flip involution, then induction);
* **`sum_wt`** (the averaging identity): with pairwise disjoint cores and every core meeting `S` of
  gate `1`, `Σ_ℓ wt cs z ℓ · G ℓ = G z` for every `G` that does not read the sites off `S` (induction
  on the list of cores: a core meeting `S` has gate one and drops into the weights of the rest; a core
  disjoint from `S` averages out, `χ T + (1 − χ) T = T`);
* **`smear_local`**: the completed split of an operator supported on `S` is its pinching;
* **`shellS_local`**: a Definition-S shell whose dependence on the plus label is through `S` is the
  rule's shell;
* **`compPrim_local`**: at such a principal the completed primitives are the rule's (`gd` and every
  shell), whatever the gates of the cores disjoint from `S`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QURLSmear
open I1WPrim

variable {L : ℕ}

/-! ## 1. One site -/

/-- The label `ℓ` with the site `x` flipped. -/
def flipAt (x : Fin L) (ℓ : Config L) : Config L := Function.update ℓ x (ℓ x + 1)

theorem flipAt_flipAt (x : Fin L) (ℓ : Config L) : flipAt x (flipAt x ℓ) = ℓ := by
  funext i
  by_cases h : i = x
  · subst h
    simp only [flipAt, Function.update_self]
    generalize ℓ i = b
    fin_cases b <;> rfl
  · simp only [flipAt, Function.update_of_ne h]

theorem flipAt_ne {x i : Fin L} (h : i ≠ x) (ℓ : Config L) : flipAt x ℓ i = ℓ i := by
  simp only [flipAt, Function.update_of_ne h]

/-- The flip at `x`, as an equivalence. -/
def flipEquiv (x : Fin L) : Config L ≃ Config L :=
  ⟨flipAt x, flipAt x, flipAt_flipAt x, flipAt_flipAt x⟩

theorem fin2_add_one_eq_iff (a b : Fin 2) : a + 1 = b ↔ ¬ a = b := by
  fin_cases a <;> fin_cases b <;> decide

/-- **One site averages out**: a function that does not read the site `x`. -/
theorem sum_site (x : Fin L) (z : Config L) (H : Config L → ℂ) (hH : ∀ ℓ, H (flipAt x ℓ) = H ℓ) :
    ∑ ℓ, H ℓ = 2 * ∑ ℓ, (if ℓ x = z x then (1 : ℂ) else 0) * H ℓ := by
  have h1 : ∑ ℓ, H ℓ = ∑ ℓ, (if ℓ x = z x then (1 : ℂ) else 0) * H ℓ +
      ∑ ℓ, (if ℓ x = z x then (0 : ℂ) else 1) * H ℓ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs <;> ring
  have h2 : ∑ ℓ, (if ℓ x = z x then (0 : ℂ) else 1) * H ℓ =
      ∑ ℓ, (if ℓ x = z x then (1 : ℂ) else 0) * H ℓ := by
    refine Fintype.sum_equiv (flipEquiv x) _ _ fun ℓ => ?_
    show (if ℓ x = z x then (0 : ℂ) else 1) * H ℓ =
      (if flipAt x ℓ x = z x then (1 : ℂ) else 0) * H (flipAt x ℓ)
    rw [hH ℓ]
    have e : flipAt x ℓ x = ℓ x + 1 := by simp [flipAt]
    rw [e]
    congr 1
    by_cases h : ℓ x = z x
    · have h' : ¬ ℓ x + 1 = z x := fun h'' => (fin2_add_one_eq_iff _ _).1 h'' h
      rw [show (if ℓ x = z x then (0 : ℂ) else 1) = 0 by simp [h],
        show (if ℓ x + 1 = z x then (1 : ℂ) else 0) = 0 by simp [h']]
    · have h' : ℓ x + 1 = z x := (fin2_add_one_eq_iff _ _).2 h
      rw [show (if ℓ x = z x then (0 : ℂ) else 1) = 1 by simp [h],
        show (if ℓ x + 1 = z x then (1 : ℂ) else 0) = 1 by simp [h']]
  rw [h1, h2]
  ring

/-! ## 2. A block of sites -/

theorem agree_flip {n : Finset (Fin L)} {x : Fin L} (hx : x ∉ n) (z ℓ : Config L) :
    agree n z (flipAt x ℓ) = agree n z ℓ := by
  unfold agree
  have h : ∀ i ∈ n, flipAt x ℓ i = ℓ i := fun i hi => flipAt_ne (fun h => hx (by rw [← h]; exact hi)) ℓ
  have e : (∀ i ∈ n, flipAt x ℓ i = z i) ↔ (∀ i ∈ n, ℓ i = z i) :=
    ⟨fun h1 i hi => by rw [← h i hi]; exact h1 i hi, fun h1 i hi => by rw [h i hi]; exact h1 i hi⟩
  simp only [e]

theorem agree_insert (x : Fin L) (n : Finset (Fin L)) (z ℓ : Config L) :
    agree (insert x n) z ℓ = (if ℓ x = z x then 1 else 0) * agree n z ℓ := by
  unfold agree
  simp only [Finset.forall_mem_insert]
  rw [ite_zero_mul_ite_zero, mul_one]

theorem agree_union (A B : Finset (Fin L)) (z ℓ : Config L) :
    agree (A ∪ B) z ℓ = agree A z ℓ * agree B z ℓ := by
  unfold agree
  simp only [Finset.forall_mem_union]
  rw [ite_zero_mul_ite_zero, mul_one]

/-- **A block of sites averages out**: a function that does not read the sites of `c`. -/
theorem sum_block (z : Config L) (c : Finset (Fin L)) :
    ∀ H : Config L → ℂ, (∀ x ∈ c, ∀ ℓ, H (flipAt x ℓ) = H ℓ) →
      ∑ ℓ, H ℓ = 2 ^ c.card * ∑ ℓ, ((agree c z ℓ : ℝ) : ℂ) * H ℓ := by
  induction c using Finset.induction_on with
  | empty =>
    intro H _
    simp [agree]
  | insert x c hx ih =>
    intro H hH
    rw [ih H fun y hy => hH y (Finset.mem_insert_of_mem hy)]
    have h2 := sum_site x z (fun ℓ => ((agree c z ℓ : ℝ) : ℂ) * H ℓ) fun ℓ => by
      show ((agree c z (flipAt x ℓ) : ℝ) : ℂ) * H (flipAt x ℓ) = ((agree c z ℓ : ℝ) : ℂ) * H ℓ
      rw [agree_flip hx, hH x (Finset.mem_insert_self x c) ℓ]
    have h3 : ∑ ℓ, ((agree (insert x c) z ℓ : ℝ) : ℂ) * H ℓ =
        ∑ ℓ, (if ℓ x = z x then (1 : ℂ) else 0) * (((agree c z ℓ : ℝ) : ℂ) * H ℓ) := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [agree_insert]
      by_cases h : ℓ x = z x
      · simp [h]
      · simp [h]
    rw [h3, Finset.card_insert_of_notMem hx, h2, pow_succ]
    ring

/-! ## 3. The weights of the completed state -/

/-- The factor of one core in `wt`. -/
abbrev fac (z ℓ : Config L) (c : Finset (Fin L) × ℝ) : ℝ :=
  c.2 * agree c.1 z ℓ + (1 - c.2) / 2 ^ c.1.card

theorem wt_cons (c : Finset (Fin L) × ℝ) (rest : Units L) (z ℓ : Config L) :
    wt (c :: rest) z ℓ = fac z ℓ c * ((rest.map (fac z ℓ)).prod * agree (freeOf (c :: rest)) z ℓ) := by
  unfold wt
  simp only [List.map_cons, List.prod_cons]
  ring

theorem freeOf_cons {c : Finset (Fin L) × ℝ} {rest : Units L}
    (hd : ∀ c' ∈ rest, Disjoint c.1 c'.1) : freeOf rest = c.1 ∪ freeOf (c :: rest) := by
  ext i
  simp only [freeOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    List.mem_cons, forall_eq_or_imp]
  constructor
  · intro h
    by_cases hi : i ∈ c.1
    · exact Or.inl hi
    · exact Or.inr ⟨hi, h⟩
  · rintro (hi | ⟨-, h⟩)
    · intro c' hc' hic'
      exact Finset.disjoint_left.1 (hd c' hc') hi hic'
    · exact h

theorem wt_rest (c : Finset (Fin L) × ℝ) (rest : Units L) (hd : ∀ c' ∈ rest, Disjoint c.1 c'.1)
    (z ℓ : Config L) :
    wt rest z ℓ = agree c.1 z ℓ * ((rest.map (fac z ℓ)).prod * agree (freeOf (c :: rest)) z ℓ) := by
  unfold wt
  rw [freeOf_cons hd, agree_union]
  ring

/-- **The averaging identity**: with pairwise disjoint cores, every core meeting `S` of gate `1`, a
function that does not read the sites off `S` is unchanged by the completed-state weights. -/
theorem sum_wt (S : Finset (Fin L)) (z : Config L) (G : Config L → ℂ)
    (hG : ∀ x ∉ S, ∀ ℓ, G (flipAt x ℓ) = G ℓ) :
    ∀ cs : Units L, cs.Pairwise (fun c c' => Disjoint c.1 c'.1) →
      (∀ c ∈ cs, (c.1 ∩ S).Nonempty → c.2 = 1) →
      ∑ ℓ, ((wt cs z ℓ : ℝ) : ℂ) * G ℓ = G z := by
  intro cs
  induction cs with
  | nil =>
    intro _ _
    have e : ∀ ℓ, ((wt [] z ℓ : ℝ) : ℂ) * G ℓ = if ℓ = z then G z else 0 := by
      intro ℓ
      unfold wt agree
      by_cases h : ℓ = z
      · subst h; simp
      · have : ¬ ∀ i ∈ freeOf ([] : Units L), ℓ i = z i := fun h' =>
          h (funext fun i => h' i (by simp [freeOf]))
        simp [this, h]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | cons c rest ih =>
    intro hd hg
    have hdc : ∀ c' ∈ rest, Disjoint c.1 c'.1 := (List.pairwise_cons.1 hd).1
    have hrest := ih (List.pairwise_cons.1 hd).2 fun c' hc' => hg c' (List.mem_cons_of_mem _ hc')
    set R : Config L → ℝ := fun ℓ => (rest.map (fac z ℓ)).prod * agree (freeOf (c :: rest)) z ℓ
      with hR
    have hwr : ∀ ℓ, wt rest z ℓ = agree c.1 z ℓ * R ℓ := fun ℓ => wt_rest c rest hdc z ℓ
    have hwc : ∀ ℓ, wt (c :: rest) z ℓ = fac z ℓ c * R ℓ := fun ℓ => wt_cons c rest z ℓ
    by_cases hS : (c.1 ∩ S).Nonempty
    · -- a core meeting `S` has gate one: its factor is the agreement, `wt` is `wt rest`
      have h1 : c.2 = 1 := hg c List.mem_cons_self hS
      have e : ∀ ℓ, wt (c :: rest) z ℓ = wt rest z ℓ := by
        intro ℓ
        rw [hwc, hwr]
        simp only [fac, h1, one_mul, sub_self, zero_div, add_zero]
      simp only [e]
      exact hrest
    · -- a core disjoint from `S` averages out
      have hdis : ∀ x ∈ c.1, x ∉ S := fun x hx hxS => hS ⟨x, Finset.mem_inter.2 ⟨hx, hxS⟩⟩
      have hRf : ∀ x ∈ c.1, ∀ ℓ, R (flipAt x ℓ) = R ℓ := by
        intro x hx ℓ
        simp only [hR]
        have hp : (rest.map (fac z (flipAt x ℓ))).prod = (rest.map (fac z ℓ)).prod := by
          congr 1
          refine List.map_congr_left fun c' hc' => ?_
          have hx' : x ∉ c'.1 := Finset.disjoint_left.1 (hdc c' hc') hx
          simp only [fac, agree_flip hx']
        have hf : x ∉ freeOf (c :: rest) := by
          simp only [freeOf, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
          exact ⟨c, List.mem_cons_self, fun h => h hx⟩
        rw [hp, agree_flip hf]
      have hblock := sum_block z c.1 (fun ℓ => ((R ℓ : ℝ) : ℂ) * G ℓ) fun x hx ℓ => by
        show ((R (flipAt x ℓ) : ℝ) : ℂ) * G (flipAt x ℓ) = ((R ℓ : ℝ) : ℂ) * G ℓ
        rw [hRf x hx ℓ, hG x (hdis x hx) ℓ]
      have hT : ∑ ℓ, ((agree c.1 z ℓ : ℝ) : ℂ) * (((R ℓ : ℝ) : ℂ) * G ℓ) = G z := by
        rw [← hrest]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [hwr ℓ]
        push_cast
        ring
      have hpow : (2 : ℂ) ^ c.1.card ≠ 0 := pow_ne_zero _ two_ne_zero
      calc ∑ ℓ, ((wt (c :: rest) z ℓ : ℝ) : ℂ) * G ℓ
          = (c.2 : ℂ) * ∑ ℓ, ((agree c.1 z ℓ : ℝ) : ℂ) * (((R ℓ : ℝ) : ℂ) * G ℓ) +
              ((1 - c.2 : ℝ) : ℂ) / 2 ^ c.1.card * ∑ ℓ, ((R ℓ : ℝ) : ℂ) * G ℓ := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [hwc ℓ]
            simp only [fac]
            push_cast
            ring
        _ = G z := by
            rw [hblock, hT]
            field_simp
            push_cast
            ring

/-! ## 4. The completed primitives at a principal away from the cores of gate below one -/

/-- **The completed split is the pinching** for an operator supported on `S` when every core meeting
`S` has gate `1` (cores pairwise disjoint). -/
theorem smear_local (S : Finset (Fin L)) (cs : Units L)
    (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1)) (hg : ∀ c ∈ cs, (c.1 ∩ S).Nonempty → c.2 = 1)
    (F : Op L) (hF : MFI.SupportedOn S F) : smear cs F = PX.pinch F := by
  unfold smear PX.pinch
  congr 1
  funext z
  refine sum_wt S z (fun ℓ => F ℓ ℓ) (fun x hx ℓ => ?_) cs hd hg
  exact CrowdedRun.diagonal_reads hF _ _ fun j hj => flipAt_ne (fun h => hx (by rw [← h]; exact hj)) ℓ

/-- **The Definition-S shells are the rule's** at a shell whose dependence on the plus label is
through `S` only, when every core meeting `S` has gate `1` (cores pairwise disjoint). -/
theorem shellS_local (P : Params) (S : Finset (Fin L)) (cs : Units L)
    (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1)) (hg : ∀ c ∈ cs, (c.1 ∩ S).Nonempty → c.2 = 1)
    (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx)
    (hA : ∀ x ∉ S, ∀ y, Weak.A P { X with plus := flipAt x y } i t = Weak.A P { X with plus := y } i t) :
    shellS P cs X i t = Weak.A P X i t := by
  unfold shellS
  ext s s'
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have := sum_wt S X.plus (fun y => Weak.A P { X with plus := y } i t s s')
    (fun x hx y => by simp only [hA x hx y]) cs hd hg
  exact this

/-- **The completed primitives agree with the rule's at a principal** (`gd` and the shells) whose
operator is supported on `S` and whose shells read the plus label through `S` only, when every core
meeting `S` has gate `1`. -/
theorem compPrim_local (P : Params) (S : Finset (Fin L)) (cs : Units L)
    (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1)) (hg : ∀ c ∈ cs, (c.1 ∩ S).Nonempty → c.2 = 1)
    (X : State L) (i : X.ord.idx) (hF : MFI.SupportedOn S (X.ord.entry i).op)
    (hA : ∀ t : ShellIx X.aIdx, ∀ x ∉ S, ∀ y,
      Weak.A P { X with plus := flipAt x y } i t = Weak.A P { X with plus := y } i t) :
    (compPrim P cs X).gd i = (I1WPass.rulePrim P X).gd i ∧
      ∀ t, (compPrim P cs X).A i t = (I1WPass.rulePrim P X).A i t :=
  ⟨smear_local S cs hd hg _ hF, fun t => shellS_local P S cs hd hg X i t (hA t)⟩

end QURLSmear
