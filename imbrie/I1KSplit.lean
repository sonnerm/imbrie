import imbrie.I1FTens
import imbrie.I1FRun
import imbrie.I1KSplitAux
import imbrie.I1WPrim

/-!
# I1KSplit: the split agreement `Tmap par s (S^*WS) = S^* smear(cs, W) S` (task K-1)

Worker T6, round I1c; log `imbrie/I1K_log.md` §2. Paper statement: the completed split in the working
frame is the composite conditional expectation in physical values: FR 5.2 l.510–514
(`𝒯_k = T_{B_r} ∘ ⋯ ∘ T_{B_1} ∘ 𝒵`), FR 3.1 Lemma F (iii), BR 03 (c) / BR 06 (`𝒯(W) = Σ_z Tr(ρ_zW)P_z`),
`i1z_leftovers.md` §6 Lemma F-ph; the Lean split is `I1WPrim.smear cs W =
diag(z ↦ Σ_ℓ w(z,ℓ)W_{ℓℓ})` with the product weights of `I1WPrim.wt` (IB Lemma JR (iii)).

* `opsList_ez`: the composite `opsList cs` of the one-unit maps `χ𝒵_B + (1 − χ)τ_B` sends `|ℓ⟩⟨ℓ|` to
  `Σ_z w(z, ℓ)|z⟩⟨z|` (`wt_cons`: the weights of one more unit; disjoint units).
* `opsList_smear`: `opsList cs (𝒵_{free} W) = smear cs W` (a matrix identity; the diagonal entries
  through the trace pairing `trace_opsList_pair`, the off-diagonal ones vanish by `dg_opsList`).
* **`split_agree`** (headline): for ANY unitary frame `S` and interface state `s` whose cores in birth
  order are the units `cs` (pairwise disjoint `B`), under (i) the frame commutes with the `Z` of every
  free site, (ii) `CtlOK` (the controls `S ∖ B` of a core are free sites or older cores: IS (G3)),
  (iii) `CoreOK` for every core (its table is `S^* diag(e) S` with `e` reading the guard; the gap
  `|e x − e y| ≥ g > 0` between two labels of one context when `χ ≠ 0`; when `χ ≠ 1`, the frame factors
  as `Y W V` with `Y`, `V` trivial on `B`, `W` a unitary on the guard, `W` and `Y` controlled by the
  `Z`'s of `S ∖ B`): `Tmap par s (S^*WS) = S^* smear(cs, W) S` for every `W`.

What the paper supplies: (i) is (F-b) at the free sites (`I1VFrame.FBf`); the table clause is (F-c)
(`I1VFrame.FC`) with (A2)/(BL); the gap is (G) of BR 04 (`I1Gate.gap_of_gate_pos`); (ii) is (G3); the
factorisation is (F-a) with the order of births, and, for a core with `χ < 1` that is a control of a
younger core, the condition that the younger core's rotation does not read its labels. Without the
last condition the agreement is FALSE (`I1KCE`): there `smear` is not the paper's `𝒯_k`.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace I1KSplit

open Matrix MBL I1FTens I1FRun I1KSplitAux I1WPrim

variable {L : ℕ}

/-! ## Linearity of the one-unit maps -/

theorem opU_add (c : Finset (Fin L) × ℝ) (A B : Op L) : opU c (A + B) = opU c A + opU c B := by
  unfold opU
  rw [pinch_add, tau_add, smul_add, smul_add]
  abel

theorem opU_smul (c : Finset (Fin L) × ℝ) (k : ℂ) (A : Op L) : opU c (k • A) = k • opU c A := by
  unfold opU
  rw [pinch_smul, tau_smul, smul_add, smul_comm _ k, smul_comm _ k]

theorem opsList_add : ∀ (cs : Units L) (A B : Op L), opsList cs (A + B) = opsList cs A + opsList cs B
  | [], _, _ => rfl
  | c :: cs, A, B => by
    show opsList cs (opU c (A + B)) = opsList cs (opU c A) + opsList cs (opU c B)
    rw [opU_add, opsList_add cs]

theorem opsList_smul : ∀ (cs : Units L) (k : ℂ) (A : Op L), opsList cs (k • A) = k • opsList cs A
  | [], _, _ => rfl
  | c :: cs, k, A => by
    show opsList cs (opU c (k • A)) = k • opsList cs (opU c A)
    rw [opU_smul, opsList_smul cs]

theorem opsList_zero (cs : Units L) : opsList cs (0 : Op L) = 0 := by
  have h := opsList_smul cs 0 (0 : Op L)
  rw [zero_smul, zero_smul] at h
  exact h

theorem opsList_sum {ι : Type*} (cs : Units L) (s : Finset ι) (f : ι → Op L) :
    opsList cs (∑ i ∈ s, f i) = ∑ i ∈ s, opsList cs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, opsList_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, opsList_add, ih]

theorem opsList_append_single : ∀ (cs : Units L) (c : Finset (Fin L) × ℝ) (A : Op L),
    opsList (cs ++ [c]) A = opU c (opsList cs A)
  | [], _, _ => rfl
  | c' :: cs, c, A => by
    show opsList (cs ++ [c]) (opU c' A) = opU c (opsList cs (opU c' A))
    rw [opsList_append_single cs]

/-! ## The trace pairing -/

theorem trace_opU_pair (c : Finset (Fin L) × ℝ) (A B : Op L) :
    (opU c A * B).trace = (A * opU c B).trace := by
  unfold opU
  rw [add_mul, mul_add, trace_add, trace_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, trace_smul, trace_smul, trace_smul, trace_smul, trace_pinch_pair,
    trace_tau_pair]

theorem trace_opsList_pair : ∀ (cs : Units L) (A B : Op L),
    (opsList cs A * B).trace = (A * opsList cs.reverse B).trace
  | [], _, _ => rfl
  | c :: cs, A, B => by
    show (opsList cs (opU c A) * B).trace = (A * opsList (c :: cs).reverse B).trace
    rw [trace_opsList_pair cs, trace_opU_pair, List.reverse_cons, opsList_append_single]

theorem trace_mul_ez (M : Op L) (z : Config L) : (M * ez z).trace = M z z := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ez_apply]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single z]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u = b
    · subst hu
      simp [hb]
    · simp [hu]
  · simp

/-! ## The one-unit maps on the coordinate projectors -/

theorem card_cfg' (n : Finset (Fin L)) : Fintype.card (I1FEmb.Cfg n) = 2 ^ n.card := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

theorem count_agree (B : Finset (Fin L)) (ℓ : Config L) :
    ∑ w : Config L, (if ∀ j ∈ B, w j = ℓ j then (1 : ℂ) else 0) = 2 ^ (L - B.card) := by
  have h := I1FEmb.sum_fiber Bᶜ ℓ (M := ℂ) (fun _ => (1 : ℂ))
  have hc : ∀ u : Config L, (∀ j, j ∉ Bᶜ → u j = ℓ j) ↔ (∀ j ∈ B, u j = ℓ j) := fun u =>
    ⟨fun h j hj => h j (by simpa using hj), fun h j hj => h j (by simpa using hj)⟩
  simp only [hc] at h
  rw [h, Finset.sum_const, Finset.card_univ, card_cfg', Finset.card_compl, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  rfl

theorem two_pow_mul (b L : ℕ) (hb : b ≤ L) :
    ((2 : ℂ)⁻¹) ^ L * 2 ^ (L - b) = ((2 : ℂ) ^ b)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (two_ne_zero),
    one_pow, mul_one, inv_pow]

theorem splice_eq_iff (B : Finset (Fin L)) (s w ℓ : Config L) :
    splice Bᶜ s w = ℓ ↔ (∀ j, j ∉ B → s j = ℓ j) ∧ (∀ j ∈ B, w j = ℓ j) := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := congrFun h j
      simpa [splice, hj] using this
    · have := congrFun h j
      simpa [splice, hj] using this
  · rintro ⟨h1, h2⟩
    funext j
    by_cases hj : j ∈ B
    · simp [splice, hj, h2 j hj]
    · simp [splice, hj, h1 j hj]

theorem tau_ez_apply (B : Finset (Fin L)) (ℓ s t : Config L) :
    tau B (ez ℓ) s t =
      if s = t ∧ (∀ j, j ∉ B → s j = ℓ j) then ((2 : ℂ) ^ B.card)⁻¹ else 0 := by
  unfold tau localize
  rw [Matrix.of_apply]
  by_cases hst : s = t
  · subst hst
    have hc : (if s = s ∧ (∀ j, j ∉ B → s j = ℓ j) then ((2 : ℂ) ^ B.card)⁻¹ else 0) =
        if (∀ j, j ∉ B → s j = ℓ j) then ((2 : ℂ) ^ B.card)⁻¹ else 0 := by
      by_cases h1 : ∀ j, j ∉ B → s j = ℓ j
      · rw [ite_eq_left ⟨rfl, h1⟩, ite_eq_left h1]
      · rw [ite_eq_right (fun h => h1 h.2), ite_eq_right h1]
    rw [hc, ite_eq_left (fun j _ => rfl)]
    have hw : ∀ w : Config L, ez ℓ (splice Bᶜ s w) (splice Bᶜ s w) =
        if (∀ j, j ∉ B → s j = ℓ j) ∧ (∀ j ∈ B, w j = ℓ j) then 1 else 0 := by
      intro w
      rw [ez_apply]
      by_cases h : splice Bᶜ s w = ℓ
      · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left ((splice_eq_iff B s w ℓ).mp h)]
      · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right (fun h' => h ((splice_eq_iff B s w ℓ).mpr h'))]
    rw [Finset.sum_congr rfl (fun w _ => hw w)]
    by_cases h1 : ∀ j, j ∉ B → s j = ℓ j
    · have hs : ∀ w : Config L, (if (∀ j, j ∉ B → s j = ℓ j) ∧ (∀ j ∈ B, w j = ℓ j) then
          (1 : ℂ) else 0) = if ∀ j ∈ B, w j = ℓ j then 1 else 0 := fun w => by
        by_cases hq : ∀ j ∈ B, w j = ℓ j
        · rw [ite_eq_left ⟨h1, hq⟩, ite_eq_left hq]
        · rw [ite_eq_right (fun h => hq h.2), ite_eq_right hq]
      rw [Finset.sum_congr rfl (fun w _ => hs w), count_agree,
        two_pow_mul _ _ ((Finset.card_le_univ B).trans (by simp)), ite_eq_left h1]
    · have hs : ∀ w : Config L, (if (∀ j, j ∉ B → s j = ℓ j) ∧ (∀ j ∈ B, w j = ℓ j) then
          (1 : ℂ) else 0) = 0 := fun w => ite_eq_right (fun h => h1 h.1)
      rw [Finset.sum_congr rfl (fun w _ => hs w), Finset.sum_const_zero, mul_zero, ite_eq_right h1]
  · have hr : (if s = t ∧ (∀ j, j ∉ B → s j = ℓ j) then ((2 : ℂ) ^ B.card)⁻¹ else 0) = 0 :=
      ite_eq_right (fun h => hst h.1)
    rw [hr]
    by_cases hB : ∀ j, j ∉ Bᶜ → s j = t j
    · rw [ite_eq_left hB]
      have h0 : ∀ w : Config L, ez ℓ (splice Bᶜ s w) (splice Bᶜ t w) = 0 := by
        intro w
        rw [ez_apply]
        have hne : splice Bᶜ s w ≠ splice Bᶜ t w := by
          intro h
          apply hst
          funext j
          have := congrFun h j
          by_cases hj : j ∈ Bᶜ
          · simpa [splice, hj] using this
          · exact hB j hj
        exact ite_eq_right (fun h => hne h.1)
      rw [Finset.sum_congr rfl (fun w _ => h0 w), Finset.sum_const_zero, mul_zero]
    · rw [ite_eq_right hB]

/-- `τ_B` of a coordinate projector: the uniform mixture over the labels of `B`. -/
theorem tau_ez (B : Finset (Fin L)) (ℓ : Config L) :
    tau B (ez ℓ) = ∑ ℓ', (if ∀ j, j ∉ B → ℓ' j = ℓ j then ((2 : ℂ) ^ B.card)⁻¹ else 0) • ez ℓ' := by
  ext s t
  rw [tau_ez_apply, Matrix.sum_apply, Finset.sum_eq_single s]
  · rw [Matrix.smul_apply, ez_apply, smul_eq_mul]
    by_cases h1 : s = t <;> by_cases h2 : ∀ j, j ∉ B → s j = ℓ j <;> simp [h1, h2]
  · intro b _ hb
    rw [Matrix.smul_apply, ez_apply, smul_eq_mul]
    simp [Ne.symm hb]
  · simp

theorem pinch_ez (B : Finset (Fin L)) (ℓ : Config L) : pinch B (ez ℓ) = ez ℓ := by
  ext s t
  rw [pinch_apply]
  by_cases h : ∀ j ∈ B, s j = t j
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ez_apply]
    have hst : s ≠ t := fun e => h fun j _ => by rw [e]
    simp [hst]


/-! ## The weights of `smear` -/

theorem agree_union (n m : Finset (Fin L)) (z ℓ : Config L) :
    agree (n ∪ m) z ℓ = agree n z ℓ * agree m z ℓ := by
  unfold agree
  by_cases h1 : ∀ i ∈ n, ℓ i = z i <;> by_cases h2 : ∀ i ∈ m, ℓ i = z i
  · rw [ite_eq_left (fun i hi => (Finset.mem_union.mp hi).elim (h1 i) (h2 i)), ite_eq_left h1,
      ite_eq_left h2, one_mul]
  · rw [ite_eq_right (fun h => h2 fun i hi => h i (Finset.mem_union_right _ hi)), ite_eq_right h2,
      mul_zero]
  · rw [ite_eq_right (fun h => h1 fun i hi => h i (Finset.mem_union_left _ hi)), ite_eq_right h1,
      zero_mul]
  · rw [ite_eq_right (fun h => h1 fun i hi => h i (Finset.mem_union_left _ hi)), ite_eq_right h1,
      zero_mul]

theorem agree_comm (n : Finset (Fin L)) (z ℓ : Config L) : agree n z ℓ = agree n ℓ z := by
  unfold agree
  by_cases h : ∀ i ∈ n, ℓ i = z i
  · rw [ite_eq_left h, ite_eq_left (fun i hi => (h i hi).symm)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h fun i hi => (h' i hi).symm)]

theorem agree_congr {n : Finset (Fin L)} {z ℓ ℓ' : Config L} (h : ∀ i ∈ n, ℓ' i = ℓ i) :
    agree n z ℓ' = agree n z ℓ := by
  unfold agree
  have hiff : (∀ i ∈ n, ℓ' i = z i) ↔ (∀ i ∈ n, ℓ i = z i) :=
    ⟨fun h' i hi => (h i hi).symm.trans (h' i hi), fun h' i hi => (h i hi).trans (h' i hi)⟩
  by_cases h1 : ∀ i ∈ n, ℓ i = z i
  · rw [ite_eq_left h1, ite_eq_left (hiff.mpr h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h' => h1 (hiff.mp h'))]

/-- The factor of one unit. -/
def fU (c : Finset (Fin L) × ℝ) (z ℓ : Config L) : ℝ :=
  c.2 * agree c.1 z ℓ + (1 - c.2) / 2 ^ c.1.card

theorem wt_eq (cs : Units L) (z ℓ : Config L) :
    wt cs z ℓ = (cs.map fun c => fU c z ℓ).prod * agree (freeOf cs) z ℓ := rfl

theorem freeOf_cons (c : Finset (Fin L) × ℝ) (cs : Units L)
    (hd : ∀ c' ∈ cs, Disjoint c.1 c'.1) : freeOf cs = c.1 ∪ freeOf (c :: cs) := by
  ext i
  simp only [freeOf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_cons, forall_eq_or_imp]
  constructor
  · intro h
    by_cases hi : i ∈ c.1
    · exact Or.inl hi
    · exact Or.inr ⟨hi, h⟩
  · rintro (h | ⟨-, h⟩)
    · exact fun c' hc' hi => Finset.disjoint_left.mp (hd c' hc') h hi
    · exact h

theorem prod_congr_off {cs : Units L} {n : Finset (Fin L)} (hd : ∀ c' ∈ cs, Disjoint n c'.1)
    {z ℓ ℓ' : Config L} (h : ∀ j, j ∉ n → ℓ' j = ℓ j) :
    (cs.map fun c => fU c z ℓ').prod = (cs.map fun c => fU c z ℓ).prod := by
  congr 1
  refine List.map_congr_left fun c hc => ?_
  unfold fU
  rw [agree_congr (fun i hi => h i (Finset.disjoint_right.mp (hd c hc) hi))]

theorem sum_splice (n : Finset (Fin L)) (z ℓ : Config L) (g : Config L → ℝ) :
    ∑ ℓ', (if ∀ j, j ∉ n → ℓ' j = ℓ j then g ℓ' else 0) * agree n z ℓ' = g (splice n z ℓ) := by
  rw [Finset.sum_eq_single (splice n z ℓ)]
  · have h1 : ∀ j, j ∉ n → splice n z ℓ j = ℓ j := fun j hj => by simp [splice, hj]
    have h2 : agree n z (splice n z ℓ) = 1 := by
      unfold agree
      rw [ite_eq_left (fun i hi => by simp [splice, hi])]
    rw [ite_eq_left h1, h2, mul_one]
  · intro b _ hb
    by_cases h1 : ∀ j, j ∉ n → b j = ℓ j
    · have h2 : agree n z b = 0 := by
        unfold agree
        rw [ite_eq_right]
        intro h
        apply hb
        funext j
        by_cases hj : j ∈ n
        · simp [splice, hj, h j hj]
        · simp [splice, hj, h1 j hj]
      rw [h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · simp

/-- **The weights of one more unit** (in front): `w(c :: cs) = χ w(cs) + (1 − χ) avg_B w(cs)`. -/
theorem wt_cons (c : Finset (Fin L) × ℝ) (cs : Units L) (hd : ∀ c' ∈ cs, Disjoint c.1 c'.1)
    (z ℓ : Config L) :
    wt (c :: cs) z ℓ = c.2 * wt cs z ℓ + (1 - c.2) *
      ∑ ℓ', (if ∀ j, j ∉ c.1 → ℓ' j = ℓ j then ((2 : ℝ) ^ c.1.card)⁻¹ else 0) * wt cs z ℓ' := by
  have hF : ∀ ℓ', agree (freeOf cs) z ℓ' = agree c.1 z ℓ' * agree (freeOf (c :: cs)) z ℓ' :=
    fun ℓ' => by rw [freeOf_cons c cs hd, agree_union]
  have hFoff : ∀ j, j ∈ freeOf (c :: cs) → j ∉ c.1 := by
    intro j hj
    simp only [freeOf, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
      forall_eq_or_imp] at hj
    exact hj.1
  have hterm : ∀ ℓ', (if ∀ j, j ∉ c.1 → ℓ' j = ℓ j then ((2 : ℝ) ^ c.1.card)⁻¹ else 0) *
      wt cs z ℓ' = (if ∀ j, j ∉ c.1 → ℓ' j = ℓ j then ((2 : ℝ) ^ c.1.card)⁻¹ *
        ((cs.map fun c => fU c z ℓ).prod * agree (freeOf (c :: cs)) z ℓ) else 0) *
          agree c.1 z ℓ' := by
    intro ℓ'
    by_cases h : ∀ j, j ∉ c.1 → ℓ' j = ℓ j
    · rw [ite_eq_left h, ite_eq_left h, wt_eq, hF, prod_congr_off hd h,
        agree_congr (fun i hi => h i (hFoff i hi))]
      ring
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl (fun ℓ' _ => hterm ℓ'), sum_splice, wt_eq, wt_eq, hF,
    List.map_cons, List.prod_cons]
  unfold fU
  rw [div_eq_mul_inv]
  ring

/-! ## The composite on the coordinate projectors, and the matrix identity -/

theorem opU_ez (c : Finset (Fin L) × ℝ) (ℓ : Config L) :
    opU c (ez ℓ) = ((c.2 : ℝ) : ℂ) • ez ℓ + ((1 - c.2 : ℝ) : ℂ) •
      ∑ ℓ', (if ∀ j, j ∉ c.1 → ℓ' j = ℓ j then ((2 : ℂ) ^ c.1.card)⁻¹ else 0) • ez ℓ' := by
  unfold opU
  rw [pinch_ez, tau_ez]

theorem wt_nil (z ℓ : Config L) : wt ([] : Units L) z ℓ = if z = ℓ then 1 else 0 := by
  rw [wt_eq, List.map_nil, List.prod_nil, one_mul]
  unfold agree
  by_cases h : z = ℓ
  · subst h
    rw [ite_eq_left (fun i _ => rfl), ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    apply h
    funext i
    exact (h' i (by simp [freeOf])).symm

/-- **The composite of the one-unit maps on `|ℓ⟩⟨ℓ|`** is the diagonal with the weights of `smear`. -/
theorem opsList_ez : ∀ (cs : Units L), cs.Pairwise (fun c c' => Disjoint c.1 c'.1) →
    ∀ ℓ : Config L, opsList cs (ez ℓ) = ∑ z, ((wt cs z ℓ : ℝ) : ℂ) • ez z
  | [], _, ℓ => by
    show ez ℓ = _
    simp only [wt_nil]
    rw [Finset.sum_eq_single ℓ]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  | c :: cs, hd, ℓ => by
    rw [List.pairwise_cons] at hd
    show opsList cs (opU c (ez ℓ)) = _
    rw [opU_ez, opsList_add, opsList_smul, opsList_smul, opsList_sum, opsList_ez cs hd.2]
    simp only [opsList_smul, opsList_ez cs hd.2, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_smul, ← add_smul, wt_cons c cs hd.1 z ℓ]
    congr 1
    push_cast
    rw [add_right_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    split_ifs <;> push_cast <;> ring

theorem dg_opsList : ∀ (cs : Units L) (d : Finset (Fin L)) (A : Op L), DiagOn d A →
    DiagOn (d ∪ Finset.univ.filter (fun i => ∃ c ∈ cs, i ∈ c.1)) (opsList cs A)
  | [], d, A, h => dg_mono h (fun i hi => by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hi
      · simp at hi)
  | c :: cs, d, A, h => by
    refine dg_mono (dg_opsList cs (d ∪ c.1) (opU c A) (dg_opU c h)) fun i hi => ?_
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at hi
      obtain ⟨c', hc', hic'⟩ := hi
      rcases hc' with rfl | hc'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hic')
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c', hc', hic'⟩⟩)

theorem freeOf_reverse (cs : Units L) : freeOf cs.reverse = freeOf cs := by
  ext i
  simp only [freeOf, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_reverse]

theorem wt_reverse (cs : Units L) (z ℓ : Config L) : wt cs.reverse z ℓ = wt cs ℓ z := by
  rw [wt_eq, wt_eq, List.map_reverse, List.prod_reverse, freeOf_reverse, agree_comm]
  congr 2
  refine List.map_congr_left fun c _ => ?_
  unfold fU
  rw [agree_comm]

/-- **The matrix identity**: the composite of the one-unit maps after the free pinching is
`smear` (units with pairwise disjoint sets). -/
theorem opsList_smear (cs : Units L) (hd : cs.Pairwise fun c c' => Disjoint c.1 c'.1) (W : Op L) :
    opsList cs (pinch (freeOf cs) W) = smear cs W := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    have hdr : cs.reverse.Pairwise fun c c' => Disjoint c.1 c'.1 :=
      List.pairwise_reverse.mpr (hd.imp fun h => h.symm)
    rw [← trace_mul_ez (opsList cs (pinch (freeOf cs) W)) x, trace_opsList_pair, opsList_ez cs.reverse hdr x, Finset.mul_sum,
      trace_sum]
    unfold smear
    rw [diagonal_apply_eq]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_smul_comm, trace_smul, trace_mul_ez, wt_reverse, pinch_apply,
      ite_eq_left (fun _ _ => rfl), smul_eq_mul]
  · have hdg := dg_opsList cs (freeOf cs) _ (diagOn_pinch (freeOf cs) W)
    have huniv : ∀ j, j ∈ freeOf cs ∪ Finset.univ.filter (fun i => ∃ c ∈ cs, i ∈ c.1) := by
      intro j
      by_cases hj : ∃ c ∈ cs, j ∈ c.1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      · refine Finset.mem_union_left _ ?_
        simp only [freeOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun c hc hjc => hj ⟨c, hc, hjc⟩
    unfold smear
    rw [diagonal_apply_ne _ hxy]
    by_contra hne
    exact hxy (funext fun j => hdg x y hne j (huniv j))

/-! ## The split agreement -/

theorem free_eq (s : St L) {cs : Units L} (hcs : (cores s).map (fun P => (P.B, P.χ)) = cs) :
    free s = freeOf cs := by
  subst hcs
  ext i
  simp [free, freeOf]

/-- **The split agreement for an arbitrary unitary frame** (FR 5.2 l.510–514 with BR 06 and
Lemma F (iii), read in the working frame): if the units `cs` are the cores of the interface state
(in birth order, with their gates), with pairwise disjoint `B`'s, the frame is controlled by the
`Z`'s of the free sites, every core's controls are free or older cores (`CtlOK`), and every core
satisfies `CoreOK` (its table is the physical value of a working-frame table reading the guard, with
the gap where `χ > 0`, and the frame factors around `B` where `χ < 1`), then the interface's split
`T_{B_r} ∘ ⋯ ∘ T_{B_1} ∘ 𝒵` of every physical value is the physical value of `smear`. -/
theorem split_agree (par : Params) (s : St L) (Sf : unitaryGroup (Config L) ℂ) (cs : Units L)
    (hcs : (cores s).map (fun P => (P.B, P.χ)) = cs)
    (hdisj : cs.Pairwise fun c c' => Disjoint c.1 c'.1)
    (hfree : ∀ i ∈ free s, Commute (Sf : Op L) (Zs i))
    (hctl : CtlOK (free s) (cores s)) (hok : ∀ P ∈ cores s, CoreOK Sf P) (W : Op L) :
    Tmap par s (physU Sf W) = physU Sf (smear cs W) := by
  rw [Tmap_physU par s Sf hfree hctl hok, hcs, free_eq s hcs, opsList_smear cs hdisj]

end I1KSplit
