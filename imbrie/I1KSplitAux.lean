import imbrie.I1FTens
import imbrie.I1FCalc
import imbrie.I1FEmb
import imbrie.I1FRun

/-!
# I1KSplitAux: the interface's split through a unitary frame (task K-1, tools and the core step)

Worker T6, round I1c; log `imbrie/I1K_log.md`. Tool file of the split agreement `I1KSplit` (the
interface's `Tmap par s (S^*WS) = S^* smear(cs, W) S`). Paper statements: `formal_run.md` (FR) 5.2
l.510–514 (`𝒯_k := T_{B_r} ∘ ⋯ ∘ T_{B_1} ∘ 𝒵`, `T_B = χ_BΨ_B + (1 − χ_B)τ_B`), FR 3.1 Lemma F (iii) and
`i1z_leftovers.md` §6 Lemma F-ph (r3), (r4) (`S^* diag(F) S = 𝒫(Φ)`; a Schur multiplier in the working
frame is `φ(ad D^{ph})` in physical values), `one_birth_envelope.md` (BR) 06 (`𝒯 = ∏_B T_B ∘ 𝒵` is the
completed map), read for an ARBITRARY unitary frame `S` (`physU S A = S^*AS`), not only the Lean one.

* `adFun_physU` ((r4)): `adFun (S^* diag(e) S) f (S^*AS) = S^* schurM f e A S`.
* `schurM_eq_pinch`: the Schur multiplier `ψ((e x − e y)/g)` of a table reading only the guard, with
  the gap inside every context, is the pinching on `B` on operators diagonal on `S ∖ B`.
* `trace_tau`, `trace_tau_pair`, `trace_pinch_pair`, `ext_trace`: `τ_B` and `𝒵_B` are trace preserving
  and self-adjoint; an operator trivial on `B` is fixed by its traces against such operators.
* **`commute_ctl`**, **`tau_conj_ctl`** (key lemmas): a unitary `W` on `S` controlled by the `Z`'s of
  `S ∖ B` commutes with every operator trivial on `B` and diagonal on `S ∖ B`, and does not change
  `τ_B` of an operator diagonal on `S ∖ B`.
* **`tau_physU`**: `τ_B(S^*AS) = S^*τ_B(A)S` on operators diagonal on `S ∖ B` when the frame factors
  as `Y W V` (`Y`, `V` trivial on `B`; `W` on `S` and `Y` controlled by `S ∖ B`).
* `CoreOK` (what one core needs), **`Tcore_physU`** (`T_B` in physical values is `χ𝒵_B + (1−χ)τ_B`
  in the working frame), `CtlOK` (IS (G3): controls are free sites or older cores),
  **`Tmap_physU`**: the interface's split in physical values is the composite `opsList` of the
  one-unit maps in the working frame.

What the hypotheses are, and where they hold along `𝔚`: `I1K_log.md` §2.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators ComplexOrder

namespace I1KSplitAux

open Matrix MBL I1FTens I1FCalc I1FEmb I1FRun

variable {L : ℕ}

/-! ## Physical values for a unitary frame -/

/-- `S^* A S`. -/
def physU (S : unitaryGroup (Config L) ℂ) (A : Op L) : Op L := star (S : Op L) * A * (S : Op L)

section Phys
variable (S : unitaryGroup (Config L) ℂ)

theorem sS : star (S : Op L) * (S : Op L) = 1 := Unitary.star_mul_self_of_mem S.2

theorem Ss : (S : Op L) * star (S : Op L) = 1 := Unitary.mul_star_self_of_mem S.2

theorem physU_mul (A B : Op L) : physU S (A * B) = physU S A * physU S B := by
  unfold physU
  calc star (S : Op L) * (A * B) * (S : Op L)
      = star (S : Op L) * A * ((S : Op L) * star (S : Op L)) * B * (S : Op L) := by
        rw [Ss, mul_one]; simp only [mul_assoc]
    _ = star (S : Op L) * A * (S : Op L) * (star (S : Op L) * B * (S : Op L)) := by
        simp only [mul_assoc]

theorem physU_add (A B : Op L) : physU S (A + B) = physU S A + physU S B := by
  simp only [physU, mul_add, add_mul]

theorem physU_smul (c : ℂ) (A : Op L) : physU S (c • A) = c • physU S A := by
  simp only [physU, mul_smul_comm, smul_mul_assoc]

theorem physU_zero : physU S (0 : Op L) = 0 := by simp only [physU, mul_zero, zero_mul]

theorem physU_one : physU S (1 : Op L) = 1 := by rw [physU, mul_one, sS]

theorem physU_sum {ι : Type*} (s : Finset ι) (f : ι → Op L) :
    physU S (∑ i ∈ s, f i) = ∑ i ∈ s, physU S (f i) := by
  simp only [physU, Finset.mul_sum, Finset.sum_mul]

end Phys

/-! ## Coordinate projectors of the working frame -/

/-- `|z⟩⟨z|`. -/
def ez (z : Config L) : Op L := diagonal fun s => if s = z then 1 else 0

theorem ez_apply (z s t : Config L) : ez z s t = if s = t ∧ s = z then 1 else 0 := by
  unfold ez
  rw [diagonal_apply]
  by_cases h1 : s = t <;> by_cases h2 : s = z <;> simp [h1, h2]

theorem ez_mul (z z' : Config L) : ez z * ez z' = if z = z' then ez z else 0 := by
  unfold ez
  rw [diagonal_mul_diagonal]
  split_ifs with h
  · subst h
    congr 1
    funext s
    split_ifs <;> simp
  · rw [← diagonal_zero]
    congr 1
    funext s
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · simp
    · simp
    · simp

theorem ez_sum : ∑ z : Config L, ez z = 1 := by
  unfold ez
  rw [← diagonal_one]
  ext s t
  rw [Matrix.sum_apply]
  simp only [diagonal_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst]

theorem ez_star (z : Config L) : star (ez z) = ez z := by
  unfold ez
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext s
  by_cases h : s = z <;> simp [h]

theorem ez_mul_mul_apply (z z' : Config L) (A : Op L) (s t : Config L) :
    (ez z * A * ez z') s t = if s = z ∧ t = z' then A z z' else 0 := by
  unfold ez
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h1 : s = z <;> by_cases h2 : t = z' <;> simp [h1, h2]

/-- `P_z = S^*|z⟩⟨z|S`. -/
def pzU (S : unitaryGroup (Config L) ℂ) (z : Config L) : Op L := physU S (ez z)

theorem pzU_isRes (S : unitaryGroup (Config L) ℂ) : IsRes (pzU S) where
  idem := fun z => by rw [pzU, ← physU_mul, ez_mul, ite_eq_left rfl]
  orth := fun z z' h => by rw [pzU, pzU, ← physU_mul, ez_mul, ite_eq_right h, physU_zero]
  sum := by
    simp only [pzU]
    rw [← physU_sum, ez_sum, physU_one]

theorem pzU_star (S : unitaryGroup (Config L) ℂ) (z : Config L) : star (pzU S z) = pzU S z := by
  unfold pzU physU
  rw [star_mul, star_mul, star_star, ez_star, mul_assoc]

/-- A diagonal operator is the sum of its entries times the coordinate projectors. -/
theorem diag_eq_sum_ez {d : Op L} (hd : d.IsDiag) : d = ∑ z, d z z • ez z := by
  conv_lhs => rw [← hd.diagonal_diag]
  unfold ez
  ext s t
  rw [Matrix.sum_apply]
  simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diag]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst]

/-! ## Schur multipliers in the working frame are functional calculus in physical values -/

/-- The Schur multiplier `A_{xy} ↦ f(e x − e y) A_{xy}`. -/
def schurM (f : ℝ → ℂ) (e : Config L → ℝ) (A : Op L) : Op L :=
  Matrix.of fun x y => f (e x - e y) * A x y

theorem schurM_eq_sum (f : ℝ → ℂ) (e : Config L → ℝ) (A : Op L) :
    schurM f e A = ∑ z, ∑ z', f (e z - e z') • (ez z * A * ez z') := by
  ext s t
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, ez_mul_mul_apply, smul_eq_mul]
  unfold schurM
  rw [Matrix.of_apply, Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun z' _ => ?_
    simp [Ne.symm hb]
  · simp

theorem physU_diagonal (S : unitaryGroup (Config L) ℂ) (e : Config L → ℝ) :
    physU S (diagonal fun s => ((e s : ℝ) : ℂ)) = resOp (pzU S) e := by
  have hd : (diagonal fun s => ((e s : ℝ) : ℂ)).IsDiag := isDiag_diagonal _
  conv_lhs => rw [diag_eq_sum_ez hd]
  rw [physU_sum]
  unfold resOp
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [physU_smul, diagonal_apply_eq]
  rfl

/-- **A Schur multiplier in the working frame is `f(ad K^{ph})` in physical values**, `K` the real
diagonal table with entries `e` (Lemma F-ph (r4) for an arbitrary unitary frame). -/
theorem adFun_physU (S : unitaryGroup (Config L) ℂ) (f : ℝ → ℂ) (e : Config L → ℝ) (A : Op L) :
    adFun (physU S (diagonal fun s => ((e s : ℝ) : ℂ))) f (physU S A) = physU S (schurM f e A) := by
  rw [adFun_eq (pzU_isRes S) (pzU_star S) e (physU_diagonal S e)]
  unfold calcR
  rw [schurM_eq_sum, physU_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [physU_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [physU_smul, physU_mul, physU_mul]
  rfl

/-- The Schur multiplier of a table whose values depend on the guard only and separate the labels
of `B` inside every context by the gap, on an operator diagonal on the context sites, is the
pinching on `B`. -/
theorem schurM_eq_pinch (f : ℝ → ℂ) (hf0 : f 0 = 1) (e : Config L → ℝ) {n B : Finset (Fin L)}
    (he : ∀ x y : Config L, (∀ i ∈ n, x i = y i) → e x = e y)
    (hgap : ∀ x y : Config L, (∀ i ∈ n \ B, x i = y i) → ¬ (∀ i ∈ B, x i = y i) →
      f (e x - e y) = 0)
    {A : Op L} (hA : DiagOn (n \ B) A) : schurM f e A = pinch B A := by
  ext x y
  unfold schurM
  rw [Matrix.of_apply, pinch_apply]
  by_cases hxy : A x y = 0
  · simp [hxy]
  · have hC := hA x y hxy
    by_cases hB : ∀ i ∈ B, x i = y i
    · have hn : ∀ i ∈ n, x i = y i := by
        intro i hi
        by_cases hiB : i ∈ B
        · exact hB i hiB
        · exact hC i (Finset.mem_sdiff.mpr ⟨hi, hiB⟩)
      rw [he x y hn, sub_self, hf0, one_mul, ite_eq_left hB]
    · rw [hgap x y hC hB, zero_mul, ite_eq_right hB]

/-! ## `DiagOn` -/

theorem diagOn_of_commute {n : Finset (Fin L)} {A : Op L} (h : ∀ i ∈ n, Commute A (Zs i)) :
    DiagOn n A := by
  intro s t hst j hj
  by_contra hne
  exact hst (I1FEmbZ.entry_eq_zero_of_commute_Zs (h j hj) hne)

theorem pinch_of_diagOn {n : Finset (Fin L)} {A : Op L} (h : DiagOn n A) : pinch n A = A := by
  ext s t
  rw [pinch_apply]
  by_cases hst : ∀ j ∈ n, s j = t j
  · rw [ite_eq_left hst]
  · rw [ite_eq_right hst]
    by_contra hne
    exact hst (h s t (Ne.symm hne))

theorem commute_of_diagOn {n : Finset (Fin L)} {A : Op L} (h : DiagOn n A) {i : Fin L}
    (hi : i ∈ n) : Commute A (Zs i) := by
  rw [← pinch_of_diagOn h]
  exact pinch_commute_Zs hi A

theorem diagOn_pinch (n : Finset (Fin L)) (A : Op L) : DiagOn n (pinch n A) := by
  intro s t hst
  rw [pinch_apply] at hst
  by_contra h
  exact hst (ite_eq_right h)

theorem dg_mono {n m : Finset (Fin L)} {A : Op L} (h : DiagOn n A) (hmn : m ⊆ n) :
    DiagOn m A := fun s t hst j hj => h s t hst j (hmn hj)

theorem dg_union {n m : Finset (Fin L)} {A : Op L} (h1 : DiagOn n A) (h2 : DiagOn m A) :
    DiagOn (n ∪ m) A := by
  intro s t hst j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · exact h1 s t hst j hj
  · exact h2 s t hst j hj

theorem dg_pinch {n B : Finset (Fin L)} {A : Op L} (h : DiagOn n A) : DiagOn n (pinch B A) := by
  intro s t hst
  rw [pinch_apply] at hst
  by_cases hB : ∀ j ∈ B, s j = t j
  · rw [ite_eq_left hB] at hst
    exact h s t hst
  · exact absurd (ite_eq_right hB) hst

theorem dg_mul {n : Finset (Fin L)} {A B : Op L} (hA : DiagOn n A) (hB : DiagOn n B) :
    DiagOn n (A * B) := by
  intro s t hst j hj
  rw [Matrix.mul_apply] at hst
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hst
  have h1 : A s u ≠ 0 := left_ne_zero_of_mul hu
  have h2 : B u t ≠ 0 := right_ne_zero_of_mul hu
  exact (hA s u h1 j hj).trans (hB u t h2 j hj)

theorem dg_star {n : Finset (Fin L)} {A : Op L} (hA : DiagOn n A) : DiagOn n (star A) := by
  intro s t hst j hj
  rw [star_apply] at hst
  have h : A t s ≠ 0 := fun h0 => hst (by rw [h0, star_zero])
  exact (hA t s h j hj).symm

theorem dg_add {n : Finset (Fin L)} {A B : Op L} (hA : DiagOn n A) (hB : DiagOn n B) :
    DiagOn n (A + B) := by
  intro s t hst j hj
  rw [Matrix.add_apply] at hst
  by_cases h : A s t = 0
  · rw [h, zero_add] at hst
    exact hB s t hst j hj
  · exact hA s t h j hj

theorem dg_smul {n : Finset (Fin L)} {A : Op L} (hA : DiagOn n A) (c : ℂ) :
    DiagOn n (c • A) := by
  intro s t hst j hj
  rw [Matrix.smul_apply, smul_eq_mul] at hst
  exact hA s t (right_ne_zero_of_mul hst) j hj

/-- `τ_B` is diagonal on `B` and keeps diagonality on any set. -/
theorem diagOn_tau_self (B : Finset (Fin L)) (A : Op L) : DiagOn B (tau B A) := by
  intro s t hst j hj
  unfold tau localize at hst
  rw [Matrix.of_apply] at hst
  by_cases h : ∀ k, k ∉ Bᶜ → s k = t k
  · exact h j (by simpa using hj)
  · exact absurd (ite_eq_right h) hst

theorem dg_tau {n B : Finset (Fin L)} {A : Op L} (hA : DiagOn n A) : DiagOn n (tau B A) := by
  intro s t hst j hj
  unfold tau localize at hst
  rw [Matrix.of_apply] at hst
  by_cases h : ∀ k, k ∉ Bᶜ → s k = t k
  · rw [ite_eq_left h] at hst
    have hs := right_ne_zero_of_mul hst
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have h1 := hA _ _ hw j hj
    by_cases hjB : j ∈ Bᶜ
    · simpa [splice, hjB] using h1
    · exact h j hjB
  · exact absurd (ite_eq_right h) hst

/-! ## Traces: `τ_B` preserves the trace and is self-adjoint -/

theorem trace_avg (P B : Op L) (hP : P * P = 1) : (Anderson.avg P B).trace = B.trace := by
  unfold Anderson.avg
  rw [trace_smul, trace_add, trace_mul_comm (P * B) P, ← mul_assoc, hP, one_mul]
  rw [smul_eq_mul, ← two_mul, ← mul_assoc]
  norm_num

theorem trace_traceSite (j : Fin L) (A : Op L) : (Anderson.traceSite j A).trace = A.trace := by
  have hX : siteOp j (pauli 0) * siteOp j (pauli 0) = (1 : Op L) := by
    rw [MFI.siteOp_mul_siteOp, MFI.pauli_zero_sq, MFI.siteOp_one]
  have hZ : siteOp j (pauli 2) * siteOp j (pauli 2) = (1 : Op L) := by
    rw [MFI.siteOp_mul_siteOp, MFI.pauli_two_sq, MFI.siteOp_one]
  rw [Anderson.traceSite_eq, trace_avg _ _ hZ, trace_avg _ _ hX]

/-- `τ_X` preserves the trace. -/
theorem trace_tau (X : Finset (Fin L)) (A : Op L) : (tau X A).trace = A.trace := by
  classical
  unfold tau
  induction X using Finset.induction_on generalizing A with
  | empty => rw [Finset.compl_empty, MBL.localize_univ]
  | insert j T hj ih =>
    have hjc : j ∈ Tᶜ := Finset.mem_compl.2 hj
    rw [Finset.compl_insert, Anderson.localize_erase _ j hjc, ih, trace_traceSite]

theorem trace_tau_mul {X : Finset (Fin L)} {Y : Op L} (hY : Loc Xᶜ Y) (A : Op L) :
    (tau X A * Y).trace = (A * Y).trace := by
  rw [← tau_mul_right hY, trace_tau]

/-- `τ_X` is self-adjoint for the trace pairing. -/
theorem trace_tau_pair (X : Finset (Fin L)) (A B : Op L) :
    (tau X A * B).trace = (A * tau X B).trace := by
  rw [← trace_tau X (tau X A * B), tau_mul_left (tau_loc X A), ← trace_tau X (A * tau X B),
    tau_mul_right (tau_loc X B)]

/-- The pinching is self-adjoint for the trace pairing. -/
theorem trace_pinch_pair (n : Finset (Fin L)) (A B : Op L) :
    (pinch n A * B).trace = (A * pinch n B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pinch_apply]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have hiff : (∀ j ∈ n, s j = t j) ↔ (∀ j ∈ n, t j = s j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j ∈ n, s j = t j
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h')), zero_mul, mul_zero]

/-- An operator diagonal on `n` sees only the pinched part of its partner in a trace. -/
theorem trace_diagOn {n : Finset (Fin L)} {N : Op L} (hN : DiagOn n N) (X : Op L) :
    (N * X).trace = (N * pinch n X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pinch_apply]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases h : N s t = 0
  · rw [h, zero_mul, zero_mul]
  · have h' : ∀ j ∈ n, t j = s j := fun j hj => (hN s t h j hj).symm
    rw [ite_eq_left h']

/-- Two operators trivial on `X` with the same traces against every operator trivial on `X` are
equal. -/
theorem ext_trace {X : Finset (Fin L)} {T T' : Op L} (hT : Loc Xᶜ T) (hT' : Loc Xᶜ T')
    (h : ∀ Y, Loc Xᶜ Y → (T * Y).trace = (T' * Y).trace) : T = T' := by
  have hD : Loc Xᶜ (T - T') := hT.sub hT'
  have h1 := h (T - T')ᴴ hD.conjTranspose
  have h2 : ((T - T') * (T - T')ᴴ).trace = 0 := by
    rw [sub_mul, trace_sub, h1, sub_self]
  exact sub_eq_zero.mp (trace_mul_conjTranspose_self_eq_zero_iff.mp h2)

/-! ## The two key lemmas: a rotation of `B` controlled by `S ∖ B` -/

/-- **Key lemma 2.** An operator on `S` controlled by the `Z`'s of `S ∖ B` commutes with every
operator trivial on `B` and diagonal on `S ∖ B`. -/
theorem commute_ctl {B S : Finset (Fin L)} {W M : Op L} (hW : Loc S W)
    (hWZ : ∀ i ∈ S \ B, Commute W (Zs i)) (hM : Loc Bᶜ M) (hMd : DiagOn (S \ B) M) :
    Commute W M := by
  rw [← sum_eU_mul_blk (S \ B) M]
  have hMZ : ∀ i ∈ S \ B, Commute M (Zs i) := fun i hi => commute_of_diagOn hMd hi
  refine Commute.sum_right _ _ _ fun σ _ => Commute.sum_right _ _ _ fun τ _ => ?_
  by_cases hστ : σ = τ
  · subst hστ
    have hloc : Loc (S \ B ∪ Sᶜ) M := hM.mono fun x hx => by
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, by simpa using hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hxS)
    have hb := loc_blk hloc (Finset.disjoint_of_subset_left Finset.sdiff_subset disjoint_compl_right) σ σ
    refine Commute.mul_right ?_ ?_
    · exact I1FEmbZ.commute_zproj hWZ σ
    · exact hW.commute hb disjoint_compl_right
  · have h0 : eU (S \ B) σ τ * blk (S \ B) M σ τ = 0 := by
      have hc : M * eU (S \ B) τ τ = eU (S \ B) τ τ * M := (I1FEmbZ.commute_zproj hMZ τ).eq
      rw [eU_mul_blk, mul_assoc, hc, ← mul_assoc, eU_mul, ite_eq_right hστ, zero_mul]
    rw [h0]
    exact Commute.zero_right _

/-- **Key lemma 1.** Conjugation by a unitary on `S` controlled by the `Z`'s of `S ∖ B` does not
change the partial trace over `B` of an operator diagonal on `S ∖ B`. -/
theorem tau_conj_ctl {B S : Finset (Fin L)} {W : Op L}
    (hWu' : W * star W = 1) (hW : Loc S W) (hWZ : ∀ i ∈ S \ B, Commute W (Zs i)) {N : Op L}
    (hN : DiagOn (S \ B) N) : tau B (star W * N * W) = tau B N := by
  refine ext_trace (tau_loc B _) (tau_loc B _) fun Y hY => ?_
  rw [trace_tau_mul hY, trace_tau_mul hY]
  have hWd : DiagOn (S \ B) W := diagOn_of_commute hWZ
  have hc : Commute W (pinch (S \ B) Y) :=
    commute_ctl hW hWZ hY.pinch_mem (diagOn_pinch _ _)
  calc (star W * N * W * Y).trace = (N * (W * Y * star W)).trace := by
        rw [mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]
    _ = (N * pinch (S \ B) (W * Y * star W)).trace := trace_diagOn hN _
    _ = (N * (W * pinch (S \ B) Y * star W)).trace := by
        rw [pinch_mul_right (dg_star hWd), pinch_mul_left hWd]
    _ = (N * pinch (S \ B) Y).trace := by
        rw [hc.eq, mul_assoc, hWu', mul_one]
    _ = (N * Y).trace := (trace_diagOn hN Y).symm


/-- **`τ_B` through the frame.** If the frame factors as `Y W V` with `Y`, `V` trivial on `B`, `W` a
unitary on `S` controlled by `S ∖ B`, and `Y` controlled by `S ∖ B`, then on operators diagonal on
`S ∖ B` the partial trace over `B` commutes with the passage to physical values. -/
theorem tau_physU {B S : Finset (Fin L)} (Sf : unitaryGroup (Config L) ℂ) {Y W V : Op L}
    (hfac : (Sf : Op L) = Y * W * V) (hWu : star W * W = 1) (hWu' : W * star W = 1)
    (hY : Loc Bᶜ Y) (hYZ : ∀ i ∈ S \ B, Commute Y (Zs i)) (hW : Loc S W)
    (hWZ : ∀ i ∈ S \ B, Commute W (Zs i)) (hV : Loc Bᶜ V) {A : Op L} (hA : DiagOn (S \ B) A) :
    tau B (physU Sf A) = physU Sf (tau B A) := by
  have hYd : DiagOn (S \ B) Y := diagOn_of_commute hYZ
  have hYs : Loc Bᶜ (star Y) := by rw [star_eq_conjTranspose]; exact hY.conjTranspose
  have hVs : Loc Bᶜ (star V) := by rw [star_eq_conjTranspose]; exact hV.conjTranspose
  have hN : DiagOn (S \ B) (star Y * A * Y) := dg_mul (dg_mul (dg_star hYd) hA) hYd
  have hM1 : Loc Bᶜ (star Y * tau B A * Y) := (hYs.mul (tau_loc B A)).mul hY
  have hM2 : DiagOn (S \ B) (star Y * tau B A * Y) := dg_mul (dg_mul (dg_star hYd) (dg_tau hA)) hYd
  have hc : Commute W (star Y * tau B A * Y) := commute_ctl hW hWZ hM1 hM2
  have e1 : physU Sf A = star V * (star W * (star Y * A * Y) * W) * V := by
    unfold physU
    rw [hfac, star_mul, star_mul]
    simp only [mul_assoc]
  have e2 : physU Sf (tau B A) = star V * (star W * (star Y * tau B A * Y) * W) * V := by
    unfold physU
    rw [hfac, star_mul, star_mul]
    simp only [mul_assoc]
  have e3 : star W * (star Y * tau B A * Y) * W = star Y * tau B A * Y := by
    rw [mul_assoc, ← hc.eq, ← mul_assoc, hWu, one_mul]
  rw [e1, e2, e3, tau_mul_right hV, tau_mul_left hVs, tau_conj_ctl hWu' hW hWZ hN, tau_mul_right hY,
    tau_mul_left hYs]

/-! ## One core of the split, in physical values -/

/-- The completed map of one unit in the working frame: `χ 𝒵_B + (1 − χ) τ_B`. -/
def opU (c : Finset (Fin L) × ℝ) (A : Op L) : Op L :=
  ((c.2 : ℝ) : ℂ) • pinch c.1 A + ((1 - c.2 : ℝ) : ℂ) • tau c.1 A

/-- **What the split agreement needs of one core** of the interface state, with the frame `Sf`:
(tab) its table is the physical value of a real diagonal working-frame table `e` that reads the
guard only, and if the gate is not `0` the values of `e` at two labels of one context that differ on
`B` differ by at least `g > 0` (the gap); (fac) if the gate is not `1`, the frame factors as `Y W V`
with `Y`, `V` trivial on `B`, `W` a unitary on the guard controlled by `S ∖ B`, and `Y` controlled
by `S ∖ B` (no rotation applied after `B`'s reads the labels of `B`). -/
structure CoreOK (Sf : unitaryGroup (Config L) ℂ) (P : Core L) : Prop where
  tab : ∃ e : Config L → ℝ, P.K = physU Sf (diagonal fun s => ((e s : ℝ) : ℂ)) ∧
    (∀ x y : Config L, (∀ i ∈ P.S, x i = y i) → e x = e y) ∧
    (P.χ ≠ 0 → ∀ x y : Config L, (∀ i ∈ P.S \ P.B, x i = y i) → ¬ (∀ i ∈ P.B, x i = y i) →
      P.g ≤ |e x - e y|)
  g_pos : P.χ ≠ 0 → 0 < P.g
  fac : P.χ ≠ 1 → ∃ Y W V : Op L, (Sf : Op L) = Y * W * V ∧ star W * W = 1 ∧ W * star W = 1 ∧
    Loc P.Bᶜ Y ∧ (∀ i ∈ P.S \ P.B, Commute Y (Zs i)) ∧ Loc P.S W ∧
    (∀ i ∈ P.S \ P.B, Commute W (Zs i)) ∧ Loc P.Bᶜ V

/-- **One core**: on an operator diagonal on the controls `S ∖ B`, `T_B` in physical values is
`χ 𝒵_B + (1 − χ) τ_B` in the working frame. -/
theorem Tcore_physU (par : Params) (Sf : unitaryGroup (Config L) ℂ) (P : Core L)
    (h : CoreOK Sf P) {A : Op L} (hA : DiagOn (P.S \ P.B) A) :
    Tcore par P (physU Sf A) = physU Sf (opU (P.B, P.χ) A) := by
  obtain ⟨e, hK, he, hgap⟩ := h.tab
  have h1 : ((P.χ : ℝ) : ℂ) • adFun P.K (fun x => (par.ψ (x / P.g) : ℂ)) (physU Sf A) =
      ((P.χ : ℝ) : ℂ) • physU Sf (pinch P.B A) := by
    by_cases hχ : P.χ = 0
    · rw [hχ, Complex.ofReal_zero, zero_smul, zero_smul]
    · have hf0 : (fun x => (par.ψ (x / P.g) : ℂ)) 0 = 1 := by
        show ((par.ψ (0 / P.g) : ℝ) : ℂ) = 1
        rw [zero_div, par.ψ_zero, Complex.ofReal_one]
      rw [hK, adFun_physU, schurM_eq_pinch (fun x => (par.ψ (x / P.g) : ℂ)) hf0 e he ?_ hA]
      intro x y hxy hB
      have hg := h.g_pos hχ
      have hge := hgap hχ x y hxy hB
      show ((par.ψ ((e x - e y) / P.g) : ℝ) : ℂ) = 0
      rw [par.ψ_vanish _ ?_, Complex.ofReal_zero]
      rw [abs_div, abs_of_pos hg, le_div_iff₀ hg, one_mul]
      exact hge
  have h2 : ((1 - P.χ : ℝ) : ℂ) • tau P.B (physU Sf A) =
      ((1 - P.χ : ℝ) : ℂ) • physU Sf (tau P.B A) := by
    by_cases hχ : P.χ = 1
    · rw [hχ, sub_self, Complex.ofReal_zero, zero_smul, zero_smul]
    · obtain ⟨Y, W, V, hfac, hWu, hWu', hY, hYZ, hW, hWZ, hV⟩ := h.fac hχ
      rw [tau_physU Sf hfac hWu hWu' hY hYZ hW hWZ hV hA]
  unfold Tcore opU
  rw [h1, h2, physU_add, physU_smul, physU_smul]

/-! ## The whole split -/

/-- The composite of the one-unit maps along a list of units, the first applied first. -/
def opsList : List (Finset (Fin L) × ℝ) → Op L → Op L
  | [], A => A
  | c :: cs, A => opsList cs (opU c A)

/-- **The controls of every core are processed before it** (IS (G3)): with the free sites `d`, the
sites `S ∖ B` of each core lie in the free sites or in the cores before it in the list. -/
def CtlOK : Finset (Fin L) → List (Core L) → Prop
  | _, [] => True
  | d, P :: Ps => P.S \ P.B ⊆ d ∧ CtlOK (d ∪ P.B) Ps

theorem dg_opU (c : Finset (Fin L) × ℝ) {n : Finset (Fin L)} {A : Op L} (h : DiagOn n A) :
    DiagOn (n ∪ c.1) (opU c A) :=
  dg_add (dg_smul (dg_union (dg_pinch h) (diagOn_pinch _ _)) _)
    (dg_smul (dg_union (dg_tau h) (diagOn_tau_self _ _)) _)

theorem Tlist_physU (par : Params) (Sf : unitaryGroup (Config L) ℂ) :
    ∀ (Ps : List (Core L)) (d : Finset (Fin L)) (A : Op L), CtlOK d Ps →
      (∀ P ∈ Ps, CoreOK Sf P) → DiagOn d A →
      Tlist par Ps (physU Sf A) = physU Sf (opsList (Ps.map fun P => (P.B, P.χ)) A)
  | [], _, _, _, _, _ => rfl
  | P :: Ps, d, A, hc, hok, hA => by
    show Tlist par Ps (Tcore par P (physU Sf A)) =
      physU Sf (opsList (Ps.map fun P => (P.B, P.χ)) (opU (P.B, P.χ) A))
    rw [Tcore_physU par Sf P (hok P List.mem_cons_self) (dg_mono hA hc.1)]
    exact Tlist_physU par Sf Ps (d ∪ P.B) _ hc.2
      (fun P' hP' => hok P' (List.mem_cons_of_mem _ hP')) (dg_opU _ hA)

/-- The `Z`-pinching on sites where the frame is controlled commutes with physical values. -/
theorem pinch_physU (Sf : unitaryGroup (Config L) ℂ) {F : Finset (Fin L)}
    (h : ∀ i ∈ F, Commute (Sf : Op L) (Zs i)) (W : Op L) :
    pinch F (physU Sf W) = physU Sf (pinch F W) := by
  have hd : DiagOn F (Sf : Op L) := diagOn_of_commute h
  unfold physU
  rw [pinch_mul_right hd, pinch_mul_left (dg_star hd)]

/-- **The interface's split in physical values is the composite of the one-unit maps in the
working frame**, under: the frame controlled by the free sites, every core's controls processed
before it, every core `CoreOK`. -/
theorem Tmap_physU (par : Params) (s : St L) (Sf : unitaryGroup (Config L) ℂ)
    (hfree : ∀ i ∈ free s, Commute (Sf : Op L) (Zs i)) (hctl : CtlOK (free s) (cores s))
    (hok : ∀ P ∈ cores s, CoreOK Sf P) (W : Op L) :
    Tmap par s (physU Sf W) =
      physU Sf (opsList ((cores s).map fun P => (P.B, P.χ)) (pinch (free s) W)) := by
  unfold Tmap
  rw [pinch_physU Sf hfree]
  exact Tlist_physU par Sf _ _ _ hctl hok (diagOn_pinch _ _)

end I1KSplitAux
