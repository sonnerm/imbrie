import imbrie.QPBXWO2
import imbrie.QPBXTerms

/-! # QPBXW1 · WEIGHT-A: the structural norm bound of a labeled term -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL QPBXT

namespace QPBXW1

variable {L : ℕ}

theorem norm_comm_le' (A B : Op L) : ‖PX.comm A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  unfold PX.comm
  have h1 := norm_mul_le A B
  have h2 := norm_mul_le B A
  have h3 := norm_sub_le (A * B) (B * A)
  rw [mul_comm] at h2
  linarith

theorem norm_antisym_le' (V : Op L) : ‖PX.antisym V‖ ≤ ‖V‖ := by
  unfold PX.antisym
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have h1 := norm_sub_le V (Matrix.conjTranspose V)
  have h2 : ‖Matrix.conjTranspose V‖ = ‖V‖ := Matrix.l2_opNorm_conjTranspose V
  linarith

theorem norm_G_le : ∀ {m : ℕ} (x : Op L) (φ : Fin m → Op L),
    ‖QPBXMono.G x φ‖ ≤ 2 ^ m * ‖x‖ * ∏ k : Fin m, ‖φ k‖
  | 0, x, φ => by simp [QPBXMono.G]
  | m + 1, x, φ => by
    have h : QPBXMono.G x φ = QPBXMono.G (PX.comm (φ 0) x) (fun k : Fin m => φ k.succ) := by
      simp [QPBXMono.G, List.ofFn_succ]
    rw [h]
    refine (norm_G_le _ _).trans ?_
    rw [Fin.prod_univ_succ, pow_succ]
    have := norm_comm_le' (φ 0) x
    have hp : 0 ≤ ∏ k : Fin m, ‖φ k.succ‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have h2 : (0:ℝ) ≤ 2 ^ m := by positivity
    calc 2 ^ m * ‖PX.comm (φ 0) x‖ * ∏ k : Fin m, ‖φ k.succ‖
        ≤ 2 ^ m * (2 * ‖φ 0‖ * ‖x‖) * ∏ k : Fin m, ‖φ k.succ‖ := by gcongr
      _ = _ := by ring

theorem norm_pinch_le' (A : Op L) : ‖PX.pinch A‖ ≤ ‖A‖ := PX.NormR.norm_pinch_le A

theorem hLocalWeight : QPBXW2.LocalWeightStmt := by
  intro L τ
  induction τ with
  | opq e => intro _; simp [LEx.lEval, QPBXW2.wB]
  | un k S z z' a ih =>
    intro hK
    obtain ⟨hk, ha⟩ := hK
    have hc : ‖QPBXW.cmp S z z' (LEx.lEval a)‖ ≤ QPBXW2.wB a :=
      (QPBXBlk.norm_cmp_le _ _ _ _).trans (ih ha)
    set X := QPBXW.cmp S z z' (LEx.lEval a) with hX
    have hn : 0 ≤ ‖X‖ := norm_nonneg _
    simp only [LEx.lEval, QPBXW2.wB]
    cases k with
    | pinch =>
      simp only [UKind.op, QPBXW2.kB, one_mul]
      exact (norm_pinch_le' X).trans hc
    | offd =>
      simp only [UKind.op, QPBXW2.kB]
      have := norm_sub_le X (PX.pinch X)
      have := norm_pinch_le' X
      linarith
    | conj T =>
      simp only [UKind.op, QPBXW2.kB]
      calc ‖T * X * star T‖ ≤ ‖T * X‖ * ‖star T‖ := norm_mul_le _ _
        _ ≤ ‖T‖ * ‖X‖ * ‖star T‖ := by gcongr; exact norm_mul_le _ _
        _ = ‖T‖ * ‖star T‖ * ‖X‖ := by ring
        _ ≤ _ := by gcongr
    | note m =>
      simp only [UKind.op, QPBXW2.kB, one_mul]
      exact hc
    | shell σ c κ n cs =>
      simp only at hk
      simp only [UKind.op, QPBXW2.kB]
      have e : (Matrix.of fun u v => (κ u v : ℂ) * X u v) = ((κ z z' : ℝ) : ℂ) • X := by
        ext u v
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hX]
        rw [QPBXBlk.cmp_apply]
        by_cases h1 : QPBXW.Agree S z u
        · by_cases h2 : QPBXW.Agree S z' v
          · simp [hk u v h1 h2]
          · simp [h2]
        · simp [h1]
      have e2 : PX.antisym (((κ z z' : ℝ) : ℂ) • X) = ((κ z z' : ℝ) : ℂ) • PX.antisym X := by
        unfold PX.antisym
        rw [Matrix.conjTranspose_smul, show star ((κ z z' : ℝ) : ℂ) = ((κ z z' : ℝ) : ℂ) by simp,
          ← smul_sub, smul_comm]
      rw [e, e2, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc |c| * (|κ z z'| * ‖PX.antisym X‖) ≤ |c| * (|κ z z'| * QPBXW2.wB a) := by
            gcongr; exact (norm_antisym_le' X).trans hc
        _ = _ := by ring
  | word c S0 z0 z0' a0 m S z z' as ih0 ih =>
    intro hK
    obtain ⟨h0, hs⟩ := hK
    simp only [LEx.lEval, QPBXW2.wB]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hG := norm_G_le (QPBXW.cmp S0 z0 z0' (LEx.lEval a0))
      (fun k => QPBXW.cmp (S k) (z k) (z' k) (LEx.lEval (as k)))
    have h0' : ‖QPBXW.cmp S0 z0 z0' (LEx.lEval a0)‖ ≤ QPBXW2.wB a0 :=
      (QPBXBlk.norm_cmp_le _ _ _ _).trans (ih0 h0)
    have hprod : ∏ k : Fin m, ‖QPBXW.cmp (S k) (z k) (z' k) (LEx.lEval (as k))‖ ≤
        ∏ k : Fin m, QPBXW2.wB (as k) :=
      by
        gcongr with k hk
        exact (QPBXBlk.norm_cmp_le _ _ _ _).trans (ih k (hs k))
    have hp2 : 0 ≤ ∏ k : Fin m, ‖QPBXW.cmp (S k) (z k) (z' k) (LEx.lEval (as k))‖ :=
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    calc |c| * ‖QPBXMono.G _ _‖ ≤ |c| * (2 ^ m * ‖QPBXW.cmp S0 z0 z0' (LEx.lEval a0)‖ *
          ∏ k : Fin m, ‖QPBXW.cmp (S k) (z k) (z' k) (LEx.lEval (as k))‖) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ (2:ℝ) ^ m := by positivity
        calc _ ≤ |c| * (2 ^ m * QPBXW2.wB a0 * ∏ k : Fin m, ‖QPBXW.cmp (S k) (z k) (z' k) (LEx.lEval (as k))‖) := by gcongr
          _ ≤ _ := by
            have hw0 : 0 ≤ QPBXW2.wB a0 := (norm_nonneg _).trans h0'
            have : 0 ≤ |c| * 2 ^ m * QPBXW2.wB a0 := by positivity
            calc _ = (|c| * 2 ^ m * QPBXW2.wB a0) * ∏ k : Fin m, ‖QPBXW.cmp (S k) (z k) (z' k) (LEx.lEval (as k))‖ := by ring
              _ ≤ _ := by gcongr

end QPBXW1
