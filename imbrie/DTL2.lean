import imbrie.DTL1
import imbrie.I1FCalc
import imbrie.I1FRun

/-!
# DTL2 · duality and block-diagonal expansion for the list split (DT round)

Design: `DT_design.md` §2. Log: `DT_L_log.md`.

Trace-pairing duality for `Tcore` / `Tlist` (`Tadj`, `trace_Tcore_pair`, `trace_Tlist_pair`), and the
rank-one block expansion `Y = Σ_z Tr(P_z Y) P_z` for operators off-diagonally annihilated by `P_z`
(`Pz_compress`, `eq_sum_of_blk`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.DT

open Matrix MBL I1FCalc I1FRun

variable {L : ℕ}

/-! ## Duality -/

theorem trace_calcR_pair {ι : Type*} [Fintype ι] (Q : ι → Op L) (lam : ι → ℝ) (φ : ℝ → ℂ)
    (hφ : ∀ x, φ (-x) = φ x) (X Y : Op L) :
    trace (X * calcR Q lam φ Y) = trace (calcR Q lam φ X * Y) := by
  unfold calcR
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← neg_sub, hφ]
  refine congrArg (φ (lam i - lam j) • ·) ?_
  calc trace (X * (Q j * Y * Q i)) = trace ((X * Q j * Y) * Q i) := by simp only [mul_assoc]
    _ = trace (Q i * (X * Q j * Y)) := Matrix.trace_mul_comm _ _
    _ = trace (Q i * X * Q j * Y) := by simp only [mul_assoc]

theorem trace_adFun_pair (K : Op L) (φ : ℝ → ℂ) (hφ : ∀ x, φ (-x) = φ x) (X Y : Op L) :
    trace (X * adFun K φ Y) = trace (adFun K φ X * Y) := by
  unfold adFun
  split_ifs with hK
  · exact trace_calcR_pair _ _ _ hφ X Y
  · rw [mul_zero, zero_mul]

theorem trace_Tcore_pair (par : I1FRun.Params) (P : I1FRun.Core L) (X Y : Op L) :
    trace (X * Tcore par P Y) = trace (Tcore par P X * Y) := by
  have hφ : ∀ x, (fun x => (par.ψ (x / P.g) : ℂ)) (-x) = (fun x => (par.ψ (x / P.g) : ℂ)) x := by
    intro x
    simp only [neg_div, par.ψ_even]
  unfold Tcore
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, trace_add,
    trace_add, trace_smul, trace_smul, trace_smul, trace_smul, trace_adFun_pair _ _ hφ,
    I1KSplitAux.trace_tau_pair]

/-- The adjoint of `Tlist`: the cores in the opposite order. -/
def Tadj (par : I1FRun.Params) : List (I1FRun.Core L) → Op L → Op L
  | [], X => X
  | P :: Ps, X => Tcore par P (Tadj par Ps X)

theorem trace_Tlist_pair (par : I1FRun.Params) (l : List (I1FRun.Core L)) (X Y : Op L) :
    trace (X * Tlist par l Y) = trace (Tadj par l X * Y) := by
  induction l generalizing Y with
  | nil => rfl
  | cons P Ps ih =>
    show trace (X * Tlist par Ps (Tcore par P Y)) = trace (Tcore par P (Tadj par Ps X) * Y)
    rw [ih, trace_Tcore_pair]

section Res
variable {V : Op L}

theorem Pz_compress (hV : V ∈ unitaryGroup (Config L) ℂ) (Y : Op L) (z : Config L) :
    Pz V z * Y * Pz V z = trace (Pz V z * Y) • Pz V z := by
  set M := V * Y * star V with hM
  have hw : I1VFrame.wproj z * M * I1VFrame.wproj z = M z z • I1VFrame.wproj z := by
    ext s t
    rw [wproj_eq, mul_diagonal, diagonal_mul, Matrix.smul_apply, diagonal_apply]
    by_cases hs : s = z
    · subst hs
      by_cases ht : t = s
      · subst ht
        simp
      · simp [ht, Ne.symm ht]
    · simp [hs]
  have htr : trace (Pz V z * Y) = M z z := by
    unfold Pz
    rw [show star V * I1VFrame.wproj z * V * Y = star V * (I1VFrame.wproj z * V * Y) by
        simp only [mul_assoc], Matrix.trace_mul_comm,
      show I1VFrame.wproj z * V * Y * star V = I1VFrame.wproj z * M by simp only [hM, mul_assoc],
      wproj_eq]
    simp [Matrix.trace, diagonal_mul]
  have hcb := conj_back hV Y z z
  rw [← hM, hw] at hcb
  calc Pz V z * Y * Pz V z = star V * (V * (Pz V z * Y * Pz V z) * star V) * V := by
        simp only [← mul_assoc]
        rw [sV hV, one_mul, mul_assoc _ (star V) V, sV hV, mul_one]
    _ = trace (Pz V z * Y) • Pz V z := by
        rw [← hcb, htr, mul_smul_comm, smul_mul_assoc]
        rfl

theorem eq_sum_of_blk (hV : V ∈ unitaryGroup (Config L) ℂ) {Y : Op L}
    (hY : ∀ z z', z ≠ z' → Pz V z * Y * Pz V z' = 0) :
    Y = ∑ z, trace (Pz V z * Y) • Pz V z := by
  have h1 : Y = ∑ z, ∑ z', Pz V z * Y * Pz V z' := by
    conv_lhs => rw [← one_mul Y, ← mul_one (1 * Y), ← sum_Pz hV]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  calc Y = ∑ z, ∑ z', Pz V z * Y * Pz V z' := h1
    _ = ∑ z, Pz V z * Y * Pz V z := Finset.sum_congr rfl fun z _ =>
        Finset.sum_eq_single z (fun z' _ hz' => hY z z' (Ne.symm hz'))
          (fun h => absurd (Finset.mem_univ z) h)
    _ = ∑ z, trace (Pz V z * Y) • Pz V z := Finset.sum_congr rfl fun z _ => Pz_compress hV Y z

end Res

end PX.DT
