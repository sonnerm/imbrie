import imbrie.DTL2

/-!
# DTG1Aux · gate-one adjoint split and trace-pinching helpers (DT round)

Work order: `DT_workorder.md` item G1. Log: `DT_G1_log.md`.

At gates one every `T_B` is `ψ(ad K_B / g_B)`, and it fixes every operator commuting with `K_B`
(`ψ 0 = 1`), so the trace adjoint `Tadj` fixes any operator commuting with every table (`tadj_fix`).
Also provides trace-pinching helpers (`commute_wproj_Zs`, `trace_conj`, `trace_wproj_mul`,
`pinchPX_eq_sum`).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace PX.DT

open MBL Matrix

variable {L : ℕ}

/-! ## Gate-one adjoint split and trace-pinching helpers -/

/-- At gate one, `T_B` fixes every operator commuting with the (Hermitian) table. -/
theorem Tcore_fix_one (par : I1FRun.Params) {P : I1FRun.Core L} (h1 : P.χ = 1)
    (hK : P.K.IsHermitian) {X : Op L} (hX : Commute X P.K) : I1FRun.Tcore par P X = X := by
  unfold I1FRun.Tcore
  rw [I1FSplit.adFun_of_commute _ hK hX, h1]
  simp [par.ψ_zero]

/-- The trace adjoint of `Tlist` fixes an operator commuting with every table, at gates one. -/
theorem tadj_fix (par : I1FRun.Params) (l : List (I1FRun.Core L)) {X : Op L}
    (hl : ∀ P ∈ l, P.χ = 1 ∧ P.K.IsHermitian ∧ Commute X P.K) : Tadj par l X = X := by
  induction l with
  | nil => rfl
  | cons P Ps ih =>
    show I1FRun.Tcore par P (Tadj par Ps X) = X
    rw [ih fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ)]
    obtain ⟨a, b, c⟩ := hl P List.mem_cons_self
    exact Tcore_fix_one par a b c

theorem commute_wproj_Zs (z : Config L) (i : Fin L) : Commute (I1VFrame.wproj z) (I1FTens.Zs i) := by
  rw [← (I1VFrame.Zs_isDiag i).diagonal_diag, wproj_eq z]
  show _ * _ = _ * _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext s
  exact mul_comm _ _

theorem trace_conj (V : Op L) (hV : V ∈ unitaryGroup (Config L) ℂ) (A : Op L) :
    trace (star V * A * V) = trace A := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Vs hV, one_mul]

theorem trace_wproj_mul (z : Config L) (M : Op L) : trace (I1VFrame.wproj z * M) = M z z := by
  rw [wproj_eq]
  simp [Matrix.trace, diagonal_mul]

theorem pinchPX_eq_sum (M : Op L) : PX.pinch M = ∑ z, M z z • I1VFrame.wproj z := by
  ext s t
  simp only [PX.pinch, Matrix.sum_apply, Matrix.smul_apply, wproj_eq, diagonal_apply, smul_eq_mul]
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst]

end PX.DT
