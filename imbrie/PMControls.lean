import imbrie.PMLimit

/-! # PM: controls, cross-boundary diagonal terms, and the finite-stage error

## Does `PKOutputs.Outputs` admit the endpoint of `frame_design.md` §3?

Yes, as rendered; no corrected structure is needed.

* A gate is only required to be supported on its part (`Supported`), and the parts are arbitrary
  pairwise disjoint intervals covering the volume. A controlled gate (quantum site `1`, control
  site `2`, the `X₁ + Z₁Z₂` example) is admitted with a part containing `{1, 2}`; the part is the
  interval hull of the *full* support, controls included. Consequently `Outputs.radius i` (and
  `diam`) is measured on the full support with controls: the component theorem of `PMBridge`
  must bound that, which is exactly the "farthest physical control site is part of the radius"
  of `frame_design.md` §5.
* `exact` is stated for the whole product `gates parts * U` only. Nothing is asked component by
  component, and the Hamiltonian is not required to split along the parts. Diagonal terms that
  cross part boundaries are allowed as long as the product of gates diagonalizes the whole matrix:
  a diagonal term reading only spectator/control labels commutes with
  gates that are controlled by those labels (`commute_gates_of_forall`).
* `Outputs.U = 1` with the gates alone is allowed.

What `Outputs` asks beyond the QA/lmLIOM consumers: `weak_inv` (the `Ad(U)` locality) is not used
by `PKQuasiRate.qaStatement_of_textOutputs` or `PKLmLIOM.lmLIOM_of_outputs` (they use `forward_site`
/ `tail_le`, i.e. `weak_fwd` on balls only). It is used by the inverse maps
(`Outputs.inverse_interval`, `inverse_site`), which the text needs for its inverse statement. The
design supplies it (`BHInverse.inverse_tail`), so it is kept.

## Finite-stage error from the replay identity

`frame_design.md` §3 asks at stage `k` for `F_k H F_k* = D_k + R_k + P_k` with `D_k` diagonal.
`error_of_replay`: then the `StageOutputs` error is at most `2‖R_k + P_k‖`; the factor `2` is the
cost of removing the diagonal part of a matrix in operator norm (`opNorm_offDiag_le`). So
`‖R_k‖ + ‖P_k‖ → 0` gives `δ_k → 0`. -/

noncomputable section
open MBL MBL.Imbrie Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.PMControls
open BHComponents PMLimit

variable {L : ℕ}

theorem entry_le_opNorm (A : Op L) (s t : Config L) : ‖A s t‖ ≤ opNorm A := by
  let v := EuclideanSpace.single t (1 : ℂ)
  simpa [v, MFI.opNorm_eq] using
    (PiLp.norm_apply_le ((EuclideanSpace.equiv _ ℂ).symm (A.mulVec v)) s).trans
      (Matrix.l2_opNorm_mulVec A v)

theorem opNorm_diag_le (A : Op L) : opNorm (diagonal fun s => A s s) ≤ opNorm A := by
  rw [MFI.opNorm_eq, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2
    fun s => by simpa [MFI.opNorm_eq] using entry_le_opNorm A s s

/-- Removing the diagonal costs at most a factor `2` in operator norm. -/
theorem opNorm_offDiag_le (A : Op L) : opNorm (offDiag A) ≤ 2 * opNorm A := by
  have h := norm_sub_le A (diagonal fun s => A s s)
  have h2 := opNorm_diag_le A
  simp only [MFI.opNorm_eq] at h2 ⊢
  unfold offDiag
  linarith

theorem offDiag_add_of_isDiag {D : Op L} (hD : D.IsDiag) (X : Op L) :
    offDiag (D + X) = offDiag X := by
  ext s t
  by_cases hst : s = t
  · subst hst; simp [offDiag]
  · simp [offDiag, diagonal_apply_ne _ hst, hD hst]

/-- The replay identity `F H F* = D + E` with `D` diagonal bounds the stage error by `2‖E‖`. -/
theorem error_of_replay {V : unitaryGroup (Config L) ℂ} {H D E : Op L} (hD : D.IsDiag)
    (h : inEigenbasis V H = D + E) : opNorm (offDiag (inEigenbasis V H)) ≤ 2 * opNorm E := by
  rw [h, offDiag_add_of_isDiag hD]
  exact opNorm_offDiag_le E

/-- The strong product commutes with `D` if every gate does. -/
theorem commute_gates_of_forall (parts : List (Component L)) {D : Op L}
    (h : ∀ x ∈ parts, Commute (x.2 : Op L) D) :
    Commute ((gates parts : unitaryGroup (Config L) ℂ) : Op L) D := by
  induction parts with
  | nil => simp [gates]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih fun y hy => h y (by simp [hy])
    simp only [gates, List.map_cons, List.prod_cons, Submonoid.coe_mul] at hxs ⊢
    exact hx.mul_left hxs

end ImbrieModel.PMControls
