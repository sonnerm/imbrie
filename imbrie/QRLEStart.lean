import imbrie.QRLE

/-! # QRLEStart · START of the locality engine (proved)

Log: `imbrie/QR_LE_log.md` §3. New file. `QRLE.LocStartStmt` from `QULcH0.h0_sample` (the `LocEq` half, no
margin), `QPLR.locEq_strip`, the start's cell gates (all `1`, one partition) and the start gates `(1, 0)`.
The start does not read `rq` (definitional, as `QULcH0.fstartY_Pr`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QRLE

set_option smartUnfolding false in
/-- The canonical start does not read the window factor `rq`. -/
theorem fstartY_rq {L : ℕ} (P : PX.Params) (r : (L : ℕ) → (Pt : PX.Partition L) → Finset (Fin Pt.n) → ℕ → ℝ) (n : Birth.Stage.Numerics) (μ : ℤ → Bool)
    (ω : Disorder) (o : ℤ) (plus : Config L) :
    FC.fstartY { P with rq := r } n μ ω o L plus = FC.fstartY P n μ ω o L plus := rfl

/-- **START.** -/
theorem locStart : LocStartStmt := by
  intro L P P' n μ ω ω' o plus K hP hs
  have e1 : FC.fstartY P' n μ ω' o L plus = FC.fstartY P n μ ω' o L plus := by
    rw [← hP]
    exact (fstartY_rq P' _ n μ ω' o plus).symm
  rw [e1]
  have h0 := QULcH0.h0_sample (L := L) P n μ plus hs
  refine ⟨⟨?_, ?_⟩, rfl, fun _ _ => rfl⟩
  · exact QPLR.locEq_trans (QPLR.locEq_strip K _).symm (QPLR.locEq_trans h0 (QPLR.locEq_strip K _))
  · intro c c' _ _
    rfl

end QRLE
