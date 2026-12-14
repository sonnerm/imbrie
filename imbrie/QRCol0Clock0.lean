import imbrie.QRCol0Chain
import imbrie.QPD7Loc
import imbrie.QULaWit
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QRCol0Clock0 · the plain clause at clock 0 on the local runs (collar births included)

Round of 2026-12-09, item `QRCol0`. Log: `QR_COL0_log.md`.

`QRCol0Chain.chain0_F3` discharges `QUSw.Chain0`, so `QUSw.opInLoc0_F3_of_chain` / `opInForm0_F3_of_chain`
(QUSup's `Cover0` route: the local half is the decoupling `QUSupDec`, i.e. the coupling-level EdgeReads
refinement `QUSup.Off`/`Qd`, closed under `Prefix.run`; the witness half is the guard (A2)) give the plain
clause at clock 0 with no hypothesis beyond `γ` in range.

* `collarOpIn_clock0`: `QRD7.CollarOpIn` restricted to `t = 0`, verbatim shape.
* `opInForm_clock0`: the formal run (`QUSur.OpInForm … 0`, the run `QPLR.wL`'s state) at every point of `Dr''`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCol0

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun PX.FC QPRun QPT1Def QPT1Price QPRLT1
  QPRLK QXFinal3

/-- **`QRD7.CollarOpIn` at clock `0`**: every bare or positive atom assigned (after the pass of the local run
at `y`) to a clock-0 birth whose box leaves `Q` acts inside the clip of the birth's guard. -/
theorem collarOpIn_clock0 (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ)
    (hγ : (F3 P q).InRange γ) :
    ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3 P q) par' γ L e n r,
      ∀ (τ : TIx L (birthsAt (decH r.1.1) 0))
        (i : (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y 0).st.aIdx),
        ¬ (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (0 + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y 0) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y 0).st.atom i).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y 0).st.atom i).op := by
  intro L e n r hr _ y _ τ i _ ha hnt
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  exact QUSw.opInLoc0_F3_of_chain P q hγ hW (QUSw.hQ_of_rowBase'' hr)
    (chain0_F3 P q par' γ L e ω μ H) ((F3 P q).D L) y τ i ha hnt

/-- **The formal twin at clock 0** (`QUSur.OpInForm … 0`) at every point of `Dr''` of every witnessed row. -/
theorem opInForm_clock0 (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ)
    (hγ : (F3 P q).InRange γ) :
    ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
      ∀ y ∈ Dr'' (F3 P q) par' γ L e n r,
        QUSur.OpInForm (F3 P q) par' γ L e r.1 ((F3 P q).D L) y 0 := by
  intro L e n r hr y _
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  exact QUSw.opInForm0_F3_of_chain P q hγ hW (QUSw.hQ_of_rowBase'' hr)
    (chain0_F3 P q par' γ L e ω μ H) ((F3 P q).D L) y

/-- **Non-vacuity at QULa's concrete row** (`QULa.rowWit_W`: `L = 647`, `e = (40, 5, 6)`, soft collar at `lo e = 5`,
a clock-0 birth with `B.lo = 6`): the plain clause at clock 0 holds on the local run at every input and rule,
so in particular QULa's collar atom (booked at `lo e − 1 = 4 ∉ clip S`, `QRCol.qula_offsite_free_W`) acts
inside `clip S`. -/
theorem opInLoc0_QULa_W (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ)
    (hγ : (F3 P q).InRange γ) (D : Diag QULa.LW) (x : coords QULa.eW → ℝ) :
    QUSur.OpInLoc (F3 P q) par' γ QULa.LW QULa.eW (QULa.rW P q par' γ) D x 0 :=
  QUSw.opInLoc0_F3_of_chain P q hγ (QULa.rowWit_W P q par' γ) (by show (5 : ℤ) + 1 ≤ 6; norm_num)
    (chain0_F3 P q par' γ _ _ _ _ _) D x

end QRCol0
