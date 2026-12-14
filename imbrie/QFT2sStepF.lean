import imbrie.QRCSDGate
import imbrie.QRCSDStmt
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QFTyIPC
import imbrie.QPRLT1
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRCSDKey
import imbrie.QXFinal3

/-! # QFT2sStepF · round-2 freeze of the collar strip: step form, and the pad leaf at atom / booking level

Log: `QF_T2S_log_r2F.md` (Fable lead, round 2). New file; nothing existing is edited.

Decisions frozen here (lead):

* **D-F2 (step form, one point strip).** `CollarStripPtS`: the point strip at clock `t` for keys with `KeyBdK`, at
  points with `QFTyIPC.PtDLt … t` (tests of the births of clocks `< t`), with the hypothesis `OpBelow … t`
  (`QUSur.OpInLoc` of the local run at every clock `< t`). The consumers are clock inductions and have `OpBelow`
  in hand; with it `QUSur.clockLoc_upto` gives `ClockLoc` below `t`, hence the state invariant `SInv`, the frame
  clauses and EdgeReads at clock `t` (`QRCLP.runSC_low`, `QRCLP.edgeReadsAt_low`).
  The former `collarStripPtS_of_lt` (Type I's frozen `QFTyIPC.CollarStripPtDLt` implies it, so it is the weaker
  statement), `collarStripPtS_of_parts` (the combination lemma) and the former consumer check `opLocUpToK_of_S`
  (Type I's `QFTyIPC.OpLocUpTo` at keys with `KeyBdK`, with its one-clock step `opInLoc_at_S`) were removed as
  unused (now in the attic).
* **D-F3 (the pad leaf at atom level, in bookings).** `PadBookS s`: at a pad birth, every NONZERO non-table atom
  of the local pass state of clock `t` that is assigned to the birth and booked on the pad site has its physical
  booking inside `DomSet W ∪ ExtSet`, `W` the strip's witness set. This is the collar comparison in the form every
  model run measured (bookings of the surviving local atoms against the witness guard); no record of an earlier
  clock, no parity clause and no grade clause appear (a record with odd parity at a charged site, or one that is
  not promoted, leaves no nonzero atom).
  `PadBookFullS s`: the whole pad leaf at booking level (booking inside `clip S_τ ∪ KmBg ∪ freeDec`).
  `InBookS`: every non-table atom of the local pass state acts inside its physical booking (the `pos` / `bare`
  clauses of `I1MPass.SInv` at the pass state; available in step form).
  The former wiring lemmas `collarStripPadS_of_book` (`InBookS` and `PadBookFullS s` give the pad leaf
  `CollarStripPadS s`), `collarStripPadS_of_padBook` and `collarStripPtS_of_leaves` were removed as unused (now in
  the attic).
  OPEN, assigned in round 2: `InBookS` (from `SInv`), and `PadBookFullS s` from `PadBookS s` by geometry
  (`PadGeoStmt`): local stored cells are clips of local guards, local guards meet `Q` and are witness guards,
  the witness set is saturated by witness cells. With these the exterior clause `ExtPt'` is no separate leaf.
* The record-level targets of round 1 (`QFT2sBk.CDTgtWtBStmt`, `QFT2sBkWire.CoreBridgeWtBStmt`,
  `QRCSD.BW1.Start1Stmt`) stay as the proof route to `PadBookS` (record comparison + provenance + start atoms);
  they are no longer leaves of the reduction.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFT2sStepF

open ImbrieModel PX PX.RS I1OpRun I1OpStep I1WRun QPT1Def QPT1Price QPRLT1 QXFinal3

/-! ## 1. The point strip in step form -/

section Strip
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **The operator clause of the local run at every clock `< t`** (the induction hypothesis of the consumers). -/
def OpBelow (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (t : ℕ) : Prop :=
  ∀ s < t, QUSur.OpInLoc (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y s

/-- **FROZEN (round 2). The point strip in step form.** Keys with `KeyBdK`, clock `1 ≤ t ≤ jOf`, points with
`PtDLt … t`, hypothesis `OpBelow … t`. Conclusion verbatim that of `QRCSP.CollarStripPtD`. -/
def CollarStripPtS (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → QRCSD.KeyB.KeyBdK L e →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
    QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t → OpBelow Crec P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

/-- **FROZEN (round 2). The pad leaf of side `s` in step form.** -/
def CollarStripPadS (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → QRCSD.KeyB.KeyBdK L e →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
    QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t → OpBelow Crec P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        QRCSD.padBeyond s e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

/-- **FROZEN (round 2). The core leaf in step form** (births meeting the window: neither pad case). -/
def CollarStripCoreS (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → QRCSD.KeyB.KeyBdK L e →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
    QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t → OpBelow Crec P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        ¬ QRCSD.padBeyond .L e (tB τ) → ¬ QRCSD.padBeyond .R e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

end Strip

/-! ## 3. The pad leaf at atom level, in bookings (FROZEN, round 2) -/

section Book
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **FROZEN (round 2; OPEN): the collar comparison at atom level.** At a pad birth `τ` of side `s` (step form),
every nonzero non-table atom of the local pass state of clock `t` assigned to `B_τ` and booked on the pad site
has its physical booking inside `DomSet W ∪ ExtSet`, `W = wSites` of the witness pass state at clock `t`. -/
def PadBookS (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → QRCSD.KeyB.KeyBdK L e →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
    QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t → OpBelow Crec P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        QRCSD.padBeyond s e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op ≠ 0 →
        QRCSD.PadIn s e (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).book →
        (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.part.phys
            ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).book ⊆
          QRCSD.DomSet s e (QRCLS.wSites (FC.wPassC par' (WT (F3g Crec P q) par' γ ω)
            (runT (F3g Crec P q) par' γ L ω μ H t)) (runT (F3g Crec P q) par' γ L ω μ H t).F (tB τ)) ∪
            QRCSD.ExtSet s e

/-- **The whole pad leaf at booking level** (step form): the physical booking of a nonzero non-table atom
assigned to a pad birth lies in `clip S_τ ∪ KmBg ∪ freeDec`. To be derived from `PadBookS s` by geometry
(`PadGeoStmt`). -/
def PadBookFullS (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → QRCSD.KeyB.KeyBdK L e →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
    QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t → OpBelow Crec P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        QRCSD.padBeyond s e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op ≠ 0 →
        (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.part.phys
            ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).book ⊆
          (clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e

/-- **The geometric step (statement for round 2; OPEN):** the atom-level comparison gives the whole pad leaf at
booking level. -/
def PadGeoStmt (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  (F3g Crec P q).InRange γ → PadBookS Crec s P q par' γ → PadBookFullS Crec s P q par' γ

/-- **Non-table atoms of the local pass state act inside their physical bookings** (step form; statement for
round 2, OPEN: the `pos` and `bare` clauses of `I1MPass.SInv` at the pass state, `SP2.sinv_cpassC` after
`QRCLP.runSC_low`). -/
def InBookS (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  (F3g Crec P q).InRange γ →
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e,
    OpBelow Crec P q par' γ L e r y t →
      ∀ i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx,
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.part.phys
            ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).book)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

end Book

end QFT2sStepF
