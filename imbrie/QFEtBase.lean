import imbrie.QFEtMode
import imbrie.QFEtR6Frz

/-! # QFEtBase · the base halves at `F3g` (worker `et6-base`, Type I end of the two-sample engine)

Proves `QFEtR6Frz.CoreSepXF3gStmt`, `AtomSuppXF3gStmt`, `AtomSuppXFinF3gStmt` (headlines `coreSepX`,
`atomSuppX`, `atomSuppXFin`). New file; nothing existing is edited.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPEvents QPObs QPT1Def

namespace QFEtBase
open QPT1Price QPRLT1 QPDR QPDRA QPDRAe QPRLK QPDRA2 ImbrieModel.SLPolar QUO2aRun QUO2a I1OpStep
  I1OpRun I1WRun QUCore QPD8b I1RLDefs QUNear QUNv QRD8 I1ZDefs I1QRel QRS4C I1YDefs

section Gen
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey'')

/-- The all-frozen copy at `x` at the frames `π x x` of the own provider, at clock `k`, is the own copy at
tables off, given the mode equality at `k`. -/
theorem zR_frz_off (T : Bix → Prop) (cn : TabMode) (x : coords e → ℝ) (k : ℕ)
    (hmode : runR F par' γ L e r.1 (ownAt F γ L e x) cn x k =
      runR F par' γ L e r.1 (ownAt F γ L e x) (fun _ _ => false) x k) :
    QCRem.zR F par' γ L e r.1 (frzProv (piM F par' γ L e r.1 T (ownAt F γ L e) cn x x)) cn x k =
      QUP3.ZAy F par' γ L e r x k := by
  rw [QFEtOff.zR_frz_own]
  unfold QCRem.zR
  rw [hmode]
  rfl

theorem coreSepAt_base (T : Bix → Prop) (cn : TabMode) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (x : coords e → ℝ)
    (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x)
    (hmode : runR F par' γ L e r.1 (ownAt F γ L e x) cn x k =
      runR F par' γ L e r.1 (ownAt F γ L e x) (fun _ _ => false) x k) :
    QFEtR6Frz.CoreSepAt F par' γ L e r.1 T (ownAt F γ L e) cn τ₀
      (clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2) x x := by
  have hz := zR_frz_off F par' γ L e r T cn x k hmode
  have hreg : regC F par' γ L e r.1 (frzProv (piM F par' γ L e r.1 T (ownAt F γ L e) cn x x)) cn x k =
      QPD7.Rj F par' γ L e r x k :=
    (QFEtOff.regC_point F par' γ L e r.1 _ (ownAt F γ L e x) cn (fun _ _ => false) x x k).trans rfl
  refine ⟨?_, ?_⟩
  · rw [hz, hreg]
    exact QRRA.own_sep_loc F par' γ L e r x h hk
  · rw [hz]
    have hBL := (QPD7.own_supp_loc F par' γ L e r x h hk).2.2.1 τ₀
    have hc := h.clock k hk
    have hcell := I1TAdm.cellS_of hc.reg hc.cells τ₀
    have hcell' : (sPart L (QPD7.Rj F par' γ L e r x k)).cell
        (sCell (QPD7.Rj F par' γ L e r x k) (birthsAt (decH r.1.1) k) τ₀) =
        clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2 := by
      have hrunEq : QUP3.runAy F par' γ L e r x k =
          FC.wRunC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
            (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L))
            I1Geom.reg0 (decH r.1.1) k := by
        rw [QPD7.runAy_eq]
        rfl
      show (sPart L (QUP3.regAt (QUP3.Wy F par' γ e x) (QUP3.bsj r k) (QUP3.runAy F par' γ L e r x k))).cell
        (sCell (QUP3.regAt (QUP3.Wy F par' γ e x) (QUP3.bsj r k) (QUP3.runAy F par' γ L e r x k))
          (birthsAt (decH r.1.1) k) τ₀) = _
      rw [hrunEq]
      exact hcell
    have h2 := hBL.2
    rw [hcell'] at h2
    exact h2

/-- The all-frozen run at `x` at the frames `π x x` of the own provider is the own copy, at every clock. -/
theorem runR_frz_own (T : Bix → Prop) (cn : TabMode) (x : coords e → ℝ) (N : ℕ) :
    runR F par' γ L e r.1 (frzProv (piM F par' γ L e r.1 T (ownAt F γ L e) cn x x)) cn x N =
      runR F par' γ L e r.1 (ownAt F γ L e x) cn x N := by
  rw [piM_base, ← mixProv_true (framesR F par' γ L e r.1 (ownAt F γ L e x) cn x) (ownAt F γ L e x),
    runR_freeze]

/-- `AtomSupp` of the post-pass state of the local run at clock `k < jOf`. -/
theorem atomSupp_pass (x : coords e → ℝ) (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x) {k : ℕ}
    (hk : k < jOf F.par e) : QUT1Ref.AtomSupp (QUP3.ZAy F par' γ L e r x k).st := by
  have hrun := QUGCdRun.h1_wRunC (par := par') (W := WT F par' γ (ofBox e x)) (D := F.D L)
    (ω := ofBox e x) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1.1) h.start rfl (jOf F.par e) h.clock
  obtain ⟨hR, hT⟩ := (hrun k hk.le).1
  have hc := h.clock k hk
  have hrunEq : QUP3.runAy F par' γ L e r x k =
      FC.wRunC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L))
        I1Geom.reg0 (decH r.1.1) k := by
    rw [QPD7.runAy_eq]
    rfl
  set x' := FC.wRunC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L))
        I1Geom.reg0 (decH r.1.1) k with hx'
  have hπ := PX.GF.SP2.primOK_TC par' (WT F par' γ (ofBox e x)).P x'.gt hR.s.passSupp hR.FA hR.herm hR.x2
    hc.gcell hc.reg.K3 hc.diag
  have hZs : I1MPass.SInv (FC.wPassC par' (WT F par' γ (ofBox e x)) x').st :=
    PX.GF.SP2.sinv_cpassC (WT F par' γ (ofBox e x)).P x'.Y _ _ hπ hR.s
  have hTs : QUDRSupp.TabSupp (FC.wPassC par' (WT F par' γ (ofBox e x)) x').st :=
    QUDRSupp.tabSupp_cpassC (WT F par' γ (ofBox e x)).P x'.Y _ _ hT
  show QUT1Ref.AtomSupp (FC.wPassC par' (QUP3.Wy F par' γ e x) (QUP3.runAy F par' γ L e r x k)).st
  rw [hrunEq]
  exact QUDRSupp.atomSupp_of hZs hTs

end Gen

section Headlines
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

theorem coreSepX (P : DisorderLaw) : QFEtR6Frz.CoreSepXF3gStmt Crec P := by
  intro hs γ hγ L e n r hr T cn k hk τ₀ x hx
  exact coreSepAt_base _ _ γ L e r T cn hk τ₀ x
    (QFTyIDr.locRunOfOp P (QFTyIDr.opOnDr P hs) γ hγ L e n r hr x hx)
    (QFEtMode.ownModeF3g Crec P hs γ hγ L e n r hr x hx cn k hk.le)

theorem atomSuppX (P : DisorderLaw) : QFEtR6Frz.AtomSuppXF3gStmt Crec P := by
  intro hs γ hγ L e n r hr T cn k hk x hx
  have hmode := QFEtMode.ownModeF3g Crec P hs γ hγ L e n r hr x hx cn k hk.le
  show QUT1Ref.AtomSupp (QCRem.zR _ _ γ L e r.1 _ cn x k).st
  rw [zR_frz_off _ _ γ L e r T cn x k hmode]
  exact atomSupp_pass _ _ γ L e r x
    (QFTyIDr.locRunOfOp P (QFTyIDr.opOnDr P hs) γ hγ L e n r hr x hx) hk

theorem atomSuppXFin (P : DisorderLaw) : QFEtR6Frz.AtomSuppXFinF3gStmt Crec P := by
  intro hs γ hγ L e n r hr T cn x hx
  have hmode := QFEtMode.ownModeF3g Crec P hs γ hγ L e n r hr x hx cn _ le_rfl
  have hloc := QFTyIDr.locRunOfOp P (QFTyIDr.opOnDr P hs) γ hγ L e n r hr x hx
  show QUT1Ref.AtomSupp (runR _ _ γ L e r.1 (frzProv (piM _ _ γ L e r.1 T (ownAt _ γ L e) cn x x)) cn x _).Y.st
  rw [runR_frz_own, hmode, runR_own]
  exact QUGCdStmt.H1State.atomSupp _ _ _ _ _ _ ((QUGCdRun.h1_local hloc).1 _ le_rfl)

end Headlines

end QFEtBase
