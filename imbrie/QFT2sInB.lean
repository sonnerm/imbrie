import imbrie.I1OpStep
import imbrie.QFT2sStepF
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QXFinal3

/-! # QFT2sInB · non-table atoms of the local pass state act inside their physical bookings (step form)

Task `t2s-r2-inb`. Log: `QF_T2S_INB_log.md`. New file; nothing existing is edited.

`sinv_passD_low`: `I1MPass.SInv` of the pass state of clock `k ≤ j` of the local run, from `ClockLoc` at the
clocks below `k` only (the proof of `QRCLP.passDiagLow`, returning the whole invariant instead of its `diag`
clause). `inBookS`: the frozen `QFT2sStepF.InBookS`. `atomBkS`: the `pos` and `bare` clauses of the invariant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFT2sInB

open ImbrieModel PX PX.RS PX.GF I1OpStep QPRun QPT1Def QPT1Price QPRLT1 QXFinal3

section Gen
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

/-- **`SInv` of the pass state of clock `k ≤ j` of the local run from `ClockLoc` below `k`.** -/
theorem sinv_passD_low (hε : 0 ≤ (F.P γ).ε) {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {k : ℕ} (hk : k ≤ j)
    (hlow : ∀ s < k, QRCLP.LocClk F par' γ L e r D x s) :
    I1MPass.SInv (QUGCdStmt.passD F par' γ L e r D x k).st := by
  have h0 := QUSup.locRun_start F γ L e r x
  have hε' : 0 ≤ (WT F par' γ (ofBox e x)).P.ε := hε
  have hsingle : ∀ c, ∃ i, (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L
      (F.plus L)).st.part.cell c = {i} := fun c => ⟨c, Partition.single_cell c⟩
  have hB0 : I1VFrame.FBf (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L
      (F.plus L)).st (cc I1Geom.reg0) := I1VAlong.FBf_of_gates_one _ _ fun _ => rfl
  have hI := QULp.dtf_wRunC (par := par') (W := WT F par' γ (ofBox e x)) (D := D)
    (ω := ofBox e x) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1) rfl hε' h0 hsingle rfl k hlow k le_rfl
  have hR := QRCLP.runSC_low (F := F) (par' := par') (γ := γ) D x hlow
  have hreg := QUGCdReg.reg_runLD hW D x (t := k) (by omega)
  have hd := PX.DT.diagAll_of par' hI.frame hreg.regDisj hI.ord
    (PX.DT.wRunC_FBf par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) hB0 k) (fun k => hR.s.diag k) hR.herm hI.tabLoc hI.gap
  have hπ := SP2.primOK_TC par' (WT F par' γ (ofBox e x)).P _ hR.s.passSupp hR.FA hR.herm hR.x2
    (QUGCdReg2.gcell_runLD hW D x (t := k) (by omega)) hreg.K3 (PX.DT.gd_diag_of_diagAll hd)
  exact SP2.sinv_cpassC (WT F par' γ (ofBox e x)).P _ _ _ hπ hR.s

end Gen

section Main
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- `OpBelow` gives `ClockLoc` below `t` (`QUSur.clockLoc_upto`). -/
theorem clockLoc_below {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {y : coords e → ℝ} {t : ℕ}
    (ht : t ≤ jOf (F3g Crec P q).par e)
    (hop : QFT2sStepF.OpBelow Crec P q par' γ L e r y t) :
    ∀ s < t, QRCLP.LocClk (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y s := by
  have hL := QUDRFin.legal_F3g P q hγ
  have hCA := QUSur.hCA_F3g (Crec := Crec) P q γ
  have hst := QUSup.locRun_start (F3g Crec P q) γ L e r y
  have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit hL hW
  exact QUSur.clockLoc_upto hL hCA hW ((F3g Crec P q).D L) y hst (M := t) (by omega) hop

/-- `SInv` of the pass state of clock `t ≤ jOf` of the local run at `F3g`, from `OpBelow … t`. -/
theorem sinv_pass {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {y : coords e → ℝ} {t : ℕ}
    (ht : t ≤ jOf (F3g Crec P q).par e)
    (hop : QFT2sStepF.OpBelow Crec P q par' γ L e r y t) :
    I1MPass.SInv (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st := by
  have hL := QUDRFin.legal_F3g P q hγ
  have hJ : jOf (F3g Crec P q).par e = j := QUSur.jOf_wit hL hW
  exact sinv_passD_low hL.valid.ε_pos.le hW _ y (by omega) (clockLoc_below Crec hγ hW ht hop)

/-- **HEADLINE 1.** `QFT2sStepF.InBookS`, verbatim. -/
theorem inBookS {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ} :
    QFT2sStepF.InBookS Crec P q par' γ := by
  intro hγ L e r ω H μ j hW y t ht hop i hnt
  have hs := sinv_pass Crec hγ hW ht hop
  rcases hk : ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).kind
    with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · have := hs.bare i src hk
    exact this.1.mono this.2
  · exact (hs.pos i ⟨p, x, α, I0, hk⟩).1
  · exact absurd ⟨K, ρ, hk⟩ hnt

/-- **HEADLINE 2.** The `pos` and `bare` clauses of `SInv` at the pass state. -/
theorem atomBkS {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {y : coords e → ℝ} {t : ℕ}
    (ht : t ≤ jOf (F3g Crec P q).par e)
    (hop : QFT2sStepF.OpBelow Crec P q par' γ L e r y t) :
    (∀ i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx,
      ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsPos →
      (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.part.IsBooking
        ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).book) ∧
    (∀ (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx) src,
      ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).kind = .bare src →
      MFI.SupportedOn (bareSites src)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op ∧
        bareSites src ⊆ (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.part.phys
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).book) := by
  have hs := sinv_pass Crec hγ hW ht hop
  exact ⟨fun i hi => (hs.pos i hi).2, fun i src hk => hs.bare i src hk⟩

end Main

end QFT2sInB
