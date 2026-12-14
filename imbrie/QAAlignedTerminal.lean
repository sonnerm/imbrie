import imbrie.QAAlignedDelta
import imbrie.QAAlignedPlan
import imbrie.QAGaugeGuardRead
import imbrie.QAGaugeMarkSignal

/-! # Removal of the marked contribution at the terminal time -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel
namespace QAAligned

theorem own_coh {ρ : QPFRow.FormalRow} {x : ρ.κ → ℝ} (hx : QRD7.LocRunHypG ρ x) :
    I1TCover.TabCoh (QRD7.runAG ρ x ρ.clock).Y.st (QRD7.runAG ρ x ρ.clock).F := by
  rw [QRD7.runAG,QPFRow.runG_own]
  exact (QUGCdRun.h1_wRunC (par := ρ.par') (W := QPFRow.W ρ x) (D := ρ.F.D ρ.L) (ω := ρ.emb x) (o := 0)
    (F0 := I1Geom.reg0) (H := ρ.hist) hx.1 rfl ρ.clock hx.2 ρ.clock le_rfl).1.1.tab

theorem final_register {ρ : QPFRow.FormalRow} {y : ρ.κ → ℝ} (R : QUO2aRun.Prov ρ.L)
    (hR : QFInrRegDef.RowRegII ρ y ρ.clock) :
    (QPFRow.runG ρ R (fun _ _ => false) y ρ.clock).F = I1Geom.fReg ρ.F.par ρ.hist ρ.clock :=
  (QRS5P.runMR_of_reg (par := ρ.par') (W := QPFRow.W ρ y) (R := R)
    (cn := fun _ _ => false) (ω := ρ.emb y) (o := 0) (ρ.F.D ρ.L) hR.valid hR.start hR.hs hR.hA
    ρ.clock hR.hfd hR.hck ρ.clock le_rfl).F

section Rows
variable {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {c : QPT2Cat.T2Class}
  {h : QPT2Cat.KRow} {o : QPBXTCCertP.OwnW} {L : ℕ} {x y : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}
  {K V : ℕ → Finset (Fin L)}

theorem changes (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) (e : CD.Key)
    (hK : QAGauge.affectedSites L h ⊆ K h.t) (c : QPT2Cat.T2Class) (pl : Config L) :
    let ρ := QPFRow.rowII T F γ L e c h
    ∀ i, ρ.u pl i ≠ ρ.u' pl i → i ∈ QAGauge.insideS0 L c h ∧ i ∈ K h.t := by
  intro ρ i hn
  have ha := QAGauge.affected (h := h) (pl := pl) hn
  exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,QPGeoFz.act_sub_S0 c h ha⟩,
    hK (Finset.mem_filter.2 ⟨Finset.mem_univ _,ha⟩)⟩

theorem terminal (ho : QAGauge.Track.Scope c.hist h.t o)
    (hK : QAGauge.affectedSites L h ⊆ K h.t)
    (hR : ∀ z, QFInrRegDef.RowRegII (QPFRow.rowII T F γ L e c h) z h.t)
    (hd : I1TCover.RegDisj (I1Geom.fReg F.par c.hist h.t))
    (hx : QRD7.LocRunHypG (QPFRow.rowII T F γ L e c h) x)
    (hy : QRD7.LocRunHypG (QPFRow.rowII T F γ L e c h) y)
    (hz : let ρ := QPFRow.rowII T F γ L e c h
          Region ρ x (QPFRow.ownG ρ x) K V)
    (hr : let ρ := QPFRow.rowII T F γ L e c h
          Checked ρ y (pair ρ x y).R1)
    (ht : Tail T F γ L e c h x y o) :
    let ρ := QPFRow.rowII T F γ L e c h
    let t := pair ρ x y
    let w := t.rA ρ.clock
    let w' := t.rB ρ.clock
    let G := QAGauge.insideS0 L c h
    let B := roster ρ x y V G o
    let a := marks ρ x y G o x y
    let lead := QPBXTCCertP.OwnW.lead (QRM11.prov T F γ) L e c h o
    ∀ E : I1RLDefs.LocIso (QUNear.UL L) w.Y w'.Y,
      ∑ i ∈ (QAGauge.Track.pre t B a ρ.clock).rest, QFEgNeed.dRow (ρ := ρ) w w' E i =
        lead y - lead x - a.signal (ρ.u w.Y.st.plus) (ρ.u' w.Y.st.plus) := by
  intro ρ t w w' G
  have hF : w.F = I1Geom.fReg F.par c.hist h.t := final_register (ρ := ρ) (y := x) t.R (hR x)
  have hF' : w'.F = w.F := (final_register (ρ := ρ) (y := y) t.R1 (hR y)).trans hF.symm
  have hc : QAGauge.Track.ClosedReg G w.F := QAGauge.Track.closedReg_S0 (c := c) (h := h) hF
  have hA : QAGauge.TabZone (K h.t) w.Y.st w.F := (checked_own hx).tabs (hR x) hx le_rfl _
  have hB : QAGauge.TabZone (K h.t) w'.Y.st w.F := Eq.mp (congrArg (QAGauge.TabZone (K h.t) w'.Y.st) hF')
    (show QAGauge.TabZone (K h.t) w'.Y.st w'.F from hr.tabs (hR y) hy le_rfl _)
  have hchanges := changes (K := K) (h := h) T F γ e hK c w.Y.st.plus
  have hp := plan_run (ρ := ρ) (j := ρ.clock) (x := x) (y := y) (G := G) (z := x) (z' := y) (hR x) hx hz ho le_rfl
  cases o with
  | free s =>
    intro B a lead E
    have hr := hp.rest_free (ρ := ρ) (w := w) (w' := w') hA hB hc hchanges E
    have hs : a.signal (ρ.u w.Y.st.plus) (ρ.u' w.Y.st.plus) = lead y - lead x := by
      have H := QAGauge.Track.row_signal_free (e := e) (L := L) (s := s) T F γ (fun _ => 0) c h x y ht.1 ht.2
      let σ := QRM12N.rowC T F γ (fun _ => 0) L e c h
      have hp : w.Y.st.plus = ((QAGauge.Track.pair σ x y).rA σ.clock).Y.st.plus :=
        (QPFRowGen.runG_plus ρ t.R t.cn x ρ.clock).trans (QPFRowGen.runG_plus σ (QAGauge.Track.pair σ x y).R (QAGauge.Track.pair σ x y).cn x σ.clock).symm
      rw [hp]
      exact H
    rw [hs,sub_self]
    exact hr
  | core b =>
    intro B a lead E
    obtain ⟨i,r,hi,he⟩ := ht
    have hs : a.signal (ρ.u w.Y.st.plus) (ρ.u' w.Y.st.plus) = 0 :=
      QAGauge.Track.signal_core (Z := (t.rA 0).Y) (G := G) (b := b) (x := x) (y := y) (QAGauge.Track.same_outside T F γ (fun _ => 0) L e c h w.Y.st.plus)
    have hdis : I1TCover.RegDisj w.F := by rw [hF]; exact hd
    rw [hs,sub_zero]
    exact (hp.rest_core (ρ := ρ) (w := w) (w' := w') ho.after hA hB hc hchanges
      (own_coh hx) hdis hi E).trans (he E)

end Rows

end QAAligned
