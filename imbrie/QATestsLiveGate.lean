import imbrie.QATestsLiveIso
import imbrie.QATestsLiveRoute
import imbrie.QATestsLiveGuard
import imbrie.QATestsArmGuard
import imbrie.QATestsArmCore

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j s t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}


variable {D : Diag L} {u : QPT1Price.coords e → ℝ}

abbrev witnessPrim (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ)
    (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (s : ℕ) :
    I1WPass.Prim (QPT1Def.runT F par' γ L ω μ H s).Y.st :=
  let Y := QPT1Def.runT F par' γ L ω μ H s
  I1WTRun.compPrimT par' (F.Pr γ ω) Y.F Y.gt Y.Y.st

abbrev RouteFront (R : LocalRoute F par' γ L e r D u) (ω : Disorder)
    (μ : ℤ → Bool) (H : I1Hist.Hist) (s : ℕ) (S : Finset (Fin L)) : Prop :=
  LiveFrontier ((F.P γ).a (s+1)) (R.pre s).st (QPT1Def.runT F par' γ L ω μ H s).Y.st S

theorem route_gate (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (R : LocalRoute F par' γ L e r D u) (hs : s ≤ j)
    (hA : Schedule (F.Pr γ ω)) (hA' : Schedule (F.Pr γ (QPRLT1.ofBox e u))) :
    LiveGate (F.Pr γ (QPRLT1.ofBox e u)) (F.Pr γ ω) (R.pre s) (QPT1Def.runT F par' γ L ω μ H s).Y
      (R.prim s) (witnessPrim F par' γ L ω μ H s) s := by
  let P := F.Pr γ (QPRLT1.ofBox e u)
  have hP : P.Valid := PX.SJ.withRq_valid F.bp (F.P γ) (QPRLT1.ofBox e u) 0 hL.valid
  have hQ := PX.SJ.withRq_valid F.bp (F.P γ) ω 0 hL.valid
  have hG := QULj.gf_runT F par' γ hL.valid L ω μ H
    (I1Hist.Ordered.sorted (GF.adm_of_admC hw.2.1).2) s
  have hG' := QULj.gf_wRunC (par := par') (W := QPT1Def.WT F par' γ (QPRLT1.ofBox e u)) (D := D)
    (ω := QPRLT1.ofBox e u) (o := 0)
    (Y0 := FC.fstartY P (F.n γ) (QPRLT1.maskL e r) (QPRLT1.ofBox e u) 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := QPRLT1.decH r.1) rfl (QPRLT1.decH_sorted r.1) hP
    (QULj.pendGF_startStYm _ _ _ _ _ _ _) (QULj.gf_startStYm _ _ _ _ _ _ _) s
  have hY := (GF.runM_wRunC (par := par') (W := QPT1Def.WT F par' γ ω) (D := F.D L) (ω := ω) (o := 0)
    hQ (GF.adm_of_admC hw.2.1).1 (QUSur.startM_free hL ω μ ω 0 (F.plus L)) s).roster.st
  obtain ⟨x⟩ := R.same s
  refine ⟨hP,hQ,hA',hA,route_clock R s,(QRCLS.runT_kF hw s).1.trans (route_clock R s).symm,?_,hG,
    fun _ h => QUSw.mem_short_rowWit hL hw s h,
    fun _ hi _ ht => acc_witness hL hw hi ht,
    route_roster_iso x (QUSur.runM_loc hL hw D u s (by omega)).roster,hY,R.live s,
    route_beyond_iso P x hG' (local_floor hL par' L e r D u s)⟩
  rw [route_part]
  exact local_refines_witness hw D u hs

theorem route_pass (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (R : LocalRoute F par' γ L e r D u) (hs : s ≤ j)
    (hA : Schedule (F.Pr γ ω)) (hA' : Schedule (F.Pr γ (QPRLT1.ofBox e u)))
    {S : Finset (Fin L)} (hf : RouteFront R ω μ H s S) :
    LiveFrontier ((F.P γ).a (s+2)) (R.post s).st (QRCLS.Wp F par' γ L ω μ H s).st S := by
  have hg := route_gate hL hw R hs hA hA'
  have he : (F.P γ).a (s+2) = (F.Pr γ (QPRLT1.ofBox e u)).b (R.pre s).st.k := by rw [hg.clock]; rfl
  rw [he]
  exact live_pass hg (by rw [hg.clock]; exact hf) (I1JPass.IsLongF (F.Pr γ (QPRLT1.ofBox e u)) (R.pre s).st)

theorem route_guard (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (R : LocalRoute F par' γ L e r D u)
    (ht : t ≤ j) (hpar : F.par = QPConstEx.parT)
    (hA : Schedule (F.Pr γ ω)) (hA' : Schedule (F.Pr γ (QPRLT1.ofBox e u)))
    {I S : Finset (Fin L)} (hf : RouteFront R ω μ H s S)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) t))
    (hi : I.Nonempty) (hic : I ⊆ clip L (I1OpStep.tC τ)) (hst : s ≤ t) :
    let Z := (QUGCbStmt.runLD F par' γ L e r D u t).Y.st.part
    LiveGuard (F.Pr γ (QPRLT1.ofBox e u)) (F.Pr γ ω) (R.pre s) (QPT1Def.runT F par' γ L ω μ H s).Y Z
      (R.prim s) (witnessPrim F par' γ L ω μ H s)
      I S (Z.meeting (clip L (I1OpStep.tB τ))) (Z.meeting (clip L (I1VCompose.tS τ)))
      ((F.P γ).a (t+1)) ((F.P γ).a (t+2)) s := by
  intro Z
  have hsj := hst.trans ht
  have hmono := hL.valid.a_mono.monotone
  have hlo := hmono (by omega : s+1 ≤ t+1)
  have hup := hmono (by omega : s+2 ≤ t+2)
  have hsub : (R.pre s).st.part.Refines Z := by rw [route_part]; exact local_grows hw D u hst ht
  have hg := route_gate hL hw R hsj hA hA'
  obtain ⟨x⟩ := R.same s
  refine ⟨hg,by rw [hg.clock]; exact hf,hsub,guard_marks hL hw D u ht hpar hA τ hi hic,
    by rw [hg.clock]; exact hlo, by rw [hg.same,hg.clock]; exact hup,
    by rw [hg.clock]; exact hup,
    fun i hi => (route_pos_iso x (local_pos_floor hL hw D u hsj hA') i hi).trans (Nat.mul_le_mul_left 3 hlo),?_⟩
  intro i hsel hl
  obtain ⟨hlband,huband⟩ := WeakA.mem_selSet_of_mem_sel (F.Pr γ (QPRLT1.ofBox e u)) hsel
  rw [hg.clock] at hlband huband
  exact core_absorbed hw D u ht τ (carried_lifted hL hw hst hl hlband huband) hsub

end QATests
