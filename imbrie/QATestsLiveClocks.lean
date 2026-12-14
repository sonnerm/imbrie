import imbrie.QATestsLiveInitial
import imbrie.QATestsLiveGate
import imbrie.QATestsLivePass

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}

variable {D : Diag L} {u : QPT1Price.coords e → ℝ}

def LiveBudget (R : LocalRoute F par' γ L e r D u) (ω : Disorder)
    (μ : ℤ → Bool) (H : I1Hist.Hist) (t : ℕ) (S : Finset (Fin L)) : Prop :=
  CoupledAgreement (QPRLT1.ofBox e u) (QPRLT1.maskL e r) μ S ∧ ∀ s ≤ t, RouteFront R ω μ H s S

theorem ready_before (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (R : LocalRoute F par' γ L e r D u)
    (ht : t ≤ j) (hpar : F.par = QPConstEx.parT)
    (hA : Schedule (F.Pr γ ω)) (hA' : Schedule (F.Pr γ (QPRLT1.ofBox e u)))
    {I S : Finset (Fin L)}
    (hr : LiveBudget R ω μ H t S)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) t))
    (hi : I.Nonempty) (hic : I ⊆ clip L (I1OpStep.tC τ)) :
    let Z := (QUGCbStmt.runLD F par' γ L e r D u t).Y.st.part
    ∀ s ≤ t, ReadyAt (R.pre s) (QPT1Def.runT F par' γ L ω μ H s).Y Z I S
      (Z.meeting (clip L (I1OpStep.tB τ))) (Z.meeting (clip L (I1VCompose.tS τ))) ((F.P γ).a (t+2)) := by
  intro Z s hs
  induction s with
  | zero =>
    rw [R.start]
    exact ready_initial hL hw D u ht hpar hA hr.1 τ hi hic
  | succ s ih =>
    have hst : s ≤ t := by omega
    exact ready_next hw R (hs.trans ht)
      (hL.valid.a_mono.monotone (by omega : s+2 ≤ t+2)) (local_grows hw D u hs ht)
      (ready_pass (route_guard hL hw R ht hpar hA hA' (hr.2 s hst) τ hi hic hst)
        (ih hst))

theorem ready_retirement (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (R : LocalRoute F par' γ L e r D u)
    (ht : t ≤ j) (hpar : F.par = QPConstEx.parT)
    (hA : Schedule (F.Pr γ ω)) (hA' : Schedule (F.Pr γ (QPRLT1.ofBox e u)))
    {I S : Finset (Fin L)}
    (hr : LiveBudget R ω μ H t S)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) t))
    (hi : I.Nonempty) (hic : I ⊆ clip L (I1OpStep.tC τ)) :
    let Z := (QUGCbStmt.runLD F par' γ L e r D u t).Y.st.part
    ReadyAt (R.post t) (QRCLS.Wp F par' γ L ω μ H t) Z I S
      (Z.meeting (clip L (I1OpStep.tB τ))) (Z.meeting (clip L (I1VCompose.tS τ))) ((F.P γ).a (t+2)) :=
  ready_pass (route_guard hL hw R ht hpar hA hA' (hr.2 t le_rfl) τ hi hic le_rfl)
    (ready_before hL hw R ht hpar hA hA' hr τ hi hic t le_rfl)

end QATests
