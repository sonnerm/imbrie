import imbrie.QATestsCopies
import imbrie.QATestsLiveResolve

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}
    {D : Diag L} {u : QPT1Price.coords e → ℝ}

theorem live_next (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (R : LocalRoute F par' γ L e r D u)
    (ht : t+1 ≤ j) (hpar : F.par = QPConstEx.parT)
    (hA : Schedule (F.Pr γ ω)) (hA' : Schedule (F.Pr γ (QPRLT1.ofBox e u)))
    {S : Finset (Fin L)} (hr : LiveBudget R ω μ H t S) :
    RouteFront R ω μ H (t+1) S := by
  have hp := route_pass hL hw R (by omega : t ≤ j) hA hA' (hr.2 t le_rfl)
  let g := QRCLS.Sd F par' γ L ω μ H t
  have hx : (R.step t).part.Refines g.part := by
    rw [route_step_part]
    exact strong_refines hw D u ht
  have hy : (QRCLS.Wp F par' γ L ω μ H t).st.part.Refines g.part := witness_refines_succ hw t
  unfold RouteFront
  rw [route_next]
  exact ⟨live_piece_step (R.step t) g hx hy hp.ord (live_release hL hw R ht hpar hA hA' hr),
    live_copies_out (R.step t) g hx hy hp.pos (assigned_one hw t),
    live_pads_step (R.step t) g hx hy hp.pad⟩

theorem live_all (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (R : LocalRoute F par' γ L e r D u)
    (ht : t ≤ j) (hpar : F.par = QPConstEx.parT)
    (hA : Schedule (F.Pr γ ω)) (hA' : Schedule (F.Pr γ (QPRLT1.ofBox e u)))
    {S : Finset (Fin L)} (hm : CoupledAgreement (QPRLT1.ofBox e u) (QPRLT1.maskL e r) μ S) :
    LiveFrontier ((F.P γ).a (t+2)) (R.post t).st (QRCLS.Wp F par' γ L ω μ H t).st S := by
  apply route_pass hL hw R ht hA hA'
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero =>
      have h1 : 2 ≤ (F.Pr γ ω).a 1 := by rw [hA.2.2.1]; decide
      unfold RouteFront
      rw [R.start]
      exact ⟨live_initial (F.Pr γ (QPRLT1.ofBox e u)) (F.n γ) (QPRLT1.maskL e r) (QPRLT1.ofBox e u) (F.plus L)
        (F.Pr γ ω) (F.n γ) ω μ (F.plus L) h1 rfl hm,
        live_copies_initial (F.Pr γ (QPRLT1.ofBox e u)) (F.n γ) (QPRLT1.maskL e r) (QPRLT1.ofBox e u) (F.plus L)
          (F.Pr γ ω) (F.n γ) ω μ (F.plus L) rfl hm,
        live_pads_initial (F.Pr γ (QPRLT1.ofBox e u)) (F.n γ) (QPRLT1.maskL e r) (QPRLT1.ofBox e u) (F.plus L)
          (F.Pr γ ω) (F.n γ) ω μ (F.plus L) h1 rfl hm⟩
    | succ t =>
      exact live_next hL hw R ht hpar hA hA' ⟨hm,fun s hs => ih s (by omega) (by omega)⟩

end QATests
