import imbrie.QATestsLiveClocks
import imbrie.QATestsArmClose
import imbrie.QATestsSplitCopy
import imbrie.QATestsFirstBranches
import imbrie.QATestsSubcopy

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}
    {D : Diag L} {u : QPT1Price.coords e → ℝ}

/-- A live release can be copied by one or two ordinary records. When it is
inside the retiring guard, even the smaller reserve gives the whole cell
in the next partition. -/
theorem resolve_ready (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (D : Diag L) (u : QPT1Price.coords e → ℝ)
    (ht : t+1 ≤ j) (hpar : F.par = QPConstEx.parT) (hA : Schedule (F.Pr γ ω))
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) t)) {I : Finset (Fin L)}
    (hn : I.Nonempty) (hi : I ⊆ clip L (I1OpStep.tC τ)) {d : ℕ} (hd : (F.P γ).a (t+2) ≤ d)
    {W : Partition L} (hw' : W = (QUGCbStmt.runLD F par' γ L e r D u t).Y.st.part) {B : Finset (Fin W.n)} :
    let Z := (QUGCbStmt.runLD F par' γ L e r D u t).Y.st.part
    let X := (QUGCbStmt.runLD F par' γ L e r D u (t+1)).Y.st.part
    let Y := (QPT1Def.runT F par' γ L ω μ H (t+1)).Y.st
    Ready W (QRCLS.Wp F par' γ L ω μ H t) Z I
      (Z.meeting (clip L (I1OpStep.tB τ))) (Z.meeting (clip L (I1VCompose.tS τ)))
      ((F.P γ).a (t+2)) d B →
    Pieces X Y ((F.P γ).a (t+2)) d (W.rebook X B) := by
  subst W
  intro Z X Y h
  have ht' : t ≤ j := by omega
  have hx : X.Refines Y.part := pre_refines hw D u ht
  let G := Z.meeting (clip L (I1VCompose.tS τ))
  have hc : Z.phys G ⊆ clip L (I1VCompose.tS τ) := guard_cell_closed hw D u ht' τ
  by_cases hsub : B ⊆ G
  · obtain ⟨K,hk,hne,ha⟩ := h.2 hd
    apply exact_split_rebook hx
    intro k hdk
    have he : Z.rebook Y.part K = Z.rebook Y.part B :=
      meeting_eq_guard hw τ (Z.phys_nonempty hne) (Z.phys_mono hk) ((Z.phys_mono hsub).trans hc)
    rw [←he]
    exact ordinary_at_retirement hL hw le_rfl (hd.trans hdk) τ hi (ha k hdk)
  rcases h.1 with ⟨-,ha⟩ | hm
  · apply exact_split_rebook hx
    intro k hk
    exact ordinary_at_retirement hL hw le_rfl (hd.trans hk) τ hi (ha k hk)
  obtain ⟨hne,hit,-,htg,hg,-⟩ := guard_marks hL hw D u ht' hpar hA τ hn hi
  apply pieces_post t
  refine balance_close (at_release_self hm) (zones_cover hne (hit.trans htg) hg)
    hsub (QRCLS.Sd F par' γ L ω μ H t) (strong_refines hw D u ht)
    (witness_refines_succ hw t) ?_
  intro x hx
  exact hc.trans (collapsed_local hw D u ht' τ x (hc hx))

theorem live_release (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (R : LocalRoute F par' γ L e r D u)
    (ht : t+1 ≤ j) (hpar : F.par = QPConstEx.parT)
    (hA : Schedule (F.Pr γ ω)) (hA' : Schedule (F.Pr γ (QPRLT1.ofBox e u)))
    {S : Finset (Fin L)} (hr : LiveBudget R ω μ H t S) :
    let Z := R.post t
    let X := (R.step t).part
    let Y := (QPT1Def.runT F par' γ L ω μ H (t+1)).Y.st
    ∀ q, (R.step t).rel q = true → (Z.st.pend.entry q).op ≠ 0 →
      Z.st.part.phys (Z.st.pend.entry q).base ⊆ S →
      Pieces X Y ((F.P γ).a (t+2)) (Z.st.pend.entry q).grade
        (Z.st.part.rebook X (Z.st.pend.entry q).base) := by
  intro Z X Y q hq hn hb
  let P := F.Pr γ (QPRLT1.ofBox e u)
  have hrel : (decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) &&
      I1OpStep.sRet Z (I1OpRun.birthsAt (QPRLT1.decH r.1) t) (Z.orig q)) = true := hq
  have hk : Z.st.k = t+1 := route_clock R t
  rw [Bool.and_eq_true,decide_eq_true_iff,hk,I1OpStep.sRet,decide_eq_true_iff] at hrel
  obtain ⟨hd,-,τ,hi⟩ := hrel
  have ht' : t ≤ j := by omega
  have hg := route_gate hL hw R ht' hA hA'
  have hR : GF.Roster P Z :=
    GF.roster_cpassC P (R.pre t) (R.prim t) (I1JPass.IsLongF P (R.pre t).st) hg.valid hg.roster
  have hI := (hR.p2.ival q).2
  have h := ready_retirement hL hw R ht' hpar hA hA' hr τ hI hi q hn rfl hb
  have he : X = (QUGCbStmt.runLD F par' γ L e r D u (t+1)).Y.st.part := route_step_part R t
  rw [he]
  exact resolve_ready hL hw D u ht hpar hA τ hI hi hd
    (W := Z.st.part) (route_part R t) h

end QATests
