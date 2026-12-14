import imbrie.QATestsArmGuard
import imbrie.QATestsArmCore
import imbrie.QATestsBeyond
import imbrie.QATestsLiveRoute
import imbrie.QATestsLiveReserve
import imbrie.QATestsLiveSeed

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j s t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}

theorem ready_initial (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (D : Diag L) (u : QPT1Price.coords e → ℝ)
    (ht : t ≤ j) (hpar : F.par = QPConstEx.parT) (hA : Schedule (F.Pr γ ω))
    {I S : Finset (Fin L)}
    (hm : CoupledAgreement (QPRLT1.ofBox e u) (QPRLT1.maskL e r) μ S)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1) t))
    (hi : I.Nonempty) (hic : I ⊆ clip L (I1OpStep.tC τ)) :
    let Z := (QUGCbStmt.runLD F par' γ L e r D u t).Y.st.part
    ReadyAt (QUGCbStmt.runLD F par' γ L e r D u 0).Y (QPT1Def.runT F par' γ L ω μ H 0).Y Z I S
      (Z.meeting (clip L (I1OpStep.tB τ))) (Z.meeting (clip L (I1VCompose.tS τ))) ((F.P γ).a (t+2)) := by
  intro Z q hn he hs
  let X := (QUGCbStmt.runLD F par' γ L e r D u 0).Y
  have hR := (QUSur.runM_loc hL hw D u 0 (by omega)).roster
  by_cases hd : (F.P γ).a (t+2) ≤ (X.st.pend.entry q).grade
  · have h2 : 2 ≤ (F.P γ).a 1 := by
      have he : (F.P γ).a = QPConstEx.aT := hA.2.2.1
      rw [he,QPConstEx.aT_one]
      decide
    have hg := h2.trans ((hL.valid.a_mono.monotone (by omega : 1 ≤ t+2)).trans hd)
    have ha := active_seed (F.Pr γ (QPRLT1.ofBox e u)) (F.Pr γ ω) (F.n γ)
      (QPRLT1.maskL e r) μ (QPRLT1.ofBox e u) ω (F.plus L) h2 hm q hn hs hg
    rw [← he]
    exact ⟨Or.inl ⟨hd,ha⟩,fun _ => ⟨_,Finset.Subset.refl _,(hR.st.pendBk q).1,ha⟩⟩
  refine ⟨?_,fun h => False.elim (hd h)⟩
  have hsub : I ⊆ X.st.part.phys (X.st.pend.entry q).base := he.symm.subset.trans (hR.p2.sub q)
  refine prepared_low (local_grows hw D u (Nat.zero_le _) ht)
    (guard_marks hL hw D u ht hpar hA τ hi hic) (hR.st.pendBk q) hsub ?_ (not_le.mp hd)
  rw [← he]
  have hh := hR.p3.reach q
  have hsize : (QPT1Def.WT F par' γ (QPRLT1.ofBox e u)).P.s = 3 := hL.sched.s
  rw [hsize] at hh
  exact (Nat.le_add_right _ _).trans hh

variable {D : Diag L} {u : QPT1Price.coords e → ℝ}

theorem ready_next (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (R : LocalRoute F par' γ L e r D u)
    (hs : s+1 ≤ j) {Z : Partition L} {I S : Finset (Fin L)}
    {T G : Finset (Fin Z.n)} {b : ℕ}
    (hb : (F.P γ).a (s+2) ≤ b) (hr : (QUGCbStmt.runLD F par' γ L e r D u (s+1)).Y.st.part.Refines Z)
    (hp : ReadyAt (R.post s) (QRCLS.Wp F par' γ L ω μ H s) Z I S T G b) :
    ReadyAt (R.pre (s+1)) (QPT1Def.runT F par' γ L ω μ H (s+1)).Y Z I S T G b := by
  let V := QPT1Def.runT F par' γ L ω μ H s
  let R' := I1OpStep.cc (I1OpStep.commitBs (cfg (QPT1Def.WT F par' γ ω).par V.Y.st.k) V.F (I1OpRun.birthsAt H s))
  have hk : (QRCLS.Wp F par' γ L ω μ H s).st.k = s+1 := (QRCLS.runT_kF hw s).1
  have hb' : (F.Pr γ ω).b (QRCLS.Wp F par' γ L ω μ H s).st.k ≤ b := by rw [hk]; exact hb
  have hW : (R.post s).st.part.Refines (R.step s).part := by
    change (R.pre s).st.part.Refines (R.step s).part
    rw [route_part,route_step_part]
    exact QUSur.coarsen_loc hw D u (by omega : s ≤ j)
  have hX : (R.step s).part.Refines Z := by rw [route_step_part]; exact hr
  have hY : (R.step s).part.Refines (QRCLS.Sd F par' γ L ω μ H s).part := by
    rw [route_step_part]
    exact strong_refines hw D u hs
  change ReadyAt (FH.stripW (R.pre (s+1))) _ Z I S T G b
  rw [R.succ]
  exact ready_strong (R.step s) (F.Pr γ ω) (F.D L) R' (I1OpRun.birthsAt H s) hb'
    hW hX (fun _ => rfl) hp hY (witness_refines_succ hw s)

end QATests
