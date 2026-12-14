import imbrie.QAGaugeWindowBuild
import imbrie.QAGaugeWindowMajorStep
import imbrie.QAGaugeWindowSize
import imbrie.QAGaugeWindowSoft

/-! # Weak half of a comparison step on nested windows -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX


namespace QADual
variable {L : ℕ} {κ : Type} {T : QUNv.TwoRun L} {N : ℕ} {A u : ℕ → ℝ} {b : CD.Key}
  {ε : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}

def CrowdHere (par : I1FRun.Params) (p : Params) (w : I1WRun.WSt L) (V : Finset (Fin L)) : Prop :=
  QAGauge.Major V w.Y p.Γ → ∀ a : QULocNF.AccN p w.Y.st (QUNv.lF p w.Y), Weak.Crowded p w.Y.st a.1.1 →
    w.Y.st.part.phys (QULocNF.tbN p w.Y.st (QUNv.lF p w.Y) a) ⊆ V →
    ‖QAGauge.rawShell (I1WTRun.compPrimT par p w.F w.gt w.Y.st) a‖ ≤ QAGauge.radius a

theorem weak {K V : Finset (Fin L)} {M : ℝ} (ok : T.OK N) (hP : T.W.P.Valid)
    (hn : QAGauge.NonnegWeights T.Y0) (heq : T.W'.P.Γ = T.W.P.Γ)
    (hψA : QFEcSplit.PsiPD T.par.ψ) (hϑA : ∀ s, 0 ≤ T.W.ϑ s ∧ T.W.ϑ s ≤ 1)

    (hψ : QFEcSplit.PsiPD T.par'.ψ) (hϑ : ∀ s, 0 ≤ T.W'.ϑ s ∧ T.W'.ϑ s ≤ 1)
    (hd : ∀ c, 0 ≤ dv c) (hA : ∀ j < N, 0 ≤ A j ∧ u (j+1) ≤ u j)
    {j : ℕ} (hj : j < N) {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}
    (hc : CrowdHere T.par T.W.P (T.rA j) V) (hv : V ⊆ K)
    (hm : QAGauge.Major K (T.rA j).Y T.W.P.Γ)
    (he : QAGauge.Monitor K (A j) ε (u j) S φ dv ((QAGauge.rateLedger T A u ε φ).a j) e)
    (h : QAGauge.SoftData T j e ok hj V (A j) M ε (u (j+1)) S φ dv) :
    QAGauge.Major V (T.zA j) T.W.P.Γ ∧
    QAGauge.Monitor V M ε (u (j+1)) S φ dv ((QAGauge.rateLedger T A u ε φ).z j)
      (QUNv.passIsoN (QUNv.TwoRun.ctx ok j hj e) (T.πA j) (T.πB j)) := by
  obtain ⟨δ,θ,Γ,hδ,hr,hs,hres,hpoint⟩ := h
  let C := QUNv.TwoRun.ctx ok j hj e
  have hg : 0 ≤ T.W.P.Γ := Real.rpow_nonneg hP.ε_pos.le _
  have hmv := hm.mono hg le_rfl hv
  have hw0 := QAGauge.NonnegWeights.run (T := T) hn hP j
  obtain ⟨hmain,cr,hl,hw⟩ := QAGauge.MotionTest.letters C (T.πA j) (T.πB j) hP heq hw0
    (fun a ha hx => hc hmv a hx ha) hpoint hr
  constructor
  · refine hmv.pass (P := T.W.P) (π := T.πA j) hg (fun i =>
      QFEcSplit.norm_splitT_le hψA (T.rA j).Y.st (T.rA j).F (T.rA j).gt
        ((QFEcSplit.gateAll_rA T hϑA j).range _) ((T.rA j).Y.st.ord.entry i).op)
      (ok.okA j hj).bb (ok.okA j hj).book ?_
    exact ⟨hmain,fun i hi hv' => (hres i hi hv').2⟩
  · have hlarge := hm.mono hg hpoint.ratio hv
    have hres' : QAGauge.smallResidual T j e V (A j + δ) ε (u (j+1)) Γ S φ dv := by
      intro i hi hi'
      have hseed := hres i hi hi'
      exact ⟨hseed.1,hseed.2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hg hpoint.ratio _) (abs_nonneg _))⟩
    have hsd := QAGauge.prepare_two (Γ := Γ) ok hj hψA hϑA hψ hϑ he hv (hA j hj).1 hr.pos hr.eps hd (hA j hj).2
      hδ hs ⟨hlarge.ord,hlarge.pend⟩ hres'
    have hb := QAGauge.build_fresh C (T.πA j) (T.πB j) hr hd hsd hl hw (ok.okA j hj).bb
    exact he.fresh C (T.πA j) (T.πB j) (hA j hj).1 ((le_add_of_nonneg_right hδ).trans hr.le)
      hr.pos hr.eps (hA j hj).2 hd hv hb

end QADual
