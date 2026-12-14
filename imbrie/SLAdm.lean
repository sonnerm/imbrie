import imbrie.SLRun
import imbrie.SKAdm

/-! # SL · the admission bound at the rule's window (`SK.norm_A_le_tS_ruleRun`) at `PSJ`

The extra hypotheses of `SK.norm_A_le_tS_ruleRun` beyond those of `ruleRunS_inv` hold at the legal
parameters: `Ksh χ ≤ K_sh` (equality), the margin `3 + 3/4 ≤ 63/16`, `ε ≤ δ_aux`,
`τ_0^{−3}·2ε² = 16 ε² ≤ 1`, `0 < τ_0 = 1/2 ≤ 1` (`adm_hyps`). Hence along the rule's run at
`withRq bp PSJ ω o` every shell of every crowded record satisfies `‖A_t‖ ≤ S_t`
(`legal_norm_A_le_tS`), and a crowded record whose shells pass the length screen is admitted
(`legal_admitted`). With `legal_isLong_iff`: no crowded record is refused (`legal_not_isLong`). -/

open scoped Classical Matrix.Norms.L2Operator

namespace PX.SL

open MBL ImbrieModel PX.RS PX.RP PX.RT

theorem εS_le_eighth : εS ≤ 1 / 8 :=
  (min_le_left _ _).trans (δS_le_θS.trans (θS_le.trans (by unfold RunInst.θ0; norm_num)))

/-- The hypotheses of `SK.norm_A_le_tS_ruleRun` that are not those of `ruleRunS_inv`. -/
theorem adm_hyps :
    0 < nSJ.τ0 ∧ nSJ.τ0 ≤ 1 ∧ PZ.Ksh PSJ.χ ≤ PSJ.Ksh ∧
      3 + 3 * PSJ.κ ≤ (PSJ.B - 1) * (1 - PSJ.β) ∧ PSJ.ε ≤ PSJ.δaux ∧
      (nSJ.τ0⁻¹) ^ 3 * (2 * PSJ.ε ^ 2) ≤ 1 := by
  have h0 := εS_pos
  have h1 := εS_le_eighth
  refine ⟨by norm_num [nSJ, nS], by norm_num [nSJ, nS], le_rfl, ?_, min_le_left _ _, ?_⟩
  · show 3 + 3 * (1 / 4 : ℝ) ≤ ((64 : ℝ) - 1) * (1 - 15 / 16); norm_num
  · show ((1 / 2 : ℝ)⁻¹) ^ 3 * (2 * εS ^ 2) ≤ 1
    have hsq : εS ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := sq_le_sq' (by linarith) h1
    norm_num
    linarith

/-- **`‖A_t‖ ≤ S_t` for every shell of every crowded record along the rule's run** at the legal
parameters (`SK.norm_A_le_tS_ruleRun` instantiated). -/
theorem legal_norm_A_le_tS (bp : BoxPar) (ω : Disorder) (hω : AJGood.UnitBox ω) {o : ℤ}
    {L : ℕ} (plus : Config L) (D : Diag L) (j : ℕ)
    (i : (SH.runX (withRq bp PSJ ω o) parS D (ruleGate bp (withRq bp PSJ ω o) ω o) nSJ ω o
      plus j).st.ord.idx)
    (hc : Weak.Crowded (withRq bp PSJ ω o)
      (SH.runX (withRq bp PSJ ω o) parS D (ruleGate bp (withRq bp PSJ ω o) ω o) nSJ ω o
        plus j).st i)
    (t : ShellIx (SH.runX (withRq bp PSJ ω o) parS D (ruleGate bp (withRq bp PSJ ω o) ω o) nSJ
      ω o plus j).st.aIdx)
    (ht : t ∈ Weak.shells (SH.runX (withRq bp PSJ ω o) parS D
      (ruleGate bp (withRq bp PSJ ω o) ω o) nSJ ω o plus j).st i) :
    ‖Weak.A (withRq bp PSJ ω o) (SH.runX (withRq bp PSJ ω o) parS D
        (ruleGate bp (withRq bp PSJ ω o) ω o) nSJ ω o plus j).st i t‖ ≤
      Weak.tS (withRq bp PSJ ω o) (SH.runX (withRq bp PSJ ω o) parS D
        (ruleGate bp (withRq bp PSJ ω o) ω o) nSJ ω o plus j).st i t := by
  have h := legal_params ω hω
  have hH := SJ.withRq_hyp bp PSJ ω o h.1
  obtain ⟨hτ, hτ1, hK, hm, hεδ, hsm⟩ := adm_hyps
  exact SK.norm_A_le_tS_ruleRun D _ bp θS KS h.2.1 (SJ.withRq_small bp PSJ ω o h.2.2.1)
    (SJ.withRq_compat bp PSJ ω o h.2.2.2.1) hω hH.sched (SB.start_inv hH) hτ hτ1 hK hm hεδ hsm
    j i hc t ht

/-- **No record is refused** along the rule's run at the legal parameters: by `legal_isLong_iff`
refusal needs a crowded record with a shell failing the norm half, which `legal_norm_A_le_tS`
excludes. So `short = sel` at every step. -/
theorem legal_not_isLong (bp : BoxPar) (ω : Disorder) (hω : AJGood.UnitBox ω) {o : ℤ} {L : ℕ}
    (plus : Config L) (D : Diag L) (j : ℕ)
    (i : (SH.runX (withRq bp PSJ ω o) parS D (ruleGate bp (withRq bp PSJ ω o) ω o) nSJ ω o
      plus j).st.ord.idx) :
    ¬ Weak.IsLong (withRq bp PSJ ω o) (SH.runX (withRq bp PSJ ω o) parS D
      (ruleGate bp (withRq bp PSJ ω o) ω o) nSJ ω o plus j).st i := by
  rw [legal_isLong_iff bp ω hω plus D j i]
  rintro ⟨hc, t, ht, hn⟩
  exact hn (legal_norm_A_le_tS bp ω hω plus D j i hc t ht)

end PX.SL
