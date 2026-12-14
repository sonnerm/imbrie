import imbrie.QAInsideExact

/-! # Recover the physical cover before weakening the localization rate

Use the already checked interior-mask lemmas of QAInsideExact. These are the
last two assembly steps of QAGaugeSafeDirect and QAInsideCriterion, stopping
at the cover so callers can choose the final probability estimate.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical NNReal
open ImbrieModel
open QAInside.Proof.QAGauge.BoxSafe

namespace AstraRadius

local notation "C₀" => QRPC.ConstRec.new
local notation "q₀" => QUConst.qStar
local notation "F₀" => (fun P => QXFinal3.F3g C₀ P q₀)
local notation "T₀" => (fun P => QXFinal3.T3g C₀ P q₀)

private theorem cover_of_rows (P : DisorderLaw)
    (hActual : ∀ γ, (F₀ P).InRange γ → QAInside.Proof.QULt.ClsStepB (T₀ P) (F₀ P) γ 0 4000 → Actual (T₀ P) (F₀ P) γ)
    (hLate : QFXrclsLate.TailLateLeaf P)
    (hRow : ∀ γ (hγ : (F₀ P).InRange γ),
      QAGauge.Box.Kept (F₀ P) γ (QPBXTCLink.cutYO (F₀ P) γ (2/3))
        (Plain (T₀ P) (F₀ P) γ (QAWide.geo (F₀ P) γ QRCI.iTop) (QUFin.Csg C₀ hγ) 2))
    (hC : QAInside.Proof.QFT2sGoal.CoreLeafKQ P)
    (hp : ∀ s, QAInside.Proof.QFStFrz.PadOpLeaf P s)
    (hf : QAInside.Proof.QFTyIR3.FormLeafC C₀ P)
    (hi : ∀ γ, (F₀ P).InRange γ → QAInside.Proof.QATests.FormalInterior C₀ P q₀ γ)
    (hrad : QAInside.Proof.QFTyITop.RadDLeaf C₀ P) : Nonempty (RemainingGEC P) := by
  have hT := fun γ (hγ : (F₀ P).InRange γ) => QAInside.Proof.QATests.clsTests P q₀ hγ
  have hF := fun γ (hγ : (F₀ P).InRange γ) =>
    QAInside.Proof.QATests.clsFormal_of_sample_interior P hγ ((QAInside.Proof.QATests.formalSample_iff P).mpr hf) (hi γ hγ)
  have hcC : QAInside.Proof.QFT2sGoal.ClsCoreLeaf P := fun γ hγ =>
    QAInside.Proof.QATests.clsCore_of_pt_formal P q₀ hγ (hC γ hγ) (hF γ hγ).1
  have ht := QAInside.Proof.QFStFrz.t2s_of_opLeaves P hcC (fun s γ hγ =>
    QAInside.Proof.QFStCls.clsPadOpC_of_pt C₀ s P q₀ γ hγ (hp s γ hγ) (hT γ hγ)) (fun s γ hγ => (hF γ hγ).2 s)
  refine ⟨?_⟩
  refine remainingGC_of_priceg C₀ (QUConst.condQ_qStarg (Crec := C₀) P).S_pos (fun γ hγ => hActual γ hγ (ht γ hγ)) ?_
    (QAInside.Proof.QULt.t2_rl_F3Lg P q₀ (by norm_num) (by norm_num) (by norm_num) ht)
    (QAInside.Proof.QFTyIAudit3.priceIg_of_leavesR3 (QAInside.Proof.QFStFrz.stripNeedC_of_op P hC (hp .L) (hp .R)) hf hrad)
  intro γ hγ
  refine bx hγ (select hγ QRCI.iTop (QPCodex.ledgOK_spg P hγ)
    (QAInside.Proof.QAGauge.Box.tri_of_anchor hγ QRM7.bsh_new QRCI.iTop ?_ (QFXrclsLate.thinAnchorR43_of_late P hγ (hLate γ hγ))) (ht γ hγ) ?_)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact trivial
  · intro L ω j i t hf τ hτ hne keep he
    exact plain_frozen (QPCodex.ledgOK_spg P hγ).D_nonneg (hRow γ hγ L ω j i t hf τ hτ hne keep he)

private theorem cover_small (P : DisorderLaw)
    (hu : QAShell.UniformSmall P) : Nonempty (RemainingGEC P) := by
  have hi : QAInside.Proof.QAInside.Inside := fun _ _ _ h => (of_decide_eq_true h).1
  have full : ∀ γ, (F₀ P).InRange γ →
      QAInside.Proof.QFT2sAuditR2.CollarStripPtSQ C₀ P q₀ QUConst.qStar.par1 γ :=
    fun _ hγ => QAInside.Proof.QAInside.point P q₀ hi hγ
  have sample : QAInside.Proof.QATests.FormalSample C₀ P := QAInside.Proof.QATests.sample_of_gap P (fun _ hγ _ _ _ _ _ _ _ hw _ _ =>
    QAInside.Proof.QAInside.formal P q₀ hi hγ hw _)
  have interior : ∀ γ, (F₀ P).InRange γ → QAInside.Proof.QATests.FormalInterior C₀ P q₀ γ :=
    fun _ hγ => QAInside.Proof.QAInside.interior P q₀ hγ hi
  have hc := QAInside.Proof.QAProtected.Prices.local_costs (QAInside.Proof.QFTyIR3.stripNeedC_of_SQ full) hu
  refine cover_of_rows P (fun _ hγ hl => QAInside.Proof.QAAligned.cover_guarded hγ hl)
    (QATail.tailLate P) ?_ ?_ ?_
    ((QAInside.Proof.QATests.formalSample_iff P).mp sample) interior
    (QAInside.Proof.QALastRadial.radD (QAInside.Proof.QFTyIR3.stripNeedC_of_SQ full)
      (QAInside.Proof.QAProtected.Local.other (QAInside.Proof.QFTyIR3.stripNeedC_of_SQ full) hc))
  · intro γ hγ
    have hs := QAInside.Proof.QFT2sAuditR2.collarStripPtS_of_SQ C₀ (full γ hγ)
    have hl := QAInside.Proof.QATests.t2s_of_pointwise P full sample interior γ hγ
    exact QAInside.Proof.QAAligned.direct_joint hγ _ hs hl (QAInside.Proof.QAAligned.pass_all hγ _ hs hl hu)
  · intro γ hγ L e r ω H μ j hW hK y t ht ht1 hy hop τ a _ _
    exact full γ hγ L e r ω H μ j hW hK y t ht ht1 hy hop τ a
  · intro s γ hγ
    refine QAInside.Proof.QATests.padOp_of_padSK P q₀ hγ ?_ 4000
    exact fun L e r ω H μ j hW hK y t ht ht1 hy hop τ a _ =>
      full γ hγ L e r ω H μ j hW hK y t ht ht1 hy hop τ a

/-- Raising the density certificate leaves the physical law unchanged. -/
theorem cover (P : DisorderLaw) :
    ∃ r : ℝ≥0, Nonempty (RemainingGEC (QAShell.inflate P r)) := by
  let M := max (PZ.c0 Birth.Stage.Cutoff.witness)
    (QAGauge.bumpPrice (AHMultiplier.residualBump Birth.Stage.Cutoff.witness))
  let t := min QAShell.ceiling (1 / (1+|M|))
  have ht : 0 < t := lt_min QAShell.ceiling_pos (by positivity)
  let b := Real.exp (-(QPConstEx.lamT + 3) * (QPConstEx.aT 1 : ℝ))
  let r := Real.toNNReal (b/t)
  have hr : b/t ≤ (max P.densityBound r : ℝ≥0) :=
    by
      have hx : (r:ℝ) ≤ (max P.densityBound r : ℝ≥0) := NNReal.coe_le_coe.mpr (le_max_right _ _)
      unfold r at hx ⊢
      rw [Real.coe_toNNReal _ (show 0 ≤ b/t by unfold b; positivity)] at hx
      exact hx
  have he : QPConstEx.τT (QAShell.inflate P r).densityBound ≤ t := by
    change b / (4 * (((max P.densityBound r : ℝ≥0) : ℝ) + 1)) ≤ t
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ ht).mp hr, mul_nonneg (NNReal.coe_nonneg (max P.densityBound r)) ht.le]
  refine ⟨r, cover_small (QAShell.inflate P r) ?_⟩
  intro C inst γ hγ
  have hs := QAShell.tiny (he.trans (min_le_left _ _)) hγ
  refine ⟨hs,?_⟩
  have hε : QPConstEx.epsOf γ ≤ QPConstEx.epsOf γ ^ QPConstEx.κT := by
    simpa only [Real.rpow_one] using hs.power (by norm_num [QPConstEx.κT] : QPConstEx.κT ≤ (1:ℝ))
  have hτ := hε.trans ((QAShell.root_tau hγ).trans (he.trans (min_le_right _ _)))
  have hM : M ≤ 1+|M| := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_left hM hs.pos.le).trans ((le_div_iff₀ (by positivity)).1 hτ)

end AstraRadius
