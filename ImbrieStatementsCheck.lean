import ImbrieStatements
import imbrie.UniformLaw
import imbrie.AstraLmLIOM
import imbrie.QAInsideMain

/-!
# Verification for uniform disorder

The distribution and Hamiltonian agree by definition with the original model
at `ImbrieModel.uniformLaw`. We translate its bounds into real probabilities,
keeping the same gap assumption, unitaries and decay rates.

The exported theorems hide the coupling threshold under an existential
quantifier. We keep it visible through the last steps of AstraRadiusCover,
QPConstExFam and AstraRadius. Both conclusions use the same radius estimate.
-/

set_option autoImplicit false
noncomputable section

namespace ImbrieStatements.Check

open ImbrieModel (uniformLaw)
open MeasureTheory

theorem law_eq : μ = ImbrieModel.law uniformLaw := rfl

theorem hamiltonian_eq (γ : ℝ) (o : ℤ) (L : ℕ) (ω : Sample) :
    chain γ o L ω = ImbrieModel.boxHam γ ω o L := rfl

/-- The original bounds use extended nonnegative reals. A negative right
side becomes zero when converted with `ENNReal.ofReal`. -/
private theorem prob_le_iff (event : Set Sample) (b : ℝ) :
    Pr event ≤ max 0 b ↔ μ event ≤ ENNReal.ofReal b := by
  change (μ event).toReal ≤ max 0 b ↔ _
  rw [← ENNReal.toReal_le_toReal (measure_ne_top μ event) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal', max_comm]

theorem lla_eq (γ ν C : ℝ) : LLA γ ν C = ImbrieModel.LLA uniformLaw γ ν C := by
  simp only [LLA, prob_le_iff]
  rfl

private def copyLm {γ : ℝ}
    (w : MBL.LmLIOMWitness (ImbrieModel.law uniformLaw) (ImbrieModel.hamiltonian γ)) :
    LmLIOMWitness (chain γ 0) where
  ξ := w.ξ
  ξ_pos := w.ξ_pos
  U := w.U
  cap := w.cap
  cap_nonneg := w.cap_nonneg
  cap_measurable := w.cap_measurable
  conserved := w.conserved
  spatial := w.spatial
  momentBound := w.momentBound
  momentBound_nonneg := w.momentBound_nonneg
  log_integrable := w.log_integrable
  log_moment := w.log_moment

section Construction

open scoped NNReal Classical
open ImbrieModel
open QAInside.Proof.QAGauge.BoxSafe

local notation "C₀" => QRPC.ConstRec.new
local notation "q₀" => QUConst.qStar
local notation "F₀" => (fun P => QXFinal3.F3g C₀ P q₀)
local notation "T₀" => (fun P => QXFinal3.T3g C₀ P q₀)

/-- Use the density upper bound from AstraRadius.cover. Only the certificate
changes. The measure and random Hamiltonians stay the same. -/
private def raised : DisorderLaw :=
  let χ := Birth.Stage.Cutoff.witness
  let M := max (PZ.c0 χ) (QAGauge.bumpPrice (AHMultiplier.residualBump χ))
  let t := min QAShell.ceiling (1 / (1 + |M|))
  QAShell.inflate uniformLaw (QPConstEx.E26 / t).toNNReal

/-! ### Match the explicit constants with the proof -/

theorem lambda_eq : Coupling.lambda = QPConstEx.lamT := rfl

private theorem scale_eq : Coupling.scale = QPConstEx.aT := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [Coupling.scale, QPConstEx.aT_succ_succ, ih]

private theorem sum_eq : Coupling.scaleSum = QPConstEx.ΛT := by
  unfold Coupling.scaleSum
  rw [scale_eq]
  rfl

private theorem loss_eq : Coupling.loss = QPConstEx.CinvtT * QPConstEx.ΛT := by
  unfold Coupling.loss
  rw [sum_eq]
  rfl

private theorem delta_eq : Coupling.δ = QPConstEx.δT := by
  unfold Coupling.δ
  rw [loss_eq]
  rfl

private theorem rho_eq : Coupling.ρ = raised.densityBound := by
  unfold Coupling.ρ
  rw [delta_eq]
  rfl

private theorem basic_eq : Coupling.basic = QPConstEx.εb raised.densityBound := by
  unfold Coupling.basic Coupling.τ
  rw [delta_eq, loss_eq, rho_eq]
  rfl

private theorem extra_eq : Coupling.extra = QXFinal3.εX3g C₀ raised q₀ := by
  unfold Coupling.extra Coupling.typeI Coupling.typeII Coupling.rate Coupling.τ
  rw [loss_eq, rho_eq]
  rfl

theorem fixed_eq : Coupling.γfixed = (F₀ raised).γb := by
  unfold Coupling.γfixed Coupling.initial
  rw [basic_eq, extra_eq, rho_eq]
  rfl

/-- Exact agreement with the gap exponent used by QPConstEx.gap_cutoff. -/
theorem cutoff_eq (ν C : ℝ) :
    γ₀ ν C = min (F₀ raised).γb (Real.exp (-(162 * QPConstEx.Lg ν (max C 1)))) / 2 := by
  unfold γ₀ QPConstEx.Lg QPConstEx.κBT QPConstEx.κT QPConstEx.CcmpT
  rw [fixed_eq, lambda_eq]
  push_cast
  ring_nf

theorem cutoff_pos (ν C : ℝ) : 0 < γ₀ ν C := by
  rw [cutoff_eq]
  have hx := QXFinal3.εX3g_pos (C := C₀) raised q₀
    (QUConst.condQ_qStarg (Crec := C₀) raised).S_pos
  exact half_pos (lt_min (QPConstEx.FTc_γb_pos _ (QXFinal.FX_pos hx)) (Real.exp_pos _))

/-! ### Size of the bound

The count in the Type I estimate alone forces a very small cutoff.
This upper bound describes the proof's range. It does not locate a
physical transition.
-/

open Real Coupling in
private theorem typeI_small : Coupling.typeI ^ (162 : ℝ) < exp (-(10 ^ 30)) := by
  have history_nonneg : 0 ≤ history := by
    have hq : (17 / 10 : ℝ) ^ (1 - (13 / 10 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hd := sub_pos.mpr hq
    unfold history A q p G
    positivity
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hcost : 4000 ≤ 720 / log 2 ^ 6 := by
    rw [le_div_iff₀ (by positivity)]
    have h := pow_le_pow_left₀ h₂.le (show log 2 ≤ 3 / 4 by linarith [log_two_lt_d9]) 6
    linarith
  have hhist := mul_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) history_nonneg
  have hρ := log_nonneg (le_max_left 1 (2 * (Coupling.ρ : ℝ)))
  have hlam : 0 < Coupling.lambda := QPConstEx.lamT_pos
  unfold typeI
  rw [← exp_mul, exp_lt_exp]
  norm_num [G, Coupling.κ, q]
  linarith only [h₂, hcost, hhist, hρ, hlam, log_pos (by norm_num : (1 : ℝ) < 12)]

/-- An upper bound on the cutoff, independent of the LLA parameters. -/
theorem cutoff_size (ν C : ℝ) : γ₀ ν C < Real.exp (-(10 ^ 30)) := by
  have hx : 0 < Coupling.extra := by
    rw [extra_eq]
    exact QXFinal3.εX3g_pos (C := C₀) raised q₀ (QUConst.condQ_qStarg (Crec := C₀) raised).S_pos
  have hi : 0 < Coupling.initial := QPConstEx.e26_pos Coupling.ρ
  have hu : min Coupling.initial Coupling.extra ≤ Coupling.typeI :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hf : Coupling.γfixed < Real.exp (-(10 ^ 30)) :=
    lt_of_le_of_lt (min_le_right _ _) ((Real.rpow_le_rpow (lt_min hi hx).le hu
      (by norm_num : (0 : ℝ) ≤ 162)).trans_lt typeI_small)
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    ((div_lt_iff₀ zero_lt_two).mpr (by linarith [Real.exp_pos (-(10 ^ 30))]))

/-! ### Keep track of the cutoff in AstraRadiusCover

The cover there is packaged as `Nonempty`, which hides its `εx` field.
Retain that field when applying the same lemmas about the physical sample.
-/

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
    (hrad : QAInside.Proof.QFTyITop.RadDLeaf C₀ P) : ∃ h : RemainingGEC P, h.εx = QXFinal3.εX3g C₀ P q₀ := by
  have hT := fun γ (hγ : (F₀ P).InRange γ) => QAInside.Proof.QATests.clsTests P q₀ hγ
  have hF := fun γ (hγ : (F₀ P).InRange γ) =>
    QAInside.Proof.QATests.clsFormal_of_sample_interior P hγ ((QAInside.Proof.QATests.formalSample_iff P).mpr hf) (hi γ hγ)
  have hcC : QAInside.Proof.QFT2sGoal.ClsCoreLeaf P := fun γ hγ =>
    QAInside.Proof.QATests.clsCore_of_pt_formal P q₀ hγ (hC γ hγ) (hF γ hγ).1
  have ht := QAInside.Proof.QFStFrz.t2s_of_opLeaves P hcC (fun s γ hγ =>
    QAInside.Proof.QFStCls.clsPadOpC_of_pt C₀ s P q₀ γ hγ (hp s γ hγ) (hT γ hγ)) (fun s γ hγ => (hF γ hγ).2 s)
  refine ⟨remainingGC_of_priceg C₀ (QUConst.condQ_qStarg (Crec := C₀) P).S_pos (fun γ hγ => hActual γ hγ (ht γ hγ)) ?_
    (QAInside.Proof.QULt.t2_rl_F3Lg P q₀ (by norm_num) (by norm_num) (by norm_num) ht)
    (QAInside.Proof.QFTyIAudit3.priceIg_of_leavesR3 (QAInside.Proof.QFStFrz.stripNeedC_of_op P hC (hp .L) (hp .R)) hf hrad), rfl⟩
  intro γ hγ
  refine bx hγ (select hγ QRCI.iTop (QPCodex.ledgOK_spg P hγ)
    (QAInside.Proof.QAGauge.Box.tri_of_anchor hγ QRM7.bsh_new QRCI.iTop ?_ (QFXrclsLate.thinAnchorR43_of_late P hγ (hLate γ hγ))) (ht γ hγ) ?_)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact trivial
  · intro L ω j i t hf τ hτ hne keep he
    exact plain_frozen (QPCodex.ledgOK_spg P hγ).D_nonneg (hRow γ hγ L ω j i t hf τ hτ hne keep he)

private theorem cover_small (P : DisorderLaw)
    (hu : QAShell.UniformSmall P) : ∃ h : RemainingGEC P, h.εx = QXFinal3.εX3g C₀ P q₀ := by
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

private theorem cover : ∃ h : RemainingGEC raised, h.εx = QXFinal3.εX3g C₀ raised q₀ := by
  let P := uniformLaw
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
  refine cover_small (QAShell.inflate P r) ?_
  intro C inst γ hγ
  have hs := QAShell.tiny (he.trans (min_le_left _ _)) hγ
  refine ⟨hs,?_⟩
  have hε : QPConstEx.epsOf γ ≤ QPConstEx.epsOf γ ^ QPConstEx.κT := by
    simpa only [Real.rpow_one] using hs.power (by norm_num [QPConstEx.κT] : QPConstEx.κT ≤ (1:ℝ))
  have hτ := hε.trans ((QAShell.root_tau hγ).trans (he.trans (min_le_right _ _)))
  have hM : M ≤ 1+|M| := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_left hM hs.pos.le).trans ((le_div_iff₀ (by positivity)).1 hτ)

/-! ### The two restrictions on the coupling -/

open QPConstEx in
private theorem gap_at {ν C γ : ℝ} (hν : 0 < ν) (hC : 1 ≤ C) (hγ0 : 0 < |γ|)
    (hγ : |γ| < Real.exp (-(162 * Lg ν C))) :
    QPLadder.GapIneq (FT raised.densityBound) lamT ν C γ := by
  intro k n hn
  have hε0 := epsOf_pos hγ0
  -- `log ε = log|γ|/162 ≤ −L_g`
  have hlogε : Real.log (epsOf γ) ≤ -Lg ν C := by
    unfold epsOf
    rw [Real.log_rpow hγ0]
    have h1 : Real.log |γ| < -(162 * Lg ν C) := by
      rw [← Real.exp_log hγ0] at hγ
      exact Real.exp_lt_exp.1 hγ
    have : (162 : ℝ)⁻¹ * Real.log |γ| ≤ (162 : ℝ)⁻¹ * -(162 * Lg ν C) := by
      apply mul_le_mul_of_nonneg_left h1.le (by norm_num)
    linarith
  have hνκ : 0 < ν * κBT := mul_pos hν κBT_pos
  have hlog : ν * ((434935 : ℝ) + 1) + ν * κBT * Real.log (epsOf γ) + (CcmpT : ℝ) * Real.log C +
      lamT + Real.log 6 ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hlogε hνκ.le
    have e : ν * κBT * -Lg ν C =
        -(ν * ((434935 : ℝ) + 1) + (CcmpT : ℝ) * Real.log C + lamT + Real.log 6) := by
      unfold Lg
      field_simp [κBT_pos.ne']
    linarith
  have ha : 1 ≤ aT (k + 1) := le_trans (by norm_num) (aT_ge k)
  exact gap_bound (by norm_num) hν hC hε0 hlog (aT (k + 1)) ha n hn

open AstraRadius

open MBL in
private theorem radius_zero (P : DisorderLaw) (A b : ℝ) : Nonempty (Witness P 0 A b) := by
  refine ⟨⟨fun _ _ => 1, fun _ _ _ => 0, ?_, fun _ _ _ => Nat.zero_le _, ?_, ?_⟩⟩
  · intro L ω
    simp [ImbrieModel.hamiltonian, boxHam_zero, Imbrie.inEigenbasis, bareDiagonal]
  · intro L i ω a r _
    rw [tail_one]
    have : 0 < Kw := zero_lt_one.trans_le one_le_Kw
    positivity
  · intro L i m
    simp

/-- AstraRadius.from_cover with the two explicit bounds kept separate. -/
private theorem radius_at {A b ν C γ : ℝ} (hr : RadiusLaw A b) (hν : 0 < ν)
    (small : |γ| ≤ γ₀ ν C) (gap : LLA γ ν C) :
    Nonempty (Witness raised γ A b) := by
  have lla : ImbrieModel.LLA raised γ ν C := (lla_eq γ ν C).mp gap
  by_cases hc : C ≤ 0
  · exact (LLAVacuous.not_LLA_of_nonpos hc lla).elim
  by_cases hz : γ = 0
  · subst γ
    exact radius_zero raised A b
  obtain ⟨h, he⟩ := cover
  let F := QXFinal.FX raised.densityBound h.εx
  have hs := QXFinal.consts_X _ h.εx_pos raised le_rfl
  have hg := abs_pos.mpr hz
  rw [cutoff_eq] at small
  have hd := lt_min_iff.mp ((show |γ| < |γ| * 2 by linarith).trans_le
    ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp small))
  have hγ : F.InRange γ := by
    refine ⟨hg, ?_⟩
    unfold F
    rw [he]
    exact hd.1
  have hgap := gap_at hν (le_max_right C 1) hg hd.2
  let hm := QPAssembly.machineReadout
    ⟨hs, QPElem.elem raised, hgap, QAInside.Proof.QAGauge.BoxSafe.inputsAtGEC h γ hγ⟩ hγ
    (ImbrieModel.LLA.mono_C (lt_of_not_ge hc) (le_max_left ..) lla)
  let d : QDFrame.DetHyp (QDBridgeQP.toRunPar F γ) γ :=
    ⟨1, QPConstEx.θT, 19 / 20, QPConstEx.KT, 1, 1 / 4, (QXFinal.legal_X _ hγ).toL, hs.coupling γ hγ⟩
  have det : AJTarget.DeterministicOn (fun γ L i m => {ω | F.R γ L i ω ≤ m}) γ Kw (1/2) := by
    have rate : d.μ = 1 / 2 := by norm_num [d, QDFrame.DetHyp.μ]
    rw [← rate]
    exact QDBridgeQP.deterministicOn_QP F hγ d fun _ => QDSignPf.signFacts
  choose U good using det
  refine ⟨⟨U, F.R γ, ?_, F.R_le γ, ?_, hr raised _ hm rfl rfl⟩⟩
  · intro L ω
    cases L with
    | zero =>
      intro x y hxy
      exact (hxy (funext fun i => Fin.elim0 i)).elim
    | succ n => exact (good _ ω 0 _ (F.R_le γ _ 0 ω)).1
  · intro L i ω
    exact (good L ω i (F.R γ L i ω) (le_refl (F.R γ L i ω))).2

/-! ### Derive both conclusions from the same radius estimate -/

private theorem quasi {A b γ : ℝ} (w : Witness raised γ A b) (hA : 0 < A) (hb : 0 < b) :
    QLIOM (chain γ 0) := by
  obtain ⟨K, hK, bound⟩ := AJRate.tail_law_le two_lt.le hA hb one_le_Kw
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨{
    κ := b / 4
    K := K
    α := 1
    κ_pos := by positivity
    K_nonneg := hK.le
    α_pos := one_pos
    U := w.U
    diagonalizes := fun L => Filter.Eventually.of_forall (w.diag L)
    tail_bound := ?_
  }⟩
  intro L i M hM
  have decay := Filter.Eventually.of_forall (f := MeasureTheory.ae (law raised))
    (fun ω i a r => w.decay L i ω a r)
  have rare := bound raised L (w.U L) (fun ω i => w.R L i ω) decay (w.rare L) i M hM
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, ← max_eq_right (div_pos hK hM).le, prob_le_iff]
  exact rare

theorem imbrie : imbrieStatement := by
  obtain ⟨A, b, hA, hb, hr⟩ := uniform_law
  intro ν C hν
  refine ⟨cutoff_pos ν C, ?_⟩
  intro γ small gap
  obtain ⟨w⟩ := radius_at hr hν small gap
  obtain ⟨v, _⟩ := AstraLmLIOM.same_frame w hA hb
  exact ⟨⟨copyLm v⟩, quasi w hA hb⟩

theorem lmLIOM : lmLIOMStatement := by
  intro ν C hν
  obtain ⟨pos, both⟩ := imbrie ν C hν
  exact ⟨pos, fun γ small gap => (both γ small gap).1⟩

theorem QLIOM : QLIOMStatement := by
  intro ν C hν
  obtain ⟨pos, both⟩ := imbrie ν C hν
  exact ⟨pos, fun γ small gap => (both γ small gap).2⟩

theorem uniformLmLIOM : uniformLmLIOMStatement := by
  obtain ⟨A, b, hA, hb, hr⟩ := uniform_law
  refine ⟨AstraMoments.momentConst Kw (1 / 2) A b ζ, ?_⟩
  intro ν C hν
  refine ⟨cutoff_pos ν C, ?_⟩
  intro γ small gap
  obtain ⟨w⟩ := radius_at hr hν small gap
  obtain ⟨v, _, hξ, hK⟩ := AstraLmLIOM.same_frame w hA hb
  exact ⟨copyLm v, hξ, hK⟩

end Construction

end ImbrieStatements.Check
