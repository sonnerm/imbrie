import imbrie.LogPowerFamily
import imbrie.LogPowerResponseRates
import imbrie.LogPowerBareErrorRun
import imbrie.LogCubedEpochReference

/-! # Initializing all epoch invariants with the exact bare run -/
noncomputable section
open MBL Matrix MeasureTheory Filter BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator ENNReal
namespace ImbrieModel.Multiscale.LogPower
open LogCubedBareResponse LogCubedEpochFootprint LogPowerHull LogSquaredSweep
open LogCubedEpochRates (exponent initialWeight)

private theorem clipped_response {L : ℕ} {o : ℤ} {μ s : ℝ}
    {X : Disorder → Interaction L (Region L)} {H G : Disorder → Hulls L}
    (h : FiniteOrder.BankResponse o H X μ s)
    (keep : ∀ ω i, Clear (G ω) i → Clear (H (clipTransverse ω)) i) :
    FiniteOrder.BankResponse o G (fun ω => X (clipTransverse ω)) μ s := by
  refine ⟨⟨fun j => (h.measurable_bank.term j).comp clipTransverse_measurable,
    fun j S => (h.measurable_bank.region j S).preimage clipTransverse_measurable⟩,?_⟩
  intro ω i x y f hx hy
  exact h.secant (clipTransverse ω) i x y (keep _ _ hx) (keep _ _ hy)

theorem seed_family_with_reserve {P : DisorderLaw} {t γ sd sx : ℝ} {o : ℤ} {L n w : ℕ}
    (wEq : w = LogSquaredSchedule.width ⌊t/2000000⌋₊)
    (H : History P o L) (sp : Spatial t 0 H) (marks : H.certificate.mask = FiniteOrderHull.marks w t o L)
    (ht : 4 ≤ t) (hn : 1 ≤ n) (cap : (n:ℝ) ≤ t/2048) (linear : (1/512000000)*t ≤ (n:ℝ))
    {B : Banks L} {E} (h : ErrorControl (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=n) (w:=w) B E)
    (dSmall : (n:ℝ)*sourceRate 0 t ≤ sd) (xSmall : sourceRate n t+errorSlope n t ≤ sx) :
    ∃ f : Family P γ t o L 0 sd sx,
      FiniteOrder.BankResponse o (f.history.certificate.pad f.oldPad).paid f.D (initialWeight 0 t)
        ((n:ℝ)*sourceRate 0 t) ∧
      (∀ ω, (f.D ω).Bounded (initialWeight 0 t) (slack t*FiniteOrder.reserve n t)) ∧
      FiniteOrder.BankResponse o (f.history.certificate.pad f.oldPad).paid
        (fun ω => B.P (clipTransverse ω)) (initialWeight 0 t) (2*n*sourceRate 0 t) ∧
      (∀ ω, (B.P (clipTransverse ω)).Bounded (initialWeight 0 t) (slack t*FiniteOrder.reserve n t)) ∧
      ∀ ω, ∃ z : LogPower.State γ t o (clipTransverse ω) L (exponent 0 t) (initialWeight 0 t)
        (inheritedCollar t 0) (inheritedReserve t 0) (f.history.certificate.mask ω) (transportLoss 0),
        z.D = f.D ω ∧ z.X = f.X ω ∧ z.P = B.P (clipTransverse ω) ∧
        ∀ i : Fin L, ‖lbit z.U i 2 - siteOp i (pauli 2)‖ ≤ (n:ℝ)*2*Real.exp (-(2/3)*t) := by
  let D := fun ω => B.D (clipTransverse ω)
  let X := fun ω => (((B.R (clipTransverse ω)).append (E (clipTransverse ω))).bySupport).hermitianPart
  let G := (H.certificate.pad (w+2)).paid
  have keep (ω i) (hc : Clear (G ω) i) : Clear (paidAt w t o L (clipTransverse ω)) i := by
    apply FiniteOrder.clear_paidOn.mpr
    refine ⟨clipTransverse_bound _,?_⟩
    rw [LogCubedEpochReference.paid_clipTransverse]
    simpa only [G,LocalMarks.paid,LocalMarks.pad,marks,FiniteOrderHull.paid] using hc
  have ht0 : 0 ≤ t := by linarith only [ht]
  have νle : initialWeight 0 t ≤ errorWeight n t := by
    unfold initialWeight LogCubedEpochRates.coefficients errorWeight μ
    linarith only [cap,ht0]
  have errLe : errorWeight n t ≤ μ n t := by unfold errorWeight; linarith only [ht0]
  have μpos : 0 ≤ μ n t := by unfold μ; linarith only [cap,ht0]
  have dr := clipped_response ((h.regular.diagonal.weaken_weight μpos)) keep
  have xr := clipped_response ((((h.regular.active.weaken_weight (νle.trans errLe)).append
    (h.error_response.weaken_weight νle)).bySupport).hermitianPart) keep
  have natural (ω) : ∃ z : FiniteOrder.State γ t o (clipTransverse ω) L n n w,
      Controlled z ∧ z.D.bySupport = B.D (clipTransverse ω) ∧ z.P.bySupport = B.P (clipTransverse ω) ∧
      z.R.bySupport = B.R (clipTransverse ω) ∧
      (E (clipTransverse ω)).total = z.E ∧ (E (clipTransverse ω)).Intervals ∧
      (E (clipTransverse ω)).Bounded (errorWeight n t) (errorPrice n n t) := by
    obtain ⟨z,hz,hd,hp,hr,he,hi,hb⟩ := h.same_state (clipTransverse ω) (clipTransverse_bound _)
    exact ⟨z,hz,hd,hp,hr,he,hi,hb⟩
  have aligned (ω) : ∃ z : LogPower.State γ t o (clipTransverse ω) L (exponent 0 t) (initialWeight 0 t)
      (inheritedCollar t 0) (inheritedReserve t 0) (H.certificate.mask ω) (transportLoss 0),
      z.D = D ω ∧ z.X = X ω ∧ z.P = B.P (clipTransverse ω) ∧
      ∀ i : Fin L, ‖lbit z.U i 2 - siteOp i (pauli 2)‖ ≤ (n:ℝ)*2*Real.exp (-(2/3)*t) := by
    obtain ⟨z,hz,hd,hp,hr,he,hi,hb⟩ := natural ω
    have actual := LogCubedEpochInput.handoff_with_bank z hz ht hn νle (E (clipTransverse ω)) he hi hb
    rw [hr] at actual
    obtain ⟨ints,herm,bound,total,_⟩ := actual
    have small : (X ω).Bounded (initialWeight 0 t) (Real.exp (-exponent 0 t)) := by
      intro i
      apply (bound i).trans (Real.exp_le_exp.mpr ?_)
      dsimp only [exponent,LogCubedEpochRates.coefficients]
      nlinarith only [mul_le_mul_of_nonneg_left linear ht0]
    obtain ⟨y,yu,yd,yp,yx⟩ := of_bare z hz.trans (X ω) ints herm small total
    have markEq : FiniteOrderHull.marks w t o L (clipTransverse ω) = H.certificate.mask ω := by
      rw [marks]
      ext i
      simp only [FiniteOrderHull.marks,Finset.mem_filter,Finset.mem_univ,true_and,
        FiniteScaleHull.gapTest,Set.mem_ofPred_eq,FiniteScaleHull.windowEnergy_chunk,clipTransverse_bare]
    have align (v : ℕ) (M : Region L) (widthEq : v = w)
        (maskEq : M = FiniteOrderHull.marks w t o L (clipTransverse ω)) :
        ∃ z : LogPower.State γ t o (clipTransverse ω) L (exponent 0 t) (initialWeight 0 t)
          (max 2 v) v M (transportLoss 0), z.D = D ω ∧ z.X = X ω ∧ z.P = B.P (clipTransverse ω) ∧
          ∀ i : Fin L, ‖lbit z.U i 2 - siteOp i (pauli 2)‖ ≤ (n:ℝ)*2*Real.exp (-(2/3)*t) := by
      subst v
      subst M
      exact ⟨y,yd.trans hd,yx,yp.trans hp,fun i => yu ▸ hz.motion i⟩
    exact align _ _ wEq.symm markEq.symm
  refine ⟨⟨H,sp,w+2,w+2,?_,?_,?_,D,X,?_,fun _ => rfl,?_,?_,
    response_weaken_slope dr dSmall,response_weaken_slope xr xSmall,?_⟩,
    clipped_response (h.regular.diagonal.weaken_weight (νle.trans errLe)) keep,?_,
    clipped_response (h.regular.reserved.weaken_weight (νle.trans errLe)) keep,?_,aligned⟩
  · simp only [inheritedReserve,← wEq]; omega
  · simp only [spatialSize,← wEq]; omega
  · simp only [spatialSize,inheritedCollar,← wEq]; omega
  · intro ω
    obtain ⟨z,_,hd,_⟩ := natural ω
    change (B.D (clipTransverse ω)).region = id
    rw [← hd]
    rfl
  · intro ω ω' S eq
    exact (h.regular.reads _ _ S eq.clip).1
  · have rr : Reads o (w+2) B.R := fun ⦃_ _⦄ S eq => (h.regular.reads _ _ S eq).2.2
    have ee : Reads o (w+2) E := fun ⦃_ _⦄ S eq => h.error_reads _ _ S eq
    have src := ((rr.append ee).bySupport).hermitianPart
    intro ω ω' S eq
    exact src S eq.clip
  · intro ω
    obtain ⟨z,hd,hx,_⟩ := aligned ω
    exact ⟨z,hd,hx⟩
  · intro ω
    obtain ⟨z,ctrl,hd,_⟩ := natural ω
    change (B.D (clipTransverse ω)).Bounded _ _
    rw [← hd]
    exact (Interaction.bySupport_bounded ctrl.wd).weaken (νle.trans errLe)
  · intro ω
    obtain ⟨z,ctrl,_,hp,_⟩ := natural ω
    rw [← hp]
    exact (Interaction.bySupport_bounded ctrl.wp).weaken (νle.trans errLe)

theorem seed_family_weighted {P : DisorderLaw} {t γ sd sx : ℝ} {o : ℤ} {L n w : ℕ}
    (wEq : w = LogSquaredSchedule.width ⌊t/2000000⌋₊)
    (H : History P o L) (sp : Spatial t 0 H) (marks : H.certificate.mask = FiniteOrderHull.marks w t o L)
    (ht : 4 ≤ t) (hn : 1 ≤ n) (cap : (n:ℝ) ≤ t/2048) (linear : (1/512000000)*t ≤ (n:ℝ))
    {B : Banks L} {E} (h : ErrorControl (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=n) (w:=w) B E)
    (dSmall : (n:ℝ)*sourceRate 0 t ≤ sd) (xSmall : sourceRate n t+errorSlope n t ≤ sx) :
    ∃ f : Family P γ t o L 0 sd sx,
      FiniteOrder.BankResponse o (f.history.certificate.pad f.oldPad).paid f.D (initialWeight 0 t)
        ((n:ℝ)*sourceRate 0 t) ∧
      ∀ ω, (f.D ω).Bounded (initialWeight 0 t) (slack t*FiniteOrder.reserve n t) := by
  obtain ⟨f,dr,dm,_,_⟩ := seed_family_with_reserve wEq H sp marks ht hn cap linear h dSmall xSmall
  exact ⟨f,dr,dm⟩

theorem seed_family {P : DisorderLaw} {t γ sd sx : ℝ} {o : ℤ} {L n w : ℕ}
    (wEq : w = LogSquaredSchedule.width ⌊t/2000000⌋₊)
    (H : History P o L) (sp : Spatial t 0 H) (marks : H.certificate.mask = FiniteOrderHull.marks w t o L)
    (ht : 4 ≤ t) (hn : 1 ≤ n) (cap : (n:ℝ) ≤ t/2048) (linear : (1/512000000)*t ≤ (n:ℝ))
    {B : Banks L} {E} (h : ErrorControl (γ:=γ) (t:=t) (o:=o) (n:=n) (k:=n) (w:=w) B E)
    (dSmall : (n:ℝ)*sourceRate 0 t ≤ sd) (xSmall : sourceRate n t+errorSlope n t ≤ sx) :
    Nonempty (Family P γ t o L 0 sd sx) := by
  obtain ⟨f,_⟩ := seed_family_weighted wEq H sp marks ht hn cap linear h dSmall xSmall
  exact ⟨f⟩


/-- Seed all physical, response and footprint invariants with the attained
bare run at its actual linear stopping order. -/
theorem eventually_seed_family (P : DisorderLaw) : ∀ᶠ t : ℝ in atTop,
    ∀ γ : ℝ, |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
      Nonempty (Family P γ t o L 0 (diagonalSlope 0) (sourceSlope 0 t)) := by
  filter_upwards [reaches_errorControl,eventually_seed P,lastOrder_linear,eventually_ge_atTop (512000000:ℝ)] with
    t attained seed linear cold
  intro γ size o L
  let n := lastOrder t
  let w := LogSquaredSchedule.width ⌊t/2000000⌋₊
  have t0 : 0 ≤ t := by linarith only [cold]
  have n₁ : (1:ℝ) ≤ n := by linarith only [linear,cold]
  have hn : 1 ≤ n := by exact_mod_cast n₁
  obtain ⟨cap,wide,_⟩ := order_room t0 hn (le_rfl : n ≤ lastOrder t)
  obtain ⟨H, spatial, marks⟩ := seed o L
  obtain ⟨B,E,control⟩ := attained n w cap wide γ size o L
  have slope := bare_handoff_response (by linarith only [cold]) n cap
  exact seed_family rfl H spatial marks (by linarith only [cold]) hn cap linear control slope.1 slope.2

end ImbrieModel.Multiscale.LogPower
