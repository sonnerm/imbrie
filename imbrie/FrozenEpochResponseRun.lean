import imbrie.FrozenEpochBanks
import imbrie.FrozenEpochTrialResponse
import imbrie.FrozenEpochAnalyticResponse
import imbrie.FrozenEpochResponseBounds
import imbrie.LogPowerBareErrorBounds

/-! # Field response of the entire canonical frozen run -/

noncomputable section
open MBL MBL.Imbrie Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FrozenEpoch

open LogCubedEpochRates
open FiniteOrder (BankResponse InstalledReference correctionSlope)

variable {L : ℕ} {o : ℤ} {A ν r : ℝ} {j W radius : ℕ}
  {paid : Disorder → Hulls L} {old : Disorder → Region L}
  {ref : InstalledReference o L}

private theorem weaken_slope {ι : Type} [Fintype ι]
    {X : Disorder → Interaction L ι} {μ s s' : ℝ}
    (h : BankResponse o paid X μ s) (le : s ≤ s') : BankResponse o paid X μ s' :=
  ⟨h.measurable_bank, fun ω i x y hx hy =>
    (h.secant ω i x y hx hy).trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))⟩

/-- Clear-field slopes for the four support-grouped banks carried by the physical recursion. -/
structure Banks.Response (o : ℤ) (paid : Disorder → Hulls L) (ν : ℝ) (j : ℕ) (r : ℝ)
    (B : Disorder → Banks L) : Prop where
  diagonal : BankResponse o paid (fun ω => (B ω).D) (weight ν j) ((j:ℝ)*r)
  reserve : BankResponse o paid (fun ω => (B ω).P) (weight ν j) (2*j*r)
  active : BankResponse o paid (fun ω => (B ω).R) (weight ν j) r
  discarded : BankResponse o paid (fun ω => (B ω).E) (errorWeight ν j) (savedSlope j r)

/-- The deterministic inputs for the field comparison at one index. -/
structure Banks.Sizes (A ν : ℝ) (j : ℕ) (B : Banks L) : Prop where
  indexed : B.R.region = id
  intervals : B.R.Intervals
  hermitian : ∀ S, (B.R.term S).IsHermitian
  width : ∀ S, B.R.term S ≠ 0 → S.card ≤ LogCubedEpochRates.width A
  diagonal : B.D.Bounded (weight ν j) (spent A j)
  reserve : B.P.Bounded (weight ν j) (2*spent A j)
  active : B.R.Bounded (weight ν j) (mass A j)
  discarded : B.E.Bounded (errorWeight ν j) (error A ν j)

theorem Banks.Represents.sizes {γ t : ℝ} {ω : Disorder} {marks : Region L}
    {background : Op L} {U : Frame L} {slots : ℕ}
    {x : Stage γ t o ω L A ν j marks background} {B : Banks L}
    (rep : B.Represents x) (h : Control U x slots) : B.Sizes A ν j := by
  constructor
  · rw [← rep.active]; rfl
  · rw [← rep.active]; exact grouped_intervals x.ri
  · rw [← rep.active]
    intro S
    change star (x.R.piece S) = x.R.piece S
    simp only [Interaction.piece,star_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hit : x.R.region k = S <;> simp [hit,(x.rHerm k).star_eq]
  · rw [← rep.active]
    intro S nz
    obtain ⟨k,rfl,live⟩ := Interaction.bySupport_witness x.R S nz
    exact x.rwid k live
  · rw [← rep.diag]; exact Interaction.bySupport_bounded h.wd
  · rw [← rep.reserve]; exact Interaction.bySupport_bounded h.wp
  · rw [← rep.active]; exact Interaction.bySupport_bounded h.wr
  · exact rep.error.bounded

theorem Banks.response_start (ν0 : 0 ≤ ν) {X : Disorder → Interaction L (Region L)}
    (h : BankResponse o paid X ν r) : Banks.Response o paid ν 0 r (fun ω => Banks.start W (X ω)) := by
  have const : BankResponse o paid (fun _ => (LogCubedBareResponse.zeroBank L).bySupport) ν 0 :=
    ⟨⟨fun _ => measurable_const,fun _ _ => MeasurableSet.const _⟩, by
      intro ω i x y atH hx hy
      simp [responseMass]⟩
  have weight0 : weight ν 0 = ν := by simp [weight]
  have err0 : errorWeight ν 0 ≤ ν := by rw [errorWeight,weight0]; linarith only [ν0]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Banks.start,weight0,Nat.cast_zero,zero_mul] using const
  · simpa only [Banks.start,weight0,Nat.cast_zero,mul_zero,zero_mul] using const
  · simpa only [Banks.start,weight0] using (h.short W).bySupport
  · simpa only [Banks.start,savedSlope_zero] using ((h.long W).weaken_weight err0).bySupport

set_option maxHeartbeats 1000000 in
theorem Banks.response_step {B : Disorder → Banks L}
    (h : Banks.Response o paid ν j r B)
    (room : Room A ν ref.collar) (later : j+1 ≤ rotations ν) (warm : 1024 ≤ ν)
    (fiber : TrialFiber ref paid old (gapFloor A) (LogCubedEpochRates.width A) radius)
    (rmin : Real.exp (-A/8) ≤ r) (rmax : r ≤ 1)
    (radiusBound : 4+16*(2*(radius:ℝ)+1) ≤ Real.exp (A/16))
    (atSample : ∀ ω i, Clear (paid ω) i → (B ω).Sizes A ν j)
    (indexed : ∀ ω, (B ω).R.region = id) :
    Banks.Response o paid ν (j+1) r
      (fun ω => (B ω).step (ref.energy ω) (gapFloor A) ref.collar
        (LogCubedEpochRates.width A) (old ω) (ref.local_gaps ω)) := by
  let μ := weight ν j
  let μ' := weight ν (j+1)
  let η := errorWeight ν j
  let η' := errorWeight ν (j+1)
  let a := generatorMass A j
  let b := 6*Real.exp (-A)
  let q := 4*Real.exp 1*a/(μ-μ')
  let W := LogCubedEpochRates.width A
  let g := gapFloor A
  let D := fun ω => (B ω).D
  let P := fun ω => (B ω).P
  let R := fun ω => (B ω).R
  let E := fun ω => (B ω).E
  let G := fun ω => generator (ref.energy ω) g ref.collar (old ω) (R ω).offPart (ref.local_gaps ω)
  let S := fun ω => accepted (ref.energy ω) g ref.collar (old ω) (R ω).offPart
  let F := fun ω => deferred (ref.energy ω) g ref.collar (old ω) (R ω).offPart
  let GS := generatorSlope A μ ref.collar radius ref.slope r j
  let ds := GS/a
  obtain ⟨next2,η0,ηs,ret,ew,loss,half,small,_,_,_⟩ := room.step_prices later
  have μ0 : 0 ≤ μ := by linarith only [next2,loss]
  have μ'0 : 0 ≤ μ' := by linarith only [next2]
  have ν0 : 0 ≤ ν := by linarith only [warm]
  have r0 : 0 ≤ r := (Real.exp_pos _).le.trans rmin
  have gs0 : 0 ≤ GS := generatorSlope_nonneg _ _ _ fiber.slope_nonneg r0
  have a0 : 0 < a := Real.exp_pos _
  have b0 : 0 ≤ b := by positivity
  have ds0 : 0 ≤ ds := div_nonneg gs0 a0.le
  have gpos : 0 < g := Real.exp_pos _
  have eDiff : η-η' = μ-μ' := by
    exact (errorWeight_drop ν j).trans (weight_drop ν j).symm
  have half' : q ≤ 1/2 := by simpa only [q, ← eDiff] using half
  have q0 : 0 ≤ q := div_nonneg (by positivity) (sub_nonneg.mpr loss.le)
  obtain ⟨acceptedResp,deferredResp,generatorResp⟩ :=
    trial_response fiber gpos R indexed (fun ω i c => (atSample ω i c).intervals)
      (fun ω i c => (atSample ω i c).width) μ0 le_rfl (Real.exp_pos _).le
      (fun ω i c => (atSample ω i c).active) h.active
  have gr : BankResponse o paid G μ (ds*a) := by
    have eq : ds*a = GS := div_mul_cancel₀ GS a0.ne'
    rw [eq]
    exact generatorResp
  have genBound (ω : Disorder) (i : Fin L) (c : Clear (paid ω) i) :
      (G ω).Bounded μ a := by
    have hb := atSample ω i c
    have ob := (R ω).offPart_bound hb.active
    have gb := generator_bounded (ref.energy ω) gpos ref.collar (old ω) (R ω).offPart
      (ref.local_gaps ω) (off_zero (R ω) hb.hermitian) μ0 (by unfold mass; positivity)
      ((R ω).part_intervals hb.intervals).2 ob
    have μle : μ ≤ ν := by dsimp only [μ,weight]; linarith only [Nat.cast_nonneg (α:=ℝ) j]
    have er : 2*μ*(ref.collar:ℝ) ≤ A/16 := by
      nlinarith only [mul_le_mul_of_nonneg_right μle (Nat.cast_nonneg (α:=ℝ) ref.collar),room.collar]
    have scalar := generator_budget j er room.centers
    intro k
    apply (gb k).trans
    rw [show μ*(2*(ref.collar:ℝ)) = 2*μ*ref.collar by ring]
    exact (le_of_eq (by dsimp only [g]; ring)).trans scalar
  have rawBound (ω : Disorder) (i : Fin L) (c : Clear (paid ω) i) :
      (((D ω).append (P ω)).append (R ω)).Bounded μ b := by
    have hb := atSample ω i c
    have bankRoom := (parked_mass_budget (by linarith only [room.cold] : 24 ≤ A) j).2
    change 3*spent A j+2*Real.exp (-A) ≤ _ at bankRoom
    intro k
    exact (Interaction.bounded_append (Interaction.bounded_append hb.diagonal hb.reserve) hb.active k).trans
      (by dsimp only [b]; linarith only [bankRoom,room.mass_le j,Real.exp_pos (-A)])
  have acceptedBound (ω : Disorder) (i : Fin L) (c : Clear (paid ω) i) :
      (S ω).Bounded μ b := by
    have ob := (R ω).offPart_bound (atSample ω i c).active
    intro k
    exact (Interaction.bounded_select _ ob k).trans
      (by dsimp only [b]; linarith only [room.mass_le j,Real.exp_pos (-A)])
  have gsMax : GS ≤ Real.exp (5*A/8) :=
    generatorSlope_le room fiber.slope_nonneg fiber.slope_le_two r0 rmax radiusBound
  have price : correctionSlope q b b ds (((j:ℝ)*r+2*j*r)+r) (2*r) ≤ r :=
    (correction_response_price room later gs0 gsMax r0 rmax).trans rmin
  have full : BankResponse o paid (fun ω => SweptPulledLie.correction (G ω)
        (((D ω).append (P ω)).append (R ω)) (S ω)) μ'
        (correctionSlope q b b ds (((j:ℝ)*r+2*j*r)+r) (2*r)) :=
    FiniteOrder.full_correction_response G (fun ω => ((D ω).append (P ω)).append (R ω)) S
    μ'0 loss a0.le b0 b0 ds0 genBound rawBound acceptedBound gr
    ((h.diagonal.append h.reserve).append h.active) acceptedResp small
  have T := (weaken_slope full price).hermitianPart
  have transported := (gr.weaken_weight ew).errorTransport h.discarded η0 ηs a0.le (error_nonneg ..) ds0
    (fun ω i c => (genBound ω i c).weaken ew) (fun ω i c => (atSample ω i c).discarded)
    (by rwa [eDiff])
  constructor
  · have next := ((h.diagonal.append h.active.diagPart).weaken_weight loss.le).bySupport
    have slope : ((j+1:ℕ):ℝ)*r = (j:ℝ)*r+r := by push_cast; ring
    rw [slope]
    exact next
  · have next := ((h.reserve.append deferredResp).weaken_weight loss.le).bySupport
    have slope : 2*((j+1:ℕ):ℝ)*r = 2*(j:ℝ)*r+2*r := by push_cast; ring
    rw [slope]
    exact next
  · exact (T.short W).bySupport
  · have next := (transported.append ((T.long W).weaken_weight ret)).bySupport
    apply weaken_slope next
    rw [eDiff, savedSlope_succ]
    exact LogCubedBareResponse.transport_slope_budget q0 half' ds0 b0
      (error_le_bulk room warm (Nat.le_of_succ_le later))
      (by positivity) (by positivity) (savedSlope_nonneg _ r0) price

/-- The active supports are canonically indexed even on samples with no physical witness. -/
theorem Banks.run_indexed (e : Config L → ℝ) (g : ℝ) (d W : ℕ) (old : Region L)
    (loc : ∀ F, LocalEnergyDifferences e F (pad d F))
    (X : Interaction L (Region L)) (j : ℕ) :
    (Banks.run e g d W old loc X j).R.region = id := by
  cases j <;> rfl

/-- Iterate the actual frozen bank recurrence. Deterministic mass bounds
are required only where the clear-field comparisons are used. -/
theorem Banks.response_run {X : Disorder → Interaction L (Region L)}
    (room : Room A ν ref.collar) (warm : 1024 ≤ ν)
    (fiber : TrialFiber ref paid old (gapFloor A) (LogCubedEpochRates.width A) radius)
    (rmin : Real.exp (-A/8) ≤ r) (rmax : r ≤ 1)
    (radiusBound : 4+16*(2*(radius:ℝ)+1) ≤ Real.exp (A/16))
    (hX : BankResponse o paid X ν r)
    (atSample : ∀ k ≤ rotations ν, ∀ ω i, Clear (paid ω) i →
      (Banks.run (ref.energy ω) (gapFloor A) ref.collar (LogCubedEpochRates.width A)
        (old ω) (ref.local_gaps ω) (X ω) k).Sizes A ν k)
    (j : ℕ) (depth : j ≤ rotations ν) :
    Banks.Response o paid ν j r
      (fun ω => Banks.run (ref.energy ω) (gapFloor A) ref.collar (LogCubedEpochRates.width A)
        (old ω) (ref.local_gaps ω) (X ω) j) := by
  induction j with
  | zero => exact Banks.response_start (by linarith only [warm]) hX
  | succ j ih =>
    exact Banks.response_step (ih (Nat.le_of_succ_le depth)) room depth warm fiber rmin rmax radiusBound
      (atSample j (Nat.le_of_succ_le depth)) (fun ω => Banks.run_indexed _ _ _ _ _ _ _ j)

theorem Banks.Response.handoff_source {B : Disorder → Banks L} (ν0 : 0 ≤ ν) (r0 : 0 ≤ r)
    (h : Banks.Response o paid ν (rotations ν) r B) :
    BankResponse o paid (fun ω => ((B ω).R.append (B ω).E).bySupport.hermitianPart)
      (ν/1024) (3*Real.exp (ν/64)*r) := by
  obtain ⟨a,b,_⟩ := weights ν0 (le_rfl : rotations ν ≤ rotations ν)
  have rWeight : ν/1024 ≤ weight ν (rotations ν) := by linarith only [a,ν0]
  have eWeight : ν/1024 ≤ errorWeight ν (rotations ν) := by linarith only [b,ν0]
  exact weaken_slope
    (((h.active.weaken_weight rWeight).append (h.discarded.weaken_weight eWeight)).bySupport.hermitianPart)
    (handoff_response_price ν0 r0)

theorem Banks.Response.handoff_gap {B : Disorder → Banks L}
    (h : Banks.Response o paid ν j r B)
    (weight0 : 0 ≤ weight ν j)
    (keep : ∀ ω i, Clear (paid ω) i → Clear (ref.paid ω) i) :
    GapResponse o paid (fun ω s => ref.energy ω s+(B ω).D.energy s)
      (ref.slope+2*((j:ℝ)*r)) :=
  h.diagonal.install_gap weight0 ref.response keep

end ImbrieModel.Multiscale.FrozenEpoch
