import imbrie.ext.bounded_mbl.ScaleClass

/-! # Physical initial data and the common-proposal closure target -/

open MBL Matrix MeasureTheory Filter MBL.Imbrie
open scoped Topology ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Multiscale

def Schedule.Starts (p : Schedule) (J : ℝ) : Prop :=
  6*Real.exp (p.μ 0*3)*|J| ≤ p.strength 0

/-- A volume-independent schedule for checking the initial data and the
first transition. Its later transition estimates are open. -/
def geometricSchedule (J : ℝ) : Schedule where
  μ := fun _ => 1
  floor := 1
  floor_pos := zero_lt_one
  floor_le := fun _ => le_rfl
  shellRate := 1
  μ_le_shellRate := fun _ => le_rfl
  range := fun k => k+1
  range_mono := fun _ _ h => Nat.succ_le_succ h
  strength := fun k => (6*Real.exp 3*|J|)*(1/2)^k
  allowance := fun k => 1-(1/2:ℝ)^k
  allowance_nn := fun k => sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  allowance_le := fun k => sub_le_self _ (by positivity)
  risk := fun k => 1-(1/2:ℝ)^k
  hullRisk := fun k => (1/2:ℝ)^k
  risk_nn := fun k => sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  hullRisk_nn := fun _ => by positivity
  ξ := 1
  α := 1
  β := 1
  K := 1
  ξ_pos := zero_lt_one
  α_pos := zero_lt_one
  β_pos := zero_lt_one
  β_le := le_rfl
  weight_le_exterior := fun _ => by simp
  one_le_K := le_rfl
  risk_le := fun k => sub_le_self _ (by positivity)
  stop := id
  exhausts := Nat.lt_succ_self
  decay := by
    simpa [mul_left_comm,mul_comm,mul_assoc] using
      (tendsto_self_mul_const_pow_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul
        (6*Real.exp 3*|J|)

theorem geometric_starts (J : ℝ) : (geometricSchedule J).Starts J := by
  simp [Schedule.Starts,geometricSchedule]

/-- A boundary interaction reaching the freely rotating seed already spans
at least the seed length. This is where the seed's spatial buffer is used. -/
theorem RepairLayer.Profile.crossing_seed {L σ} {v : RepairLayer L} (hv : v.Profile σ)
    {b : CoreRepair L} (hb : b ∈ v.repairs) {I : Region L}
    (interval : ∀ j ∈ I, ∀ k ∈ I, Finset.Icc j k ⊆ I)
    (meet : ¬Disjoint I b.seed.window) (cross : ¬I ⊆ b.footprint) :
    b.seed.window.card ≤ I.card := by
  obtain ⟨i,hi,seed⟩ := Finset.not_disjoint_iff.mp meet
  apply Interaction.crossing_size (i := i) (r := 0) interval
    (Finset.not_disjoint_iff.mpr ⟨i,hi,by simp [ball]⟩)
  simpa only [zero_add] using
    (fun incl => cross (incl.trans ((hv.2 b hb).2.1 i seed)) : ¬I ⊆ ball i b.seed.window.card)

def ShellGate.feedback {L : ℕ} {ι : Type} (s : ShellGate L) (A : Interaction L ι) :=
  ParentCollar.shellInteraction A s.window 1 s.gate
    (fun _ _ _ => Commute.one_right _) s.support

/-- A boundary term that reaches the seed pays for its enlargement by
spending one extra input weight. This estimate is uniform in the seed gate. -/
theorem RepairLayer.Profile.seed_feedback {L σ} {v : RepairLayer L} (hv : v.Profile σ)
    {b : CoreRepair L} (hb : b ∈ v.repairs) {ι : Type} (A : Interaction L ι)
    (intervals : A.Intervals) (x : ι) (meet : ¬Disjoint (A.region x) b.seed.window)
    (cross : ¬A.region x ⊆ b.footprint) {μ : ℝ} (hμ : 0 ≤ μ) :
    (b.seed.feedback A).weight μ x ≤ 2*A.weight (2*μ) x := by
  by_cases zero : A.term x=0
  · simp [ShellGate.feedback,ParentCollar.shellInteraction,Interaction.weight,zero,inEigenbasis]
  have sz := hv.crossing_seed hb (intervals x zero) meet cross
  have card : ((b.seed.window ∪ A.region x).card : ℝ) ≤ 2*(A.region x).card := by
    exact_mod_cast (show (b.seed.window ∪ A.region x).card ≤ 2*(A.region x).card by
      have := Finset.card_union_le b.seed.window (A.region x); omega)
  have ex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left card hμ)
  have norm := norm_sub_le (inEigenbasis b.seed.gate (A.term x)) (inEigenbasis 1 (A.term x))
  rw [LightCone.norm_inEigenbasis,LightCone.norm_inEigenbasis] at norm
  exact (mul_le_mul ex norm (norm_nonneg _) (Real.exp_pos _).le).trans_eq
    (by simp [Interaction.weight,show μ*(2*((A.region x).card:ℝ))=(2*μ)*(A.region x).card by ring]; ring)

/-- Each shell can see a different incoming interaction. A uniform bound
on those inputs pays for the full sum of their shell corrections. -/
theorem RepairLayer.Profile.shell_feedback {L : ℕ} {μ σ a : ℝ} {v : RepairLayer L}
    (hv : v.Profile σ) {b : CoreRepair L} (hb : b ∈ v.repairs) {ι : Type} [Fintype ι]
    (A : ShellGate L → Interaction L ι) (hμ : 0 ≤ μ) (room : μ ≤ σ) (ha : 0 ≤ a)
    (bound : ∀ s ∈ b.shells, (A s).Bounded μ a) :
    (b.shells.map fun s => ∑ x, (s.feedback (A s)).weight μ x).sum ≤ a := by
  have price (ls : List (ShellGate L)) (hin : ∀ s ∈ ls, s ∈ b.shells) :
      (ls.map fun s => ∑ x, (s.feedback (A s)).weight μ x).sum ≤
        (ls.map fun s => s.fee σ).sum * a := by
    induction ls with
    | nil => simp
    | cons s ls ih =>
      have mass := ParentCollar.shellInteraction_mass (A s) s.window 1 s.gate
        (fun _ _ _ => Commute.one_right _) s.support hμ (bound s (hin s (by simp))) le_rfl
      simp only [List.map_cons,List.sum_cons,add_mul]
      apply add_le_add _ (ih fun t ht => hin t (List.mem_cons_of_mem _ ht))
      have mono : s.fee μ ≤ s.fee σ := by unfold ShellGate.fee; gcongr
      exact mass.trans ((by simp [ShellGate.fee,mul_assoc] : _ = s.fee μ*a).le.trans
        (mul_le_mul_of_nonneg_right mono ha))
  exact (price b.shells (fun _ h => h)).trans
    (mul_le_of_le_one_left ha ((hv.2 b hb).2.2.2))

theorem bareFields {L : ℕ} (Δ : ℝ) (H : Disorder → Hulls L) {q : ℝ} (hq : 0 ≤ q)
    (hm : ∀ i, MeasurableSet {ω | ∀ I ∈ H ω, ¬NearHull i I}) :
    FieldControl Δ H (fun ω s => bareEnergy Δ ω 0 L s) q where
  measurable := measurable_bareEnergy Δ 0
  clear_measurable := hm
  secant := by
    intro i s ω x y
    dsimp only
    intro _ _
    simp only [sub_self,abs_zero]; positivity

theorem FieldControl.window {L : ℕ} {Δ q : ℝ} {H : Disorder → Hulls L} {E}
    (h : FieldControl Δ H E q) (hq : q ≤ 1) (i : Fin L) {s t : Config L} (flip : s i ≠ t i)
    (c ε : ℝ) (ω : Disorder) :
    WeakLink.unif {z | let u := Function.update ω i.val z
      (∀ I ∈ H u, ¬NearHull i I) ∧ |E u s-E u t-c| ≤ ε} ≤ ENNReal.ofReal ε := by
  apply unif_le_of_diameter
  intro x hx y hy
  let u := fun z => Function.update ω i.val z
  have sec (v : Config L) :
      |(E (u x) v-E (u y) v)-(x-y)*(Anderson.zsign (v i)).re| ≤ |x-y|/2 := by
    have b := bareEnergy_field_secant Δ 0 i v ω x y
    simp only [zero_add] at b
    rw [← b]
    apply le_trans _ (mul_le_of_le_one_left (by positivity : 0 ≤ |x-y|/2) hq)
    convert h.secant i v ω x y hx.1 hy.1 using 2
    dsimp [u]; ring
  have hs := sec s
  have ht := sec t
  have a := abs_le.mp hx.2
  have b := abs_le.mp hy.2
  change _ ≤ E (u x) s-E (u x) t-c ∧ _ at a
  change _ ≤ E (u y) s-E (u y) t-c ∧ _ at b
  generalize s i = v at flip hs
  generalize t i = w at flip ht
  fin_cases v <;> fin_cases w <;> simp [Anderson.zsign] at flip hs ht
  all_goals
    obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
    rcases le_total y x with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at *; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at *; linarith

theorem FieldControl.law_window {L : ℕ} {Δ q : ℝ} {H : Disorder → Hulls L} {E}
    (h : FieldControl Δ H E q) (hq : q ≤ 1) (i : Fin L) {s t : Config L} (flip : s i ≠ t i)
    (c ε : ℝ) {A : Set Disorder} (ma : MeasurableSet A)
    (fresh : ∀ ω z, Function.update ω i.val z ∈ A ↔ ω ∈ A) :
    law (A ∩ {ω | (∀ I ∈ H ω, ¬NearHull i I) ∧ |E ω s-E ω t-c| ≤ ε}) ≤
      law A * ENNReal.ofReal ε := by
  let F := {ω | (∀ I ∈ H ω, ¬NearHull i I) ∧ |E ω s-E ω t-c| ≤ ε}
  have mf : MeasurableSet (A ∩ F) := ma.inter ((h.clear_measurable i).inter
    (measurableSet_le (((h.measurable s).sub (h.measurable t)).sub measurable_const).abs measurable_const))
  let upd := fun p : Disorder × ℝ => Function.update p.1 i.val p.2
  have hm : (law.prod WeakLink.unif).map upd=law := Anderson.map_update_disorderLaw WeakLink.unif _
  calc
    _ = ∫⁻ ω, WeakLink.unif {x | upd (ω,x) ∈ A ∩ F} ∂law := by
      conv_lhs => rw [← hm]
      rw [Measure.map_apply measurable_update' mf,Measure.prod_apply (measurable_update' mf)]
      rfl
    _ ≤ ∫⁻ ω, A.indicator (fun _ => ENNReal.ofReal ε) ω ∂law := by
      apply lintegral_mono
      intro ω
      by_cases ha : ω ∈ A
      · rw [Set.indicator_of_mem ha]
        exact (measure_mono fun _ hx => hx.2).trans (h.window hq i flip c ε ω)
      · rw [Set.indicator_of_notMem ha]
        have empty : {x | upd (ω,x) ∈ A ∩ F} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          (fun x hx => ha ((fresh ω x).mp hx.1))
        change WeakLink.unif {x | upd (ω,x) ∈ A ∩ F} ≤ 0
        rw [empty,measure_empty]
    _ = _ := by rw [lintegral_indicator_const ma,mul_comm]

end BoundedMBL.Multiscale

namespace BoundedMBL.ScaleClass
open Multiscale

def base (J Δ : ℝ) (p : Schedule) (start : p.Starts J) (L : ℕ) :
    ScaleClass J Δ p L 0 where
  DIndex := Fin L
  CIndex := Fin 0
  RIndex := Fin L
  U := fun _ => 1
  D := fun ω => Interaction.physical 0 Δ ω 0 L
  C := fun _ => ⟨Fin.elim0,Fin.elim0,fun x => x.elim0⟩
  R := fun _ => Interaction.hopping J L
  cores := fun _ => ∅
  layers := fun _ => []
  form := .of_forall fun ω => by
    rw [hamiltonian_eq_boxHam,boxHam_eq_zero_add_hopping J Δ ω 0]
    simp [Interaction.total,inEigenbasis]
    rfl
  diagonal := .of_forall fun ω => ⟨Interaction.bare_real_diagonal Δ ω 0 L,
    Interaction.intervals_of_balls id (fun _ => 1) (fun _ => rfl)⟩
  reserved := .of_forall fun _ x => x.elim0
  geometry := .of_forall fun _ => ⟨by simp,by simp,by simp⟩
  fields := bareFields Δ _ (p.allowance_nn _) (fun i => by simp [paidHulls])
  exterior := .of_forall fun _ _ _ _ _ => by simpa [tail_one] using p.allowance_nn 0
  shell_profile := .of_forall fun _ => Recorded.nil
  cores_paid := fun _ => Finset.empty_subset _
  remainder := .of_forall fun _ => ⟨Interaction.intervals_of_balls id (fun _ => 1) (fun _ => rfl),
    fun i => (Interaction.hopping_bounded J L (p.floor_pos.le.trans (p.floor_le 0)) i).trans start⟩
  hull_law := fun i M _ => by simp [hullEvent,paidHulls]

/-- Each of the four targets refers to the same proposed construction. -/
abbrev Construction (J Δ : ℝ) (p : Schedule) :=
  ∀ L k, ScaleClass J Δ p L k → Proposal L

structure Closes {J Δ : ℝ} {p : Schedule} (v : Construction J Δ p) : Prop where
  elimination : ∀ L k x, ChargedElimination x (v L k x)
  repair : ∀ L k x, InternalRepair x (v L k x)
  budget : ∀ L k x, RangeBudget p k (v L k x)
  control : ∀ L k x, SelectedCoreControl x (v L k x)

/-- Open theorem target, including the choice of schedule and the uniform
hopping interval. The construction may depend on the LLA parameters. -/
def ClosureTarget : Prop :=
  ∀ Δ ν C : ℝ, 0 < ν → ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, |J| ≤ J₀ → LLA J Δ ν C →
    ∃ p : Schedule, p.Starts J ∧ ∃ v : Construction J Δ p, Closes v

theorem localized_of_closes {J Δ : ℝ} {p : Schedule} (start : p.Starts J)
    {v : Construction J Δ p} (h : Closes v) : IsPLAIOMLocalized law (hamiltonian J Δ) p.β := by
  let run (L : ℕ) : (k : ℕ) → ScaleClass J Δ p L k := Nat.rec (base J Δ p start L)
    (fun k x => step x (v L k x) (h.elimination L k x) (h.repair L k x)
      (h.budget L k x) (h.control L k x))
  exact localized_of_stopped fun L => run L (p.stop L)

theorem paStatement_of_closure (h : ClosureTarget) : PAStatement := by
  intro Δ ν C hν
  obtain ⟨J₀,pos,build⟩ := h Δ ν C hν
  refine ⟨J₀,pos,fun J small lla => ?_⟩
  obtain ⟨p,start,v,closes⟩ := build J small lla
  exact ⟨p.β,localized_of_closes start closes⟩

end BoundedMBL.ScaleClass
