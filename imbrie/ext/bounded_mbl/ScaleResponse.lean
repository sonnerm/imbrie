import imbrie.ext.bounded_mbl.FirstScaleHulls

/-! # Resampling the remainder before the next diagonal update

Use a common support decomposition at the two field values. The total
weighted change caused by one local resampling controls its per-site mass
and the change of every labeled diagonal matrix entry, uniformly in volume.
-/

open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Multiscale

variable {L : ℕ}

/-- Compare the coefficients on the same physical sets, including sets
which appear or disappear when a test changes its decision. -/
def responseMass {ι κ : Type} [Fintype ι] [Fintype κ] (μ : ℝ)
    (A : Interaction L ι) (B : Interaction L κ) :=
  ∑ S : Region L, Real.exp (μ*S.card)*‖A.piece S-B.piece S‖

theorem responseMass_site {ι κ : Type} [Fintype ι] [Fintype κ] (μ : ℝ)
    (A : Interaction L ι) (B : Interaction L κ) (i : Fin L) :
    (∑ S : Region L, if i ∈ S then Real.exp (μ*S.card)*‖A.piece S-B.piece S‖ else 0) ≤
      responseMass μ A B := Finset.sum_le_sum fun S _ => by split_ifs <;> first | rfl | positivity

theorem responseMass_total {ι κ : Type} [Fintype ι] [Fintype κ] {μ : ℝ} (hμ : 0 ≤ μ)
    (A : Interaction L ι) (B : Interaction L κ) : ‖A.total-B.total‖ ≤ responseMass μ A B := by
  rw [← A.bySupport_total,← B.bySupport_total,Interaction.total,Interaction.total,← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun S _ => ?_)
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))

structure RemainderResponse {ι : Type} [Fintype ι] (H : Disorder → Hulls L)
    (R : Disorder → Interaction L ι) (μ slope : ℝ) : Prop where
  region_measurable : ∀ j S, MeasurableSet {ω | (R ω).region j=S}
  term_measurable : ∀ j s t, Measurable fun ω => (R ω).term j s t
  secant : ∀ (i : Fin L) (ω : Disorder) (x y : ℝ),
    let u := fun z => Function.update ω i.val z
    (∀ I ∈ H (u x), ¬NearHull i I) → (∀ I ∈ H (u y), ¬NearHull i I) →
      responseMass μ (R (u x)) (R (u y)) ≤ slope*(|x-y|/2)

theorem RemainderResponse.const {ι : Type} [Fintype ι] (H : Disorder → Hulls L)
    (R : Interaction L ι) (μ : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    RemainderResponse H (fun _ => R) μ q where
  region_measurable := fun _ _ => MeasurableSet.const _
  term_measurable := fun _ _ _ => measurable_const
  secant := by intro i ω x y; dsimp only; intro _ _; simp [responseMass]; positivity

/-- In particular this applies to the actual reserved interaction of
`first_sweep_proposal`, with `B F = (reservedPairs J F).bySupport`. -/
theorem response_of_first_mask {ι : Type} [Fintype ι] (J Δ g μ : ℝ)
    (B : Region L → Interaction L ι) :
    RemainderResponse (fun ω => firstFootprints (failedMask J Δ g L ω))
      (fun ω => B (failedMask J Δ g L ω)) μ 0 where
  region_measurable := fun j S => measurable_mask_property J Δ g (fun F => (B F).region j=S)
  term_measurable := fun j s t T _ =>
    measurable_mask_property J Δ g (fun F => (B F).term j s t ∈ T)
  secant := by
    intro i ω x y; dsimp only; intro hx hy
    rw [failedMask_eq_on_clear J Δ g i ω x y hx hy]
    simp [responseMass]

theorem response_of_mask_on {ι : Type} [Fintype ι] (J Δ d μ : ℝ) (H : Disorder → Hulls L)
    (B : Region L → Interaction L ι) (same : ∀ (i : Fin L) ω x y,
      (∀ I ∈ H (Function.update ω i.val x), ¬NearHull i I) →
      (∀ I ∈ H (Function.update ω i.val y), ¬NearHull i I) →
      failedMask J Δ d L (Function.update ω i.val x)=failedMask J Δ d L (Function.update ω i.val y)) :
    RemainderResponse H (fun ω => B (failedMask J Δ d L ω)) μ 0 where
  region_measurable := fun j S => measurable_mask_property J Δ d (fun F => (B F).region j=S)
  term_measurable := fun j s t T _ => measurable_mask_property J Δ d (fun F => (B F).term j s t∈T)
  secant := by intro i ω x y; dsimp only; intro hx hy; rw [same i ω x y hx hy]; simp [responseMass]

theorem RemainderResponse.weaken {ι : Type} [Fintype ι] {H : Disorder → Hulls L}
    {R : Disorder → Interaction L ι} {μ a b : ℝ} (h : RemainderResponse H R μ a) (le : a≤b) :
    RemainderResponse H R μ b where
  region_measurable := h.region_measurable
  term_measurable := h.term_measurable
  secant := fun i ω x y hx hy => (h.secant i ω x y hx hy).trans (mul_le_mul_of_nonneg_right le (by positivity))

theorem RemainderResponse.bySupport {ι : Type} [Fintype ι] {H : Disorder → Hulls L}
    {R : Disorder → Interaction L ι} {μ a : ℝ} (h : RemainderResponse H R μ a) :
    RemainderResponse H (fun ω => (R ω).bySupport) μ a where
  region_measurable := fun j S => MeasurableSet.const (j=S)
  term_measurable := by
    classical
    intro j s t
    change Measurable fun ω => ((R ω).piece j) s t
    simp only [Interaction.piece,Matrix.sum_apply]
    apply Finset.measurable_sum; intro k _
    have m : Measurable (fun ω => if (R ω).region k=j then (R ω).term k s t else 0) :=
      Measurable.ite (h.region_measurable k j) (h.term_measurable k s t) (measurable_const (a := (0:ℂ)))
    convert m using 1; funext ω; split_ifs <;> rfl
  secant := by
    have eq (A : Interaction L ι) (S : Region L) : A.bySupport.piece S=A.piece S := by
      change (∑ w, if w=S then A.piece w else 0)=_
      rw [Finset.sum_eq_single S] <;> simp_all
    intro i ω x y; dsimp only; intro hx hy
    simpa only [responseMass,eq] using h.secant i ω x y hx hy

private theorem piece_append {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Interaction L ι) (B : Interaction L κ) (S : Region L) :
    (A.append B).piece S=A.piece S+B.piece S := by
  simp [Interaction.piece,Interaction.append,Fintype.sum_sum_type]
  rfl

theorem RemainderResponse.append {ι κ : Type} [Fintype ι] [Fintype κ] {H : Disorder → Hulls L}
    {R : Disorder → Interaction L ι} {T : Disorder → Interaction L κ} {μ a b d : ℝ}
    (hr : RemainderResponse H R μ a) (ht : RemainderResponse H T μ b) (fits : a+b ≤ d) :
    RemainderResponse H (fun ω => (R ω).append (T ω)) μ d where
  region_measurable := by rintro (j|j) S; exact hr.region_measurable j S; exact ht.region_measurable j S
  term_measurable := by rintro (j|j) s t; exact hr.term_measurable j s t; exact ht.term_measurable j s t
  secant := by
    intro i ω x y
    dsimp only
    intro hx hy
    let u := fun z => Function.update ω i.val z
    apply le_trans _ ((add_le_add (hr.secant i ω x y hx hy) (ht.secant i ω x y hx hy)).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right fits (by positivity)))
    unfold responseMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S _
    rw [piece_append,piece_append,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    convert norm_add_le ((R (u x)).piece S-(R (u y)).piece S)
      ((T (u x)).piece S-(T (u y)).piece S) using 2
    abel

/-- Installing the entire diagonal of the remainder costs at most its
one-field response. This gives the field predicate used by internal repair. -/
theorem RemainderResponse.install_diagonal {ι : Type} [Fintype ι]
    {H : Disorder → Hulls L} {R : Disorder → Interaction L ι} {μ q : ℝ}
    (h : RemainderResponse H R μ q) (hμ : 0 ≤ μ) (E : Disorder → Config L → ℝ)
    (me : ∀ s, Measurable fun ω => E ω s) (clear : ∀ i, MeasurableSet {ω | ∀ I ∈ H ω, ¬NearHull i I}) :
    FieldIncrement H E (fun ω s => E ω s+((R ω).total s s).re) q where
  measurable := fun s => (me s).add (Complex.measurable_re.comp (by
    simp only [Interaction.total,Matrix.sum_apply]
    exact Finset.measurable_sum _ fun j _ => h.term_measurable j s s))
  clear_measurable := clear
  secant := by
    intro i s ω x y
    dsimp only
    intro hx hy
    simp only [add_sub_cancel_left]
    let u := fun z => Function.update ω i.val z
    have entry := entry_le_norm ((R (u x)).total-(R (u y)).total) s s
    exact (Complex.abs_re_le_norm _).trans (entry.trans
      ((responseMass_total hμ _ _).trans (h.secant i ω x y hx hy)))

end BoundedMBL.Multiscale

namespace BoundedMBL.ScaleClass
open Multiscale

/-- The measurable encoding records the paid hulls, every gate matrix and
the physical windows of all ordered seed and shell factors. -/
def RepairLayer.geometryCode {L : ℕ} (v : RepairLayer L) :=
  (v.paid,v.repairs.map fun b => (b.footprint,b.seed.window,b.shells.map ShellGate.window))

def RepairLayer.gates {L : ℕ} (v : RepairLayer L) :=
  v.bulk :: v.repairs.flatMap fun b => b.seed.gate :: b.shells.map ShellGate.gate

structure LayerMeasurable {L : ℕ} (v : Disorder → RepairLayer L) : Prop where
  geometry : ∀ d, MeasurableSet {ω | RepairLayer.geometryCode (v ω)=d}
  gates : ∀ (n : ℕ) (s t : Config L), Measurable fun ω =>
    (((RepairLayer.gates (v ω))[n]?).getD (1 : Frame L)).val s t

theorem layerMeasurable_no_repairs {L : ℕ} (v : Proposal L) (nil : ∀ ω, v.repairs ω=[])
    (foot : ∀ P : Hulls L → Prop, MeasurableSet {ω | P (v.footprints ω)})
    (g : ∀ s t, Measurable fun ω => (v.G ω).val s t) : LayerMeasurable v.layer where
  geometry := fun d => by
    simpa only [RepairLayer.geometryCode,Proposal.layer,nil,List.map_nil] using
      foot (fun H => (H,[]) = d)
  gates := by
    intro n s t
    cases n with
    | zero => simpa [RepairLayer.gates,Proposal.layer,nil] using g s t
    | succ n => simp [RepairLayer.gates,Proposal.layer,nil,measurable_const]

/-- A measurable ordered history with deterministic depth. Its shape may
depend on disorder within each layer. -/
inductive HistoryMeasurable {L : ℕ} : (Disorder → List (RepairLayer L)) → Prop
  | nil : HistoryMeasurable (fun _ => [])
  | cons {v : Disorder → RepairLayer L} {h : Disorder → List (RepairLayer L)} : LayerMeasurable v → HistoryMeasurable h →
      HistoryMeasurable (fun ω => v ω :: h ω)

structure Regular {J Δ : ℝ} {p : Schedule} {L k : ℕ} (x : ScaleClass J Δ p L k) (q : ℝ) : Prop where
  remainder : RemainderResponse (fun ω => paidHulls (x.layers ω)) x.R (p.μ k) q
  reserved : RemainderResponse (fun ω => paidHulls (x.layers ω)) x.C (p.μ k) q
  cores : ∀ F, MeasurableSet {ω | x.cores ω=F}
  history : HistoryMeasurable x.layers

theorem base_regular (J Δ : ℝ) (p : Schedule) (start : p.Starts J) (L : ℕ) {q : ℝ} (hq : 0≤q) :
    (base J Δ p start L).Regular q :=
  ⟨RemainderResponse.const _ _ _ hq,RemainderResponse.const _ _ _ hq,
    fun F => MeasurableSet.const ((∅ : Hulls L)=F),HistoryMeasurable.nil⟩

structure ResponseBudget {J Δ : ℝ} {p : Schedule} {L k : ℕ} (x : ScaleClass J Δ p L k)
    (v : Proposal L) (q : ℝ) : Prop where
  costs : ∃ a b : ℝ, a+b ≤ q ∧
    RemainderResponse (fun ω => paidHulls (v.history x ω)) v.bulk (p.μ (k+1)) a ∧
    RemainderResponse (fun ω => paidHulls (v.history x ω)) v.feedback (p.μ (k+1)) b
  reserved : RemainderResponse (fun ω => paidHulls (v.history x ω)) v.C (p.μ (k+1)) q
  cores : ∀ F, MeasurableSet {ω | v.cores ω=F}
  layer : LayerMeasurable v.layer

theorem step_regular {J Δ : ℝ} {p : Schedule} {L k : ℕ} {q : ℝ} (x : ScaleClass J Δ p L k)
    (v : Proposal L) (a : ChargedElimination x v) (b : InternalRepair x v) (c : RangeBudget p k v)
    (d : SelectedCoreControl x v) (cost : ResponseBudget x v q) (past : HistoryMeasurable x.layers) :
    (step x v a b c d).Regular q := by
  obtain ⟨_,_,fits,bulk,feedback⟩ := cost.costs
  exact ⟨bulk.append feedback fits,cost.reserved,cost.cores,.cons cost.layer past⟩

/-- A uniform construction may use the quantitative resampling hypothesis
at its input and must deliver it for precisely the same outgoing proposal. -/
def RegularClosureTarget : Prop :=
  ∀ Δ ν C : ℝ, 0<ν → ∃ J₀ : ℝ, 0<J₀ ∧ ∀ J : ℝ, |J|≤J₀ → LLA J Δ ν C →
    ∃ (p : Schedule) (q : ℕ → ℝ), p.Starts J ∧ 0≤q 0 ∧
      ∀ L k (x : ScaleClass J Δ p L k), x.Regular (q k) → ∃ v : Proposal L,
        ChargedElimination x v ∧ InternalRepair x v ∧ RangeBudget p k v ∧
        SelectedCoreControl x v ∧ ResponseBudget x v (q (k+1))

theorem paStatement_of_regular_closure (h : RegularClosureTarget) : PAStatement := by
  classical
  intro Δ ν C hν
  obtain ⟨j,hj,build⟩ := h Δ ν C hν
  refine ⟨j,hj,fun J small lla => ?_⟩
  obtain ⟨p,q,start,nn,advance⟩ := build J small lla
  have run (L k : ℕ) : ∃ x : ScaleClass J Δ p L k, x.Regular (q k) := by
    induction k with
    | zero => exact ⟨base J Δ p start L,base_regular J Δ p start L nn⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨v,a,b,c,d,cost⟩ := advance L k x hx
      exact ⟨step x v a b c d,step_regular x v a b c d cost hx.history⟩
  exact ⟨p.β,localized_of_stopped fun L => (run L (p.stop L)).choose⟩

end BoundedMBL.ScaleClass
