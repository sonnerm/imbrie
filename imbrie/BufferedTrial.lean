import imbrie.BufferedRatio
import imbrie.GradedClearTests
import imbrie.PaidClearStep
import imbrie.ClearFlipGenerator

/-! # A priced trial for a finite family of local, pivot-flipping sources

A window of degree n uses floor exp(-a*t*n)/2. Fixed local configurations
give at most 4^|W| denominator tests per window. In reservation mode both
portions of a label are rejected if it has any nonzero deferred entry.
-/

noncomputable section
open MBL MBL.Imbrie Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.BufferedTrial
variable {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {L k : ℕ}
variable {ι : Type} [Fintype ι]
private abbrev Sample := ImbrieModel.Disorder

def floor (a t : ℝ) (n : ℕ) := Real.exp (-a*t*n)/2
theorem floor_pos (a t : ℝ) (n : ℕ) : 0 < floor a t n := by unfold floor; positivity

/-- A supported term flips a specified pivot on every nonzero entry.
The frozen-gap condition identifies its possible denominators from local
spin patterns. Sources intersecting old paid regions belong in the rest. -/
structure Family (x : ScaleClass P γ t p o L k) (ι : Type) [Fintype ι] (a : ℝ) where
  W : ι → Region L
  degree : ι → ℕ
  positive : ∀ j, 0 < degree j
  pivot : ι → Fin L
  inside : ∀ j, pivot j ∈ W j
  H : Sample → ι → Op L
  supported : ∀ ω j, MFI.SupportedOn (W j) (H ω j)
  herm : ∀ ω j, (H ω j).IsHermitian
  flip : ∀ ω j s u, H ω j s u ≠ 0 → s (pivot j) ≠ u (pivot j)
  frozen : ∀ ω j s u, H ω j s u ≠ 0 →
    x.energy ω s-x.energy ω u = x.energy ω (splice (W j) s 0)-x.energy ω (splice (W j) u 0)
  clear : ∀ ω j, H ω j ≠ 0 → ∀ I ∈ x.paid ω, Disjoint (W j) I
  measurable : ∀ j, MeasurableSet {ω | Clear (x.paid ω) (pivot j)}
  amplitude : ∀ᵐ ω ∂law P, ∀ j, ‖H ω j‖ ≤ Real.exp (-p.gain*t*degree j) * floor a t (degree j)
  rest : Sample → Interaction L x.RIndex
  split : ∀ᵐ ω ∂law P, (x.remainder ω).total = (∑ j, H ω j)+(rest ω).total

variable {x : ScaleClass P γ t p o L k} {a : ℝ} (F : Family x ι a)
namespace Family

def soft (ω : Sample) : Interaction L ι where
  region := F.W
  term j := BufferedRatio.passing (floor a t (F.degree j)) (x.energy ω) (F.H ω j)
  supported j := (BufferedRatio.supported _ _ _ (F.supported ω j) (F.frozen ω j)).1

def deferred (ω : Sample) : Interaction L ι where
  region := F.W
  term j := BufferedRatio.retained (floor a t (F.degree j)) (x.energy ω) (F.H ω j)
  supported j := (BufferedRatio.supported _ _ _ (F.supported ω j) (F.frozen ω j)).2.1

def source (ω : Sample) := (F.soft ω).append (F.deferred ω)
def grade : ι ⊕ ι → ℕ := Sum.elim F.degree F.degree

def pass (reserve : Bool) (ω : Sample) : Finset (ι ⊕ ι) :=
  Finset.univ.filter (Sum.elim (fun j => F.H ω j ≠ 0 ∧ (reserve = true → (F.deferred ω).term j = 0)) (fun _ => False))

private theorem portions_zero (ω : Sample) (j : ι) (h : F.H ω j = 0) :
    (F.soft ω).term j = 0 ∧ (F.deferred ω).term j = 0 := by
  constructor <;> ext s u <;> simp [soft,deferred,BufferedRatio.retained,BufferedRatio.passing,h]

private theorem rejected (reserve : Bool) (ω : Sample) (q : ι ⊕ ι) (no : q ∉ F.pass reserve ω)
    (nz : (F.source ω).term q ≠ 0) :
    (F.deferred ω).term (q.elim id id) ≠ 0 := by
  cases q with
  | inr j => exact nz
  | inl j =>
    have nh : F.H ω j ≠ 0 := fun z => nz (F.portions_zero ω j z).1
    intro z
    change (F.deferred ω).term j = 0 at z
    exact no (by simp [pass,nh,z])

def Pattern (j : ι) := {r : (F.W j → Fin 2) × (F.W j → Fin 2) //
  r.1 ⟨F.pivot j,F.inside j⟩ ≠ r.2 ⟨F.pivot j,F.inside j⟩}
instance (j : ι) : Fintype (F.Pattern j) := by unfold Pattern; infer_instance

def extend (j : ι) (s : F.W j → Fin 2) : Config L :=
  fun i => if hi : i ∈ F.W j then s ⟨i,hi⟩ else 0

private theorem extend_restrict (j : ι) (s : Config L) :
    F.extend j (fun i => s i.val) = splice (F.W j) s 0 := by
  funext i; by_cases hi : i ∈ F.W j <;> simp [extend,splice,hi]

def test (q : Σ j, F.Pattern j) : ClearRatioTest L where
  degree := F.degree q.1
  left := F.extend q.1 q.2.val.1
  right := F.extend q.1 q.2.val.2
  pivot := F.pivot q.1
  flipped := by simpa [extend,F.inside] using q.2.property
  center := 0
  numerator _ := (Real.exp (-a*t*F.degree q.1) : ℂ)

def menu (J : Finset ι) : Finset (Σ j, F.Pattern j) := J.sigma fun _ => Finset.univ

theorem pattern_count (j : ι) : Fintype.card (F.Pattern j) ≤ 4^(F.W j).card := by
  refine (Fintype.card_subtype_le _).trans_eq ?_
  simp [Fintype.card_prod,← mul_pow]

theorem count (J : Finset ι) (n : ℕ) :
    (((F.menu J).filter fun q => (F.test q).degree = n).card : ℝ) ≤
      ∑ j ∈ J.filter (fun j => F.degree j = n), (4:ℝ)^(F.W j).card := by
  have eq : (F.menu J).filter (fun q => (F.test q).degree = n) =
      F.menu (J.filter fun j => F.degree j = n) := by ext q; simp [menu,test]
  rw [eq,menu,Finset.card_sigma]
  push_cast
  exact Finset.sum_le_sum fun j _ => by exact_mod_cast F.pattern_count j

private theorem witness (ω : Sample) (j : ι) (nz : (F.deferred ω).term j ≠ 0) :
    ∃ v : F.Pattern j, ω ∈ (F.test ⟨j,v⟩).failure x 0 := by
  obtain ⟨s,u,h⟩ : ∃ s u, (F.deferred ω).term j s u ≠ 0 := by
    by_contra! h; exact nz (Matrix.ext fun s u => h s u)
  have hH : F.H ω j s u ≠ 0 := by
    intro z; exact h (by simp [deferred,BufferedRatio.retained,BufferedRatio.passing,z])
  have small : |x.energy ω s-x.energy ω u| < 2*floor a t (F.degree j) :=
    lt_of_not_ge fun far => h (BufferedRatio.retained_zero (floor_pos ..) _ _ _ _ far)
  have cl : Clear (x.paid ω) (F.pivot j) := fun I hI hi =>
    Finset.disjoint_left.mp (F.clear ω j (fun z => hH (by rw [z]; rfl)) I hI) (F.inside j) hi
  refine ⟨⟨⟨fun i => s i.val,fun i => u i.val⟩,F.flip ω j s u hH⟩,cl,?_⟩
  change Real.exp (-(0:ℝ)*t*F.degree j) *
    |x.energy ω (F.extend j (fun i => s i.val))-x.energy ω (F.extend j (fun i => u i.val))-0| <
    ‖(Real.exp (-a*t*F.degree j):ℂ)‖
  simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,sub_zero,extend_restrict,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← F.frozen ω j s u hH]
  unfold floor at small
  linarith only [small]

/-- Fixed windows in J can use all local spectator patterns. The numerical
multiplicity bound counts the window labels as well as those patterns. -/
theorem law_deferred (J : Finset ι) (d : ℕ) (b C : ℝ) (hC : 0 ≤ C) (left : 0 < a*t-b)
    (count : ∀ n, (∑ j ∈ J.filter (fun j => F.degree j = n), (4:ℝ)^(F.W j).card) ≤ C*Real.exp (b*n)) :
    law P {ω | ∃ j ∈ J, d ≤ F.degree j ∧ (F.deferred ω).term j ≠ 0} ≤
      ENNReal.ofReal (2*(P.densityBound:ℝ)*C/(1-Real.exp (-(a*t-b)))*Real.exp (-(a*t-b)*d)) := by
  have est := x.law_clear_ratio_menu_graded_le (F.menu J) F.test d a 0 b C hC (by simpa using left)
    (fun n => (F.count J n).trans (count n)) (fun q _ => F.measurable q.1)
    (fun q _ => Filter.Eventually.of_forall fun _ => by
      change ‖((Real.exp (-a*t*F.degree q.1):ℝ):ℂ)‖ ≤ Real.exp (-a*t*F.degree q.1)
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)])
  apply le_trans (measure_mono ?_) (by simpa only [sub_zero] using est)
  rintro ω ⟨j,mem,deg,nz⟩
  obtain ⟨v,h⟩ := F.witness ω j nz
  exact ⟨⟨j,v⟩,by simpa [menu] using mem,deg,h⟩

def atSite (i : Fin L) : Finset ι := Finset.univ.filter (fun j => i ∈ F.W j)

/-- Both modes use the same pair of summands per label. Reservation mode
admits a soft summand only on a window with zero deferred operator. -/
def trial (reserve : Bool) (b C : ℝ) (hC : 0 ≤ C) (left : 0 < a*t-b)
    (count : ∀ i n, (∑ j ∈ (F.atSite i).filter (fun j => F.degree j = n), (4:ℝ)^(F.W j).card) ≤ C*Real.exp (b*n))
    (rate : p.hullRate*t ≤ a*t-b) (factor : 2*(P.densityBound:ℝ)*C/(1-Real.exp (-(a*t-b))) ≤ p.hullFactor) :
    ClearTrial x (ι ⊕ ι) where
  source := F.source
  rest := F.rest
  split := by
    filter_upwards [F.split] with ω h
    rw [h,source,Interaction.append_total]
    congr 1
    simp only [Interaction.total,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (BufferedRatio.split _ _ _).symm
  degree := F.grade
  degree_pos := fun q => by cases q <;> apply F.positive
  pass := F.pass reserve
  herm := fun ω q => by cases q with
    | inl j => exact BufferedRatio.passing_hermitian _ _ (F.herm ω j)
    | inr j => exact BufferedRatio.retained_hermitian _ _ (F.herm ω j)
  ratio := by
    filter_upwards [F.amplitude] with ω amp q yes s u
    cases q with
    | inl j => exact BufferedRatio.passing_ratio (floor_pos ..) _ _ s u ((entry_le_norm _ _ _).trans (amp j))
    | inr j => simp [pass] at yes
  failure_price := by
    intro i d
    refine (measure_mono ?_).trans ((F.law_deferred (F.atSite i) d b C hC left (count i)).trans ?_)
    · rintro ω ⟨q,no,nz,mem,deg⟩
      have h := F.rejected reserve ω q no nz
      cases q with
      | inl j => exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩,deg,h⟩
      | inr j => exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩,deg,h⟩
    · simpa only [sub_zero] using clear_menu_price_le_step_price P p a 0 b C d
        (by simpa using rate) (by simpa using left) hC (by simpa using factor)
  window := fun _ => Sum.elim F.W F.W
  local_generator := by
    intro ω q yes
    cases q with
    | inl j => exact BufferedRatio.generator_eq_sw (floor_pos ..) _ _ ▸
        (BufferedRatio.supported _ _ _ (F.supported ω j) (F.frozen ω j)).2.2
    | inr j => simp [pass] at yes
  clear_window := by
    intro ω q yes
    cases q with
    | inl j => exact F.clear ω j (by simpa [pass] using (Finset.mem_filter.mp yes).2.1)
    | inr j => simp [pass] at yes

/-- Actual enlargement by precisely the windows with a nonzero deferred entry. -/
def newPaid (ω : Sample) : Hulls L := x.paid ω ∪
  (Finset.univ.filter (fun j => (F.deferred ω).term j ≠ 0)).image F.W

private theorem mem_new (ω : Sample) (I : Region L) :
    I ∈ F.newPaid ω ↔ I ∈ x.paid ω ∨ ∃ j, (F.deferred ω).term j ≠ 0 ∧ F.W j = I := by
  simp [newPaid]

theorem cover_rejected (reserve : Bool) (ω : Sample) (q : ι ⊕ ι) (no : q ∉ F.pass reserve ω)
    (nz : (F.source ω).term q ≠ 0) : (F.source ω).region q ∈ F.newPaid ω := by
  have h := F.rejected reserve ω q no nz
  apply (F.mem_new _ _).mpr
  cases q with
  | inl j => exact Or.inr ⟨j,h,rfl⟩
  | inr j => exact Or.inr ⟨j,h,rfl⟩

theorem new_geometry (apart : ∀ j l : ι, j ≠ l → Disjoint (F.W j) (F.W l))
    (interval : ∀ j, ∀ i ∈ F.W j, ∀ l ∈ F.W j, Finset.Icc i l ⊆ F.W j) (ω : Sample) :
    CoreGeometry (F.newPaid ω) 1 := by
  have dis (j : ι) (nz : (F.deferred ω).term j ≠ 0) :=
    F.clear ω j (fun z => nz (F.portions_zero ω j z).2)
  constructor
  · intro I hi
    rcases (F.mem_new _ _).mp hi with old | ⟨j,_,rfl⟩
    · exact (x.geometry ω).large _ old
    · exact Finset.card_pos.mpr ⟨_,F.inside j⟩
  · intro I hi
    rcases (F.mem_new _ _).mp hi with old | ⟨j,_,rfl⟩
    · exact (x.geometry ω).intervals _ old
    · exact interval j
  · intro I hi Q hq ne
    rcases (F.mem_new _ _).mp hi with old | ⟨j,nj,rfl⟩ <;>
        rcases (F.mem_new _ _).mp hq with old' | ⟨l,nl,rfl⟩
    · exact (x.geometry ω).disjoint _ old _ old' ne
    · exact (dis l nl _ old).symm
    · exact dis j nj _ old'
    · exact apart _ _ (fun eq => ne (congrArg F.W eq))

theorem passing_avoids_new (apart : ∀ j l : ι, j ≠ l → Disjoint (F.W j) (F.W l))
    (ω : Sample) (q : ι ⊕ ι) (yes : q ∈ F.pass true ω) :
    ∀ I ∈ F.newPaid ω, Disjoint (Sum.elim F.W F.W q) I := by
  cases q with
  | inr j => simp [pass] at yes
  | inl j =>
    have hy : F.H ω j ≠ 0 ∧ (F.deferred ω).term j = 0 := by simpa [pass] using yes
    intro I hi
    rcases (F.mem_new _ _).mp hi with old | ⟨l,nl,rfl⟩
    · exact F.clear ω j hy.1 _ old
    · exact apart j l (by rintro rfl; exact nl hy.2)

def nearSite (i : Fin L) : Finset ι := Finset.univ.filter fun j => NearHull i (F.W j)

/-- The new hull law is a sum of the old law and a fresh degree-tail cost.
The near-anchor menu also counts windows that do not contain the anchor. -/
theorem law_newPaid (i : Fin L) (m d : ℕ) (b C : ℝ) (hC : 0 ≤ C) (left : 0 < a*t-b)
    (size : ∀ j, m ≤ (F.W j).card → d ≤ F.degree j)
    (count : ∀ n, (∑ j ∈ (F.nearSite i).filter (fun j => F.degree j = n), (4:ℝ)^(F.W j).card) ≤ C*Real.exp (b*n)) :
    law P {ω | ∃ I ∈ F.newPaid ω, NearHull i I ∧ m ≤ I.card} ≤
      law P {ω | ∃ I ∈ x.paid ω, NearHull i I ∧ m ≤ I.card} +
      ENNReal.ofReal (2*(P.densityBound:ℝ)*C/(1-Real.exp (-(a*t-b)))*Real.exp (-(a*t-b)*d)) := by
  let A := {ω | ∃ I ∈ x.paid ω, NearHull i I ∧ m ≤ I.card}
  let B := {ω | ∃ j ∈ F.nearSite i, d ≤ F.degree j ∧ (F.deferred ω).term j ≠ 0}
  refine (measure_mono (t := A ∪ B) ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl (F.law_deferred _ d b C hC left count)))
  rintro ω ⟨I,hi,near,card⟩
  rcases (F.mem_new _ _).mp hi with old | ⟨j,nz,rfl⟩
  · exact Or.inl ⟨I,old,near,card⟩
  · exact Or.inr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,near⟩,size j card,nz⟩

/-- Construct the paid-growth record for the reserved version. The last
inequality reserves room in the prescribed hull allowance for the old
hulls and the separately calculated cost of the new windows. -/
def growth (b C : ℝ) (hC : 0 ≤ C) (left : 0 < a*t-b)
    (count : ∀ i n, (∑ j ∈ (F.atSite i).filter (fun j => F.degree j = n), (4:ℝ)^(F.W j).card) ≤ C*Real.exp (b*n))
    (rate : p.hullRate*t ≤ a*t-b) (factor : 2*(P.densityBound:ℝ)*C/(1-Real.exp (-(a*t-b))) ≤ p.hullFactor)
    (apart : ∀ j l : ι, j ≠ l → Disjoint (F.W j) (F.W l))
    (interval : ∀ j, ∀ i ∈ F.W j, ∀ l ∈ F.W j, Finset.Icc i l ⊆ F.W j)
    (d : ℕ → ℕ) (size : ∀ m j, m ≤ (F.W j).card → d m ≤ F.degree j)
    (nearCount : ∀ i n, (∑ j ∈ (F.nearSite i).filter (fun j => F.degree j = n), (4:ℝ)^(F.W j).card) ≤ C*Real.exp (b*n))
    (room : ∀ i m, law P {ω | ∃ I ∈ x.paid ω, NearHull i I ∧ m ≤ I.card} +
      ENNReal.ofReal (2*(P.densityBound:ℝ)*C/(1-Real.exp (-(a*t-b)))*Real.exp (-(a*t-b)*d m)) ≤ hullPrice p m) :
    (F.trial true b C hC left count rate factor).PaidGrowth where
  paid := F.newPaid
  geometry := F.new_geometry apart interval
  covers _ I hI := ⟨I,(F.mem_new _ _).mpr (Or.inl hI),Finset.Subset.rfl⟩
  clear_window := F.passing_avoids_new apart
  hull_law i m := (F.law_newPaid i m (d m) b C hC left (size m) (nearCount i)).trans (room i m)

/-- Single-flip extraction from each label of the actual physical
remainder. The complementary operator is retained label by label.
Eligibility, degree pricing and locality of each installed gap are inputs. -/
def ofSingleFlips (x : ScaleClass P γ t p o L k) (a : ℝ)
    (W : x.RIndex → Region L) (degree : x.RIndex → ℕ) (positive : ∀ j, 0 < degree j)
    (pivot : x.RIndex → Fin L) (inside : ∀ j, pivot j ∈ W j)
    (eligible : Sample → Finset x.RIndex)
    (window : ∀ ω j, j ∈ eligible ω → (x.remainder ω).region j ⊆ W j)
    (clear : ∀ ω j, j ∈ eligible ω → ∀ I ∈ x.paid ω, Disjoint (W j) I)
    (meas : ∀ j, MeasurableSet {ω | Clear (x.paid ω) (pivot j)})
    (herm : ∀ ω j, j ∈ eligible ω → ((x.remainder ω).term j).IsHermitian)
    (gap : ∀ ω j, j ∈ eligible ω → ∀ s, x.energy ω s-x.energy ω (ImbrieModel.flip s (pivot j)) =
      x.energy ω (splice (W j) s 0)-x.energy ω (splice (W j) (ImbrieModel.flip s (pivot j)) 0))
    (amplitude : ∀ᵐ ω ∂law P, ∀ j ∈ eligible ω,
      ‖singleFlipProjection (pivot j) ((x.remainder ω).term j)‖ ≤
        Real.exp (-p.gain*t*degree j)*floor a t (degree j)) : Family x x.RIndex a := by
  let H (ω : Sample) (j : x.RIndex) : Op L := if j ∈ eligible ω then
    singleFlipProjection (pivot j) ((x.remainder ω).term j) else 0
  have support (ω : Sample) (j : x.RIndex) : MFI.SupportedOn (W j) (H ω j) := by
    by_cases yes : j ∈ eligible ω
    · simpa only [H,yes,ite_true] using singleFlipProjection_supported _ (inside j)
        (((x.remainder ω).supported j).mono (window ω j yes))
    · simp only [H,yes,ite_false]; exact fun _ _ _ => Commute.zero_right _
  let rest (ω : Sample) : Interaction L x.RIndex := {
    region := fun j => (x.remainder ω).region j ∪ W j
    term := fun j => (x.remainder ω).term j - H ω j
    supported := fun j i out Q =>
      (((x.remainder ω).supported j).mono Finset.subset_union_left i out Q).sub_right
        ((support ω j).mono Finset.subset_union_right i out Q) }
  have dest (ω : Sample) (j : x.RIndex) (s u : Config L) (nz : H ω j s u ≠ 0) :
      j ∈ eligible ω ∧ u = ImbrieModel.flip s (pivot j) := by
    by_cases yes : j ∈ eligible ω
    · exact ⟨yes,by by_contra ne; exact nz (by simp [H,yes,singleFlipProjection_apply,ne])⟩
    · exact False.elim (nz (by simp [H,yes]))
  refine {
    W, degree, positive, pivot, inside, H, supported := support, measurable := meas, rest
    herm := fun ω j => ?_, flip := fun ω j s u nz => ?_, frozen := fun ω j s u nz => ?_
    clear := fun ω j nz => clear ω j (by by_contra no; exact nz (by simp [H,no]))
    amplitude := ?_, split := ?_ }
  · by_cases h : j ∈ eligible ω
    · simpa only [H,h,ite_true] using singleFlipProjection_hermitian (pivot j) (herm ω j h)
    · simp [H,h]
  · rw [(dest ω j s u nz).2,flip_same]
    generalize s (pivot j) = v
    fin_cases v <;> decide
  · rw [(dest ω j s u nz).2]
    exact gap ω j (dest ω j s u nz).1 s
  · filter_upwards [amplitude] with ω bound j
    by_cases yes : j ∈ eligible ω
    · simpa only [H,yes,ite_true] using bound j yes
    · simp only [H,yes,ite_false,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (floor_pos ..).le
  · apply Filter.Eventually.of_forall
    intro ω
    simp [Interaction.total,rest,Finset.sum_sub_distrib]

end Family
end ImbrieModel.Multiscale.BufferedTrial
