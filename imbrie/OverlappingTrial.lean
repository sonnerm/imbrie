import imbrie.BufferedTrial

/-! # Paid components for overlapping trial windows -/

noncomputable section
open MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale

variable {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {L k : ℕ}
variable {x : ScaleClass P γ t p o L k} {ι : Type} [Fintype ι]

namespace BufferedTrial.Family

variable {a : ℝ} (F : Family x ι a)

/-- Merge the old and newly rejected intervals by taking the contiguous
components of their union. -/
def closedPaid (ω : Disorder) : Hulls L :=
  contiguousComponents ((F.newPaid ω).biUnion id)

theorem closed_geometry (ω : Disorder) : CoreGeometry (F.closedPaid ω) 1 :=
  contiguousComponents_geometry _

/-- Every original paid or rejected interval lies in a single merged hull. -/
theorem closedPaid_covers (ω : Disorder) {I : Region L} (mem : I ∈ F.newPaid ω)
    (nonempty : I.Nonempty) (interval : ∀ i ∈ I, ∀ j ∈ I, Finset.Icc i j ⊆ I) :
    ∃ J ∈ F.closedPaid ω, I ⊆ J :=
  collarInterval_contained ⟨nonempty,
    fun _ hz => Finset.mem_biUnion.mpr ⟨I, mem, hz⟩, interval⟩

theorem closedPaid_reserves
    (interval : ∀ j, ∀ i ∈ F.W j, ∀ l ∈ F.W j, Finset.Icc i l ⊆ F.W j)
    (reserve : Bool) (ω : Disorder) (q : ι ⊕ ι) (no : q ∉ F.pass reserve ω)
    (nz : (F.source ω).term q ≠ 0) :
    Internal (F.closedPaid ω) (F.source ω) q := by
  have mem := F.cover_rejected reserve ω q no nz
  cases q with
  | inl j => exact F.closedPaid_covers ω mem ⟨F.pivot j, F.inside j⟩ (interval j)
  | inr j => exact F.closedPaid_covers ω mem ⟨F.pivot j, F.inside j⟩ (interval j)

/-- Only the passing windows must miss the failed windows. Windows with
the same outcome may overlap without affecting this separation. -/
theorem passing_avoids_closed
    (separated : ∀ ω j l, Sum.inl j ∈ F.pass true ω → (F.deferred ω).term l ≠ 0 →
      Disjoint (F.W j) (F.W l))
    (ω : Disorder) (q : ι ⊕ ι) (yes : q ∈ F.pass true ω) :
    ∀ I ∈ F.closedPaid ω, Disjoint (Sum.elim F.W F.W q) I := by
  cases q with
  | inr j => simp [pass] at yes
  | inl j =>
    have hj : F.H ω j ≠ 0 := (show F.H ω j ≠ 0 ∧ (F.deferred ω).term j = 0 by
      simpa [pass] using yes).1
    intro I hi
    apply Finset.disjoint_left.mpr
    intro z zj zi
    obtain ⟨J,hJ,zJ⟩ := Finset.mem_biUnion.mp ((mem_contiguousComponents.mp hi).1.2.1 zi)
    have cases : J ∈ x.paid ω ∨ ∃ l, (F.deferred ω).term l ≠ 0 ∧ F.W l = J := by
      simpa [newPaid] using hJ
    rcases cases with old | ⟨l,nz,rfl⟩
    · exact Finset.disjoint_left.mp (F.clear ω j hj J old) zj zJ
    · exact Finset.disjoint_left.mp (separated ω j l yes nz) zj zJ

/-- The merged paid growth record uses the law of the merged components
and a separation condition only between passing and deferred windows. -/
def closedGrowth (b C : ℝ) (hC : 0 ≤ C) (left : 0 < a*t-b)
    (count : ∀ i n, (∑ j ∈ (F.atSite i).filter (fun j => F.degree j = n), (4:ℝ)^(F.W j).card)
      ≤ C*Real.exp (b*n))
    (rate : p.hullRate*t ≤ a*t-b)
    (factor : 2*(P.densityBound:ℝ)*C/(1-Real.exp (-(a*t-b))) ≤ p.hullFactor)
    (separated : ∀ ω j l, Sum.inl j ∈ F.pass true ω → (F.deferred ω).term l ≠ 0 →
      Disjoint (F.W j) (F.W l))
    (hull_law : ∀ (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ F.closedPaid ω, NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m) :
    (F.trial true b C hC left count rate factor).PaidGrowth where
  paid := F.closedPaid
  geometry := F.closed_geometry
  covers ω I hI := F.closedPaid_covers ω (Finset.mem_union_left _ hI)
    (Finset.card_pos.mp ((x.geometry ω).large I hI)) ((x.geometry ω).intervals I hI)
  hull_law := hull_law
  clear_window := F.passing_avoids_closed separated

section Remainder

variable {a' : ℝ} (G : Family x x.RIndex a')

/-- All deferred labels remain eligible. A label with zero deferred term is
eligible only when its window misses every deferred window. -/
def oneHopKeep (ω : Disorder) (j : x.RIndex) : Prop :=
  (G.deferred ω).term j ≠ 0 ∨
    ∀ l, (G.deferred ω).term l ≠ 0 → Disjoint (G.W j) (G.W l)

/-- Withhold only passing labels that directly meet a deferred window.
The original source term of each withheld label returns to its rest slot. -/
def oneHop (fits : ∀ ω j, G.W j ⊆ (G.rest ω).region j) : Family x x.RIndex a' := by
  let H (ω : Disorder) (j : x.RIndex) := if G.oneHopKeep ω j then G.H ω j else 0
  let R (ω : Disorder) : Interaction L x.RIndex := {
    region := (G.rest ω).region
    term := fun j => (G.rest ω).term j + if G.oneHopKeep ω j then 0 else G.H ω j
    supported := by
      intro j
      by_cases keep : G.oneHopKeep ω j
      · simpa only [keep, ite_true, add_zero] using (G.rest ω).supported j
      · simp only [keep, ite_false]
        intro i hi Q
        exact ((G.rest ω).supported j i hi Q).add_right
          ((G.supported ω j).mono (fits ω j) i hi Q) }
  have kept (ω : Disorder) (j : x.RIndex) (nonzero : H ω j ≠ 0) : G.oneHopKeep ω j := by
    by_contra no
    exact nonzero (by simp [H,no])
  refine { G with
    H := H
    rest := R
    supported := ?_
    herm := ?_
    flip := ?_
    frozen := ?_
    clear := ?_
    amplitude := ?_
    split := ?_ }
  · intro ω j
    by_cases h : G.oneHopKeep ω j
    · simpa only [H,h,ite_true] using G.supported ω j
    · simp only [H,h,ite_false]
      exact fun _ _ _ => Commute.zero_right _
  · intro ω j
    by_cases h : G.oneHopKeep ω j
    · simpa only [H,h,ite_true] using G.herm ω j
    · simp [H,h]
  · intro ω j s u nz
    have yes := kept ω j (fun z => nz (by rw [z]; rfl))
    exact G.flip ω j s u (by simpa only [H,yes,ite_true] using nz)
  · intro ω j s u nz
    have yes := kept ω j (fun z => nz (by rw [z]; rfl))
    exact G.frozen ω j s u (by simpa only [H,yes,ite_true] using nz)
  · intro ω j nz
    exact G.clear ω j (by simpa only [H,kept ω j nz,ite_true] using nz)
  · filter_upwards [G.amplitude] with ω amp j
    by_cases h : G.oneHopKeep ω j
    · simpa only [H,h,ite_true] using amp j
    · simp only [H,h,ite_false,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (floor_pos ..).le
  · filter_upwards [G.split] with ω split
    rw [split]
    simp only [Interaction.total, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : G.oneHopKeep ω j
    · simp [H,R,h]
    · simp [H,R,h,add_comm]

/-- The rest changes by exactly the withheld term at its original label. -/
theorem oneHop_rest_increment (fits : ∀ ω j, G.W j ⊆ (G.rest ω).region j)
    (ω : Disorder) (j : x.RIndex) :
    ((G.oneHop fits).rest ω).term j - (G.rest ω).term j =
      if G.oneHopKeep ω j then 0 else G.H ω j := by
  change (G.rest ω).term j + (if G.oneHopKeep ω j then 0 else G.H ω j) -
    (G.rest ω).term j = _
  abel

theorem oneHop_rest_increment_le (fits : ∀ ω j, G.W j ⊆ (G.rest ω).region j) :
    ∀ᵐ ω ∂law P, ∀ j,
      ‖((G.oneHop fits).rest ω).term j - (G.rest ω).term j‖ ≤
        Real.exp (-p.gain*t*G.degree j)*floor a' t (G.degree j) := by
  filter_upwards [G.amplitude] with ω amplitude j
  rw [G.oneHop_rest_increment fits]
  by_cases keep : G.oneHopKeep ω j
  · simp only [keep, ite_true, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (floor_pos ..).le
  · simpa only [keep, ite_false] using amplitude j

/-- A withheld window lies in the collar of an actual paid hull, with radius
at most its own cardinality. It does not propagate payment to another window. -/
theorem oneHop_withheld_in_collar
    (interval : ∀ j, ∀ i ∈ G.W j, ∀ l ∈ G.W j, Finset.Icc i l ⊆ G.W j)
    (ω : Disorder) (j : x.RIndex) (withheld : ¬ G.oneHopKeep ω j) :
    ∃ I ∈ G.closedPaid ω, G.W j ⊆ pad (G.W j).card I := by
  have conflict : ∃ l, (G.deferred ω).term l ≠ 0 ∧ ¬Disjoint (G.W j) (G.W l) := by
    by_contra! absent
    exact withheld (Or.inr absent)
  obtain ⟨l,nz,hit⟩ := conflict
  have mem : G.W l ∈ G.newPaid ω := by
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩,rfl⟩)
  obtain ⟨I,hI,sub⟩ := G.closedPaid_covers ω mem ⟨G.pivot l,G.inside l⟩ (interval l)
  obtain ⟨z,hz,hzl⟩ := Finset.not_disjoint_iff.mp hit
  refine ⟨I,hI,fun i hi => Finset.mem_biUnion.mpr ⟨z,sub hzl,?_⟩⟩
  have left := Finset.card_le_card (interval j i hi z hz)
  have right := Finset.card_le_card (interval j z hz i hi)
  rw [Fin.card_Icc] at left right
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Withholding passing labels introduces no additional deferred terms. -/
theorem oneHop_deferred (fits : ∀ ω j, G.W j ⊆ (G.rest ω).region j)
    (ω : Disorder) (j : x.RIndex) :
    ((G.oneHop fits).deferred ω).term j = (G.deferred ω).term j := by
  by_cases keep : G.oneHopKeep ω j
  · simp [deferred,oneHop,keep]
  · have zero : (G.deferred ω).term j = 0 := by
      by_contra nz
      exact keep (Or.inl nz)
    rw [zero]
    ext s u
    simp [deferred,oneHop,keep,BufferedRatio.retained,BufferedRatio.passing]

theorem oneHop_closedPaid (fits : ∀ ω j, G.W j ⊆ (G.rest ω).region j) (ω : Disorder) :
    (G.oneHop fits).closedPaid ω = G.closedPaid ω := by
  simp [closedPaid,newPaid,oneHop_deferred,show (G.oneHop fits).W = G.W from rfl]

theorem oneHop_separated (fits : ∀ ω j, G.W j ⊆ (G.rest ω).region j)
    (ω : Disorder) (j l : x.RIndex) (yes : Sum.inl j ∈ (G.oneHop fits).pass true ω)
    (fail : ((G.oneHop fits).deferred ω).term l ≠ 0) :
    Disjoint ((G.oneHop fits).W j) ((G.oneHop fits).W l) := by
  have parts : (G.oneHop fits).H ω j ≠ 0 ∧ ((G.oneHop fits).deferred ω).term j = 0 := by
    simpa [pass] using yes
  have keep : G.oneHopKeep ω j := by
    by_contra h
    exact parts.1 (by simp [oneHop,h])
  rcases keep with nz | away
  · exact (nz (by simpa only [G.oneHop_deferred fits] using parts.2)).elim
  · exact away l (by simpa only [G.oneHop_deferred fits] using fail)

/-- Construct a separated rotation without enlarging the original failed
components or adding a new graded rejection event. -/
def oneHopGrowth (fits : ∀ ω j, G.W j ⊆ (G.rest ω).region j)
    (b C : ℝ) (hC : 0 ≤ C) (left : 0 < a'*t-b)
    (count : ∀ i n, (∑ j ∈ (G.atSite i).filter (fun j => G.degree j = n), (4:ℝ)^(G.W j).card)
      ≤ C*Real.exp (b*n))
    (rate : p.hullRate*t ≤ a'*t-b)
    (factor : 2*(P.densityBound:ℝ)*C/(1-Real.exp (-(a'*t-b))) ≤ p.hullFactor)
    (hull_law : ∀ (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ G.closedPaid ω, NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m) :
    ((G.oneHop fits).trial true b C hC left count rate factor).PaidGrowth :=
  (G.oneHop fits).closedGrowth b C hC left count rate factor (G.oneHop_separated fits)
    (fun i m => by simpa only [G.oneHop_closedPaid fits] using hull_law i m)

end Remainder

end BufferedTrial.Family

namespace ClearTrial

variable (v : ClearTrial x ι)

/-- All passing windows and all windows of nonzero sources are included
when deciding which intervals can be handled together. -/
def activeWindowsMask (ω : Disorder) : Region L :=
  (x.paid ω).biUnion id ∪
    (Finset.univ.filter (fun j => j ∈ v.pass ω ∨ (v.source ω).term j ≠ 0)).biUnion (v.window ω)

/-- Pay the occupied components meeting an old hull or a failed window. -/
def componentPaid (ω : Disorder) : Hulls L :=
  (contiguousComponents (v.activeWindowsMask ω)).filter
    (fun I => ¬ Disjoint I (PaidGrowth.failedWindowsMask v ω))

/-- If active windows fill the box, even one marked site pays the whole box
under component saturation. -/
theorem componentPaid_eq_full_of_cover (ω : Disorder)
    (cover : v.activeWindowsMask ω = Finset.univ)
    (marked : (PaidGrowth.failedWindowsMask v ω).Nonempty) :
    v.componentPaid ω = {Finset.univ} := by
  obtain ⟨z,hz⟩ := marked
  have full : CollarInterval (v.activeWindowsMask ω) (Finset.univ : Region L) :=
    ⟨⟨z,Finset.mem_univ _⟩, cover ▸ Finset.Subset.rfl, fun _ _ _ _ => Finset.subset_univ _⟩
  ext I
  rw [Finset.mem_singleton]
  constructor
  · intro mem
    have raw := (Finset.mem_filter.mp mem).1
    exact ((mem_contiguousComponents.mp raw).2 _ full (Finset.subset_univ _)).symm
  · rintro rfl
    apply Finset.mem_filter.mpr
    exact ⟨mem_contiguousComponents.mpr ⟨full, fun J _ hJ =>
      Finset.Subset.antisymm (Finset.subset_univ _) hJ⟩,
      Finset.not_disjoint_iff.mpr ⟨z,Finset.mem_univ _,hz⟩⟩

/-- Keep only passing windows that remain disjoint from those components. -/
def componentPass (ω : Disorder) : Finset ι :=
  (v.pass ω).filter (fun j => ∀ I ∈ v.componentPaid ω, Disjoint (v.window ω j) I)

theorem componentPaid_geometry (ω : Disorder) : CoreGeometry (v.componentPaid ω) 1 := by
  have geom := contiguousComponents_geometry (v.activeWindowsMask ω)
  constructor
  · exact fun I hI => geom.large I (Finset.mem_filter.mp hI).1
  · exact fun I hI => geom.intervals I (Finset.mem_filter.mp hI).1
  · exact fun I hI J hJ ne =>
      geom.disjoint I (Finset.mem_filter.mp hI).1 J (Finset.mem_filter.mp hJ).1 ne

theorem componentPaid_covers (ω : Disorder) (I : Region L) (hI : I ∈ x.paid ω) :
    ∃ J ∈ v.componentPaid ω, I ⊆ J := by
  have subset : I ⊆ (x.paid ω).biUnion id :=
    fun _ hz => Finset.mem_biUnion.mpr ⟨I,hI,hz⟩
  obtain ⟨z,hz⟩ := Finset.card_pos.mp ((x.geometry ω).large I hI)
  obtain ⟨J,hJ,contains⟩ := collarInterval_contained (M := v.activeWindowsMask ω)
    ⟨⟨z,hz⟩, fun _ hh => Finset.mem_union_left _ (subset hh), (x.geometry ω).intervals I hI⟩
  exact ⟨J, Finset.mem_filter.mpr ⟨hJ, Finset.not_disjoint_iff.mpr
    ⟨z, contains hz, Finset.mem_union_left _ (subset hz)⟩⟩, contains⟩

/-- Every nonzero reject, including a passing window withheld because it
touches a paid component, is supported inside one paid interval. -/
theorem componentPaid_reserves (ω : Disorder) (j : ι) (reject : j ∉ v.componentPass ω)
    (nz : (v.source ω).term j ≠ 0) (support : (v.source ω).region j ⊆ v.window ω j)
    (nonempty : (v.window ω j).Nonempty)
    (interval : ∀ a ∈ v.window ω j, ∀ b ∈ v.window ω j, Finset.Icc a b ⊆ v.window ω j) :
    Internal (v.componentPaid ω) (v.source ω) j := by
  have key : j ∈ Finset.univ.filter (fun l => l ∈ v.pass ω ∨ (v.source ω).term l ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr nz⟩
  have sub : v.window ω j ⊆ v.activeWindowsMask ω :=
    fun _ hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,key,hz⟩)
  obtain ⟨J,hJ,contains⟩ := collarInterval_contained ⟨nonempty,sub,interval⟩
  refine ⟨J, ?_, support.trans contains⟩
  by_cases yes : j ∈ v.pass ω
  · have hit : ∃ I ∈ v.componentPaid ω, ¬ Disjoint (v.window ω j) I := by
      by_contra! clear
      exact reject (Finset.mem_filter.mpr ⟨yes,clear⟩)
    obtain ⟨I,hI,hit⟩ := hit
    have eq : I = J := by
      by_contra ne
      have dis := (contiguousComponents_geometry (v.activeWindowsMask ω)).disjoint
        I (Finset.mem_filter.mp hI).1 J hJ ne
      exact hit (dis.symm.mono_left contains)
    exact eq ▸ hI
  · have failed : j ∈ Finset.univ.filter
        (fun l => l ∉ v.pass ω ∧ (v.source ω).term l ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes,nz⟩
    obtain ⟨z,hz⟩ := nonempty
    exact Finset.mem_filter.mpr ⟨hJ, Finset.not_disjoint_iff.mpr
      ⟨z, contains hz, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,failed,hz⟩)⟩⟩

/-- The anchor price includes the additional labels withheld in merged
components. -/
def componentFailurePrice : Prop :=
  ∀ (i : Fin L) (d : ℕ), law P {ω | ∃ j, j ∉ v.componentPass ω ∧ (v.source ω).term j ≠ 0 ∧
    i ∈ (v.source ω).region j ∧ d ≤ v.degree j} ≤
      ENNReal.ofReal (p.hullFactor*Real.exp (-p.hullRate*t*d))

/-- Use the same source and ratio test, withhold the passing windows inside
paid components, and use the price for the enlarged rejection event. -/
def componentTrial (price : v.componentFailurePrice) : ClearTrial x ι where
  __ := v
  pass := v.componentPass
  ratio := by
    filter_upwards [v.ratio] with ω ratio j hj s u
    exact ratio j (Finset.mem_filter.mp hj).1 s u
  failure_price := price
  local_generator ω j hj := v.local_generator ω j (Finset.mem_filter.mp hj).1
  clear_window ω j hj := v.clear_window ω j (Finset.mem_filter.mp hj).1

/-- The component trial requires no geometric separation hypothesis.
Its two prices concern the enlarged rejection event and the paid hulls. -/
def componentGrowth (price : v.componentFailurePrice)
    (hull_law : ∀ (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ v.componentPaid ω, NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m) :
    (v.componentTrial price).PaidGrowth where
  paid := v.componentPaid
  geometry := v.componentPaid_geometry
  covers := v.componentPaid_covers
  hull_law := hull_law
  clear_window _ _ hj := (Finset.mem_filter.mp hj).2

end ClearTrial

end ImbrieModel.Multiscale
