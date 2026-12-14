import imbrie.ext.bounded_mbl.TransitionTestLaw

/-! # Disorder coordinates read by a local transition test and its generator -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale

variable {L : ℕ} {ι : Type} [Fintype ι]

/-- These disorder coordinates determine the indicated function exactly. -/
def ReadsFields {α : Type*} (Q : Finset ℕ) (f : Disorder → α) : Prop :=
  ∀ ω ν, (∀ i∈Q, ω i=ν i) → f ω=f ν

theorem ReadsFields.mono {α : Type*} {Q Q' : Finset ℕ} {f : Disorder → α}
    (r : ReadsFields Q f) (sub : Q ⊆ Q') : ReadsFields Q' f :=
  fun ω ν eq => r ω ν fun i hi => eq i (sub hi)

namespace Interaction

/-- Only diagonal terms meeting the flip support can contribute to a gap. -/
def touchingFields (T : ι → Finset (Fin L)) (keys : ι → Finset ℕ) (F : Finset (Fin L)) : Finset ℕ :=
  (Finset.univ.filter (fun j => ¬Disjoint (T j) F)).biUnion keys

theorem gap_reads_fields (D : Disorder → Interaction L ι) (T : ι → Finset (Fin L)) (keys : ι → Finset ℕ)
    (reg : ∀ ω j, (D ω).region j ⊆ T j)
    (reads : ∀ j s, ReadsFields (keys j) (fun ω => (((D ω).term j) s s).re))
    (F : Finset (Fin L)) {s t : Config L} (out : ∀ i∉F, s i=t i) :
    ReadsFields (touchingFields T keys F) (fun ω => (D ω).energy s-(D ω).energy t) := by
  intro ω ν eq
  simp only [energy,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases far : Disjoint (T j) F
  · have same (w : Disorder) := (D w).diagonal_entry_congr j s t
      (fun i hi => out i (Finset.disjoint_left.mp far (reg w j hi)))
    rw [same ω,same ν,sub_self,sub_self]
  · have e (i : ℕ) (hi : i ∈ keys j) : ω i=ν i :=
      eq i (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,far⟩,hi⟩)
    exact congrArg₂ (·-·) (reads j s ω ν e) (reads j t ω ν e)

theorem localTransitionPass_reads_fields (D : Disorder → Interaction L ι) (T : ι → Finset (Fin L))
    (keys : ι → Finset ℕ) (reg : ∀ ω j, (D ω).region j ⊆ T j)
    (reads : ∀ j s, ReadsFields (keys j) (fun ω => (((D ω).term j) s s).re))
    (F W : Finset (Fin L)) (h fee : ℝ) :
    ReadsFields (touchingFields T keys F) (fun ω => LocalTransitionPass (D ω) F W h fee) := by
  intro ω ν eq
  apply propext
  constructor <;> intro pass s t ne out hs ht
  · exact (pass s t ne out hs ht).trans_eq (congrArg abs (gap_reads_fields D T keys reg reads F out ω ν eq))
  · exact (pass s t ne out hs ht).trans_eq (congrArg abs (gap_reads_fields D T keys reg reads F out ω ν eq)).symm

omit [Fintype ι] in
/-- A term with range beyond the truncation reads no fields in the truncated diagonal. -/
theorem short_energy_reads_fields (D : Disorder → Interaction L ι) (T : ι → Finset (Fin L))
    (keys : ι → Finset ℕ) (reg : ∀ ω j, (D ω).region j=T j)
    (d : ℕ) (reads : ∀ j, (T j).card<d → ∀ s, ReadsFields (keys j) (fun ω => (((D ω).term j) s s).re))
    (j : ι) (s : Config L) :
    ReadsFields (if (T j).card<d then keys j else ∅)
      (fun ω => ((((D ω).short d).term j) s s).re) := by
  by_cases size : (T j).card<d
  · simpa [size,short,select,reg] using reads j size s
  · simp [ReadsFields,size,short,select,reg]

/-- Propagate the exact field keys through a canonical Schrieffer–Wolff term.
Zero entries outside the flip sector eliminate every other diagonal field. -/
theorem swGenerator_reads_fields (D : Disorder → Interaction L ι) (T : ι → Finset (Fin L))
    (keys : ι → Finset ℕ) (reg : ∀ ω j, (D ω).region j ⊆ T j)
    (reads : ∀ j s, ReadsFields (keys j) (fun ω => (((D ω).term j) s s).re))
    (V : Disorder → Op L) (F : Finset (Fin L)) (flip : ∀ ω, FlipsIn F (V ω))
    (Q : Finset ℕ) (v : ReadsFields Q V) :
    ReadsFields (Q ∪ touchingFields T keys F) (fun ω => swGenerator (D ω).energy (V ω)) := by
  intro ω ν eq
  have ve := v ω ν fun i hi => eq i (Finset.mem_union_left _ hi)
  ext s t
  by_cases out : ∀ i∉F, s i=t i
  · have same := gap_reads_fields D T keys reg reads F out ω ν (fun i hi => eq i (Finset.mem_union_right _ hi))
    simp only [swGenerator,Matrix.of_apply,same,ve]
  · push Not at out
    simp [swGenerator,flip ω s t out,flip ν s t out]

/-- Field labels carried by terms whose entire operator support is in S. -/
def containedFields (T : ι → Region L) (keys : ι → Finset ℕ) (S : Region L) : Finset ℕ :=
  (Finset.univ.filter (fun j => T j ⊆ S)).biUnion keys

theorem containedFields_subset (T : ι → Region L) (keys : ι → Finset ℕ)
    (mask : Region L → Finset ℕ) (mono : Monotone mask) (inside : ∀ j, keys j ⊆ mask (T j))
    (S : Region L) : containedFields T keys S ⊆ mask S := by
  intro i hi
  obtain ⟨j,hj,hit⟩ := Finset.mem_biUnion.mp hi
  exact mono (Finset.mem_filter.mp hj).2 (inside j hit)

/-- If the short diagonal's field keys are enclosed by a monotone window
function, the same function on the collared flip support encloses every
key read by its gap. -/
theorem short_touchingFields_subset (T : ι → Region L) (keys : ι → Finset ℕ)
    (mask : Region L → Finset ℕ) (mono : Monotone mask)
    (ints : ∀ j, ∀ b∈T j, ∀ z∈T j, Finset.Icc b z ⊆ T j)
    (i : Fin L) (r d : ℕ) (inside : ∀ j, (T j).card<d → keys j ⊆ mask (T j)) :
    touchingFields T (fun j => if (T j).card<d then keys j else ∅) (ball i r) ⊆ mask (ball i (r+d)) := by
  intro b hb
  obtain ⟨j,hj,hit⟩ := Finset.mem_biUnion.mp hb
  by_cases size : (T j).card<d
  · have sub : T j ⊆ ball i (r+d) := by
      by_contra spans
      exact (Nat.not_le.mpr size) (crossing_size (ints j) (Finset.mem_filter.mp hj).2 spans)
    exact mono sub (inside j size (by simpa only [size,ite_true] using hit))
  · simp [size] at hit

/-- Regrouping the entire Lie series on S reads only fields of generators
and source terms physically contained in S. The field footprint remains
valid after summing arbitrarily long words on the same support. -/
theorem lieTail_reads_fields {κ : Type} [Fintype κ] (A : Disorder → Interaction L ι)
    (V : Disorder → Interaction L κ) (T : ι → Region L) (U : κ → Region L)
    (ga : ∀ ω j, (A ω).region j=T j) (gv : ∀ ω j, (V ω).region j=U j)
    (K : ι → Finset ℕ) (B : κ → Finset ℕ)
    (ka : ∀ j, ReadsFields (K j) (fun ω => (A ω).term j))
    (kv : ∀ j, ReadsFields (B j) (fun ω => (V ω).term j))
    (c : ℕ → ℝ) (S : Region L) :
    ReadsFields (containedFields T K S ∪ containedFields U B S) (fun ω => (lieTail (A ω) (V ω) c).term S) := by
  intro ω ν eq
  have a j (sub : T j ⊆ S) := ka j ω ν (fun i hi => eq i (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub⟩,hi⟩)))
  have v j (sub : U j ⊆ S) := kv j ω ν (fun i hi => eq i (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub⟩,hi⟩)))
  let P w n := nested (A w) (V w) n
  have word (n : ℕ) (j : Word ι κ n) : (P ω n).region j=(P ν n).region j ∧
      ((P ω n).region j ⊆ S → (P ω n).term j=(P ν n).term j) := by
    induction n with
    | zero => exact ⟨(gv ω j).trans (gv ν j).symm,fun sub => v j ((gv ω j) ▸ sub)⟩
    | succ n ih =>
      obtain ⟨i,u⟩ := j
      obtain ⟨rg,term⟩ := ih u
      refine ⟨congrArg₂ (· ∪ ·) ((ga ω i).trans (ga ν i).symm) rg,?_⟩
      intro sub
      have sa : (A ω).region i ⊆ S := Finset.subset_union_left.trans sub
      have su : (P ω n).region u ⊆ S := Finset.subset_union_right.trans sub
      have ea : (A ω).term i=(A ν).term i := a i ((ga ω i) ▸ sa)
      change (A ω).term i*(P ω n).term u-(P ω n).term u*(A ω).term i=_
      rw [ea,term su]
      rfl
  apply tsum_congr
  intro n
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨rg,term⟩ := word n j
  change (if (P ω n).region j=S then (c n:ℂ) • (P ω n).term j else 0)=
    (if (P ν n).region j=S then (c n:ℂ) • (P ν n).term j else 0)
  by_cases hit : (P ω n).region j=S
  · simp only [← rg,hit,ite_true,term hit.subset]
  · simp only [← rg,hit,ite_false]

end Interaction

/-- Selecting a canonical term on a pass decision adds precisely the
decision coordinates to any known footprint for the unselected term. -/
theorem ReadsFields.select {α : Type*} [Zero α] {Q K : Finset ℕ}
    {v : Disorder → α} {pass : Disorder → Prop} [DecidablePred pass]
    (vr : ReadsFields Q v) (pr : ReadsFields K pass) :
    ReadsFields (K ∪ Q) (fun ω => if pass ω then v ω else 0) := by
  intro ω ν eq
  have same := pr ω ν fun i hi => eq i (Finset.mem_union_left _ hi)
  have val := vr ω ν fun i hi => eq i (Finset.mem_union_right _ hi)
  change (if pass ω then v ω else 0)=(if pass ν then v ν else 0)
  simp only [same,val]

namespace Interaction

/-- Field footprint of a selected generator for the short diagonal. The
decision mask may include clearance as well as a local transition test. -/
theorem selected_short_generator_reads_fields (D : Disorder → Interaction L ι) (T : ι → Region L)
    (keys : ι → Finset ℕ) (reg : ∀ ω j, (D ω).region j=T j)
    (d : ℕ) (reads : ∀ j, (T j).card<d → ∀ s, ReadsFields (keys j) (fun ω => (((D ω).term j) s s).re))
    (V : Disorder → Op L) (F : Region L) (flip : ∀ ω, FlipsIn F (V ω))
    (Q B : Finset ℕ) (v : ReadsFields Q V) (pass : Disorder → Prop) [DecidablePred pass]
    (test : ReadsFields B pass) :
    ReadsFields (B ∪ (Q ∪ touchingFields T (fun j => if (T j).card<d then keys j else ∅) F))
      (fun ω => if pass ω then swGenerator ((D ω).short d).energy (V ω) else 0) :=
  (swGenerator_reads_fields (fun ω => (D ω).short d) T _ (fun ω j => (reg ω j).subset)
    (short_energy_reads_fields D T keys reg d reads) V F flip Q v).select test

end Interaction

/-- Among the candidate hulls, only those near a site of the flip support
have to be queried when deciding clearance. -/
def clearanceFields (candidates : Hulls L) (keys : Region L → Finset ℕ) (F : Region L) : Finset ℕ :=
  open Classical in (candidates.filter (fun I => ∃ i∈F, NearHull i I)).biUnion keys

theorem clearance_reads_fields (H : Disorder → Hulls L) (candidates : Hulls L)
    (keys : Region L → Finset ℕ) (all : ∀ ω, H ω ⊆ candidates)
    (reads : ∀ I∈candidates, ReadsFields (keys I) (fun ω => I∈H ω)) (F : Region L) :
    ReadsFields (clearanceFields candidates keys F) (fun ω => ∀ i∈F, ∀ I∈H ω, ¬NearHull i I) := by
  classical
  intro ω ν eq
  have same (i : Fin L) (hi : i∈F) (I : Region L) (hc : I∈candidates) (near : NearHull i I) :
      I∈H ω ↔ I∈H ν := Iff.of_eq (reads I hc ω ν (fun b hb => eq b
        (Finset.mem_biUnion.mpr ⟨I,Finset.mem_filter.mpr ⟨hc,i,hi,near⟩,hb⟩)))
  apply propext
  constructor <;> intro clean i hi I hI near
  · exact clean i hi I ((same i hi I (all ν hI) near).mpr hI) near
  · exact clean i hi I ((same i hi I (all ω hI) near).mp hI) near

namespace ScaleClass

/-- Supply the 'reads' hypothesis of the joint clear-transition law from
the deterministic diagonal support enclosures, diagonal field keys, and
individual hull-membership field keys. -/
theorem clearTestFailure_reads_fields {J Δ : ℝ} {p : Schedule} {k : ℕ}
    (x : ScaleClass J Δ p L k) (T : x.DIndex → Region L) (keys : x.DIndex → Finset ℕ)
    (reg : ∀ ω j, (x.D ω).region j ⊆ T j)
    (reads : ∀ j s, ReadsFields (keys j) (fun ω => (((x.D ω).term j) s s).re))
    (candidates : Hulls L) (Hkeys : Region L → Finset ℕ)
    (cover : ∀ ω, paidHulls (x.layers ω) ⊆ candidates)
    (hull : ∀ I∈candidates, ReadsFields (Hkeys I) (fun ω => I∈paidHulls (x.layers ω)))
    (F W : Region L) (h fee : ℝ) :
    ReadsFields (clearanceFields candidates Hkeys F ∪ Interaction.touchingFields T keys F)
      (fun ω => ω ∈ x.clearTestFailure F W h fee) := by
  intro ω ν eq
  have c := clearance_reads_fields _ candidates Hkeys cover hull F ω ν (fun i hi => eq i (Finset.mem_union_left _ hi))
  have g := Interaction.localTransitionPass_reads_fields x.D T keys reg reads F W h fee ω ν
    (fun i hi => eq i (Finset.mem_union_right _ hi))
  change (_ ∧ ¬Interaction.LocalTransitionPass (x.D ω) F W h fee) = (_ ∧ ¬Interaction.LocalTransitionPass (x.D ν) F W h fee)
  exact congrArg₂ And c (congrArg Not g)


variable {J Δ : ℝ} {p : Schedule} {k : ℕ}

theorem shortPass_of_not_clearShortFailure (x : ScaleClass J Δ p L k) {c : Fin L} {r d : ℕ} {h : ℝ}
    {ω : Disorder} (clear : ∀ i∈ball c r, ∀ I∈paidHulls (x.layers ω), ¬NearHull i I)
    (pass : ω∉x.clearShortFailure c r d h) :
    Interaction.LocalTransitionPass ((x.D ω).short d) (ball c r) (ball c (r+d)) h 0 := by
  intro s t ne out _ _
  rw [add_zero]
  exact le_of_not_gt fun bad => pass ⟨clear,s,t,ne,out,bad⟩

/-- Exact coordinates for a test on the short diagonal. Long diagonal terms
need neither finite field keys nor any locality with respect to the disorder. -/
theorem clearShortFailure_reads_fields (x : ScaleClass J Δ p L k) (T : x.DIndex → Region L)
    (keys : x.DIndex → Finset ℕ) (reg : ∀ ω j, (x.D ω).region j = T j)
    (c : Fin L) (r d : ℕ) (h : ℝ)
    (reads : ∀ j, (T j).card<d → ∀ s, ReadsFields (keys j) (fun ω => (((x.D ω).term j) s s).re))
    (C : Finset ℕ) (clearance : ReadsFields C (fun ω => ∀ i∈ball c r, ∀ I∈paidHulls (x.layers ω), ¬NearHull i I)) :
    ReadsFields (C ∪ Interaction.touchingFields T (fun j => if (T j).card<d then keys j else ∅) (ball c r))
      (fun ω => ω∈x.clearShortFailure c r d h) := by
  intro ω ν eq
  have cEq := clearance ω ν fun i hi => eq i (Finset.mem_union_left _ hi)
  have g {s t : Config L} (out : ∀ i∉ball c r, s i=t i) := Interaction.gap_reads_fields
    (fun w => (x.D w).short d) T _ (fun w j => (reg w j).subset)
    (Interaction.short_energy_reads_fields x.D T keys reg d reads) (ball c r) out ω ν
    (fun i hi => eq i (Finset.mem_union_right _ hi))
  apply propext
  constructor <;> rintro ⟨cl,s,t,ne,out,hit⟩
  · exact ⟨cEq.mp cl,s,t,ne,out,(congrArg abs (g out)).symm.trans_lt hit⟩
  · exact ⟨cEq.mpr cl,s,t,ne,out,(congrArg abs (g out)).trans_lt hit⟩

theorem measurable_clearShortFailure (x : ScaleClass J Δ p L k) (c : Fin L) (r d : ℕ) (h : ℝ)
    (ms : ∀ s, Measurable fun ω => ((x.D ω).short d).energy s) :
    MeasurableSet (x.clearShortFailure c r d h) := by
  unfold clearShortFailure
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => by
      simpa only [Set.ofPred_forall] using x.fields.clear_measurable i
  · simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion; intro s
    apply MeasurableSet.iUnion; intro t
    by_cases pass : s≠t ∧ (∀ j∉ball c r, s j=t j)
    · rw [show {ω | s≠t ∧ (∀ j∉ball c r,s j=t j) ∧ |((x.D ω).short d).energy s-((x.D ω).short d).energy t|<h} =
          {ω | |((x.D ω).short d).energy s-((x.D ω).short d).energy t|<h} from
          Set.ext fun _ => ⟨fun a => a.2.2,fun a => ⟨pass.1,pass.2,a⟩⟩]
      exact measurableSet_lt ((ms s).sub (ms t)).abs measurable_const
    · simp only [← and_assoc,pass,false_and,Set.ofPred_false,MeasurableSet.empty]

/-- The joint window law for local truncated tests, priced against the full
diagonal's field secant. Neither the full energies nor the discarded diagonal
terms need be invariant under resampling a fresh pivot. -/
theorem joint_short_failures (x : ScaleClass J Δ p L k) (cent : ℕ → Fin L) (r d : ℕ → ℕ)
    (h b : ℕ → ℝ) (T : x.DIndex → Region L) (keys : ℕ → x.DIndex → Finset ℕ) (C : ℕ → Finset ℕ)
    (reg : ∀ ω j, (x.D ω).region j=T j) (n : ℕ)
    (reads : ∀ j<n, ∀ a, (T a).card<d j → ∀ s, ReadsFields (keys j a) (fun ω => (((x.D ω).term a) s s).re))
    (clearance : ∀ j<n, ReadsFields (C j) (fun ω => ∀ i∈ball (cent j) (r j), ∀ I∈paidHulls (x.layers ω), ¬NearHull i I))
    (ms : ∀ j<n, ∀ s, Measurable fun ω => ((x.D ω).short (d j)).energy s)
    (tail : ∀ j<n, ∀ᵐ ω ∂law, ((x.D ω).long (d j)).Bounded 0 (b j))
    (fresh : ∀ j m, j < m → m<n → ∀ i∈ball (cent m) (r m), i.val ∉ C j ∪
      Interaction.touchingFields T (fun a => if (T a).card<d j then keys j a else ∅) (ball (cent j) (r j))) :
    law {ω | ∀ j<n, ω∈x.clearShortFailure (cent j) (r j) (d j) (h j)} ≤
      ∏ j ∈ Finset.range n, (2:ℝ≥0∞)^((ball (cent j) (r j+d j)).card+(ball (cent j) (r j)).card) *
        ENNReal.ofReal ((h j+2*((ball (cent j) (r j)).card*b j))/(2-p.allowance k)) := by
  let E j := x.clearShortFailure (cent j) (r j) (d j) (h j)
  induction n with
  | zero => simp
  | succ n ih =>
    let P := {ω | ∀ j<n, ω∈E j}
    have measurable : MeasurableSet P := by
      simp only [P,Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
        x.measurable_clearShortFailure (cent j) (r j) (d j) (h j) (ms j (by omega))
    have fixed (i : Fin L) (inF : i∈ball (cent n) (r n)) (ω : Disorder) (z : ℝ) :
        Function.update ω i.val z∈P ↔ ω∈P := by
      have eq (j : ℕ) (hj : j<n) := x.clearShortFailure_reads_fields T (keys j) reg (cent j) (r j) (d j) (h j)
        (reads j (by omega)) (C j) (clearance j (by omega)) (Function.update ω i.val z) ω
        (by
          intro a ha
          apply Function.update_of_ne
          rintro rfl
          exact fresh j n hj (by omega) i inF ha)
      exact ⟨fun all j hj => (eq j hj).mp (all j hj),fun all j hj => (eq j hj).mpr (all j hj)⟩
    have split : {ω | ∀ j<n+1, ω∈E j}=P∩E n := by
      ext ω
      exact ⟨fun all => ⟨fun j hj => all j (by omega),all n (by omega)⟩,
        fun ⟨old,last⟩ j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (old j) (fun e => e ▸ last)⟩
    change law {ω | ∀ j<n+1,ω∈E j}≤_
    rw [split,Finset.prod_range_succ]
    apply (x.clearShortFailure_law _ _ _ _ _ (tail n (by omega)) measurable fixed).trans
    gcongr
    exact ih (fun j hj => reads j (by omega)) (fun j hj => clearance j (by omega))
      (fun j hj => ms j (by omega)) (fun j hj => tail j (by omega)) (fun j m hj hm => fresh j m hj (by omega))


/-- For the bare physical interaction the only field-dependent summand at j
is the onsite field. Its contribution to a transition vanishes when the two
spins at j agree. This gives the support F itself as a disorder footprint. -/
theorem base_gap_reads_fields (Δ : ℝ) (F : Region L) {s t : Config L} (out : ∀ i∉F,s i=t i) :
    ReadsFields (F.image Fin.val) (fun ω => (Interaction.physical 0 Δ ω 0 L).energy s-
      (Interaction.physical 0 Δ ω 0 L).energy t) := by
  intro ω ν eq
  simp only [Interaction.energy,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Interaction.physical,zero_add,Matrix.add_apply,Complex.add_re,Matrix.smul_apply,smul_eq_mul,
    Anderson.siteOp_pauli_two,diagonal_apply_eq]
  by_cases hj : j∈F
  · rw [eq j (Finset.mem_image.mpr ⟨j,hj,rfl⟩)]
  · rw [out j hj]
    ring

/-- Distinct physically disjoint flip supports suffice for a product law at
the actual base of the schedule, even for overlapping comparison collars. -/
theorem base_joint_clearTestFailures (J Δ : ℝ) (p : Schedule) (start : p.Starts J)
    (F W : ℕ → Region L) (h fee : ℕ → ℝ) (n : ℕ)
    (separate : ∀ j m, j < m → m<n → Disjoint (F j) (F m)) :
    let x := base J Δ p start L
    law {ω | ∀ j<n, ω∈x.clearTestFailure (F j) (W j) (h j) (fee j)} ≤
      ∏ j ∈ Finset.range n, (2:ℝ≥0∞)^((W j).card+(F j).card) *
        ENNReal.ofReal ((h j+fee j)/(2-p.allowance 0)) := by
  intro x
  apply x.joint_clearTestFailures F W h fee (fun j => (F j).image Fin.val) n
  · intro j _ ω ν eq
    have gap {s t : Config L} (out : ∀ i∉F j,s i=t i) := base_gap_reads_fields Δ (F j) out ω ν eq
    have pass : Interaction.LocalTransitionPass (x.D ω) (F j) (W j) (h j) (fee j) ↔
        Interaction.LocalTransitionPass (x.D ν) (F j) (W j) (h j) (fee j) := by
      constructor <;> intro a s t ne out hs ht
      · exact (a s t ne out hs ht).trans_eq (congrArg abs (gap out))
      · exact (a s t ne out hs ht).trans_eq (congrArg abs (gap out)).symm
    exact and_congr Iff.rfl (not_congr pass)
  · intro j m hj hm i hi mem
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp mem
    exact Finset.disjoint_left.mp (separate j m hj hm) (Fin.ext eq ▸ hz) hi

end ScaleClass
end BoundedMBL
