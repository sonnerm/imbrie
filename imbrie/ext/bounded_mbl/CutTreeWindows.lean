import imbrie.ext.bounded_mbl.CutConditioning
import Mathlib.Probability.Independence.InfinitePi

/-! # Joint window probabilities on a fixed tree of disjoint cuts -/

open MBL MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL

/-- A history which depends only on the fields of its block and is unchanged
by a common shift of those fields. -/
structure CutHistory where
  sites : Finset ℕ
  nonempty : sites.Nonempty
  event : Set Disorder
  measurable : MeasurableSet event
  local_on : ∀ ω ν, (∀ j ∈ sites, ω j = ν j) → (ω ∈ event ↔ ν ∈ event)
  invariant : ∀ ω h, shiftFields sites h ω ∈ event ↔ ω ∈ event

namespace CutHistory

/-- The initial history on a single physical site. -/
def singleton (i : ℕ) : CutHistory where
  sites := {i}
  nonempty := Finset.singleton_nonempty _
  event := Set.univ
  measurable := MeasurableSet.univ
  local_on _ _ _ := Iff.rfl
  invariant _ _ := Iff.rfl

private def pin (i : ℕ) (ω : Disorder) : Disorder := Function.update ω i (-1)

private lemma measurable_pin (i : ℕ) : Measurable (pin i) :=
  measurable_update'.comp (measurable_id.prodMk measurable_const)

def pinned (A : CutHistory) (i : ℕ) := law (pin i ⁻¹' A.event)

def faces (A : CutHistory) := ∑ i ∈ A.sites, A.pinned i

def budget (A : CutHistory) := max (law A.event) A.faces

private lemma pin_local (A : CutHistory) (i : ℕ) (ω ν : Disorder)
    (h : ∀ j ∈ A.sites, ω j = ν j) :
    pin i ω ∈ A.event ↔ pin i ν ∈ A.event := by
  apply A.local_on
  intro j hj
  by_cases e : j = i <;> simp [pin,e,Function.update_of_ne,h j hj]

private lemma pin_out (A : CutHistory) {i : ℕ} (hi : i ∉ A.sites) (ω : Disorder) :
    pin i ω ∈ A.event ↔ ω ∈ A.event := by
  apply A.local_on
  intro j hj
  exact Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) ..

private lemma pin_shift {S : Finset ℕ} {i : ℕ} (hi : i ∉ S) (h : ℝ) (ω : Disorder) :
    pin i (shiftFields S h ω) = shiftFields S h (pin i ω) := by
  funext j
  by_cases e : j = i <;> simp [pin,shiftFields,e,hi,Function.update_of_ne]

private lemma shift_out (A : CutHistory) {S : Finset ℕ} (dis : Disjoint S A.sites) (ω h) :
    shiftFields S h ω ∈ A.event ↔ ω ∈ A.event := by
  apply A.local_on
  intro j hj
  simp [shiftFields,Finset.disjoint_left.mp dis.symm hj]

private def extendFields (S : Finset ℕ) (v : S → ℝ) (j : ℕ) : ℝ :=
  if hj : j ∈ S then v ⟨j,hj⟩ else 0

private lemma measurable_extend (S : Finset ℕ) : Measurable (extendFields S) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j ∈ S
  · simpa only [extendFields,dite_eq_left hj] using (measurable_pi_apply (⟨j,hj⟩ : S) : Measurable (fun v : S → ℝ => v ⟨j,hj⟩))
  · simpa only [extendFields,dite_eq_right hj] using (measurable_const : Measurable (fun _ : S → ℝ => (0 : ℝ)))

private lemma representation (S : Finset ℕ) (E : Set Disorder)
    (loc : ∀ ω ν, (∀ j ∈ S, ω j = ν j) → (ω ∈ E ↔ ν ∈ E)) :
    (fun (ω : Disorder) (j : S) => ω j) ⁻¹' (extendFields S ⁻¹' E) = E := by
  ext ω
  exact loc _ _ fun j hj => by simp [extendFields,hj]

private lemma independent_pins (A B : CutHistory) (dis : Disjoint A.sites B.sites) (i j : ℕ) :
    law ((pin i ⁻¹' A.event) ∩ (pin j ⁻¹' B.event)) = A.pinned i * B.pinned j := by
  have ind : iIndepFun (fun (i : ℕ) (ω : Disorder) => ω i) law :=
    iIndepFun_infinitePi (P := fun _ : ℕ => WeakLink.unif) (X := fun _ x => x)
      (fun _ => measurable_id)
  have h := (ind.indepFun_finset A.sites B.sites dis (fun i => measurable_pi_apply i)).measure_inter_preimage_eq_mul
      _ _ (measurable_extend A.sites (measurable_pin i A.measurable))
          (measurable_extend B.sites (measurable_pin j B.measurable))
  simpa only [representation A.sites (pin i ⁻¹' A.event) (pin_local A i),representation B.sites (pin j ⁻¹' B.event) (pin_local B j),pinned] using h

/-- The pre-existing pin lies outside the child whose common shift is integrated. -/
private lemma pay (A B : CutHistory) (dis : Disjoint A.sites B.sites)
    (W : Set Disorder) (mw : MeasurableSet W) (r : ℝ≥0∞) (slice : ShiftSlice A.sites W r)
    (i : ℕ) (hi : i ∉ A.sites) :
    law (pin i ⁻¹' ((A.event ∩ B.event) ∩ W)) ≤ r * (A.faces * B.pinned i) := by
  let H := pin i ⁻¹' (A.event ∩ B.event)
  have inv (ω h) : shiftFields A.sites h ω ∈ H ↔ ω ∈ H := by
    change pin i (shiftFields A.sites h ω) ∈ A.event ∩ B.event ↔ _
    rw [pin_shift hi,Set.mem_inter_iff,A.invariant,B.shift_out dis]
    rfl
  have bound := law_slice_on_faces A.sites A.nonempty H (measurable_pin i (A.measurable.inter B.measurable)) inv
    (pin i ⁻¹' W) (measurable_pin i mw) r (fun ω => by
      simpa only [Set.mem_preimage,pin_shift hi] using (slice (pin i ω)))
  have factor (j) (hj : j ∈ A.sites) :
      law {ω | Function.update ω j (-1) ∈ H} = A.pinned j * B.pinned i := by
    rw [← independent_pins A B dis j i]
    congr 1
    ext ω
    change (pin i (pin j ω) ∈ A.event ∧ pin i (pin j ω) ∈ B.event) ↔ _
    rw [A.pin_out hi]
    have he : pin i (pin j ω) ∈ B.event ↔ pin i ω ∈ B.event := by
      apply pin_local
      intro n hn
      exact Function.update_of_ne (show n ≠ j from fun e => Finset.disjoint_left.mp dis hj (e ▸ hn)) ..
    rw [he]
    rfl
  rw [Finset.sum_congr rfl factor, ← Finset.sum_mul] at bound
  simpa only [H,Set.preimage_inter,faces] using bound

/-- A fixed-label window with opposite exact responses to shifts of the
two children. Subtracting a fixed centre from the gap preserves the hypotheses. -/
structure Window (A B : CutHistory) where
  disjoint : Disjoint A.sites B.sites
  gap : Disorder → ℝ
  measurable : Measurable gap
  local_on : ∀ ω ν, (∀ j ∈ A.sites ∪ B.sites, ω j = ν j) → gap ω = gap ν
  slope : ℝ
  nonzero : slope ≠ 0
  left : ∀ ω h, gap (shiftFields A.sites h ω) = gap ω + slope*h
  right : ∀ ω h, gap (shiftFields B.sites h ω) = gap ω + (-slope)*h

/-- A local test with controlled total window length along both child shifts. -/
structure SliceWindow (A B : CutHistory) where
  disjoint : Disjoint A.sites B.sites
  event : Set Disorder
  measurable : MeasurableSet event
  local_on : ∀ ω ν, (∀ j ∈ A.sites ∪ B.sites, ω j = ν j) → (ω ∈ event ↔ ν ∈ event)
  invariant : ∀ ω h, shiftFields (A.sites ∪ B.sites) h ω ∈ event ↔ ω ∈ event
  cost : ℝ≥0∞
  left : ShiftSlice A.sites event cost
  right : ShiftSlice B.sites event cost

lemma shift_union (A B : CutHistory) (dis : Disjoint A.sites B.sites) (ω h) :
    shiftFields (A.sites ∪ B.sites) h ω = shiftFields B.sites h (shiftFields A.sites h ω) := by
  funext j
  by_cases a : j ∈ A.sites
  · simp [shiftFields,a,Finset.disjoint_left.mp dis a]
  · by_cases b : j ∈ B.sites <;> simp [shiftFields,a,b]

namespace SliceWindow
variable {A B : CutHistory} (w : SliceWindow A B)

def merge : CutHistory where
  sites := A.sites ∪ B.sites
  nonempty := A.nonempty.mono Finset.subset_union_left
  event := (A.event ∩ B.event) ∩ w.event
  measurable := (A.measurable.inter B.measurable).inter w.measurable
  local_on ω ν eq := by
    simp only [Set.mem_inter_iff]
    rw [A.local_on ω ν (fun j hj => eq j (Finset.mem_union_left _ hj)),
      B.local_on ω ν (fun j hj => eq j (Finset.mem_union_right _ hj)),w.local_on ω ν eq]
  invariant ω h := by
    simp only [Set.mem_inter_iff,w.invariant]
    simp only [shift_union A B w.disjoint,A.shift_out w.disjoint.symm,
      B.invariant,A.invariant,B.shift_out w.disjoint]

private lemma pinned_left (i : ℕ) (hi : i ∉ B.sites) :
    w.merge.pinned i ≤ w.cost * (A.pinned i * B.faces) := by
  have h := pay B A w.disjoint.symm w.event w.measurable w.cost w.right i hi
  simpa only [pinned,merge,Set.inter_comm B.event A.event,mul_comm B.faces] using h

private lemma pinned_right (i : ℕ) (hi : i ∉ A.sites) :
    w.merge.pinned i ≤ w.cost * (A.faces * B.pinned i) :=
  pay A B w.disjoint w.event w.measurable w.cost w.left i hi

/-- Summing over inherited pins costs two per split, independently of the
sizes of the children. The unpinned law is covered by the same budget. -/
theorem merge_budget :
    w.merge.budget ≤ 2 * w.cost * A.budget * B.budget := by
  let r := w.cost
  have hp (C : CutHistory) {i} (hi : i ∉ C.sites) : C.pinned i = law C.event := by
    unfold pinned
    congr 1
    ext ω
    exact C.pin_out hi ω
  have unpinned : law w.merge.event ≤ r * (A.budget * B.budget) := by
    obtain ⟨i,hi⟩ := w.merge.sites.exists_notMem
    have outside : i ∉ A.sites ∪ B.sites := hi
    have h := w.pinned_left i (fun h => outside (Finset.mem_union_right _ h))
    rw [hp _ hi,hp _ (fun h => outside (Finset.mem_union_left _ h))] at h
    exact h.trans (by gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _)
  have pins : w.merge.faces ≤ r * (A.faces * B.faces) + r * (A.faces * B.faces) := by
    change (∑ i ∈ A.sites ∪ B.sites, w.merge.pinned i) ≤ _
    rw [Finset.sum_union w.disjoint]
    apply add_le_add
    · calc
        _ ≤ ∑ i ∈ A.sites, r * (A.pinned i * B.faces) := Finset.sum_le_sum fun i hi =>
            w.pinned_left i (Finset.disjoint_left.mp w.disjoint hi)
        _ = _ := by rw [← Finset.mul_sum,← Finset.sum_mul]; rfl
    · calc
        _ ≤ ∑ i ∈ B.sites, r * (A.faces * B.pinned i) := Finset.sum_le_sum fun i hi =>
            w.pinned_right i (Finset.disjoint_left.mp w.disjoint.symm hi)
        _ = _ := by rw [← Finset.mul_sum,← Finset.mul_sum]; rfl
  have hb : r * (A.faces * B.faces) ≤ r * (A.budget * B.budget) := by
    gcongr <;> exact le_max_right _ _
  have two : r * (A.budget * B.budget) + r * (A.budget * B.budget) =
      2 * r * A.budget * B.budget := by rw [← two_mul]; ac_rfl
  rw [← two]
  exact max_le (unpinned.trans le_self_add) (pins.trans (add_le_add hb hb))

end SliceWindow

namespace Window
variable {A B : CutHistory} (w : Window A B)

def asSlice (ε : ℝ) : SliceWindow A B where
  disjoint := w.disjoint
  event := {ω | |w.gap ω| ≤ ε}
  measurable := measurableSet_le w.measurable.abs measurable_const
  local_on ω ν eq := by simp only [Set.mem_ofPred_eq,w.local_on ω ν eq]
  invariant ω h := by
    simp only [Set.mem_ofPred_eq,shift_union A B w.disjoint,w.right,w.left]
    ring_nf
  cost := ENNReal.ofReal (ε/|w.slope|)
  left := by simpa only [sub_zero] using secant_slice A.sites w.gap w.nonzero w.left 0 ε
  right := by simpa only [sub_zero,abs_neg] using secant_slice B.sites w.gap (neg_ne_zero.mpr w.nonzero) w.right 0 ε

def merge (ε : ℝ) := (w.asSlice ε).merge

theorem merge_budget (ε : ℝ) :
    (w.merge ε).budget ≤ 2 * ENNReal.ofReal (ε/|w.slope|) * A.budget * B.budget :=
  (w.asSlice ε).merge_budget

private lemma family_slice {ι : Type*} [Fintype ι] (S : Finset ℕ)
    (f width : ι → Disorder → ℝ) (k : ι → ℝ) (hk : ∀ z, k z ≠ 0)
    (sec : ∀ z ω h, f z (shiftFields S h ω) = f z ω + k z*h)
    (fixed : ∀ z ω h, width z (shiftFields S h ω) = width z ω)
    (r : ℝ≥0∞) (bound : ∀ ω, ∑ z, ENNReal.ofReal (width z ω/|k z|) ≤ r) :
    ShiftSlice S (⋃ z, {ω | |f z ω| ≤ width z ω}) r := by
  intro ω
  let V (z : ι) := {y : ℝ | |f z (shiftFields S (y+1) ω)| ≤ width z ω}
  have lines : {y | shiftFields S (y+1) ω ∈ ⋃ z, {ν | |f z ν| ≤ width z ν}} = ⋃ z, V z := by
    ext y
    simp [V,fixed]
  rw [lines]
  apply (measure_iUnion_fintype_le WeakLink.unif V).trans
  apply le_trans _ (bound ω)
  apply Finset.sum_le_sum
  intro z _
  simpa only [V,Set.mem_ofPred_eq,sub_zero] using
    secant_slice S (f z) (hk z) (sec z) 0 (width z ω) ω

/-- Any member of a finite transition family may trigger the resonance.
Widths may be distributed among labels using the internal disorder. -/
def family {ι : Type*} [Fintype ι] (dis : Disjoint A.sites B.sites)
    (w : ι → Window A B) (width : ι → Disorder → ℝ) (mw : ∀ z, Measurable (width z))
    (loc : ∀ z ω ν, (∀ j ∈ A.sites ∪ B.sites, ω j = ν j) → width z ω = width z ν)
    (wl : ∀ z ω h, width z (shiftFields A.sites h ω) = width z ω)
    (wr : ∀ z ω h, width z (shiftFields B.sites h ω) = width z ω)
    (r : ℝ≥0∞) (bound : ∀ ω, ∑ z, ENNReal.ofReal (width z ω/|(w z).slope|) ≤ r) :
    SliceWindow A B where
  disjoint := dis
  event := ⋃ z, {ω | |(w z).gap ω| ≤ width z ω}
  measurable := MeasurableSet.iUnion fun z => measurableSet_le (w z).measurable.abs (mw z)
  local_on ω ν eq := by
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    exact exists_congr fun z => by rw [(w z).local_on ω ν eq,loc z ω ν eq]
  invariant ω h := by
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,shift_union A B dis]
    apply exists_congr
    intro z
    rw [(w z).right,(w z).left,wr,wl]
    ring_nf
  cost := r
  left := family_slice A.sites _ width _ (fun z => (w z).nonzero) (fun z => (w z).left) wl r bound
  right := family_slice B.sites _ width (fun z => -(w z).slope) (fun z => neg_ne_zero.mpr (w z).nonzero)
    (fun z => (w z).right) wr r (fun ω => by simpa only [abs_neg] using bound ω)

/-- An active crossing exchange in the physical box, after a fixed finite
sweep of internal exchange rotations. The boundary ZZ interaction is retained.
The gap is a diagonal difference in the frame specified by the sweep. -/
def crossing {L : ℕ} (A B : CutHistory) (J Δ : ℝ) (o n : ℕ) (S : Finset (Fin L))
    (leftSites : A.sites = regionFields o S) (rightSites : B.sites = regionFields o Sᶜ)
    (a b : ℕ → Fin L) (g : ℕ → ℝ) (internal : ∀ j < n, a j ∈ S ↔ b j ∈ S)
    (u v : Fin L) (hu : u ∈ S) (hv : v ∉ S) (s : Config L) (active : s u ≠ s v)
    (c : ℝ) : Window A B := by
  let p (j : ℕ) (x : Config L) := x ∘ Equiv.swap (a j) (b j)
  let t := s ∘ Equiv.swap u v
  let k := blockCharge S s - blockCharge S t
  have inv (j : ℕ) (_ : j < n) : Function.Involutive (p j) := by intro x; funext l; simp [p]
  have rate : |k| = 2 := crossing_charge_abs S u v hu hv s active
  have opp : blockCharge Sᶜ s - blockCharge Sᶜ t = -k := by
    change _ - _ = -(_ - _)
    rw [neg_sub,← neg_sub (blockCharge Sᶜ t) (blockCharge Sᶜ s)]
    simp [t,charge_swap_sub,hu,hv]
  refine {
    disjoint := ?_
    gap := fun ω => sweepGap p g J Δ o n s t ω - c
    slope := k
    nonzero := fun e => by simp [e] at rate
    measurable := (((Complex.measurable_re.comp (measurable_sweep_entry p g J Δ o n s s)).sub
      (Complex.measurable_re.comp (measurable_sweep_entry p g J Δ o n t t))).sub measurable_const)
    local_on := ?_
    left := ?_
    right := ?_
  }
  · rw [leftSites,rightSites]
    apply (Finset.disjoint_map _).mpr
    exact Finset.disjoint_left.mpr fun _ hj hc => (Finset.mem_compl.mp hc) hj
  · intro ω ν eq
    have same : boxHam J Δ ω o L = boxHam J Δ ν o L := by
      unfold boxHam chainHam
      apply Finset.sum_congr rfl
      intro j _
      have hj : o+j.val ∈ A.sites ∪ B.sites := by
        rw [leftSites,rightSites,Finset.mem_union,mem_regionFields,mem_regionFields]
        by_cases h : j ∈ S <;> simp [h]
      simp only [eq _ hj]
    simp only [sweepGap,same]
  · intro ω h
    rw [leftSites,sweepGap_block_shift p g J Δ o n S inv
      (fun j hj => blockCharge_swap_preserved S _ _ (internal j hj))]
    dsimp only [k]; ring
  · intro ω h
    rw [rightSites,sweepGap_block_shift p g J Δ o n Sᶜ inv
      (fun j hj => blockCharge_swap_preserved Sᶜ _ _ (by simpa using not_congr (internal j hj))),opp]
    ring

theorem crossing_abs_slope {L : ℕ} (A B : CutHistory) (J Δ : ℝ) (o n : ℕ) (S : Finset (Fin L))
    (leftSites : A.sites = regionFields o S) (rightSites : B.sites = regionFields o Sᶜ)
    (a b : ℕ → Fin L) (g : ℕ → ℝ) (internal : ∀ j < n, a j ∈ S ↔ b j ∈ S)
    (u v : Fin L) (hu : u ∈ S) (hv : v ∉ S) (s : Config L) (active : s u ≠ s v)
    (c : ℝ) :
    |(crossing A B J Δ o n S leftSites rightSites a b g internal u v hu hv s active c).slope| = 2 :=
  crossing_charge_abs S u v hu hv s active

end Window

/-- A fixed finite binary tree, retaining the product of its node costs. -/
inductive Tree : CutHistory → ℝ≥0∞ → Prop where
  | leaf (A : CutHistory) (h : A.sites.card = 1) : Tree A 1
  | node {A B : CutHistory} {a b : ℝ≥0∞} (w : Window A B) (ε : ℝ)
      (left : Tree A a) (right : Tree B b) :
      Tree (w.merge ε) (2 * ENNReal.ofReal (ε/|w.slope|) * a * b)

  | family {A B : CutHistory} {a b : ℝ≥0∞} (w : SliceWindow A B)
      (left : Tree A a) (right : Tree B b) : Tree w.merge (2 * w.cost * a * b)

theorem Tree.singleton (i : ℕ) : Tree (CutHistory.singleton i) 1 :=
  .leaf _ (Finset.card_singleton _)

theorem Tree.bound {A : CutHistory} {a : ℝ≥0∞} (tree : Tree A a) :
    A.budget ≤ a := by
  induction tree with
  | leaf A h =>
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
    exact max_le (prob_le_one) (by simp only [faces,hi,Finset.sum_singleton,pinned]; exact prob_le_one)
  | node w ε _ _ left right =>
    exact (w.merge_budget ε).trans (by gcongr)

  | family w _ _ left right =>
    exact w.merge_budget.trans (by gcongr)

theorem Tree.probability {A : CutHistory} {a : ℝ≥0∞} (tree : Tree A a) :
    law A.event ≤ a := (le_max_left _ _).trans tree.bound

end CutHistory
end BoundedMBL
