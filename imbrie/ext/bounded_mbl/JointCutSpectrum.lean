import imbrie.ext.bounded_mbl.CutTreeWindows
import imbrie.ext.bounded_mbl.SectorSpacing

/-! # Exact cut levels resolved by the magnetizations on both children -/

open MBL MBL.Imbrie Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- Two nonempty parts of a physical box, with one field anchor on each side. -/
structure SplitBox (L : ℕ) where
  offset : ℕ
  left : Finset (Fin L)
  i : Fin L
  j : Fin L
  hi : i ∈ left
  hj : j ∉ left

namespace SplitBox
variable (b : SplitBox L)

def charges (s : Config L) := (blockCharge b.left s, blockCharge b.leftᶜ s)

theorem charge_sum (s : Config L) :
    (b.charges s).1 + (b.charges s).2 = blockCharge Finset.univ s :=
  Finset.sum_add_sum_compl ..

/-- Conservation of the total charge makes the two-charge decomposition
exactly the physical hopping cut, including the crossing ZZ interaction. -/
theorem pinch_eq (J Δ : ℝ) (ω : Disorder) :
    sectorPinch b.charges (boxHam J Δ ω b.offset L) =
      chargePinch b.left (boxHam J Δ ω b.offset L) := by
  ext s t
  by_cases left : blockCharge b.left s = blockCharge b.left t
  · by_cases both : b.charges s = b.charges t
    · simp [sectorPinch,chargePinch,both,left]
    · have total : blockCharge Finset.univ s ≠ blockCharge Finset.univ t := by
        intro eq
        apply both
        apply Prod.ext left
        linarith [b.charge_sum s,b.charge_sum t,show (b.charges s).1 = (b.charges t).1 from left]
      have hz := congrFun (congrFun (chargePinch_univ J Δ ω b.offset L) s) t
      simpa [sectorPinch,chargePinch,both,left,total] using hz
  · have diff : b.charges s ≠ b.charges t := fun eq => left (congrArg Prod.fst eq)
    simp [sectorPinch,chargePinch,left,diff]

/-- The internal fields available to a label-selection rule. -/
def shape (ω : Disorder) (a : Fin L) : ℝ :=
  ω (b.offset+a.val) - if a ∈ b.left then ω (b.offset+b.i.val) else ω (b.offset+b.j.val)

theorem measurable_shape : Measurable b.shape := by
  apply Measurable.of_eval
  intro a
  by_cases h : a ∈ b.left <;> simp [shape,h] <;> fun_prop

theorem shape_left (ω : Disorder) (h : ℝ) :
    b.shape (shiftFields (regionFields b.offset b.left) h ω) = b.shape ω := by
  funext a
  by_cases ha : a ∈ b.left <;> simp [shape,shiftFields,mem_regionFields,ha,b.hi,b.hj]

theorem shape_right (ω : Disorder) (h : ℝ) :
    b.shape (shiftFields (regionFields b.offset b.leftᶜ) h ω) = b.shape ω := by
  funext a
  by_cases ha : a ∈ b.left <;> simp [shape,shiftFields,mem_regionFields,ha,b.hi,b.hj]

private def centered (ω : Disorder) :=
  shiftFields (regionFields b.offset b.leftᶜ) (-(ω (b.offset+b.j.val)))
    (shiftFields (regionFields b.offset b.left) (-(ω (b.offset+b.i.val))) ω)

private theorem centered_value (ω : Disorder) (a : Fin L) :
    b.centered ω (b.offset+a.val) = b.shape ω a := by
  by_cases ha : a ∈ b.left <;> simp [centered,shape,shiftFields,mem_regionFields,ha,sub_eq_add_neg]

private lemma measurable_centered : Measurable b.centered := by
  apply Measurable.of_eval
  intro a
  by_cases l : a ∈ regionFields b.offset b.left <;> by_cases r : a ∈ regionFields b.offset b.leftᶜ <;>
    simp [centered,shiftFields,l,r] <;> fun_prop

private lemma centerHam_congr (J Δ : ℝ) {ω ν : Disorder} (same : b.shape ω = b.shape ν) :
    boxHam J Δ (b.centered ω) b.offset L = boxHam J Δ (b.centered ν) b.offset L := by
  unfold boxHam chainHam
  apply Finset.sum_congr rfl
  intro a _
  simp only [centered_value,same]

def anchorEnergy (ω : Disorder) (s : Config L) :=
  ω (b.offset+b.i.val)*(b.charges s).1 + ω (b.offset+b.j.val)*(b.charges s).2

/-- A measurable labeling of every level, including degeneracies. -/
def energy (J Δ : ℝ) (ω : Disorder) (s : Config L) :=
  sectorEigen b.charges _ (boxHam_isHermitian J Δ (b.centered ω) b.offset L) s + b.anchorEnergy ω s

theorem measurable_energy (J Δ : ℝ) (s : Config L) :
    Measurable (fun ω => b.energy J Δ ω s) := by
  apply Measurable.add
  · exact (measurable_sectorEigen b.charges (fun ω => boxHam J Δ ω b.offset L)
      (fun _ => boxHam_isHermitian ..) (fun a c => measurable_sweep_entry (fun _ => id)
      (fun _ => 0) J Δ b.offset 0 a c) s).comp b.measurable_centered
  · unfold anchorEnergy; fun_prop

private lemma core_congr (J Δ : ℝ) {ω ν : Disorder} (same : b.shape ω = b.shape ν) (s : Config L) :
    sectorEigen b.charges _ (boxHam_isHermitian J Δ (b.centered ω) b.offset L) s =
    sectorEigen b.charges _ (boxHam_isHermitian J Δ (b.centered ν) b.offset L) s := by
  congr 1
  exact b.centerHam_congr J Δ same

theorem energy_left (J Δ : ℝ) (ω : Disorder) (h : ℝ) (s : Config L) :
    b.energy J Δ (shiftFields (regionFields b.offset b.left) h ω) s =
      b.energy J Δ ω s + h*(b.charges s).1 := by
  simp only [energy,b.core_congr J Δ (b.shape_left ω h) s,anchorEnergy,shiftFields,mem_regionFields,b.hi,b.hj,ite_true,ite_false]
  ring

theorem energy_right (J Δ : ℝ) (ω : Disorder) (h : ℝ) (s : Config L) :
    b.energy J Δ (shiftFields (regionFields b.offset b.leftᶜ) h ω) s =
      b.energy J Δ ω s + h*(b.charges s).2 := by
  simp only [energy,b.core_congr J Δ (b.shape_right ω h) s,anchorEnergy,shiftFields,mem_regionFields,Finset.mem_compl,b.hi,b.hj,not_true_eq_false,not_false_eq_true,ite_true,ite_false]
  ring

private lemma recover (J Δ : ℝ) (ω : Disorder) :
    boxHam J Δ ω b.offset L = boxHam J Δ (b.centered ω) b.offset L +
      diagonal (fun s => (b.anchorEnergy ω s : ℂ)) := by
  unfold centered
  rw [boxHam_shiftFields,boxHam_shiftFields,add_assoc,add_assoc,diagonal_add,diagonal_add]
  simp [anchorEnergy,charges]

/-- Changing every field in the box by h preserves the centered matrix.
The formula allows arbitrary changes outside the physical box. -/
theorem energy_common_add (J Δ : ℝ) {ω ν : Disorder} (h : ℝ)
    (fields : ∀ r : Fin L, ν (b.offset+r.val) = ω (b.offset+r.val)+h) (s : Config L) :
    b.energy J Δ ν s = b.energy J Δ ω s + h*blockCharge Finset.univ s := by
  have same : b.shape ν=b.shape ω := by
    funext r
    by_cases hr : r ∈ b.left <;> simp [shape,fields,hr]
  rw [← b.charge_sum]
  simp only [energy,b.core_congr J Δ same s,anchorEnergy,fields]
  ring

def BareSectorSep (Δ : ℝ) (ω : Disorder) (δ : ℝ) : Prop :=
  ∀ s t : Config L, b.charges s = b.charges t → s ≠ t →
    δ ≤ |bareEnergy Δ ω b.offset L s - bareEnergy Δ ω b.offset L t|

/-- The two anchor fields cancel within a joint sector, so spacing inside
each sector is unchanged by either child shift. -/
theorem bareSectorSep_shape (Δ : ℝ) {ω ν : Disorder} (same : b.shape ω=b.shape ν) (δ : ℝ) :
    b.BareSectorSep Δ ω δ ↔ b.BareSectorSep Δ ν δ := by
  have gaps (s t : Config L) (eq : b.charges s=b.charges t) :
      bareEnergy Δ ω b.offset L s - bareEnergy Δ ω b.offset L t =
      bareEnergy Δ ν b.offset L s - bareEnergy Δ ν b.offset L t := by
    have ew (u : Config L) := congrArg (fun M : Op L => (M u u).re) (b.recover 0 Δ ω)
    have ev (u : Config L) := congrArg (fun M : Op L => (M u u).re) (b.recover 0 Δ ν)
    have centre := b.centerHam_congr 0 Δ same
    simp only [bareEnergy,Matrix.add_apply,diagonal_apply_eq,Complex.add_re,Complex.ofReal_re,centre] at ew ev ⊢
    have ww := ew s; have wt := ew t; have vs := ev s; have vt := ev t
    simp only [anchorEnergy,eq] at ww wt vs vt
    linarith
  unfold BareSectorSep
  exact forall_congr' fun s => forall_congr' fun t => forall_congr' fun eq => by rw [gaps s t eq]

/-- All levels are exact in one common unitary frame preserving both charges. -/
theorem energy_exact (J Δ : ℝ) (ω : Disorder) :
    ∃ U : unitaryGroup (Config L) ℂ,
      (∀ s t, b.charges s ≠ b.charges t → (U : Op L) s t = 0) ∧
      inEigenbasis U (chargePinch b.left (boxHam J Δ ω b.offset L)) =
        diagonal (fun s => (b.energy J Δ ω s : ℂ)) := by
  let H₀ := boxHam J Δ (b.centered ω) b.offset L
  let d (s : Config L) : ℂ := b.anchorEnergy ω s
  obtain ⟨U,off,diag⟩ := sectorFrame b.charges H₀ (boxHam_isHermitian ..)
  have comm : Commute (U : Op L) (diagonal d) := by
    ext s t
    rw [mul_diagonal,diagonal_mul]
    by_cases he : b.charges s = b.charges t
    · simp [d,anchorEnergy,he,mul_comm]
    · simp [off s t he]
  have pin : sectorPinch b.charges (H₀+diagonal d) = sectorPinch b.charges H₀+diagonal d := by
    ext s t
    by_cases he : s=t
    · subst t; simp [sectorPinch]
    · simp [sectorPinch,diagonal_apply_ne _ he]
  refine ⟨U,off,?_⟩
  rw [← b.pinch_eq,b.recover,pin]
  unfold inEigenbasis at diag ⊢
  rw [mul_add,add_mul,diag,comm.eq,mul_assoc,show (U:Op L)*star (U:Op L)=1 from Unitary.coe_mul_star_self U,mul_one,diagonal_add]
  simp only [energy,Complex.ofReal_add,H₀,d]

/-- A physical box test invariant under a common field shift needs one
diameter estimate. The opposite child shift gives the same tree cost. -/
theorem window_of_shift_diameter (W : Set Disorder) (mw : MeasurableSet W) (r : ℝ)
    (common : ∀ {ω ν : Disorder} (h : ℝ), (∀ k : Fin L, ν (b.offset+k.val)=ω (b.offset+k.val)+h) →
      (ν ∈ W ↔ ω ∈ W))
    (diam : ∀ ω x y, shiftFields (regionFields b.offset b.left) x ω ∈ W →
      shiftFields (regionFields b.offset b.left) y ω ∈ W → |x-y| ≤ 2*r)
    (A B : CutHistory) (ls : A.sites=regionFields b.offset b.left) (rs : B.sites=regionFields b.offset b.leftᶜ) :
    ∃ w : CutHistory.SliceWindow A B, w.event=W ∧ w.cost=ENNReal.ofReal r := by
  have covers (k : Fin L) : b.offset+k.val ∈ A.sites ∪ B.sites := by simp [ls,rs,mem_regionFields,Classical.em]
  have opposite (ω : Disorder) (h : ℝ) :
      shiftFields B.sites h ω ∈ W ↔ shiftFields (regionFields b.offset b.left) (-h) ω ∈ W := by
    apply common h
    intro k; by_cases hk : k ∈ b.left <;> simp [rs,shiftFields,mem_regionFields,hk]
  refine ⟨{
    disjoint := ls ▸ rs ▸ (Finset.disjoint_map _).mpr
      (Finset.disjoint_left.mpr fun _ hl hr => Finset.mem_compl.mp hr hl)
    event := W
    measurable := mw
    local_on := fun ω ν h => common 0 fun k => by simpa using h _ (covers k)
    invariant := fun ω h => common h fun k => by simp [shiftFields,covers]
    cost := _
    left := ?_
    right := ?_ },rfl,rfl⟩
  · rw [ls]; intro ω; apply unif_le_of_diameter; intro x hx y hy
    simpa only [add_sub_add_right_eq_sub] using diam ω (x+1) (y+1) hx hy
  · intro ω; apply unif_le_of_diameter; intro x hx y hy
    have bound := diam ω (-(x+1)) (-(y+1)) ((opposite ω (x+1)).mp hx) ((opposite ω (y+1)).mp hy)
    rwa [show -(x+1) - -(y+1) = -(x-y) by ring,abs_neg] at bound

private theorem shape_congr {ω ν : Disorder}
    (fields : ∀ a : Fin L, ω (b.offset+a.val) = ν (b.offset+a.val)) : b.shape ω = b.shape ν := by
  funext a
  simp only [shape,fields]

private theorem box_fields (A B : CutHistory)
    (leftSites : A.sites = regionFields b.offset b.left) (rightSites : B.sites = regionFields b.offset b.leftᶜ)
    {ω ν : Disorder} (eq : ∀ j ∈ A.sites ∪ B.sites, ω j = ν j) (a : Fin L) :
    ω (b.offset+a.val) = ν (b.offset+a.val) := by
  apply eq
  rw [leftSites,rightSites,Finset.mem_union,mem_regionFields,mem_regionFields,Finset.mem_compl]
  exact Classical.em _

/-- The pair and the window centre can be selected using all the internal
field differences in the box. Only the two common shifts are reserved. -/
def selectedWindow (J Δ : ℝ) (A B : CutHistory)
    (leftSites : A.sites = regionFields b.offset b.left)
    (rightSites : B.sites = regionFields b.offset b.leftᶜ)
    (s t : (Fin L → ℝ) → Config L) (ms : Measurable s) (mt : Measurable t)
    (c : (Fin L → ℝ) → ℝ) (mc : Measurable c)
    (k : ℝ) (hk : k ≠ 0)
    (transfer : ∀ x, (b.charges (s x)).1 - (b.charges (t x)).1 = k)
    (total : ∀ x, blockCharge Finset.univ (s x) = blockCharge Finset.univ (t x)) :
    CutHistory.Window A B := by
  let E (ω : Disorder) (u : Config L) := b.energy J Δ ω u
  have joint : Measurable (fun p : Disorder × Config L => E p.1 p.2) :=
    measurable_from_prod_countable_left (b.measurable_energy J Δ)
  have opp (x) : (b.charges (s x)).2 - (b.charges (t x)).2 = -k := by
    linarith [b.charge_sum (s x),b.charge_sum (t x),total x,transfer x]
  refine {
    disjoint := ?_
    gap := fun ω => E ω (s (b.shape ω)) - E ω (t (b.shape ω)) - c (b.shape ω)
    measurable := ((joint.comp (measurable_id.prodMk (ms.comp b.measurable_shape))).sub
      (joint.comp (measurable_id.prodMk (mt.comp b.measurable_shape)))).sub (mc.comp b.measurable_shape)
    slope := k
    nonzero := hk
    local_on := ?_
    left := ?_
    right := ?_
  }
  · rw [leftSites,rightSites]
    apply (Finset.disjoint_map _).mpr
    exact Finset.disjoint_left.mpr fun _ hl hr => Finset.mem_compl.mp hr hl
  · intro ω ν eq
    have fields := b.box_fields A B leftSites rightSites eq
    have same := b.shape_congr fields
    have levels (u : Config L) : E ω u = E ν u := by
      simp only [E,energy,b.core_congr J Δ same u,anchorEnergy,fields]
    simp only [same,levels]
  · intro ω h
    rw [leftSites]
    simp only [b.shape_left,E,b.energy_left]
    linear_combination h * transfer (b.shape ω)
  · intro ω h
    rw [rightSites]
    simp only [b.shape_right,E,b.energy_right]
    linear_combination h * opp (b.shape ω)

/-- All candidate pairs are tested on the same physical sample. When
widths are concentrated on a few levels, only their sum divided by the
respective transferred charges enters the tree cost. -/
def transferFamily {ι : Type*} [Fintype ι] (J Δ : ℝ) (A B : CutHistory)
    (leftSites : A.sites = regionFields b.offset b.left)
    (rightSites : B.sites = regionFields b.offset b.leftᶜ)
    (s t : ι → (Fin L → ℝ) → Config L) (ms : ∀ z, Measurable (s z)) (mt : ∀ z, Measurable (t z))
    (c width : ι → (Fin L → ℝ) → ℝ) (mc : ∀ z, Measurable (c z)) (mw : ∀ z, Measurable (width z))
    (k : ι → ℝ) (hk : ∀ z, k z ≠ 0)
    (transfer : ∀ z x, (b.charges (s z x)).1 - (b.charges (t z x)).1 = k z)
    (total : ∀ z x, blockCharge Finset.univ (s z x) = blockCharge Finset.univ (t z x))
    (r : ℝ≥0∞) (bound : ∀ x, ∑ z, ENNReal.ofReal (width z x / |k z|) ≤ r) :
    CutHistory.SliceWindow A B := by
  let w z := b.selectedWindow J Δ A B leftSites rightSites (s z) (t z) (ms z) (mt z)
    (c z) (mc z) (k z) (hk z) (transfer z) (total z)
  have dis : Disjoint A.sites B.sites := by
    rw [leftSites,rightSites]
    apply (Finset.disjoint_map _).mpr
    exact Finset.disjoint_left.mpr fun _ hl hr => Finset.mem_compl.mp hr hl
  exact CutHistory.Window.family dis w (fun z ω => width z (b.shape ω))
    (fun z => (mw z).comp b.measurable_shape)
    (fun z _ _ eq => congrArg (width z) (b.shape_congr (b.box_fields A B leftSites rightSites eq)))
    (fun _ ω h => by rw [leftSites,b.shape_left ω h])
    (fun _ ω h => by rw [rightSites,b.shape_right ω h]) r (fun ω => bound (b.shape ω))

end SplitBox
end BoundedMBL
