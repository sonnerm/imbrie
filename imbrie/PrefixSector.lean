import imbrie.BirthConstruction
import imbrie.ConnectorGradedProfileExact
import imbrie.FirstRemainderTrial

/-! Ordinary-spin prefix sectors. Visits are in box-relative coordinates.
The inverse reads the translate of that interval in disorder coordinates. -/
noncomputable section
open MBL Matrix BoundedMBL.Interaction
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Prefix
open Birth.Geometry (Ival)
open Birth.Stage (Numerics Cutoff)
open GraphRotation (op)
open GraphRecursion (add_cancel_right)

variable {L : ℕ}

def InBuffer (I : Ival) (i : Fin L) : Prop :=
  I.lo ≤ (i.val : ℤ) + 1 ∧ (i.val : ℤ) ≤ I.hi + 1

def Reads (I : Ival) (f : Config L → ℝ) : Prop :=
  ∀ s t, (∀ i, InBuffer I i → s i = t i) → f s = f t

def Joins (I J : Ival) : Prop := I.lo ≤ J.hi + 1 ∧ J.lo ≤ I.hi + 1

structure Term (L : ℕ) (skew : Bool) where
  degree : ℕ
  positive : 0 < degree
  visit : Ival
  flip : Config L
  row : Config L → ℝ
  inside : ∀ i, ¬ visit.Mem i.val → flip i = 0
  reads : Reads visit row
  paired : ∀ s, row (s + flip) = if skew then -row s else row s

abbrev Regular (L : ℕ) := Term L false
abbrev Generator (L : ℕ) := Term L true

def Term.value {b : Bool} (x : Term L b) : Op L := op x.flip x.row

theorem generator_skew (g : Generator L) : star g.value = -g.value := by
  rw [Term.value, GraphRotation.ConnectorGraded.Exact.op_star]
  ext s t
  by_cases h : t = s + g.flip <;> simp [op, g.paired,h]

theorem regular_hermitian (x : Regular L) : x.value.IsHermitian := by
  change star x.value = _
  rw [Term.value, GraphRotation.ConnectorGraded.Exact.op_star]
  congr 1
  funext s
  exact x.paired s

def leaf (γ : ℝ) (ω : Disorder) (o : ℤ) (i : Fin L) : Regular L where
  degree := 1
  positive := by decide
  visit := Ival.point i.val
  flip := Pi.single i 1
  row _ := γ * transverse ω (o+i.val)
  inside j hj := Pi.single_eq_of_ne (fun (h : j = i) => by subst j; exact hj ⟨le_rfl, by simp [Ival.point,Ival.hi]⟩) _
  reads _ _ _ := rfl
  paired _ := rfl

theorem leaf_value (γ : ℝ) (ω : Disorder) (o : ℤ) (i : Fin L) :
    (leaf γ ω o i).value = flipTerm γ ω o i := by
  ext s t
  have shift : s + Pi.single i 1 = flip s i := by
    ext j
    by_cases eq : j = i
    · subst j
      simp only [Pi.add_apply, Pi.single_eq_same, flip_same]
      generalize s i = v
      fin_cases v <;> decide
    · simp [Pi.single_eq_of_ne eq, flip_other s eq]
  rw [flipTerm, FirstRotation.transverse_entry]
  simp only [Term.value, leaf, op, shift, flip]

def scale (c : ℝ) (x : Regular L) : Regular L :=
  {x with row := fun s => c * x.row s
          reads := fun s t h => congrArg (c * ·) (x.reads s t h)
          paired := fun s => by simp [x.paired]}

theorem scale_value (c : ℝ) (x : Regular L) : (scale c x).value = (c : ℂ) • x.value := by
  ext s t
  by_cases h : t = s + x.flip <;> simp [Term.value, op, scale, h]

/-- Split a single sector, keeping a zero occurrence on the unused side. -/
def diagonalPart (x : Regular L) := scale (if x.flip = 0 then 1 else 0) x
def offPart (x : Regular L) := scale (if x.flip = 0 then 0 else 1) x

theorem split_value (x : Regular L) : (diagonalPart x).value + (offPart x).value = x.value := by
  by_cases h : x.flip = 0 <;> simp [diagonalPart, offPart, scale_value, h]

theorem pinch_value (x : Regular L) :
    (diagonalPart x).value = diagonal (fun s => x.value s s) := by
  ext s t
  by_cases h : x.flip = 0
  · simp [diagonalPart,scale,h,Term.value,op,diagonal_apply,eq_comm]
  · simp [diagonalPart,scale,h,Term.value,op,diagonal_apply]

def gap (ω : Disorder) (o : ℤ) (x : Regular L) (s : Config L) : ℝ :=
  bareEnergy ω o s - bareEnergy ω o (s+x.flip)

theorem gap_reads (ω : Disorder) (o : ℤ) (x : Regular L) : Reads x.visit (gap ω o x) := by
  intro s t ht
  let S := Finset.univ.filter fun i : Fin L => x.visit.Mem i.val
  let W := Finset.univ.filter fun i : Fin L => InBuffer x.visit i
  have contain : ∀ i ∈ S, ball i 1 ⊆ W := by
    intro i hi j hj
    have hh := (Finset.mem_filter.mp hi).2
    have hb := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold Ival.Mem at hh
    unfold InBuffer
    omega
  have same (u : Config L) (j : Fin L) (hj : j ∉ S) : u j = (u+x.flip) j := by
    have h : ¬ x.visit.Mem j.val := by simpa [S] using hj
    simp [x.inside j h]
  have e (u v : Config L) (hu : ∀ i, InBuffer x.visit i → u i = v i) :
      splice W u 0 = splice W v 0 := by
    funext j
    by_cases hj : j ∈ W
    · simp [splice,hj,hu j (Finset.mem_filter.mp hj).2]
    · simp [splice,hj]
  unfold gap
  rw [Multiscale.FirstRemainderTrial.bare_gap_local ω o S W contain s _ (same s),
    Multiscale.FirstRemainderTrial.bare_gap_local ω o S W contain t _ (same t), e s t ht,
    e (s+x.flip) (t+x.flip) (fun j hj => by simp [ht j hj])]

def cutoff (n : Numerics) (ω : Disorder) (o : ℤ) (I : Ival) : ℝ :=
  Birth.Records.radius ⟨o+I.lo,I.span⟩ ω * n.ε ^ n.κpre

def invert (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (x : Regular L) : Generator L where
  degree := x.degree
  positive := x.positive
  visit := x.visit
  flip := x.flip
  row s := χ.fδ (cutoff n ω o x.visit) (gap ω o x s) * x.row s
  inside := x.inside
  reads := fun s t h => by dsimp only; rw [gap_reads ω o x s t h, x.reads s t h]
  paired s := by
    have h : gap ω o x (s+x.flip) = -gap ω o x s := by simp [gap, add_cancel_right]
    rw [h, x.paired]
    simp only [Bool.false_eq_true, ↓reduceIte, Cutoff.fδ, neg_div, χ.even, div_neg, neg_mul]

private theorem buffer_mono {I J : Ival} (h : I ≤ J) (i : Fin L) (hi : InBuffer I i) :
    InBuffer J i := by
  obtain ⟨h₁,h₂⟩ := h
  unfold InBuffer at *
  omega

def bracket (g : Generator L) (x : Regular L) : Regular L where
  degree := g.degree + x.degree
  positive := Nat.add_pos_left g.positive _
  visit := g.visit.hull x.visit
  flip := g.flip + x.flip
  row s := g.row s * x.row (s+g.flip) - x.row s * g.row (s+x.flip)
  inside i hi := by
    have out (I : Ival) (h : I ≤ g.visit.hull x.visit) : ¬ I.Mem i.val := by
      intro hm
      exact hi ⟨h.1.trans hm.1,hm.2.trans h.2⟩
    simp [g.inside i (out _ (Ival.left_le_hull ..)), x.inside i (out _ (Ival.right_le_hull ..))]
  reads s t h := by
    dsimp only
    have hg := fun i => buffer_mono (Ival.left_le_hull g.visit x.visit) (L := L) i
    have hx := fun i => buffer_mono (Ival.right_le_hull g.visit x.visit) (L := L) i
    rw [g.reads s t (fun i hi => h i (hg i hi)), x.reads s t (fun i hi => h i (hx i hi)),
      x.reads (s+g.flip) (t+g.flip) (fun i hi => by simp [h i (hx i hi)]),
      g.reads (s+x.flip) (t+x.flip) (fun i hi => by simp [h i (hg i hi)])]
  paired s := by
    have a : s + (g.flip+x.flip) = (s+x.flip)+g.flip := by abel
    have b : s + (g.flip+x.flip) = (s+g.flip)+x.flip := by abel
    rw [show s + (g.flip+x.flip) + g.flip = s+x.flip by rw [a, add_cancel_right],
      show s + (g.flip+x.flip) + x.flip = s+g.flip by rw [b, add_cancel_right],
      show g.row (s+(g.flip+x.flip)) = -g.row (s+x.flip) by rw [a]; exact g.paired _,
      show x.row (s+(g.flip+x.flip)) = x.row (s+g.flip) by rw [b]; exact x.paired _]
    simp only [x.paired, g.paired, Bool.false_eq_true, ↓reduceIte]
    ring

theorem bracket_value (g : Generator L) (x : Regular L) :
    (bracket g x).value = ad g.value x.value := by
  simp only [ad_apply,Term.value,GraphRotation.op_mul]
  rw [add_comm x.flip g.flip]
  ext s t
  by_cases h : t = s+(g.flip+x.flip) <;> simp [bracket,op,h]

theorem separated_zero (g : Generator L) (x : Regular L) (h : ¬ Joins g.visit x.visit) :
    (bracket g x).value = 0 := by
  have disj {I J : Ival} (hh : ¬ Joins I J) (i : Fin L) (hi : InBuffer I i) : ¬ J.Mem i.val := by
    unfold InBuffer at hi
    unfold Joins at hh
    unfold Ival.Mem
    omega
  have h' : ¬ Joins x.visit g.visit := fun hh => h ⟨hh.2,hh.1⟩
  have ex (s : Config L) : x.row (s+g.flip) = x.row s := x.reads _ _ fun i hi => by
    simp [g.inside i (disj h' i hi)]
  have eg (s : Config L) : g.row (s+x.flip) = g.row s := g.reads _ _ fun i hi => by
    simp [x.inside i (disj h i hi)]
  ext s t
  simp [Term.value,op,bracket,ex,eg,mul_comm]

end ImbrieModel.Prefix
