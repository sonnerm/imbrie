import imbrie.GraphOrderRotation

/-! # Historical order cutoff for the exact finite-box BCH recursion

A finite set of active keys suffices up to a chosen order N. Corrections at
larger arities are stored as series of graded keys, and are transported by
later conjugations. Thus evaluation gives the full finite-box matrix.
-/

noncomputable section
open MBL Matrix NormedSpace BoundedMBL.Interaction
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.GraphRotation

variable {L N : ℕ}
attribute [local instance] Classical.propDecidable

/-- Provenance of terms beyond the working order. Every new series consists
of explicit keys above N. Conjugating it attaches positive-degree generators. -/
inductive Tail (L N : ℕ) where
  | zero
  | series (K : ℕ → Family L) (rows : ∀ j, Rows (K j))
      (above : ∀ j i, N < (K j).degree i)
  | transport (G : Family L) (g : Rows G) (positive : ∀ i, 1 ≤ G.degree i) (old : Tail L N)
  | add (a b : Tail L N)

def Tail.value : Tail L N → Op L
  | .zero => 0
  | .series K rows _ => ∑' j, (K j).total (rows j)
  | .transport G g _ old => exp (G.total g) * old.value * exp (-G.total g)
  | .add a b => a.value + b.value

/-- Fields enter the state through its energy and its rows. Each operation
acts pointwise on these functions of disorder, with a field-independent label type. -/
structure State (F : Family L) (N : ℕ) where
  energy : Config L → ℝ
  rows : Rows F
  tail : Tail L N

def State.value {F : Family L} (X : State F N) :=
  diag X.energy + F.total X.rows + X.tail.value

def outgoing (F : Family L) (hi N : ℕ) : Family L where
  Label := (F.select (fun i => hi ≤ F.degree i)).Label ⊕
    ((j : Fin N) × (layer (generators F hi) F (j.val+1)).Label)
  finite := inferInstance
  degree
    | .inl i => F.degree i.val
    | .inr ⟨j,c⟩ => (layer (generators F hi) F (j.val+1)).degree c
  flip
    | .inl i => F.flip i.val
    | .inr ⟨j,c⟩ => (layer (generators F hi) F (j.val+1)).flip c

def outgoingRows (F : Family L) (hi N : ℕ) (g : Rows (generators F hi)) (b : Rows F) :
    Rows (outgoing F hi N)
  | .inl i => b i.val
  | .inr ⟨j,c⟩ => correction F hi g b (j.val+1) c

def Lower (F : Family L) (lo : ℕ) := ∀ i, lo ≤ F.degree i

private theorem correction_lower (F : Family L) (lo hi : ℕ) (h : Lower F lo) (p : ℕ)
    (c : (layer (generators F hi) F p).Label) :
    (p+1)*lo ≤ (layer (generators F hi) F p).degree c :=
  layer_lower (generators F hi) F (fun i => h i.val) h p c

theorem outgoing_lower (F : Family L) (lo hi N : ℕ) (h : Lower F lo) (room : hi ≤ 2*lo) :
    Lower (outgoing F hi N) hi := by
  rintro (i | ⟨j,c⟩)
  · exact i.property
  · exact room.trans ((Nat.mul_le_mul_right lo (by omega : 2 ≤ j.val+1+1)).trans
      (correction_lower F lo hi h _ c))

private theorem outgoing_total (F : Family L) (hi N : ℕ) (g : Rows (generators F hi)) (b : Rows F) :
    (outgoing F hi N).total (outgoingRows F hi N g b) =
      part F (fun i => hi ≤ F.degree i) b +
      ∑ j ∈ Finset.range N, (layer (generators F hi) F (j+1)).total (correction F hi g b (j+1)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  let f (i : (F.select (fun i => hi ≤ F.degree i)).Label ⊕
      ((j : Fin N) × (layer (generators F hi) F (j.val+1)).Label)) :=
    op ((outgoing F hi N).flip i) (outgoingRows F hi N g b i)
  exact (Fintype.sum_sum_type f).trans
    (congrArg (part F (fun i => hi ≤ F.degree i) b + ·) (Fintype.sum_sigma (fun i => f (.inr i))))

/-- Store the first N positive arities as active keys and all remaining
arities as a separate series. Above-cutoff active keys may be carried. -/
def advance (F : Family L) (lo hi : ℕ) (pos : 1 ≤ lo) (h : Lower F lo)
    (div : Division) (X : State F N) : State (outgoing F hi N) N :=
  let G := generators F hi
  let g := genRows F hi div X.energy X.rows
  { energy := install F hi X.energy X.rows
    rows := outgoingRows F hi N g X.rows
    tail := .add (.series (fun j => layer G F (j+N+1))
        (fun j => correction F hi g X.rows (j+N+1)) (by
          intro j c
          change N < (layer (generators F hi) F (j+N+1)).degree c
          have lb := correction_lower F lo hi h (j+N+1) c
          have mon := Nat.mul_le_mul_left (j+N+1+1) pos
          rw [Nat.mul_one] at mon
          omega))
      (.transport G g (fun i => pos.trans (h i.val)) X.tail) }

/-- Replacing every physical division by its cap gives exactly the same
energy, labelled coefficients and tail on the passing sample. -/
theorem advance_agrees {ε : ℝ} (he : 0 < ε) (F : Family L) (lo hi : ℕ)
    (pos : 1 ≤ lo) (h : Lower F lo) (X : State F N) (pass : Pass ε F hi X.energy X.rows) :
    advance F lo hi pos h (extended ε) X = advance F lo hi pos h physical X := by
  unfold advance
  rw [gen_agrees he F hi X.energy X.rows pass]

def rotation (F : Family L) (hi : ℕ) (X : State F N) (H : Op L) : Op L :=
  let S := (generators F hi).total (genRows F hi physical X.energy X.rows)
  exp S * H * exp (-S)

set_option maxHeartbeats 800000 in
/-- Equality with the full exponential conjugation. The old tail is
transported intact and the infinite BCH tail is summed independently. -/
theorem advance_exact_nonzero {ε : ℝ} (he : 0 < ε) (F : Family L) (lo hi : ℕ)
    (pos : 1 ≤ lo) (h : Lower F lo) (X : State F N) (pass : PassNonzero ε F hi X.energy X.rows) :
    (advance F lo hi pos h physical X).value = rotation F hi X X.value := by
  let G := generators F hi
  let g := genRows F hi physical X.energy X.rows
  let S := G.total g
  let a (j : ℕ) := (layer G F (j+1)).total (correction F hi g X.rows (j+1))
  have series := correction_series_nonzero he F hi X.energy X.rows pass
  change HasSum a (exp S * (diag X.energy + F.total X.rows) * exp (-S) - _) at series
  have rest := ((hasSum_nat_add_iff' N).mpr series).tsum_eq
  change diag (install F hi X.energy X.rows) + (outgoing F hi N).total
    (outgoingRows F hi N g X.rows) + ((∑' j, a (j+N)) +
      exp S * X.tail.value * exp (-S)) =
    exp S * (diag X.energy + F.total X.rows + X.tail.value) * exp (-S)
  conv_rhs => rw [mul_add, add_mul]
  rw [outgoing_total, rest]
  change _ + (_ + ∑ i ∈ Finset.range N, a i) +
    (_ - (_ + _) - (∑ i ∈ Finset.range N, a i) + _) = _
  abel

theorem advance_exact {ε : ℝ} (he : 0 < ε) (F : Family L) (lo hi : ℕ)
    (pos : 1 ≤ lo) (h : Lower F lo) (X : State F N) (pass : Pass ε F hi X.energy X.rows) :
    (advance F lo hi pos h physical X).value = rotation F hi X X.value :=
  advance_exact_nonzero he F lo hi pos h X pass.nonzero

def bareFamily (L : ℕ) : Family L where
  Label := Fin L
  finite := inferInstance
  degree _ := 1
  flip i := Pi.single i 1

def initial (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ) : State (bareFamily L) N where
  energy := bareEnergy ω o
  rows i _ := γ * transverse ω (o+i.val)
  tail := .zero

theorem initial_value (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ) :
    (initial γ ω o L N).value = boxHam γ ω o L := by
  change bareDiagonal ω o L + (∑ i : Fin L, op (Pi.single i 1) (fun _ => γ * transverse ω (o+i.val))) + 0 = _
  rw [add_zero, boxHam]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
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
  simp only [op, shift, flip]

end ImbrieModel.GraphRotation
