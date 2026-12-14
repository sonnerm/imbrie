import imbrie.ScaleRunReads

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.ScaleRun
open Prefix
variable {L : ℕ}

def resetMatrix (keep : Fin L → Prop) (A : Op L) : Op L := fun s t =>
  if ∀ i, ¬keep i → s i = t i then A (plusReset keep s) (plusReset keep t) else 0

theorem reset_inverse_entry (χ : Birth.Stage.Cutoff) (r : ℝ) (ω : Disorder) (o : ℤ)
    (ds : List (Regular L)) (x : Regular L) (keep : Fin L → Prop) (s : Config L) :
    resetMatrix keep (Birth.Construction.diagonalInverse χ r (bankEnergy ω o ds) x.value) s (s+x.flip) =
      if ∀ i, ¬keep i → x.flip i = 0 then (resetRow χ r ω o ds x keep s : ℂ) else 0 := by
  have eq : (∀ i, ¬keep i → s i = (s+x.flip) i) ↔ ∀ i, ¬keep i → x.flip i = 0 := by
    simp [Pi.add_apply]
  by_cases hf : ∀ i, ¬keep i → x.flip i = 0
  · unfold resetMatrix
    have mask : plusReset keep (s+x.flip) = plusReset keep s + x.flip := by
      funext i
      by_cases hk : keep i
      · simp [plusReset,hk,Pi.add_apply]
      · simp [plusReset,hk,Pi.add_apply,hf i hk]
    simp [Birth.Construction.diagonalInverse,mask,Term.value,GraphRotation.op,resetRow,difference]
  · simp only [resetMatrix,mt eq.mp hf,hf,↓reduceIte]

private def increment {A : Type*} [AddCommGroup A] (f : ℕ → A) : ℕ → A
  | 0 => f 0
  | k+1 => f (k+1)-f k

private theorem sum_increment {A : Type*} [AddCommGroup A] (f : ℕ → A) (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), increment f i = f m := by
  induction m with
  | zero => simp [increment]
  | succ m ih => rw [Finset.sum_range_succ,ih,increment]; abel

/-- Row/column zero are the one-ended boundary differences including the base. -/
def shell (contexts : ℕ → ℕ → Op L) (i j : ℕ) :=
  increment (fun v => increment (fun u => contexts u v) i) j

theorem mixed_shell (contexts : ℕ → ℕ → Op L) (i j : ℕ) :
    shell contexts (i+1) (j+1) =
      contexts (i+1) (j+1) - contexts i (j+1) - contexts (i+1) j + contexts i j := by
  unfold shell; simp only [increment]; abel

theorem sum_shells (contexts : ℕ → ℕ → Op L) (m n : ℕ) :
    ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1), shell contexts i j = contexts m n := by
  simp only [shell,sum_increment]

def intervalContexts (χ : Birth.Stage.Cutoff) (r : ℝ) (ω : Disorder) (o : ℤ)
    (ds : List (Regular L)) (x : Regular L) (I : Birth.Geometry.Ival) (u v : ℕ) : Op L :=
  resetMatrix (fun i => I.lo-u ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ I.hi+v)
    (Birth.Construction.diagonalInverse χ r (bankEnergy ω o ds) x.value)

theorem physical_shells (χ : Birth.Stage.Cutoff) (r : ℝ) (ω : Disorder) (o : ℤ)
    (ds : List (Regular L)) (x : Regular L) (I : Birth.Geometry.Ival) (m n : ℕ)
    (cover : ∀ i : Fin L, I.lo-m ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ I.hi+n) :
    ∑ u ∈ Finset.range (m+1), ∑ v ∈ Finset.range (n+1),
      shell (intervalContexts χ r ω o ds x I) u v =
      Birth.Construction.diagonalInverse χ r (bankEnergy ω o ds) x.value := by
  rw [sum_shells]
  ext s t
  have keepAll (u : Config L) : plusReset (fun _ => True) u = u := by funext i; simp [plusReset]
  simp [intervalContexts,resetMatrix,cover,keepAll]

end ImbrieModel.ScaleRun
