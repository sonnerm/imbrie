import imbrie.GraphGradedKeys

/-! # One exact block-free rotation with a finite list of active keys -/

noncomputable section
open MBL Matrix NormedSpace BoundedMBL.Interaction
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.GraphRotation

variable {L : ℕ}
attribute [local instance] Classical.propDecidable

def Family.select (F : Family L) (pred : F.Label → Prop) : Family L where
  Label := {i : F.Label // pred i}
  finite := inferInstance
  degree i := F.degree i.val
  flip i := F.flip i.val

def restricted {F : Family L} (pred : F.Label → Prop) (b : Rows F) : Rows (F.select pred) :=
  fun i => b i.val

private theorem total_select (F : Family L) (pred : F.Label → Prop) (b : Rows F) :
    (F.select pred).total (restricted pred b) =
      ∑ i, if pred i then op (F.flip i) (b i) else 0 := by
  classical
  change (∑ i : {i // pred i}, op (F.flip i.val) (b i.val)) = _
  rw [← Finset.sum_filter, Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter pred ↔ pred i)]

def accepted (F : Family L) (hi : ℕ) (i : F.Label) := F.degree i < hi ∧ F.flip i ≠ 0

def installed (F : Family L) (hi : ℕ) (i : F.Label) := F.degree i < hi ∧ F.flip i = 0

abbrev generators (F : Family L) (hi : ℕ) := F.select (accepted F hi)

def gap (E : Config L → ℝ) (a s : Config L) := E s - E (s+a)

abbrev Division := ℕ → ℝ → ℝ → ℝ

def physical : Division := fun _ v h => v/h

def extended (ε : ℝ) : Division := fun d v h =>
  GraphFloorResponse.cap (ε^(19*d)) (v * GraphFloorResponse.floorInv (ε^d) h)

def genRows (F : Family L) (hi : ℕ) (div : Division) (E : Config L → ℝ) (b : Rows F) :
    Rows (generators F hi) := fun i s => div (F.degree i.val) (b i.val s) (gap E (F.flip i.val) s)

def Pass (ε : ℝ) (F : Family L) (hi : ℕ) (E : Config L → ℝ) (b : Rows F) :=
  ∀ (i : (generators F hi).Label) s, ε^(F.degree i.val) ≤ |gap E (F.flip i.val) s| ∧
    |b i.val s / gap E (F.flip i.val) s| ≤ ε^(19*F.degree i.val)

/-- Only nonzero numerators need an inverse or an amplitude test. -/
def PassNonzero (ε : ℝ) (F : Family L) (hi : ℕ) (E : Config L → ℝ) (b : Rows F) :=
  ∀ (i : (generators F hi).Label) s, b i.val s ≠ 0 →
    ε^(F.degree i.val) ≤ |gap E (F.flip i.val) s| ∧
    |b i.val s / gap E (F.flip i.val) s| ≤ ε^(19*F.degree i.val)

theorem Pass.nonzero {ε : ℝ} {F : Family L} {hi E b} (h : Pass ε F hi E b) :
    PassNonzero ε F hi E b := fun i s _ => h i s

theorem gen_agrees_nonzero {ε : ℝ} (he : 0 < ε) (F : Family L) (hi : ℕ) (E : Config L → ℝ)
    (b : Rows F) (pass : PassNonzero ε F hi E b) :
    genRows F hi (extended ε) E b = genRows F hi physical E b := by
  funext i s
  by_cases zero : b i.val s = 0
  · simp only [genRows,extended,physical,zero,zero_mul,zero_div]
    exact GraphFloorResponse.cap_eq (pow_pos he _) (by rw [abs_zero]; positivity)
  exact GraphFloorResponse.generator_eq he _ (fun _ => b i.val s)
    (fun _ => gap E (F.flip i.val) s) 0 (pass i s zero).1 (pass i s zero).2

theorem gen_agrees {ε : ℝ} (he : 0 < ε) (F : Family L) (hi : ℕ) (E : Config L → ℝ)
    (b : Rows F) (pass : Pass ε F hi E b) :
    genRows F hi (extended ε) E b = genRows F hi physical E b :=
  gen_agrees_nonzero he F hi E b pass.nonzero

def diag (E : Config L → ℝ) : Op L := diagonal fun s => (E s : ℂ)

def install (F : Family L) (hi : ℕ) (E : Config L → ℝ) (b : Rows F) (s : Config L) :=
  E s + ∑ i, if installed F hi i then b i s else 0

def part (F : Family L) (pred : F.Label → Prop) (b : Rows F) :=
  (F.select pred).total (restricted pred b)

theorem split_total (F : Family L) (hi : ℕ) (b : Rows F) :
    F.total b = part F (accepted F hi) b + part F (fun i => ¬accepted F hi i) b := by
  simp only [part, total_select]
  rw [Family.total, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : accepted F hi i <;> simp [h]

theorem install_split (F : Family L) (hi : ℕ) (E : Config L → ℝ) (b : Rows F) :
    diag E + part F (fun i => ¬accepted F hi i) b =
      diag (install F hi E b) + part F (fun i => hi ≤ F.degree i) b := by
  classical
  have single (i : F.Label) :
      (@ite (Op L) (¬accepted F hi i) (Classical.propDecidable _) (op (F.flip i) (b i)) 0) =
      diag (fun s => if installed F hi i then b i s else 0) +
      (@ite (Op L) (hi ≤ F.degree i) (Classical.propDecidable _) (op (F.flip i) (b i)) 0) := by
    ext s t
    by_cases low : F.degree i < hi <;> by_cases z : F.flip i = 0 <;>
      by_cases st : s = t <;>
      simp [Ne.symm, accepted, installed, op, diag,
        Nat.not_le.mpr, Nat.le_of_not_gt, *]
  simp only [part, total_select]
  have splitSum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => single i)
  calc
    _ = diag E + _ := congrArg (diag E + ·) splitSum
    _ = _ := ?_
  rw [Finset.sum_add_distrib, ← add_assoc]
  congr 1
  ext s t
  by_cases h : s = t
  · subst t
    simp [diag, install, Matrix.sum_apply, apply_ite]
  · simp [diag, h, Matrix.sum_apply]

theorem cancellation_nonzero {ε : ℝ} (he : 0 < ε) (F : Family L) (hi : ℕ)
    (E : Config L → ℝ) (b : Rows F) (pass : PassNonzero ε F hi E b) :
    ad ((generators F hi).total (genRows F hi physical E b)) (diag E) =
      -part F (accepted F hi) b := by
  rw [ad_apply]
  unfold part Family.total
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ext s t
  simp only [diag, Matrix.sub_apply, mul_diagonal, diagonal_mul, op, Matrix.neg_apply]
  change (if t = s+F.flip i.val then (genRows F hi physical E b i s : ℂ) else 0) * (E t : ℂ) -
    (E s : ℂ) * (if t = s+F.flip i.val then (genRows F hi physical E b i s : ℂ) else 0) =
    -(if t = s+F.flip i.val then (b i.val s : ℂ) else 0)
  by_cases h : t = s+F.flip i.val
  · subst t
    by_cases zero : b i.val s = 0
    · simp [genRows,physical,zero]
    have nonzero := abs_pos.mp ((pow_pos he _).trans_le (pass i s zero).1)
    simp only [genRows, physical, ↓reduceIte, Complex.ofReal_div]
    have ne : (E s : ℂ) - E (s+F.flip i.val) ≠ 0 := by exact_mod_cast nonzero
    simp only [gap, Complex.ofReal_sub]
    field_simp
    ring
  · simp [h]

theorem cancellation {ε : ℝ} (he : 0 < ε) (F : Family L) (hi : ℕ)
    (E : Config L → ℝ) (b : Rows F) (pass : Pass ε F hi E b) :
    ad ((generators F hi).total (genRows F hi physical E b)) (diag E) =
      -part F (accepted F hi) b :=
  cancellation_nonzero he F hi E b pass.nonzero

/-- Coefficient of a seed according to whether it was eliminated or carried. -/
def weight (take : Prop) (p : ℕ) : ℝ :=
  if take then (p : ℝ)/(p+1).factorial else (p.factorial : ℝ)⁻¹

def weighted (F : Family L) (hi p : ℕ) (b : Rows F) : Rows F :=
  fun i s => weight (accepted F hi i) p * b i s

private theorem weighted_total (F : Family L) (hi p : ℕ) (b : Rows F) :
    F.total (weighted F hi p b) =
      ((p : ℂ)/(p+1).factorial) • part F (accepted F hi) b +
      (p.factorial : ℂ)⁻¹ • part F (fun i => ¬accepted F hi i) b := by
  simp only [part, total_select]
  rw [Family.total, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ext s t
  by_cases take : accepted F hi i <;> by_cases hit : t = s+F.flip i <;>
    simp [weighted, weight, take, op, hit]

def correction (F : Family L) (hi : ℕ) (g : Rows (generators F hi)) (b : Rows F) (p : ℕ) :=
  layerRows (generators F hi) F g (weighted F hi p b) p

theorem correction_series_nonzero {ε : ℝ} (he : 0 < ε) (F : Family L) (hi : ℕ)
    (E : Config L → ℝ) (b : Rows F) (pass : PassNonzero ε F hi E b) :
    let G := generators F hi
    let g := genRows F hi physical E b
    let S := G.total g
    HasSum (fun n => (layer G F (n+1)).total (correction F hi g b (n+1)))
      (exp S * (diag E + F.total b) * exp (-S) -
        (diag (install F hi E b) + part F (fun i => hi ≤ F.degree i) b)) := by
  intro G g S
  rw [← install_split, split_total F hi b, ← add_assoc]
  apply (Multiscale.graph_bch_hasSum _ _ _ _ (cancellation_nonzero he F hi E b pass)).congr_fun
  intro n
  rw [correction, layer_total, weighted_total, map_add, map_smul, map_smul]

theorem correction_series {ε : ℝ} (he : 0 < ε) (F : Family L) (hi : ℕ)
    (E : Config L → ℝ) (b : Rows F) (pass : Pass ε F hi E b) :
    let G := generators F hi
    let g := genRows F hi physical E b
    let S := G.total g
    HasSum (fun n => (layer G F (n+1)).total (correction F hi g b (n+1)))
      (exp S * (diag E + F.total b) * exp (-S) -
        (diag (install F hi E b) + part F (fun i => hi ≤ F.degree i) b)) :=
  correction_series_nonzero he F hi E b pass.nonzero

end ImbrieModel.GraphRotation
