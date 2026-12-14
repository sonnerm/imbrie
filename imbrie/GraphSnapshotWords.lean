import imbrie.GraphPassingRun
import imbrie.ScaleClass

/-! # Class words for the multiset rows along a longitudinal field line -/

noncomputable section
open MBL BoundedMBL.Interaction
namespace ImbrieModel.GraphRotation
open GraphPhysicalClasses GraphFloorResponse

variable {L N : ℕ}

private theorem weight_budget (take : Prop) (p : ℕ) :
    |weight take p| * p.factorial ≤ 1 := by
  classical
  have pos : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  by_cases h : take
  · simp only [weight, h, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · simp [weight, h, abs_of_pos pos, ne_of_gt pos]

/-- Carrying a key preserves its word. A new key collects all orderings
with one common BCH weight and the actual gap at each intermediate row. -/
theorem outgoingRows_word (ε : ℝ) (earlier : (ℝ → ℝ) → Prop)
    (F : Family L) (lo hi N : ℕ) (pos : 1 ≤ lo) (h : Lower F lo) (room : hi ≤ 2*lo)
    (E : ℝ → Config L → ℝ) (b : ℝ → Rows F)
    (words : ∀ i s, ClassWord ε earlier (F.degree i) 0 (fun x => b x i s))
    (old : ∀ (i : (generators F hi).Label) s, earlier (fun x => gap (E x) (F.flip i.val) s))
    (i : (outgoing F hi N).Label) (s : Config L) :
    ClassWord ε earlier ((outgoing F hi N).degree i) 0 (fun x =>
      outgoingRows F hi N (genRows F hi (extended ε) (E x) (b x)) (b x) i s) := by
  rcases i with i | ⟨j,c⟩
  · exact words i.val s
  let G := generators F hi
  let kids (a : G.Label) : Child (Config L) :=
    ⟨F.degree a.val, F.flip a.val, fun t x => b x a.val t,
      fun t x => gap (E x) (F.flip a.val) t⟩
  let p := j.val+1
  let seed := c.val.1
  have word := grouped_word ε earlier p c.val kids (F.flip seed) (fun t x => b x seed t)
    (F.degree seed) (pos.trans (h seed)) (words seed)
    (fun a _ => ⟨pos.trans (h a.val), by
      have low := a.property.1
      have base := h seed
      change F.degree a.val ≤ 2*F.degree seed
      omega, fun t => ⟨old a t, words a.val t⟩⟩)
    (weight (accepted F hi seed) p) (weight_budget _ p) s
  convert word using 1 <;> try rfl
  funext x
  change layerRows G F _ (fun i t => weight (accepted F hi i) p * b x i t) p c s = _
  rw [layerRows_eq_ordered, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro w _
  rw [GraphRecursion.rowSum_eq_row]
  simp only [List.map_map, Function.comp_def]
  rfl

variable (γ ε : ℝ) (ω : Disorder) (o z : ℤ) (L N : ℕ)

/-- The only allowed divisor functions are gaps of accepted transitions
in snapshots strictly before the given rotation, along the same field line. -/
def priorGap (k : ℕ) (D : ℝ → ℝ) : Prop :=
  ∃ r < k, ∃ (a : (generators (families L N r) (cut (r+1))).Label) (s : Config L),
    D = fun x => gap (snapshot γ (Multiscale.vary ω z x) o L N (extended ε) r).energy
      ((families L N r).flip a.val) s

/-- Every active extended row is a completed class word at its key's
degree. This uses the full multiset amplitude test (normalization one). -/
theorem snapshot_word (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19)
    (k : ℕ) (i : (families L N k).Label) (s : Config L) :
    ClassWord ε (priorGap γ ε ω o z L N k) ((families L N k).degree i) 0
      (fun x => (snapshot γ (Multiscale.vary ω z x) o L N (extended ε) k).rows i s) := by
  have stages (r : ℕ) (hr : r ≤ k) (a : (families L N r).Label) (t : Config L) :
      ClassWord ε (priorGap γ ε ω o z L N k) ((families L N r).degree a) 0
        (fun x => (snapshot γ (Multiscale.vary ω z x) o L N (extended ε) r).rows a t) := by
    induction r generalizing t with
    | zero => exact ClassWord.seed (seed a)
    | succ r ih =>
      apply outgoingRows_word ε _ (families L N r) (cut r) (cut (r+1)) N
        (cut_pos _) (families_lower L N r) (cut_double _)
        (fun x => (snapshot γ (Multiscale.vary ω z x) o L N (extended ε) r).energy)
        (fun x => (snapshot γ (Multiscale.vary ω z x) o L N (extended ε) r).rows)
      · exact ih (by omega)
      · exact fun child u => ⟨r, hr, child, u, rfl⟩
  exact stages k le_rfl i s

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem row_contDiff {ι : Type*} (mask : ι → Config L)
    (g : ι → Config L → V → ℝ) (hg : ∀ i s, ContDiff ℝ 1 (g i s))
    (a : Config L) (B : Config L → V → ℝ) (hB : ∀ s, ContDiff ℝ 1 (B s))
    (l : List ι) (s : Config L) :
    ContDiff ℝ 1 (fun x => GraphRecursion.row a (fun t => B t x)
      (l.map fun i => (mask i, fun t => g i t x)) s) := by
  induction l generalizing s with
  | nil => exact hB s
  | cons i l ih =>
    simp only [List.map_cons, GraphRecursion.row, GraphRecursion.out, List.map_map,
      Function.comp_def]
    exact ((hg i s).mul (ih _)).sub ((ih s).mul (hg i _))

/-- Joint differentiability for any smooth parametrization of the box's
longitudinal fields, with bonds and transverse amplitudes fixed. -/
theorem snapshot_contDiff (fields : V → ℤ → ℝ)
    (smooth : ∀ i : Fin L, ContDiff ℝ 1 (fun x => fields x (o+i.val))) (k : ℕ) :
    let X := fun x => snapshot γ (fields x, ω.2) o L N (extended ε) k
    (∀ s, ContDiff ℝ 1 (fun x => (X x).energy s)) ∧
      ∀ i s, ContDiff ℝ 1 (fun x => (X x).rows i s) := by
  classical
  induction k with
  | zero =>
    constructor
    · intro s
      change ContDiff ℝ 1 (fun x => (∑ i : Fin L, fields x (o+i.val) * spinSign (s i)) +
        ∑ j : Fin (L+1), bond ω (o+j.val-1) * leftSpin s j * rightSpin s j)
      exact (ContDiff.sum (fun i _ => (smooth i).mul contDiff_const)).add contDiff_const
    · intro i _
      change ContDiff ℝ 1 (fun _ : V => γ * transverse ω (o+i.val))
      exact contDiff_const
  | succ k ih =>
    let F := families L N k
    let hi := cut (k+1)
    let X := fun x => snapshot γ (fields x, ω.2) o L N (extended ε) k
    let g := fun x => genRows F hi (extended ε) (X x).energy (X x).rows
    have hg (i : (generators F hi).Label) (s : Config L) :
        ContDiff ℝ 1 (fun x => g x i s) :=
      (cap_smooth _).comp ((ih.2 i.val s).mul
        ((floorInv_smooth _).comp ((ih.1 s).sub (ih.1 (s+F.flip i.val)))))
    constructor
    · intro s
      apply (ih.1 s).add
      apply ContDiff.sum
      intro i _
      change ContDiff ℝ 1 (fun x => if installed F hi i then (X x).rows i s else 0)
      by_cases h : installed F hi i
      · simpa only [h, ↓reduceIte] using ih.2 i s
      · simp only [h, ↓reduceIte]
        exact contDiff_const
    · rintro (i | ⟨j,c⟩) s
      · exact ih.2 i.val s
      · change ContDiff ℝ 1 (fun x => layerRows (generators F hi) F (g x)
          (fun i t => weight (accepted F hi i) (j.val+1) * (X x).rows i t) (j.val+1) c s)
        simp_rw [layerRows_eq_ordered]
        apply ContDiff.sum
        intro w _
        exact contDiff_const.mul (row_contDiff L _ _ hg _ _ (ih.2 c.val.1) _ s)

end Smooth

end ImbrieModel.GraphRotation
