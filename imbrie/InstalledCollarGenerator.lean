import imbrie.ext.bounded_mbl.SpectatorShell
import imbrie.ext.bounded_mbl.SecondIslandRepair

/-! # Local collars for a Schrieffer–Wolff generator with installed energies -/

noncomputable section
open MBL MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.InstalledCollarGenerator

variable {L : ℕ}

/-- Uniform gap floor on the spectator sectors of the flip support. -/
def Separated (e : Config L → ℝ) (F : Region L) (g : ℝ) : Prop :=
  ∀ s u, s ≠ u → (∀ j ∉ F, s j = u j) → g ≤ |e s-e u|

/-- The cutoff retains the actual energy, evaluated with the distant
spectators fixed to zero. -/
def cutEnergy (e : Config L → ℝ) (F : Region L) (r : ℕ) (s : Config L) : ℝ :=
  e (splice (pad r F) s 0)

def cutGenerator (e : Config L → ℝ) (F : Region L) (V : Op L) (r : ℕ) : Op L :=
  swGenerator (cutEnergy e F r) V

def collarTerm (e : Config L → ℝ) (F : Region L) (V : Op L) (r : ℕ) : Op L :=
  cutGenerator e F V (r+1) - cutGenerator e F V r

private theorem pad_mono (F : Region L) {r R : ℕ} (h : r ≤ R) : pad r F ⊆ pad R F := by
  intro j hj
  obtain ⟨i, hi, near⟩ := Finset.mem_biUnion.mp hj
  refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at near ⊢
  omega

private theorem subset_pad (F : Region L) (r : ℕ) : F ⊆ pad r F :=
  fun i hi => Finset.mem_biUnion.mpr ⟨i, hi, by simp [ball]⟩

private theorem freeze_agrees {F W : Region L} {s u : Config L}
    (same : ∀ j ∉ F, s j = u j) :
    ∀ j ∉ F, splice W s 0 j = splice W u 0 j := by
  intro j hj
  simp [splice, same j hj]

private theorem freeze_twice {W W' : Region L} (sub : W ⊆ W') (s : Config L) :
    splice W (splice W' s 0) 0 = splice W s 0 := by
  funext j
  by_cases hj : j ∈ W
  · simp [splice, hj, sub hj]
  · simp [splice, hj]

/-- Freezing spectators preserves a uniform full-reference floor. Distinct
labels in the same sector already differ at a site retained by every cut. -/
theorem separated_cut {e : Config L → ℝ} {F : Region L} {g : ℝ}
    (sep : Separated e F g) (r : ℕ) : Separated (cutEnergy e F r) F g := by
  intro s u different same
  apply sep _ _ _ (freeze_agrees same)
  intro eq
  apply different
  funext i
  by_cases h : i ∈ F
  · simpa [splice, subset_pad F r h] using congrFun eq i
  · exact same i h

/-- A cutoff test with a fee for the omitted spectators certifies the full
reference floor and therefore the same floor for every other cutoff. -/
theorem separated_of_cut {e : Config L → ℝ} {F : Region L} {r : ℕ} {g δ : ℝ}
    (test : Separated (cutEnergy e F r) F (g+δ))
    (change : ∀ s u, (∀ j ∉ F, s j = u j) →
      |(e s-e u)-(cutEnergy e F r s-cutEnergy e F r u)| ≤ δ) :
    Separated e F g := by
  intro s u different same
  have tri := abs_sub_abs_le_abs_sub (cutEnergy e F r s-cutEnergy e F r u) (e s-e u)
  rw [abs_sub_comm (cutEnergy e F r s-cutEnergy e F r u)] at tri
  linarith only [test s u different same, tri, change s u same]

private def sectors (F : Region L) (s : Config L) : {j : Fin L // j ∉ F} → Fin 2 := fun j => s j

private theorem agree_of_sectors {F : Region L} {s u : Config L} (eq : sectors F s = sectors F u) :
    ∀ j ∉ F, s j = u j := fun j hj => congrFun eq ⟨j, hj⟩

private theorem sector_source {F : Region L} {V : Op L} (h : FlipsIn F V) :
    ∀ s u, sectors F s ≠ sectors F u → V s u = 0 := by
  intro s u ne
  apply h
  by_contra! same
  exact ne (funext fun j => same j.val j.property)

private theorem flips_of_support {F : Region L} {V : Op L} (h : MFI.SupportedOn F V) : FlipsIn F V := by
  rintro s u ⟨j, out, ne⟩
  exact HeavyTail.apply_eq_zero_of_commute_z V j (h j out (pauli 2)).symm s u ne

theorem generator_norm {e : Config L → ℝ} {F : Region L} {V : Op L} (flip : FlipsIn F V)
    {g : ℝ} (hg : 0 < g) (sep : Separated e F g) : ‖swGenerator e V‖ ≤ (2/g)*‖V‖ :=
  swGenerator_bound (sectors F) e V (sector_source flip) hg
    (fun s u ne eq => sep s u ne (agree_of_sectors eq))

/-- The shell inverse estimate pays the product of the two gap floors.
Its constant is independent of the number of spin labels. -/
theorem difference_norm {e e' : Config L → ℝ} {F : Region L} {V : Op L} (flip : FlipsIn F V)
    {g g' δ : ℝ} (hg : 0 < g) (hg' : 0 < g') (hδ : 0 ≤ δ)
    (sep : Separated e F g) (sep' : Separated e' F g')
    (change : ∀ s u, (∀ j ∉ F, s j = u j) → |(e s-e u)-(e' s-e' u)| ≤ δ) :
    ‖swGenerator e V - swGenerator e' V‖ ≤ (2*δ/(g*g'))*‖V‖ := by
  refine (swGenerator_difference (sectors F) e e' V (sector_source flip) hg hg' hδ
    (fun s u ne eq => sep s u ne (agree_of_sectors eq))
    (fun s u ne eq => sep' s u ne (agree_of_sectors eq))
    (fun s u eq => change s u (agree_of_sectors eq))).trans_eq ?_
  congr 1
  ring

/-- A fixed local part of the reference can be left intact. The remaining
interval interaction contributes an exponentially small spectator correction. -/
theorem gap_cut_bound {ι : Type*} [Fintype ι] (A : Interaction L ι) (intervals : A.Intervals)
    {μ a : ℝ} (hμ : 0 ≤ μ) (bound : A.Bounded μ a)
    {base : Config L → ℝ} {F : Region L} {r : ℕ} (localBase : LocalEnergyDifferences base F (pad r F))
    (s u : Config L) (same : ∀ j ∉ F, s j = u j) :
    let e : Config L → ℝ := fun v => base v + A.energy v
    |(e s-e u)-(cutEnergy e F r s-cutEnergy e F r u)| ≤ 4*Real.exp (-μ*r)*(F.card*a) := by
  intro e
  simpa only [e, cutEnergy, add_sub_add_comm, localBase s u same 0, sub_self, zero_add, pad] using
    A.spectator_variation_flipSet intervals hμ bound F r s u same 0

/-- Consecutive cut gaps differ by only the smaller collar's error. This
uses nested freezing and pays the spectator variation once. -/
theorem consecutive_cut_change {e : Config L → ℝ} {F : Region L} {r : ℕ} {δ : ℝ}
    (change : ∀ s u, (∀ j ∉ F, s j = u j) →
      |(e s-e u)-(cutEnergy e F r s-cutEnergy e F r u)| ≤ δ)
    (s u : Config L) (same : ∀ j ∉ F, s j = u j) :
    |(cutEnergy e F (r+1) s-cutEnergy e F (r+1) u)-
      (cutEnergy e F r s-cutEnergy e F r u)| ≤ δ := by
  have sub : pad r F ⊆ pad (r+1) F := pad_mono F (by omega)
  simpa only [cutEnergy, freeze_twice sub] using
    change (splice (pad (r+1) F) s 0) (splice (pad (r+1) F) u 0) (freeze_agrees same)

theorem cut_supported {e : Config L → ℝ} {F : Region L} {V : Op L}
    (support : MFI.SupportedOn F V) (r : ℕ) :
    MFI.SupportedOn (pad r F) (cutGenerator e F V r) :=
  swGenerator_frozen_support _ e (support.mono (subset_pad F r))

theorem collar_supported {e : Config L → ℝ} {F : Region L} {V : Op L}
    (support : MFI.SupportedOn F V) (r : ℕ) :
    MFI.SupportedOn (pad (r+1) F) (collarTerm e F V r) :=
  (cut_supported support (r+1)).sub ((cut_supported support r).mono (pad_mono F (by omega)))

/-- The shell bound holds starting at radius zero whenever the fixed part
of the reference is already local there. -/
theorem collar_norm {ι : Type*} [Fintype ι] (A : Interaction L ι) (intervals : A.Intervals)
    {μ a : ℝ} (hμ : 0 ≤ μ) (ha : 0 ≤ a) (bound : A.Bounded μ a)
    {base : Config L → ℝ} {F : Region L} {r : ℕ} (localBase : LocalEnergyDifferences base F (pad r F))
    {V : Op L} (support : MFI.SupportedOn F V) {g : ℝ} (hg : 0 < g)
    (sep : Separated (fun s => base s + A.energy s) F g) :
    ‖collarTerm (fun s => base s + A.energy s) F V r‖ ≤
      (8*Real.exp (-μ*r)*(F.card*a)/(g*g))*‖V‖ := by
  refine (difference_norm (flips_of_support support) hg hg (by positivity)
    (separated_cut sep (r+1)) (separated_cut sep r)
    (consecutive_cut_change (gap_cut_bound A intervals hμ bound localBase))).trans_eq ?_
  congr 1
  ring

/-- At a terminal radius with exact gap locality the frozen expression is
the full inverse, independently of the floor. -/
theorem cut_eq_full {e : Config L → ℝ} {F : Region L} {V : Op L} {r : ℕ}
    (support : MFI.SupportedOn F V) (loc : LocalEnergyDifferences e F (pad r F)) :
    cutGenerator e F V r = swGenerator e V := by
  ext s u
  by_cases h : ∀ j ∉ F, s j = u j
  · simp only [cutGenerator, cutEnergy, swGenerator, Matrix.of_apply, ← loc s u h 0]
  · push Not at h
    simp [cutGenerator, swGenerator, flips_of_support support s u h]

/-- A finite expansion on successive physical collars, starting from any
cut including zero. The final radius can be an exact finite-range cut. -/
theorem telescope {e : Config L → ℝ} {F : Region L} {V : Op L} (support : MFI.SupportedOn F V)
    (r n : ℕ) (loc : LocalEnergyDifferences e F (pad (r+n) F)) :
    cutGenerator e F V r + ∑ i ∈ Finset.range n, collarTerm e F V (r+i) = swGenerator e V := by
  have telescopes : cutGenerator e F V r + ∑ i ∈ Finset.range n, collarTerm e F V (r+i) =
      cutGenerator e F V (r+n) := by
    clear loc
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih, collarTerm, Nat.add_succ]; abel
  exact telescopes.trans (cut_eq_full support loc)

end ImbrieModel.Multiscale.InstalledCollarGenerator
