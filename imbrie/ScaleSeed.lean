import imbrie.ScaleClass
import imbrie.QuadraticWindow

/-! # The physical Hamiltonian at scale zero -/

noncomputable section
open MBL MBL.Imbrie MeasureTheory Matrix BoundedMBL
open BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale

/-- Each label is one actual transverse Pauli flip. -/
def bareFlips (γ : ℝ) (ω : ImbrieModel.Disorder) (o : ℤ) (L : ℕ) : Interaction L (Fin L) where
  region i := {i}
  term i := flipTerm γ ω o i
  supported i j hj A := Commute.smul_right (Anderson.siteOp_commute (by simpa using hj) A (pauli 0)) _

theorem bareFlips_intervals (γ : ℝ) (ω : ImbrieModel.Disorder) (o : ℤ) (L : ℕ) :
    (bareFlips γ ω o L).Intervals := by
  intro i _ j hj k hk
  have he : j = i := Finset.mem_singleton.mp hj
  have he' : k = i := Finset.mem_singleton.mp hk
  subst j
  subst k
  simp [bareFlips]

/-- The exact per-site price has one spatial weight, independently of L. -/
theorem bareFlips_bound (γ μ : ℝ) (ω : ImbrieModel.Disorder) (o : ℤ) (L : ℕ)
    (amp : ∀ n, |transverse ω n| ≤ 1) :
    (bareFlips γ ω o L).Bounded μ (Real.exp μ * |γ|) := by
  intro i
  simp only [bareFlips, Interaction.weight, Finset.mem_singleton, Finset.card_singleton,
    Nat.cast_one, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change ‖(_ : ℂ) • siteOp i (pauli 0)‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |γ * transverse ω (o + (i.val : ℤ))| :=
      mul_le_of_le_one_right (abs_nonneg _) (Anderson.norm_siteOp_pauli_le i 0)
    _ ≤ |γ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg γ) (amp _)

/-- The identity frame, classical energies, no active cores and no paid
hulls form the seed under the physical disorder law. -/
def physicalSeed (P : DisorderLaw) (γ t : ℝ) (p : Prices t) (o : ℤ) (L : ℕ)
    (start : Real.exp (p.κ 0*t) * |γ| ≤ p.strength 0) (exterior_nn : 0 ≤ p.exteriorFactor) :
    ScaleClass P γ t p o L 0 where
  RIndex := Fin L
  CIndex := Fin 0
  U := fun _ => 1
  energy := fun ω => bareEnergy ω o
  active := fun _ => ∅
  paid := fun _ => ∅
  pending := fun _ => ⟨Fin.elim0, Fin.elim0, fun x => x.elim0⟩
  remainder := fun ω => bareFlips γ ω o L
  form := .of_forall fun ω => by simp [inEigenbasis, boxHam, bareDiagonal, Interaction.total, bareFlips]
  measurable_energy := by
    intro s
    unfold bareEnergy field bond
    fun_prop
  geometry := fun _ => ⟨by simp,by simp,by simp⟩
  covered := by simp
  reserved := .of_forall fun _ i => i.elim0
  response := by
    intro ω s u i _ x y
    dsimp only
    intro _ _
    simpa using mul_nonneg (p.slope_nn 0) (abs_nonneg (x-y))
  residual := by
    filter_upwards [ae_transverse_bound P] with ω hω
    exact ⟨bareFlips_intervals γ ω o L, (contractedBound_empty _ _ _).mpr
      (fun i => (bareFlips_bound γ (p.κ 0*t) ω o L hω i).trans start)⟩
  hull_law := by simp
  exterior := .of_forall fun _ i a r _ => by
    simpa [tail_one] using mul_nonneg exterior_nn (Real.exp_pos (-p.exteriorRate*t*r)).le

/-- Singleton footprints for the quadratic response. On samples with the
physical amplitude bound these are precisely the sites rejected by the
bare cutoff. The additional amplitude test extends the deterministic
secant invariant to arbitrary real-valued disorder samples. -/
def quadraticFootprints (L : ℕ) (o : ℤ) (ε : ℝ) (ω : ImbrieModel.Disorder) : Hulls L :=
  (Finset.univ.filter (fun j : Fin L => SiteResonant ε ω (o + (j.val : ℤ)) ∨
    1 < |transverse ω (o + (j.val : ℤ))|)).image (fun j => {j})

theorem clear_quadraticFootprints {o : ℤ} {ε : ℝ} {ω : ImbrieModel.Disorder} {i : Fin L} :
    Clear (quadraticFootprints L o ε ω) i ↔
      ¬ SiteResonant ε ω (o + (i.val : ℤ)) ∧ |transverse ω (o + (i.val : ℤ))| ≤ 1 := by
  simp [Clear, quadraticFootprints]
  grind

theorem ae_clear_quadraticFootprints (P : DisorderLaw) (ε : ℝ) (o : ℤ) (L : ℕ) :
    ∀ᵐ ω ∂law P, ∀ i : Fin L,
      Clear (quadraticFootprints L o ε ω) i ↔ i ∈ regularSites L o ε ω := by
  filter_upwards [ae_transverse_bound P] with ω hω i
  simp [clear_quadraticFootprints, regularSites, hω]

/-- The full accepted quadratic correction satisfies the response invariant
at every flipped coordinate. The slope costs no factor depending on the
number of flipped sites or the chain length. -/
theorem quadratic_gapResponse (γ : ℝ) {ε : ℝ} (he : 0 < ε) (o : ℤ) (L : ℕ) :
    GapResponse o (quadraticFootprints L o ε) (fun ω s => quadraticEnergy γ ε ω o s)
      (4 * (|γ|/ε)^2) := by
  intro ω s u i _ x y
  dsimp only
  intro hX hY
  obtain ⟨nrX, amp⟩ := clear_quadraticFootprints.mp hX
  obtain ⟨nrY, _⟩ := clear_quadraticFootprints.mp hY
  let n := o + (i.val : ℤ)
  let X := vary ω n x
  let Y := vary ω n y
  let d (v : Config L) := (quadraticEnergy γ ε X o v - bareEnergy X o v) -
    (quadraticEnergy γ ε Y o v - bareEnergy Y o v)
  have hd (v : Config L) : |d v| ≤ 2 * (γ * transverse ω n / ε)^2 * |x-y| :=
    quadraticEnergy_field_increment γ he ω o v i x y nrX nrY
  have a : |transverse ω n| ≤ 1 := amp
  have small : |γ * transverse ω n / ε| ≤ |γ|/ε := by
    rw [abs_div, abs_of_pos he, abs_mul]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg γ) a) he.le
  have cost := mul_self_le_mul_self (abs_nonneg _) small
  rw [← sq, sq_abs, ← sq] at cost
  calc
    _ = |d s-d u| := by dsimp only [d,X,Y,n]; congr 1; ring
    _ ≤ |d s|+|d u| := abs_sub _ _
    _ ≤ 4 * (|γ|/ε)^2 * |x-y| := by
      linarith only [hd s, hd u, mul_le_mul_of_nonneg_right cost (abs_nonneg (x-y))]

end ImbrieModel.Multiscale
