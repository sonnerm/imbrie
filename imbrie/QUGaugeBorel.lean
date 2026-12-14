import imbrie.RSDefs
import imbrie.ext.weak_link.Eigen

/-!
# QUGaugeBorel · eigenvalue measurability, Lagrange factors, and the simple-spectrum diagonaliser

Round "upstream" (2026-12-07), worker QUGauge. Log: `QU_GAUGE_log.md`.

Provides:
* `eig`, `eig_of`, `eigenvalues_congr`, `fac`, `fac_mulVec`, `list_map_prod_mulVec`, `lab`,
  `re_mul_star_self`;
* entrywise measurability `EMeas` (`emeas_const`, `add`, `sub`, `smul`, `star`, `mul`,
  `measurableSet_herm`, `emeas_list_prod`, `measurable_eig`, `emeas_fac`, `emeas_slice`);
* the simple-spectrum Borel diagonaliser `diagB` (`UB_conj`, `UB_phase`, `norm_phase`,
  `SimpleSlices`, `measurableSet_simpleSlices`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Matrix MeasureTheory

namespace QUGaugeBorel

open ImbrieModel

/-! ## Eigenvalues, simple spectrum, the Lagrange projector -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mathlib's eigenvalues of a Hermitian matrix (descending, relabelled by Mathlib's fixed
bijection), `0` if the matrix is not Hermitian. -/
def eig (A : Matrix ι ι ℂ) : ι → ℝ := if h : A.IsHermitian then h.eigenvalues else 0

theorem eig_of {A : Matrix ι ι ℂ} (h : A.IsHermitian) : eig A = h.eigenvalues := dite_eq_left h

/-- **Simple spectrum**: Hermitian, with pairwise distinct eigenvalues. -/
def Simple (A : Matrix ι ι ℂ) : Prop := A.IsHermitian ∧ Function.Injective (eig A)

/-- Mathlib's eigenvector unitary of a Hermitian matrix, `1` otherwise. -/
def eigU (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if h : A.IsHermitian then (h.eigenvectorUnitary : Matrix ι ι ℂ) else 1

theorem eigU_of {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    eigU A = (h.eigenvectorUnitary : Matrix ι ι ℂ) := dite_eq_left h

theorem eigenvalues_congr {A B : Matrix ι ι ℂ} (h : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : hA.eigenvalues = hB.eigenvalues := by
  subst h
  rfl

/-- The factor `(A − λ_b)/(λ_a − λ_b)` of the Lagrange projector. -/
def fac (A : Matrix ι ι ℂ) (a b : ι) : Matrix ι ι ℂ :=
  (((eig A a - eig A b)⁻¹ : ℝ) : ℂ) • (A - ((eig A b : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))

/-- **The spectral projector** of the eigenvalue `λ_a`: `∏_{b ≠ a} (A − λ_b)/(λ_a − λ_b)`, a list
product in the fixed order `(univ.erase a).toList`. -/
def proj (A : Matrix ι ι ℂ) (a : ι) : Matrix ι ι ℂ :=
  (((Finset.univ.erase a).toList).map (fac A a)).prod

theorem list_map_prod_mulVec {β : Type*} (l : List β) (f : β → Matrix ι ι ℂ) (s : β → ℂ)
    (v : ι → ℂ) (h : ∀ b ∈ l, f b *ᵥ v = s b • v) : (l.map f).prod *ᵥ v = (l.map s).prod • v := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mulVec_mulVec, ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), mulVec_smul,
      h b (by simp), smul_smul, mul_comm]

theorem fac_mulVec {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a b c : ι) :
    fac A a b *ᵥ (hA.eigenvectorBasis c).ofLp =
      ((((eig A c - eig A b) / (eig A a - eig A b) : ℝ)) : ℂ) • (hA.eigenvectorBasis c).ofLp := by
  have hv := hA.mulVec_eigenvectorBasis c
  have hfac : fac A a b = (((eig A a - eig A b)⁻¹ : ℝ) : ℂ) • A -
      ((((eig A a - eig A b)⁻¹ * eig A b : ℝ)) : ℂ) • (1 : Matrix ι ι ℂ) := by
    unfold fac
    rw [smul_sub, smul_smul]
    push_cast
    ring_nf
  rw [hfac, sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec, hv, eig_of hA]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- **The projector on the eigenvectors**: `P_a v_c = v_c` if `c = a`, `0` otherwise. -/
theorem proj_mulVec {A : Matrix ι ι ℂ} (hs : Simple A) (a c : ι) :
    proj A a *ᵥ (hs.1.eigenvectorBasis c).ofLp =
      if c = a then (hs.1.eigenvectorBasis c).ofLp else 0 := by
  unfold proj
  rw [list_map_prod_mulVec _ _ (fun b => ((((eig A c - eig A b) / (eig A a - eig A b) : ℝ)) : ℂ)) _
    (fun b _ => fac_mulVec hs.1 a b c), Finset.prod_map_toList]
  split_ifs with hca
  · subst hca
    rw [Finset.prod_eq_one, one_smul]
    intro b hb
    have hbc : b ≠ c := Finset.ne_of_mem_erase hb
    have hne : eig A c - eig A b ≠ 0 := fun h => hbc (hs.2 (sub_eq_zero.1 h)).symm
    rw [div_self hne, Complex.ofReal_one]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hca, Finset.mem_univ c⟩), zero_smul]
    simp

/-- **The projector is `V · diag(e_a) · V*`** (`V` Mathlib's eigenvector unitary). -/
theorem proj_eq {A : Matrix ι ι ℂ} (hs : Simple A) (a : ι) :
    proj A a = (hs.1.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (Pi.single a 1) *
      star (hs.1.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set V : Matrix ι ι ℂ := (hs.1.eigenvectorUnitary : Matrix ι ι ℂ) with hVdef
  have hV : V * star V = 1 := by
    rw [hVdef, ← Unitary.coe_star]
    exact Unitary.coe_mul_star_self _
  have h1 : proj A a * V = V * diagonal (Pi.single a 1) := by
    ext i c
    rw [mul_diagonal, Matrix.mul_apply]
    have key := congrFun (proj_mulVec hs a c) i
    simp only [mulVec, dotProduct] at key
    simp only [hVdef, IsHermitian.eigenvectorUnitary_apply]
    rw [key]
    by_cases hca : c = a
    · subst hca
      simp
    · simp [hca]
  calc proj A a = proj A a * (V * star V) := by rw [hV, mul_one]
    _ = (proj A a * V) * star V := by rw [mul_assoc]
    _ = V * diagonal (Pi.single a 1) * star V := by rw [h1]

/-- **The entries of the projector**: `P_a(i, j) = V_{ia} · conj V_{ja}`. -/
theorem proj_apply {A : Matrix ι ι ℂ} (hs : Simple A) (a i j : ι) :
    proj A a i j = eigU A i a * star (eigU A j a) := by
  rw [proj_eq hs a, Matrix.mul_apply, eigU_of hs.1]
  rw [Finset.sum_eq_single a]
  · rw [mul_diagonal, Pi.single_eq_same, mul_one, star_apply]
  · intro b _ hb
    rw [mul_diagonal, Pi.single_eq_of_ne hb, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Every column of the eigenvector unitary has a nonzero entry. -/
theorem exists_eigU_ne_zero {A : Matrix ι ι ℂ} (h : A.IsHermitian) (a : ι) :
    ∃ j, eigU A j a ≠ 0 := by
  by_contra hall
  push Not at hall
  have hu := congrFun (congrFun (Unitary.coe_star_mul_self h.eigenvectorUnitary) a) a
  rw [Matrix.mul_apply, one_apply_eq] at hu
  have h0 : ∀ j, (star (h.eigenvectorUnitary : Matrix ι ι ℂ)) a j *
      (h.eigenvectorUnitary : Matrix ι ι ℂ) j a = 0 := by
    intro j
    have := hall j
    rw [eigU_of h] at this
    rw [this, mul_zero]
  rw [Finset.sum_eq_zero (fun j _ => h0 j)] at hu
  exact zero_ne_one hu

theorem mul_star_self_ne_zero {z : ℂ} (hz : z ≠ 0) : z * star z ≠ 0 :=
  mul_ne_zero hz (star_ne_zero.2 hz)

theorem re_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-! ## The canonical column and the frame -/

/-- The fixed order of the labels (a bijection with `Fin`), used to break ties. -/
def lab : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι

/-- `j` is the first label (in the fixed order) at which the diagonal of `P_a` is nonzero. -/
def First (A : Matrix ι ι ℂ) (a j : ι) : Prop :=
  proj A a j j ≠ 0 ∧ ∀ j', lab j' < lab j → proj A a j' j' = 0

theorem first_unique {A : Matrix ι ι ℂ} {a j j' : ι} (h : First A a j) (h' : First A a j') :
    j = j' := by
  rcases lt_trichotomy (lab j) (lab j') with hlt | heq | hgt
  · exact absurd (h'.2 j hlt) h.1
  · exact lab.injective heq
  · exact absurd (h.2 j' hgt) h'.1

theorem exists_first {A : Matrix ι ι ℂ} (hs : Simple A) (a : ι) : ∃ j, First A a j := by
  obtain ⟨j1, hj1⟩ := exists_eigU_ne_zero hs.1 a
  let G := Finset.univ.filter fun j => proj A a j j ≠ 0
  have hG : G.Nonempty := ⟨j1, by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [proj_apply hs]
    exact mul_star_self_ne_zero hj1⟩
  obtain ⟨j, hjG, hmin⟩ := Finset.exists_min_image G lab hG
  refine ⟨j, (Finset.mem_filter.1 hjG).2, fun j' hj' => ?_⟩
  by_contra hne
  exact absurd hj' (not_lt.2 (hmin j' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)))

/-- **The Borel frame**: column `a` is `P_a e_j / ‖P_a e_j‖` at the first `j` with `P_a e_j ≠ 0`
(`‖P_a e_j‖ = √(P_a(j,j))`). A formula in the entries and eigenvalues of `A`. -/
def frameB (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i a =>
    ∑ j, if First A a j then proj A a i j * (((Real.sqrt (proj A a j j).re)⁻¹ : ℝ) : ℂ) else 0

/-- The phases of the frame against Mathlib's eigenvectors (not measurable; for statements). -/
def phase (A : Matrix ι ι ℂ) (a : ι) : ℂ :=
  ∑ j, if First A a j then star (eigU A j a) * ((‖eigU A j a‖⁻¹ : ℝ) : ℂ) else 0

/-- **`frameB A = V · diag(φ)`** on simple blocks. -/
theorem frameB_eq {A : Matrix ι ι ℂ} (hs : Simple A) : frameB A = eigU A * diagonal (phase A) := by
  ext i a
  rw [mul_diagonal]
  unfold frameB phase
  rw [Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [proj_apply hs, proj_apply hs, re_mul_star_self, Real.sqrt_sq (norm_nonneg _), mul_assoc]
  · rw [mul_zero]

theorem phase_eq {A : Matrix ι ι ℂ} {a j : ι} (hj : First A a j) :
    phase A a = star (eigU A j a) * ((‖eigU A j a‖⁻¹ : ℝ) : ℂ) := by
  unfold phase
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left hj]
  · intro b _ hb
    rw [ite_eq_right (fun h => hb (first_unique h hj))]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **The phases are unimodular.** -/
theorem norm_phase {A : Matrix ι ι ℂ} (hs : Simple A) (a : ι) : ‖phase A a‖ = 1 := by
  obtain ⟨j, hj⟩ := exists_first hs a
  rw [phase_eq hj]
  have hne : eigU A j a ≠ 0 := by
    intro h0
    apply hj.1
    rw [proj_apply hs, h0, zero_mul]
  rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), mul_inv_cancel₀ (norm_ne_zero_iff.2 hne)]

theorem phase_mul_star {A : Matrix ι ι ℂ} (hs : Simple A) (a : ι) :
    phase A a * star (phase A a) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase hs a]
  norm_num

theorem star_phase_mul {A : Matrix ι ι ℂ} (hs : Simple A) (a : ι) :
    star (phase A a) * phase A a = 1 := by
  rw [mul_comm]
  exact phase_mul_star hs a

theorem diagonal_phase_mul_star {A : Matrix ι ι ℂ} (hs : Simple A) :
    diagonal (phase A) * diagonal (star (phase A)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  exact phase_mul_star hs a

/-- **The frame is unitary** on simple blocks. -/
theorem frameB_mul_star {A : Matrix ι ι ℂ} (hs : Simple A) : frameB A * star (frameB A) = 1 := by
  have hV : eigU A * star (eigU A) = 1 := by
    rw [eigU_of hs.1, ← Unitary.coe_star]
    exact Unitary.coe_mul_star_self _
  rw [frameB_eq hs, star_mul, star_eq_conjTranspose (diagonal _), diagonal_conjTranspose]
  calc eigU A * diagonal (phase A) * (diagonal (star (phase A)) * star (eigU A))
      = eigU A * (diagonal (phase A) * diagonal (star (phase A))) * star (eigU A) := by
        simp only [mul_assoc]
    _ = 1 := by rw [diagonal_phase_mul_star hs, mul_one, hV]

end General

/-! ## Measurability -/

section MeasBasic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A family of matrices is **entrywise measurable**. -/
def EMeas {ι κ : Type*} (K : Ω → Matrix ι κ ℂ) : Prop := ∀ i j, Measurable fun ω => K ω i j

theorem emeas_const {ι κ : Type*} (M : Matrix ι κ ℂ) : EMeas (fun _ : Ω => M) :=
  fun _ _ => measurable_const

theorem EMeas.add {ι κ : Type*} {K K' : Ω → Matrix ι κ ℂ} (h : EMeas K) (h' : EMeas K') :
    EMeas (fun ω => K ω + K' ω) := fun i j => (h i j).add (h' i j)

theorem EMeas.sub {ι κ : Type*} {K K' : Ω → Matrix ι κ ℂ} (h : EMeas K) (h' : EMeas K') :
    EMeas (fun ω => K ω - K' ω) := fun i j => (h i j).sub (h' i j)

theorem EMeas.smul {ι κ : Type*} {c : Ω → ℂ} (hc : Measurable c) {K : Ω → Matrix ι κ ℂ}
    (h : EMeas K) : EMeas (fun ω => c ω • K ω) := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hc.mul (h i j)

theorem EMeas.star {ι : Type*} {K : Ω → Matrix ι ι ℂ} (h : EMeas K) :
    EMeas (fun ω => star (K ω)) := fun i j => by
  simp only [star_apply]
  exact continuous_star.measurable.comp (h j i)

theorem EMeas.mul {ι : Type*} [Fintype ι] {K K' : Ω → Matrix ι ι ℂ} (h : EMeas K)
    (h' : EMeas K') : EMeas (fun ω => K ω * K' ω) := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (h i k).mul (h' k j)

theorem measurableSet_herm {ι : Type*} [Fintype ι] {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) :
    MeasurableSet {ω | (K ω).IsHermitian} := by
  have e : {ω | (K ω).IsHermitian} = ⋂ i, ⋂ j, {ω | star (K ω j i) = K ω i j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, IsHermitian.ext_iff]
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_eq_fun (continuous_star.measurable.comp (hK j i)) (hK i j)

end MeasBasic

section Meas

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]

theorem emeas_list_prod {β : Type*} (l : List β) (f : β → Ω → Matrix ι ι ℂ)
    (hf : ∀ b ∈ l, EMeas (f b)) : EMeas (fun ω => (l.map fun b => f b ω).prod) := by
  induction l with
  | nil => simpa using emeas_const (Ω := Ω) (1 : Matrix ι ι ℂ)
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf b (by simp)).mul (ih fun c hc => hf c (List.mem_cons_of_mem _ hc))

/-- **Mathlib's eigenvalues are measurable** along an entrywise measurable family
(`WeakLink.measurable_eigenvalues` on the Hermitian part). -/
theorem measurable_eig {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) (a : ι) :
    Measurable fun ω => eig (K ω) a := by
  let K' : Ω → Matrix ι ι ℂ := fun ω => if (K ω).IsHermitian then K ω else 0
  have hK' : ∀ ω, (K' ω).IsHermitian := by
    intro ω
    by_cases h : (K ω).IsHermitian
    · have e : K' ω = K ω := ite_eq_left h
      rw [e]
      exact h
    · have e : K' ω = 0 := ite_eq_right h
      rw [e]
      exact isHermitian_zero
  have mK' : ∀ i j, Measurable fun ω => K' ω i j := by
    intro i j
    have e : (fun ω => K' ω i j) = fun ω => if (K ω).IsHermitian then K ω i j else 0 := by
      funext ω
      show (if (K ω).IsHermitian then K ω else 0) i j = _
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite (measurableSet_herm hK) (hK i j) measurable_const
  have hm := WeakLink.measurable_eigenvalues K' hK' mK' a
  have e : (fun ω => eig (K ω) a) =
      fun ω => if (K ω).IsHermitian then (hK' ω).eigenvalues a else 0 := by
    funext ω
    by_cases h : (K ω).IsHermitian
    · rw [ite_eq_left h, eig_of h]
      have hKK : K ω = K' ω := (ite_eq_left h).symm
      exact congrFun (eigenvalues_congr hKK h (hK' ω)) a
    · rw [ite_eq_right h]
      unfold eig
      rw [dite_eq_right h]
      rfl
  rw [e]
  exact Measurable.ite (measurableSet_herm hK) hm measurable_const

/-- **The simple-spectrum set is measurable.** -/
theorem measurableSet_simple {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) :
    MeasurableSet {ω | Simple (K ω)} := by
  have e : {ω | Simple (K ω)} =
      {ω | (K ω).IsHermitian} ∩ ⋂ a, ⋂ b, {ω | eig (K ω) a = eig (K ω) b → a = b} := by
    ext ω
    simp only [Simple, Function.Injective, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine (measurableSet_herm hK).inter
    (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_)
  by_cases hab : a = b
  · simp [hab]
  · have e' : {ω | eig (K ω) a = eig (K ω) b → a = b} = {ω | eig (K ω) a = eig (K ω) b}ᶜ := by
      ext ω
      simp [hab]
    rw [e']
    exact (measurableSet_eq_fun (measurable_eig hK a) (measurable_eig hK b)).compl

theorem emeas_fac {K : Ω → Matrix ι ι ℂ} (hK : EMeas K) (a b : ι) :
    EMeas (fun ω => fac (K ω) a b) := by
  unfold fac
  refine EMeas.smul ?_ (hK.sub (EMeas.smul ?_ (emeas_const _)))
  · exact Complex.measurable_ofReal.comp ((measurable_eig hK a).sub (measurable_eig hK b)).inv
  · exact Complex.measurable_ofReal.comp (measurable_eig hK b)

end Meas

/-! ## The diagonalisation rule `diagB` -/

section Rule

variable {L : ℕ}

theorem frameU_mem {Q : Finset (Fin L)} {A : BHFibers.Block Q}
    (h : Simple (BHFibers.center A)) :
    star (frameB (BHFibers.center A)) ∈ unitaryGroup (BHFibers.Inside Q) ℂ := by
  rw [mem_unitaryGroup_iff', star_star]
  exact frameB_mul_star h

/-- **The Borel rotation of a block**: `(frame of the centred block)*` on simple blocks (the
centring is the one of `Diag.spectral`), `Diag.spectral` otherwise. -/
def UB {Q : Finset (Fin L)} (A : BHFibers.Block Q) : unitaryGroup (BHFibers.Inside Q) ℂ :=
  if h : Simple (BHFibers.center A) then ⟨star (frameB (BHFibers.center A)), frameU_mem h⟩
  else (PX.RS.Diag.spectral L).U Q A

theorem UB_val {Q : Finset (Fin L)} {A : BHFibers.Block Q} (h : Simple (BHFibers.center A)) :
    (UB A).val =
      star (frameB (BHFibers.center A)) := by
  rw [UB, dite_eq_left h]

theorem UB_of_not {Q : Finset (Fin L)} {A : BHFibers.Block Q} (h : ¬ Simple (BHFibers.center A)) :
    UB A = (PX.RS.Diag.spectral L).U Q A := dite_eq_right h

theorem spectral_U_of {Q : Finset (Fin L)} {A : BHFibers.Block Q}
    (h : (BHFibers.center A).IsHermitian) :
    ((PX.RS.Diag.spectral L).U Q A).val =
      star (eigU (BHFibers.center A)) := by
  show (BHFibers.basis (BHFibers.center A)).val = _
  rw [BHFibers.basis, dite_eq_left h, Unitary.coe_star, eigU_of h]

/-- **Gauge relation**: on a block whose centred block has simple spectrum,
`UB = diag(φ̄) · Diag.spectral` with unimodular phases `φ = phase (center A)` (`norm_phase`). -/
theorem UB_phase {Q : Finset (Fin L)} {A : BHFibers.Block Q} (h : Simple (BHFibers.center A)) :
    (UB A).val =
      diagonal (star (phase (BHFibers.center A))) *
        ((PX.RS.Diag.spectral L).U Q A).val := by
  rw [UB_val h, spectral_U_of h.1, frameB_eq h, star_mul, star_eq_conjTranspose (diagonal _),
    diagonal_conjTranspose]

/-- **Same diagonal as `Diag.spectral`** on every Hermitian block. -/
theorem UB_conj {Q : Finset (Fin L)} {A : BHFibers.Block Q} (hA : A.IsHermitian) :
    (UB A).val * A * star (UB A).val =
      ((PX.RS.Diag.spectral L).U Q A).val * A *
        star ((PX.RS.Diag.spectral L).U Q A).val := by
  by_cases h : Simple (BHFibers.center A)
  · rw [UB_phase h]
    set S := ((PX.RS.Diag.spectral L).U Q A).val
    set φ := phase (BHFibers.center A)
    have hD : (S * A * star S).IsDiag := (PX.RS.Diag.spectral L).spec Q A hA
    rw [star_mul, star_eq_conjTranspose (diagonal _), diagonal_conjTranspose, star_star]
    have e : diagonal (star φ) * S * A * (star S * diagonal φ) =
        diagonal (star φ) * (S * A * star S) * diagonal φ := by
      simp only [mul_assoc]
    rw [e, ← hD.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext a
    rw [Pi.star_apply, mul_comm (star (φ a)), mul_assoc, star_phase_mul h a, mul_one]
  · rw [UB_of_not h]

/-- **The Borel diagonalisation rule**: `UB` on every block. It diagonalises every Hermitian
block, with the same diagonal as `Diag.spectral` (`UB_conj`). -/
def diagB (L : ℕ) : PX.RS.Diag L where
  U := fun _ A => UB A
  spec := fun Q A hA => by
    have h := UB_conj (L := L) (Q := Q) hA
    have hD := (PX.RS.Diag.spectral L).spec Q A hA
    rw [← h] at hD
    exact hD

/-! ### Measurability of slices -/

variable {Ω : Type*} [MeasurableSpace Ω]

theorem emeas_slice (Q : Finset (Fin L)) {K : Ω → MBL.Op L} (hK : EMeas K)
    (e : BHFibers.Outside Q) : EMeas (fun ω => BHFibers.slice Q (K ω) e) :=
  fun _ _ => hK _ _

/-- Every slice of `K` on `Q` has simple spectrum. -/
def SimpleSlices (Q : Finset (Fin L)) (K : MBL.Op L) : Prop :=
  ∀ e : BHFibers.Outside Q, Simple (BHFibers.slice Q K e)

theorem measurableSet_simpleSlices (Q : Finset (Fin L)) {K : Ω → MBL.Op L} (hK : EMeas K) :
    MeasurableSet {ω | SimpleSlices Q (K ω)} := by
  have e : {ω | SimpleSlices Q (K ω)} = ⋂ e, {ω | Simple (BHFibers.slice Q (K ω) e)} := by
    ext ω
    simp only [SimpleSlices, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun e => measurableSet_simple (emeas_slice Q hK e)

end Rule

end QUGaugeBorel
