import imbrie.ext.anderson.MeasurableSpectrum

/-! Spectral averaging for a rank-one perturbation of the one-particle Anderson Hamiltonian.

Varying the potential at a single site `x` moves the eigenvalues monotonically; the
eigenvector weight at `x` is the inverse Jacobian of the map from the energy to the value of
the potential for which that energy is an eigenvalue. -/

open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace Anderson

variable {L : ℕ}

/-- The eigenvalues of the one-particle Hamiltonian. -/
abbrev ev (p : Fin L → ℝ) (j : Fin L) : ℝ := (oneParticle_isHermitian p).eigenvalues j

/-- The entries of the orthonormal eigenvectors: `evec p z j` is the amplitude of the
`j`-th eigenvector at site `z`. -/
abbrev evec (p : Fin L → ℝ) (z j : Fin L) : ℝ := (eigenbasis p).val z j

theorem evec_eig (p : Fin L → ℝ) (j : Fin L) :
    oneParticle p *ᵥ (eigenbasis p).val.col j = ev p j • (eigenbasis p).val.col j :=
  (oneParticle_isHermitian p).mulVec_eigenvectorBasis j

theorem evec_mulVec (p : Fin L → ℝ) (j z : Fin L) :
    ∑ y, oneParticle p z y * evec p y j = ev p j * evec p z j :=
  congrFun (evec_eig p j) z

theorem evec_orth (p : Fin L → ℝ) (i j : Fin L) :
    ∑ z, evec p z i * evec p z j = if i = j then 1 else 0 := by
  have h := congrArg (fun a : Matrix (Fin L) (Fin L) ℝ => a i j) (eigenbasis p).property.1
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply] using h

theorem evec_complete (p : Fin L → ℝ) (z z' : Fin L) :
    ∑ j, evec p z j * evec p z' j = if z = z' then 1 else 0 := by
  have h := congrArg (fun a : Matrix (Fin L) (Fin L) ℝ => a z z') (eigenbasis p).property.2
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply] using h

theorem oneParticle_symm (p : Fin L → ℝ) (i j : Fin L) :
    oneParticle p i j = oneParticle p j i := by
  have h := (oneParticle_isHermitian p).apply j i
  simpa using h

theorem oneParticle_update_apply (p : Fin L → ℝ) (x : Fin L) (v : ℝ) (z y : Fin L) :
    oneParticle (Function.update p x v) z y =
      oneParticle p z y + if z = x ∧ y = x then v - p x else 0 := by
  by_cases hzy : z = y
  · subst hzy
    by_cases hz : z = x
    · subst hz
      simp [oneParticle]
    · simp [oneParticle, hz]
  · have hn : ¬ (z = x ∧ y = x) := by
      rintro ⟨rfl, rfl⟩
      exact hzy rfl
    simp [oneParticle, hzy, hn]

/-- Changing the potential at `x` is a rank-one perturbation. -/
theorem update_mulVec (p : Fin L → ℝ) (x : Fin L) (v : ℝ) (f : Fin L → ℝ) (z : Fin L) :
    ∑ y, oneParticle (Function.update p x v) z y * f y =
      ∑ y, oneParticle p z y * f y + if z = x then (v - p x) * f x else 0 := by
  simp only [oneParticle_update_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  by_cases hz : z = x
  · simp [hz]
  · simp [hz]

/-- Two eigenvectors with the same eigenvalue are proportional. -/
theorem eig_proportional [NeZero L] (p : Fin L → ℝ) {E : ℝ} {f g : Fin L → ℝ}
    (hf : oneParticle p *ᵥ f = E • f) (hg : oneParticle p *ᵥ g = E • g) (z : Fin L) :
    g 0 * f z = f 0 * g z := by
  have hsub : oneParticle p *ᵥ (g 0 • f - f 0 • g) = E • (g 0 • f - f 0 • g) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hf, hg, smul_sub]
    simp only [smul_smul, mul_comm E]
  have hzero := eigenvector_zero_of_first_zero p hsub (by simp [mul_comm])
  have h := congrFun hzero z
  change g 0 * f z - f 0 * g z = 0 at h
  linarith

/-- (d) The weights of the `k`-th eigenvector can be computed from any eigenvector with the
same eigenvalue. -/
theorem weight_eq_of_eig (p : Fin L → ℝ) (k : Fin L) {E : ℝ} {f : Fin L → ℝ}
    (hf : oneParticle p *ᵥ f = E • f) (hne : f ≠ 0) (hE : ev p k = E) (z : Fin L) :
    (weightsOfBasis (eigenbasis p)).weight k z = f z ^ 2 / ∑ y, f y ^ 2 := by
  have : NeZero L := ⟨by have := k.isLt; omega⟩
  have hψ : oneParticle p *ᵥ (eigenbasis p).val.col k = E • (eigenbasis p).val.col k := by
    rw [← hE]
    exact evec_eig p k
  have hprop : ∀ y, evec p 0 k * f y = f 0 * evec p y k := fun y => eig_proportional p hf hψ y
  have hψ0 : evec p 0 k ≠ 0 := eigenbasis_first_ne_zero p k
  have hnorm : ∑ y, evec p y k ^ 2 = 1 := (weightsOfBasis (eigenbasis p)).row k
  have hsq : ∀ y, f 0 ^ 2 * evec p y k ^ 2 = evec p 0 k ^ 2 * f y ^ 2 := fun y => by
    linear_combination (-(evec p 0 k * f y + f 0 * evec p y k)) * hprop y
  have hS : f 0 ^ 2 = evec p 0 k ^ 2 * ∑ y, f y ^ 2 := by
    calc f 0 ^ 2 = f 0 ^ 2 * ∑ y, evec p y k ^ 2 := by rw [hnorm, mul_one]
      _ = ∑ y, evec p 0 k ^ 2 * f y ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => hsq y
      _ = evec p 0 k ^ 2 * ∑ y, f y ^ 2 := by rw [Finset.mul_sum]
  have hf0 : f 0 ≠ 0 := fun h => hne (eigenvector_zero_of_first_zero p hf h)
  have hSne : ∑ y, f y ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hS
    exact hf0 ((pow_eq_zero_iff two_ne_zero).mp hS)
  change evec p z k ^ 2 = _
  rw [eq_div_iff hSne]
  apply mul_left_cancel₀ (pow_ne_zero 2 hψ0)
  linear_combination hsq z - evec p z k ^ 2 * hS

/-- The resolvent vector `(H - E)⁻¹ δ_x`. -/
def resolventVec (p : Fin L → ℝ) (x : Fin L) (E : ℝ) (z : Fin L) : ℝ :=
  ∑ j, evec p z j * evec p x j / (ev p j - E)

/-- The diagonal Green function at `x`. -/
def greenF (p : Fin L → ℝ) (x : Fin L) (E : ℝ) : ℝ :=
  ∑ j, evec p x j ^ 2 / (ev p j - E)

/-- The derivative of the diagonal Green function. -/
def greenD (p : Fin L → ℝ) (x : Fin L) (E : ℝ) : ℝ :=
  ∑ j, evec p x j ^ 2 / (ev p j - E) ^ 2

theorem resolventVec_self (p : Fin L → ℝ) (x : Fin L) (E : ℝ) :
    resolventVec p x E x = greenF p x E := by
  unfold resolventVec greenF
  exact Finset.sum_congr rfl fun j _ => by rw [sq]

theorem sum_resolventVec_sq (p : Fin L → ℝ) (x : Fin L) (E : ℝ) :
    ∑ z, resolventVec p x E z ^ 2 = greenD p x E := by
  have h1 : ∀ z, resolventVec p x E z = ∑ j, evec p z j * (evec p x j / (ev p j - E)) :=
    fun z => by simp only [resolventVec, mul_div_assoc]
  calc ∑ z, resolventVec p x E z ^ 2
      = ∑ z, ∑ i, ∑ j, (evec p z i * evec p z j) *
          ((evec p x i / (ev p i - E)) * (evec p x j / (ev p j - E))) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [h1, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, (∑ z, evec p z i * evec p z j) *
          ((evec p x i / (ev p i - E)) * (evec p x j / (ev p j - E))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ i, (evec p x i / (ev p i - E)) * (evec p x i / (ev p i - E)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [evec_orth]
    _ = greenD p x E := by
        unfold greenD
        exact Finset.sum_congr rfl fun i _ => by rw [← sq, div_pow]

/-- (a) The resolvent equation. -/
theorem resolventVec_mulVec (p : Fin L → ℝ) (x : Fin L) {E : ℝ} (hE : ∀ j, ev p j ≠ E)
    (z : Fin L) :
    ∑ y, oneParticle p z y * resolventVec p x E y =
      E * resolventVec p x E z + if z = x then 1 else 0 := by
  have h1 : ∀ y, resolventVec p x E y = ∑ j, evec p y j * (evec p x j / (ev p j - E)) :=
    fun y => by simp only [resolventVec, mul_div_assoc]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm, ← evec_complete p z x, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : ∑ y, oneParticle p z y * (evec p y j * (evec p x j / (ev p j - E))) =
      ev p j * evec p z j * (evec p x j / (ev p j - E)) := by
    rw [← evec_mulVec p j z, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h2]
  have hne : ev p j - E ≠ 0 := sub_ne_zero.mpr (hE j)
  field_simp
  ring

/-- The value of the potential at `x` for which `E` is an eigenvalue. -/
def shiftF (p : Fin L → ℝ) (x : Fin L) (E : ℝ) : ℝ := -(greenF p x E)⁻¹

/-- (c) The resolvent vector is an eigenvector of the perturbed Hamiltonian. -/
theorem resolventVec_eig (p : Fin L → ℝ) (x : Fin L) (hp : p x = 0) {E : ℝ}
    (hE : ∀ j, ev p j ≠ E) (hG : greenF p x E ≠ 0) :
    oneParticle (Function.update p x (shiftF p x E)) *ᵥ resolventVec p x E =
      E • resolventVec p x E := by
  funext z
  change ∑ y, oneParticle (Function.update p x (shiftF p x E)) z y * resolventVec p x E y =
    E * resolventVec p x E z
  rw [update_mulVec, resolventVec_mulVec p x hE, resolventVec_self, hp, shiftF]
  by_cases hz : z = x
  · simp only [hz, ↓reduceIte]
    field_simp
    ring
  · simp [hz]

theorem resolventVec_ne_zero (p : Fin L → ℝ) (x : Fin L) {E : ℝ} (hG : greenF p x E ≠ 0) :
    resolventVec p x E ≠ 0 := by
  intro h
  apply hG
  rw [← resolventVec_self, h]
  rfl

/-- Pairing of a vector with the `j`-th eigenvector. -/
def pairing (p : Fin L → ℝ) (f : Fin L → ℝ) (j : Fin L) : ℝ := ∑ z, evec p z j * f z

theorem pairing_mulVec (p : Fin L → ℝ) (f : Fin L → ℝ) (j : Fin L) :
    ∑ z, evec p z j * (∑ y, oneParticle p z y * f y) = ev p j * pairing p f j := by
  simp only [pairing, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : ev p j * (evec p y j * f y) = (∑ z, oneParticle p y z * evec p z j) * f y := by
    rw [evec_mulVec]
    ring
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [oneParticle_symm p z y]
  ring

theorem sum_evec_pairing (p : Fin L → ℝ) (f : Fin L → ℝ) (x : Fin L) :
    ∑ j, evec p x j * pairing p f j = f x := by
  simp only [pairing, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ z, ∑ j, evec p x j * (evec p z j * f z) = (if x = z then 1 else 0) * f z :=
    fun z => by
      rw [← evec_complete, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  simp [h]

/-- (e) Every eigenvector of the perturbed Hamiltonian that does not vanish at `x` comes from
the resolvent construction. -/
theorem green_of_eig (p : Fin L → ℝ) (x : Fin L) (hp : p x = 0) {v E : ℝ} {f : Fin L → ℝ}
    (hv : v ≠ 0) (hf : oneParticle (Function.update p x v) *ᵥ f = E • f) (hfx : f x ≠ 0) :
    (∀ j, ev p j ≠ E) ∧ v * greenF p x E = -1 := by
  have : NeZero L := ⟨by have := x.isLt; omega⟩
  have hf' : ∀ z, ∑ y, oneParticle p z y * f y + (if z = x then v * f x else 0) = E * f z := by
    intro z
    have h := congrFun hf z
    change ∑ y, oneParticle (Function.update p x v) z y * f y = E * f z at h
    rw [update_mulVec, hp, sub_zero] at h
    exact h
  have key : ∀ j, (ev p j - E) * pairing p f j = -(evec p x j * (v * f x)) := by
    intro j
    have e1 : ∑ z, evec p z j * (E * f z) = E * pairing p f j := by
      simp only [pairing, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    have e2 : ∑ z, evec p z j * (if z = x then v * f x else 0) = evec p x j * (v * f x) := by
      simp
    have e3 : ∑ z, evec p z j * (E * f z) =
        ∑ z, evec p z j * (∑ y, oneParticle p z y * f y) +
          ∑ z, evec p z j * (if z = x then v * f x else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by rw [← mul_add, hf' z]
    have e4 := pairing_mulVec p f j
    linarith
  have hE : ∀ j, ev p j ≠ E := by
    intro j heq
    have h0 := key j
    rw [heq, sub_self, zero_mul] at h0
    have hψx : evec p x j = 0 := by
      have h1 : evec p x j * (v * f x) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h (mul_ne_zero hv hfx)
    have hψ : oneParticle (Function.update p x v) *ᵥ (eigenbasis p).val.col j =
        E • (eigenbasis p).val.col j := by
      funext z
      change ∑ y, oneParticle (Function.update p x v) z y * evec p y j = E * evec p z j
      rw [update_mulVec, evec_mulVec, hψx, mul_zero, ite_self, add_zero, heq]
    have hprop : evec p 0 j * f x = f 0 * evec p x j :=
      eig_proportional (Function.update p x v) hf hψ x
    rw [hψx, mul_zero] at hprop
    rcases mul_eq_zero.mp hprop with h | h
    · exact eigenbasis_first_ne_zero p j h
    · exact hfx h
  refine ⟨hE, ?_⟩
  have h3 : ∑ j, evec p x j * pairing p f j = -(v * f x) * greenF p x E := by
    rw [greenF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : ev p j - E ≠ 0 := sub_ne_zero.mpr (hE j)
    have hc : pairing p f j = -(evec p x j * (v * f x)) / (ev p j - E) :=
      eq_div_of_mul_eq hne (by linarith [key j])
    rw [hc]
    ring
  rw [sum_evec_pairing] at h3
  apply mul_left_cancel₀ hfx
  linear_combination h3

/-- The number of nearest neighbours of a site is at most two. -/
theorem sum_offDiag_le (p : Fin L → ℝ) (k : Fin L) :
    ∑ j ∈ Finset.univ.erase k, ‖oneParticle p k j‖ ≤ 2 := by
  have h1 : ∀ j ∈ Finset.univ.erase k, ‖oneParticle p k j‖ ≤
      if (j.val + 1 = k.val ∨ j.val = k.val + 1) then (1 : ℝ) else 0 := by
    intro j hj
    have hjk : k ≠ j := fun h => (Finset.ne_of_mem_erase hj) h.symm
    by_cases hd : Nat.dist k.val j.val = 1
    · have hc : j.val + 1 = k.val ∨ j.val = k.val + 1 := by
        unfold Nat.dist at hd
        omega
      simp [oneParticle, hjk, hd, hc]
    · have h0 : oneParticle p k j = 0 := by simp [oneParticle, hjk, hd]
      rw [h0, norm_zero]
      split_ifs <;> norm_num
  refine (Finset.sum_le_sum h1).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ)
    (fun j _ _ => by split_ifs <;> norm_num)).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun j : Fin L => j.val + 1 = k.val ∨ j.val = k.val + 1).card
      ≤ ({k.val - 1, k.val + 1} : Finset ℕ).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro j hj
      have hj' : j.val + 1 = k.val ∨ j.val = k.val + 1 := by simpa using hj
      have : j.val = k.val - 1 ∨ j.val = k.val + 1 := by omega
      simpa using this
    · exact fun a _ b _ h => Fin.ext h
  have h2 : (({k.val - 1, k.val + 1} : Finset ℕ).card : ℝ) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  exact (Nat.cast_le.mpr hcard).trans h2

/-- (f) Eigenvalues are bounded by the size of the potential plus two. -/
theorem eig_abs_le (p : Fin L → ℝ) {R : ℝ} (hp : ∀ i, |p i| ≤ R) {E : ℝ} {f : Fin L → ℝ}
    (hf : oneParticle p *ᵥ f = E • f) (hne : f ≠ 0) : |E| ≤ R + 2 := by
  have hev : Module.End.HasEigenvalue (Matrix.toLin' (oneParticle p)) E :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact hf), hne⟩
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hev
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  have hkk : oneParticle p k k = p k := by simp [oneParticle]
  rw [hkk] at hk
  have h1 := hk.trans (sum_offDiag_le p k)
  have h2 := abs_add_le (E - p k) (p k)
  rw [sub_add_cancel] at h2
  linarith [hp k]

/-! ### The change of variables -/

theorem measurable_greenF (p : Fin L → ℝ) (x : Fin L) : Measurable (greenF p x) := by
  change Measurable fun E => ∑ j, evec p x j ^ 2 / (ev p j - E)
  exact Finset.measurable_fun_sum _ fun j _ => measurable_const.div (measurable_const.sub measurable_id)

theorem measurable_shiftF (p : Fin L → ℝ) (x : Fin L) : Measurable (shiftF p x) :=
  (measurable_greenF p x).inv.neg

/-- (b) The derivative of the Green function. -/
theorem hasDerivAt_greenF (p : Fin L → ℝ) (x : Fin L) {E : ℝ} (hE : ∀ j, ev p j ≠ E) :
    HasDerivAt (greenF p x) (greenD p x E) E := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin L)),
      HasDerivAt (fun y => evec p x j ^ 2 / (ev p j - y))
        (evec p x j ^ 2 / (ev p j - E) ^ 2) E := by
    intro j _
    have hne : ev p j - E ≠ 0 := sub_ne_zero.mpr (hE j)
    have h1 : HasDerivAt (fun y : ℝ => ev p j - y) (-1) E :=
      (hasDerivAt_id E).const_sub (ev p j)
    have h2 := (h1.inv hne).const_mul (evec p x j ^ 2)
    convert h2 using 1
    · funext y
      simp [div_eq_mul_inv]
    · field_simp
  exact HasDerivAt.fun_sum h

/-- The energies that are not eigenvalues of the unperturbed Hamiltonian and at which the
Green function does not vanish. -/
def goodSet (p : Fin L → ℝ) (x : Fin L) : Set ℝ :=
  (⋂ j, {E | ev p j = E}ᶜ) ∩ {E | greenF p x E = 0}ᶜ

theorem mem_goodSet {p : Fin L → ℝ} {x : Fin L} {E : ℝ} :
    E ∈ goodSet p x ↔ (∀ j, ev p j ≠ E) ∧ greenF p x E ≠ 0 := by
  unfold goodSet
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  exact Iff.rfl

theorem measurableSet_goodSet (p : Fin L → ℝ) (x : Fin L) : MeasurableSet (goodSet p x) :=
  (MeasurableSet.iInter fun _ => (measurableSet_eq_fun measurable_const measurable_id).compl).inter
    (measurableSet_eq_fun (measurable_greenF p x) measurable_const).compl

theorem hasDerivAt_shiftF (p : Fin L → ℝ) (x : Fin L) {E : ℝ} (hE : E ∈ goodSet p x) :
    HasDerivAt (shiftF p x) (greenD p x E / greenF p x E ^ 2) E := by
  have hE' := mem_goodSet.mp hE
  have h := ((hasDerivAt_greenF p x hE'.1).inv hE'.2).neg
  convert h using 1
  · funext y
    rfl
  · ring

theorem greenD_pos (p : Fin L → ℝ) (x : Fin L) {E : ℝ} (hG : greenF p x E ≠ 0) :
    0 < greenD p x E := by
  rw [← sum_resolventVec_sq]
  have h1 : resolventVec p x E x ^ 2 ≤ ∑ z, resolventVec p x E z ^ 2 :=
    Finset.single_le_sum (f := fun z => resolventVec p x E z ^ 2) (fun z _ => sq_nonneg _)
      (Finset.mem_univ x)
  rw [resolventVec_self] at h1
  have h2 : 0 < greenF p x E ^ 2 := by positivity
  exact h2.trans_le h1

/-- The energies `E` that are the `k`-th eigenvalue for the potential `shiftF p x E` at `x`. -/
def levelSet (p : Fin L → ℝ) (x : Fin L) (k : Fin L) : Set ℝ :=
  goodSet p x ∩ {E | ev (Function.update p x (shiftF p x E)) k = E}

theorem measurableSet_levelSet (p : Fin L → ℝ) (x : Fin L) (k : Fin L) :
    MeasurableSet (levelSet p x k) :=
  (measurableSet_goodSet p x).inter
    (measurableSet_eq_fun
      ((measurable_eigenvalue k).comp ((measurable_update p).comp (measurable_shiftF p x)))
      measurable_id)

theorem injOn_shiftF (p : Fin L → ℝ) (x : Fin L) (k : Fin L) :
    Set.InjOn (shiftF p x) (levelSet p x k) := by
  intro E hE E' hE' h
  have h1 : ev (Function.update p x (shiftF p x E)) k = E := hE.2
  have h2 : ev (Function.update p x (shiftF p x E')) k = E' := hE'.2
  rw [← h1, ← h2, h]

theorem levelSet_disjoint (p : Fin L → ℝ) (x : Fin L) {k k' : Fin L} (hkk : k ≠ k') :
    Disjoint (levelSet p x k) (levelSet p x k') := by
  refine Set.disjoint_left.mpr fun E hE hE' => hkk ?_
  have h1 : ev (Function.update p x (shiftF p x E)) k = E := hE.2
  have h2 : ev (Function.update p x (shiftF p x E)) k' = E := hE'.2
  exact oneParticle_eigenvalues_injective _ (h1.trans h2.symm)

/-- (d) On the level set the weight at `x` is the inverse Jacobian. -/
theorem weight_mul_deriv (p : Fin L → ℝ) (x : Fin L) (hp : p x = 0) (k : Fin L) {E : ℝ}
    (hE : E ∈ levelSet p x k) :
    (greenD p x E / greenF p x E ^ 2) *
      (weightsOfBasis (eigenbasis (Function.update p x (shiftF p x E)))).weight k x = 1 := by
  have hT := mem_goodSet.mp hE.1
  have hk : ev (Function.update p x (shiftF p x E)) k = E := hE.2
  rw [weight_eq_of_eig _ k (resolventVec_eig p x hp hT.1 hT.2) (resolventVec_ne_zero p x hT.2) hk x,
    sum_resolventVec_sq, resolventVec_self]
  have hD := (greenD_pos p x hT.2).ne'
  have hG := hT.2
  field_simp

theorem abs_le_of_mem_levelSet (p : Fin L → ℝ) (x : Fin L) (hp : p x = 0) (k : Fin L) {R E : ℝ}
    (hpR : ∀ j, j ≠ x → |p j| ≤ R) (hE : E ∈ levelSet p x k) (hR : |shiftF p x E| ≤ R) :
    |E| ≤ R + 2 := by
  have hT := mem_goodSet.mp hE.1
  refine eig_abs_le (Function.update p x (shiftF p x E)) (fun i => ?_)
    (resolventVec_eig p x hp hT.1 hT.2) (resolventVec_ne_zero p x hT.2)
  by_cases hi : i = x
  · rw [hi, Function.update_self]
    exact hR
  · rw [Function.update_of_ne hi]
    exact hpR i hi

/-- (e) Away from the image of the level set the weight at `x` vanishes. -/
theorem weight_eq_zero_of_notMem (p : Fin L → ℝ) (x : Fin L) (hp : p x = 0) (k : Fin L) {v : ℝ}
    (hv : v ≠ 0) (hmem : v ∉ shiftF p x '' levelSet p x k) :
    (weightsOfBasis (eigenbasis (Function.update p x v))).weight k x = 0 := by
  by_contra hne
  have hfx : (eigenbasis (Function.update p x v)).val.col k x ≠ 0 := by
    intro h0
    apply hne
    change ((eigenbasis (Function.update p x v)).val x k) ^ 2 = 0
    change (eigenbasis (Function.update p x v)).val x k = 0 at h0
    rw [h0]
    norm_num
  obtain ⟨hE, hvG⟩ := green_of_eig p x hp hv (evec_eig (Function.update p x v) k) hfx
  have hG : greenF p x (ev (Function.update p x v) k) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hvG
    norm_num at hvG
  have hs : shiftF p x (ev (Function.update p x v) k) = v := by
    unfold shiftF
    field_simp
    linarith
  refine hmem ⟨ev (Function.update p x v) k, ⟨mem_goodSet.mpr ⟨hE, hG⟩, ?_⟩, hs⟩
  change ev (Function.update p x (shiftF p x (ev (Function.update p x v) k))) k = _
  rw [hs]

theorem spectral_averaging_aux (p : Fin L → ℝ) (x : Fin L) (hp : p x = 0) (R : ℝ) (M : ℝ≥0∞)
    (g Φ : ℝ → ℝ≥0∞) (hg : Measurable g) (hΦ : Measurable Φ)
    (hgM : ∀ v, g v ≤ M) (hgR : ∀ v, R < |v| → g v = 0)
    (hpR : ∀ j, j ≠ x → |p j| ≤ R) :
    ∫⁻ v, g v * ∑ k,
        ENNReal.ofReal ((weightsOfBasis (eigenbasis (Function.update p x v))).weight k x) *
        Φ ((oneParticle_isHermitian (Function.update p x v)).eigenvalues k)
      ≤ M * ∫⁻ E in Set.Icc (-(R + 2)) (R + 2), Φ E := by
  have hWm : ∀ k : Fin L, Measurable fun v : ℝ =>
      (weightsOfBasis (eigenbasis (Function.update p x v))).weight k x := fun k =>
    (measurable_eigenbasis_weight k x).comp (measurable_update p)
  have hem : ∀ k : Fin L, Measurable fun v : ℝ => ev (Function.update p x v) k := fun k =>
    (measurable_eigenvalue k).comp (measurable_update p)
  have hhm : ∀ k : Fin L, Measurable fun v : ℝ => g v *
      (ENNReal.ofReal ((weightsOfBasis (eigenbasis (Function.update p x v))).weight k x) *
        Φ (ev (Function.update p x v) k)) := fun k =>
    hg.mul ((ENNReal.measurable_ofReal.comp (hWm k)).mul (hΦ.comp (hem k)))
  have hstep : ∀ k : Fin L, ∫⁻ v, g v *
      (ENNReal.ofReal ((weightsOfBasis (eigenbasis (Function.update p x v))).weight k x) *
        Φ (ev (Function.update p x v) k)) ≤
      ∫⁻ E in levelSet p x k, M * (Set.Icc (-(R + 2)) (R + 2)).indicator Φ E := by
    intro k
    have hSm := measurableSet_levelSet p x k
    have hinj := injOn_shiftF p x k
    have hderiv : ∀ E ∈ levelSet p x k, HasDerivWithinAt (shiftF p x)
        (greenD p x E / greenF p x E ^ 2) (levelSet p x k) E := fun E hE =>
      (hasDerivAt_shiftF p x hE.1).hasDerivWithinAt
    have himg : MeasurableSet (shiftF p x '' levelSet p x k) :=
      hSm.image_of_continuousOn_injOn (fun E hE => (hderiv E hE).continuousWithinAt) hinj
    calc ∫⁻ v, g v *
          (ENNReal.ofReal ((weightsOfBasis (eigenbasis (Function.update p x v))).weight k x) *
            Φ (ev (Function.update p x v) k))
        ≤ ∫⁻ v, (shiftF p x '' levelSet p x k).indicator (fun v => g v *
          (ENNReal.ofReal ((weightsOfBasis (eigenbasis (Function.update p x v))).weight k x) *
            Φ (ev (Function.update p x v) k))) v := by
          apply lintegral_mono_ae
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with v hv
          by_cases hmem : v ∈ shiftF p x '' levelSet p x k
          · rw [Set.indicator_of_mem hmem]
          · rw [weight_eq_zero_of_notMem p x hp k hv hmem]
            simp
      _ = ∫⁻ v in shiftF p x '' levelSet p x k, g v *
          (ENNReal.ofReal ((weightsOfBasis (eigenbasis (Function.update p x v))).weight k x) *
            Φ (ev (Function.update p x v) k)) := lintegral_indicator himg _
      _ = ∫⁻ E in levelSet p x k, ENNReal.ofReal |greenD p x E / greenF p x E ^ 2| *
          (g (shiftF p x E) * (ENNReal.ofReal ((weightsOfBasis (eigenbasis
            (Function.update p x (shiftF p x E)))).weight k x) *
            Φ (ev (Function.update p x (shiftF p x E)) k))) :=
          lintegral_image_eq_lintegral_abs_deriv_mul hSm hderiv hinj _
      _ ≤ ∫⁻ E in levelSet p x k, M * (Set.Icc (-(R + 2)) (R + 2)).indicator Φ E := by
          refine setLIntegral_mono' hSm fun E hE => ?_
          have hk : ev (Function.update p x (shiftF p x E)) k = E := hE.2
          have hT := mem_goodSet.mp hE.1
          have hG : greenF p x E ≠ 0 := hT.2
          have hpos : 0 < greenD p x E / greenF p x E ^ 2 :=
            div_pos (greenD_pos p x hG) (by positivity)
          have hone : ENNReal.ofReal |greenD p x E / greenF p x E ^ 2| *
              ENNReal.ofReal ((weightsOfBasis (eigenbasis
                (Function.update p x (shiftF p x E)))).weight k x) = 1 := by
            rw [abs_of_pos hpos, ← ENNReal.ofReal_mul hpos.le, weight_mul_deriv p x hp k hE,
              ENNReal.ofReal_one]
          rw [hk]
          calc ENNReal.ofReal |greenD p x E / greenF p x E ^ 2| *
                (g (shiftF p x E) * (ENNReal.ofReal ((weightsOfBasis (eigenbasis
                  (Function.update p x (shiftF p x E)))).weight k x) * Φ E))
              = (ENNReal.ofReal |greenD p x E / greenF p x E ^ 2| *
                  ENNReal.ofReal ((weightsOfBasis (eigenbasis
                    (Function.update p x (shiftF p x E)))).weight k x)) *
                  (g (shiftF p x E) * Φ E) := by ring
            _ = g (shiftF p x E) * Φ E := by rw [hone, one_mul]
            _ ≤ M * (Set.Icc (-(R + 2)) (R + 2)).indicator Φ E := by
                by_cases hgv : g (shiftF p x E) = 0
                · rw [hgv, zero_mul]
                  exact zero_le
                · have hR : |shiftF p x E| ≤ R := by
                    by_contra hlt
                    exact hgv (hgR _ (not_le.mp hlt))
                  have hEb := abs_le.mp (abs_le_of_mem_levelSet p x hp k hpR hE hR)
                  rw [Set.indicator_of_mem (Set.mem_Icc.mpr hEb)]
                  exact mul_le_mul' (hgM _) le_rfl
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L))) (levelSet p x) :=
    fun k _ k' _ hkk => levelSet_disjoint p x hkk
  calc ∫⁻ v, g v * ∑ k,
        ENNReal.ofReal ((weightsOfBasis (eigenbasis (Function.update p x v))).weight k x) *
        Φ ((oneParticle_isHermitian (Function.update p x v)).eigenvalues k)
      = ∑ k, ∫⁻ v, g v *
          (ENNReal.ofReal ((weightsOfBasis (eigenbasis (Function.update p x v))).weight k x) *
            Φ (ev (Function.update p x v) k)) := by
        simp only [Finset.mul_sum]
        rw [lintegral_finsetSum _ (fun k _ => hhm k)]
    _ ≤ ∑ k, ∫⁻ E in levelSet p x k, M * (Set.Icc (-(R + 2)) (R + 2)).indicator Φ E :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = ∫⁻ E in ⋃ k ∈ (Finset.univ : Finset (Fin L)), levelSet p x k,
          M * (Set.Icc (-(R + 2)) (R + 2)).indicator Φ E :=
        (lintegral_biUnion_finset hd (fun k _ => measurableSet_levelSet p x k) _).symm
    _ ≤ ∫⁻ E, M * (Set.Icc (-(R + 2)) (R + 2)).indicator Φ E := setLIntegral_le_lintegral _ _
    _ = M * ∫⁻ E in Set.Icc (-(R + 2)) (R + 2), Φ E := by
        rw [lintegral_const_mul M (hΦ.indicator measurableSet_Icc),
          lintegral_indicator measurableSet_Icc]

/-- Spectral averaging for a rank-one perturbation at site `x`. -/
theorem spectral_averaging {L : ℕ} (w : Fin L → ℝ) (x : Fin L) (R : ℝ) (M : ℝ≥0∞)
    (g Φ : ℝ → ℝ≥0∞) (hg : Measurable g) (hΦ : Measurable Φ)
    (hgM : ∀ v, g v ≤ M) (hgR : ∀ v, R < |v| → g v = 0)
    (hw : ∀ j, j ≠ x → |w j| ≤ R) :
    ∫⁻ v, g v * ∑ k,
        ENNReal.ofReal ((weightsOfBasis (eigenbasis (Function.update w x v))).weight k x) *
        Φ ((oneParticle_isHermitian (Function.update w x v)).eigenvalues k)
      ≤ M * ∫⁻ E in Set.Icc (-(R + 2)) (R + 2), Φ E := by
  have h := spectral_averaging_aux (Function.update w x 0) x (Function.update_self x 0 w) R M g Φ
    hg hΦ hgM hgR (fun j hj => by rw [Function.update_of_ne hj]; exact hw j hj)
  simpa only [Function.update_idem] using h

end Anderson