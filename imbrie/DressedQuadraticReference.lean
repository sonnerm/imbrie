import imbrie.QuadraticJoint
import imbrie.QuadraticTrial

/-! # The installed physical quadratic reference -/

noncomputable section

open MBL MBL.Imbrie Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.DressedQuadraticReference

variable {L : ℕ}

/-- The physical accepted quadratic correction centered at a single site. -/
def correction (γ ε : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) (s : Config L) : ℝ :=
  if SiteResonant ε ω (o + (i.val : ℤ)) then 0 else quadraticShift γ ω o s i

abbrev energy (γ ε : ℝ) (o : ℤ) (ω : Disorder) (s : Config L) : ℝ :=
  quadraticEnergy γ ε ω o s

def gap (γ ε : ℝ) (o : ℤ) (ω : Disorder) (s u : Config L) : ℝ :=
  energy γ ε o ω s - energy γ ε o ω u

def diagonal (γ ε : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) : Op L :=
  Matrix.diagonal fun s => (energy γ ε o ω s : ℂ)

theorem energy_eq (γ ε : ℝ) (o : ℤ) (ω : Disorder) (s : Config L) :
    energy γ ε o ω s = bareEnergy ω o s + ∑ j, correction γ ε o ω j s := by
  simp [energy, quadraticEnergy, regularSites, correction, Finset.sum_filter]

private theorem bare_measurable (o : ℤ) (s : Config L) :
    Measurable fun ω : Disorder => bareEnergy ω o s := by
  unfold bareEnergy field bond
  fun_prop

theorem measurable_correction (γ ε : ℝ) (o : ℤ) (i : Fin L) (s : Config L) :
    Measurable fun ω => correction γ ε o ω i s := by
  unfold correction
  apply Measurable.ite (measurable_site_resonant _ _) measurable_const
  unfold quadraticShift transverse
  exact (by fun_prop : Measurable fun ω : Disorder => (γ * ω.2.1 (o + (i.val : ℤ)))^2).div
    ((bare_measurable o s).sub (bare_measurable o (flip s i)))

theorem measurable_energy (γ ε : ℝ) (o : ℤ) (s : Config L) :
    Measurable fun ω => energy γ ε o ω s := by
  simp_rw [energy_eq]
  exact (bare_measurable o s).add
    (Finset.measurable_sum _ fun j _ => measurable_correction γ ε o j s)

theorem measurable_gap (γ ε : ℝ) (o : ℤ) (s u : Config L) :
    Measurable fun ω => gap γ ε o ω s u :=
  (measurable_energy γ ε o s).sub (measurable_energy γ ε o u)

theorem correction_reads (γ ε : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) (s u : Config L)
    (agree : ∀ j ∈ ball i 1, s j = u j) :
    correction γ ε o ω i s = correction γ ε o ω i u := by
  have eq : splice (ball i 1) s 0 = splice (ball i 1) u 0 := by
    funext j
    by_cases h : j ∈ ball i 1
    · simp [splice, h, agree j h]
    · simp [splice, h]
  simp only [correction, quadraticShift]
  rw [← bareEnergy_flip_sub_splice ω o s 0 i,
    ← bareEnergy_flip_sub_splice ω o u 0 i, eq]

/-- A radius-one diagonal term at each actually accepted transverse site. -/
def installed (γ ε : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) : Interaction L (Fin L) where
  region i := ball i 1
  term i := Matrix.diagonal fun s => (correction γ ε o ω i s : ℂ)
  supported i k hk P := by
    ext s u
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases he : ∀ j, j ≠ k → s j = u j
    · rw [correction_reads γ ε o ω i s u (fun j hj => he j fun h => hk (h ▸ hj)), mul_comm]
    · simp [siteOp, he]

theorem installed_realDiagonal (γ ε : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    (installed γ ε o ω L).RealDiagonal := by
  intro i
  simp [installed]

theorem installed_intervals (γ ε : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    (installed γ ε o ω L).Intervals := by
  intro i _ j hj k hk x hx
  simp only [installed, ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk ⊢
  have jx := (Finset.mem_Icc.mp hx).1
  have xk := (Finset.mem_Icc.mp hx).2
  change j.val ≤ x.val at jx
  change x.val ≤ k.val at xk
  omega

theorem installed_width (γ ε : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    ((installed γ ε o ω L).region i).card ≤ 3 := MFI.card_ball_le i 1

theorem diagonal_eq_bare_add_installed (γ ε : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    diagonal γ ε o ω L = bareDiagonal ω o L + (installed γ ε o ω L).total := by
  ext s u
  by_cases eq : s = u
  · subst u
    simp [diagonal, bareDiagonal, installed, Interaction.total, Matrix.sum_apply, energy_eq]
  · simp [diagonal, bareDiagonal, installed, Interaction.total, Matrix.sum_apply, diagonal_apply_ne _ eq]

/-- The first physical degree-two BCH coefficient installs exactly this
diagonal, with the same regular-site mask that drives the first generator. -/
theorem installed_eq_bch (γ ε : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    let good := regularSites L o ε ω
    let V := ∑ i : Fin L, flipTerm γ ω o i
    let A := ∑ i ∈ good, swGenerator (bareEnergy ω o) (flipTerm γ ω o i)
    let T := ∑ i ∈ good, flipTerm γ ω o i
    (installed γ ε o ω L).total =
      realDiag ((A * V - V * A) - (2 : ℂ)⁻¹ • (A * T - T * A)) := by
  intro good V A T
  ext s u
  by_cases eq : s = u
  · subst u
    have bch : ((A * V - V * A) - (2 : ℂ)⁻¹ • (A * T - T * A)) s s =
        ∑ i ∈ good, (quadraticShift γ ω o s i : ℂ) := quadratic_bch_diag γ ω o s good
    rw [Interaction.total, Matrix.sum_apply]
    change (∑ i, Matrix.diagonal (fun v => (correction γ ε o ω i v : ℂ)) s s) =
      (Matrix.diagonal (fun v =>
        ((((A * V - V * A) - (2 : ℂ)⁻¹ • (A * T - T * A)) v v).re : ℂ)) s s)
    simp only [Matrix.diagonal_apply_eq, bch, Complex.re_sum, Complex.ofReal_re]
    push_cast
    simp only [good, regularSites, correction, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : SiteResonant ε ω (o + (i.val : ℤ)) <;> simp [hi]
  · simp [installed, Interaction.total, Matrix.sum_apply, realDiag, diagonal_apply_ne _ eq]

/-- The diagonal projection of the grouped physical quadratic bank
agrees exactly with the reference used in the dressed denominator. -/
theorem installed_eq_physical (γ ε : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    (installed γ ε o ω L).total = (FirstField.quadraticBank γ ε o ω L).diagPart.total := by
  let good := regularSites L o ε ω
  let V := ∑ i : Fin L, flipTerm γ ω o i
  let A := ∑ i ∈ good, swGenerator (bareEnergy ω o) (flipTerm γ ω o i)
  let T := ∑ i ∈ good, flipTerm γ ω o i
  have gen : (FirstField.generator γ ε o ω : Interaction L (Fin L)).total = A := by
    simp [Interaction.total, FirstField.generator, A, good]
  have pass : (FirstField.passedFlips γ ε o ω L).total = T := by
    simp [Interaction.total, FirstField.passedFlips, FirstField.accepted, Interaction.select,
      bareFlips, T, good]
  have full : (bareFlips γ ω o L).total = V := rfl
  rw [installed_eq_bch, Interaction.diagPart_total, FirstField.quadraticBank_total,
    Interaction.scaled_total, Interaction.scaled_total, Interaction.total_bracket,
    Interaction.total_bracket, SweptPulledLie.kept_total, gen, pass, full]
  change realDiag (A * V - V * A - (2 : ℂ)⁻¹ • (A * T - T * A)) =
    realDiag ((_ : ℂ) • (A * T - T * A) + (_ : ℂ) • (A * (V - T) - (V - T) * A))
  congr 1
  have coeff : (↑(Interaction.elimCoeff 1) : ℂ) = 1 - (2 : ℂ)⁻¹ := by
    norm_num [Interaction.elimCoeff]
  rw [coeff, sub_smul]
  simp only [transportCoeff, Nat.one_ne_zero, ite_false, Nat.factorial_one, Nat.cast_one,
    inv_one, Complex.ofReal_one, one_smul, mul_sub, sub_mul]
  abel

theorem diagonal_eq_physical (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    diagonal γ (Real.exp (-t/20)) o ω L =
      bareDiagonal ω o L + (QuadraticTrial.diagonalBank γ t o ω L).total := by
  rw [diagonal_eq_bare_add_installed, installed_eq_physical]
  rfl

private theorem ball_subset_padded {S : Region L} {i j : Fin L}
    (hj : j ∈ S) (hji : j ∈ ball i 1) : ball i 1 ⊆ pad 2 S := by
  intro k hk
  refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hji hk ⊢
  omega

/-- Physical reference gaps only see the two-site collar of their
flip support. The splice may use arbitrary common spectator spins. -/
theorem gap_local_on (γ ε : ℝ) (o : ℤ) (ω : Disorder) (S W : Region L)
    (cover : pad 2 S ⊆ W) :
    LocalEnergyDifferences (energy γ ε o ω) S W := by
  intro s u agree z
  have collar (i : Fin L) (hi : i ∈ S) : ball i 1 ⊆ W := by
    intro j hj
    apply cover
    refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  have splice_agree : ∀ j ∉ S, splice W s z j = splice W u z j := by
    intro j hj
    simp [splice, agree j hj]
  have splice_reset (v : Config L) : splice W (splice W v z) 0 = splice W v 0 := by
    funext j
    by_cases hj : j ∈ W <;> simp [splice, hj]
  have bare : bareEnergy ω o s - bareEnergy ω o u =
      bareEnergy ω o (splice W s z) - bareEnergy ω o (splice W u z) := by
    rw [FirstRemainderTrial.bare_gap_local ω o S W collar s u agree,
      FirstRemainderTrial.bare_gap_local ω o S W collar _ _ splice_agree, splice_reset, splice_reset]
  simp only [energy_eq, add_sub_add_comm, bare, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases dist : Disjoint (ball i 1) S
  · have same : ∀ j ∈ ball i 1, s j = u j :=
      fun j hj => agree j (Finset.disjoint_left.mp dist hj)
    rw [correction_reads γ ε o ω i s u same, sub_self,
      correction_reads γ ε o ω i (splice W s z) (splice W u z)
        (fun j hj => by simp [splice, same j hj]), sub_self]
  · obtain ⟨j, hj, hS⟩ := Finset.not_disjoint_iff.mp dist
    have sub := (ball_subset_padded hS hj).trans cover
    have eq (v : Config L) :
        correction γ ε o ω i v = correction γ ε o ω i (splice W v z) :=
      correction_reads γ ε o ω i _ _ (fun j hj => by simp [splice, sub hj])
    rw [← eq s, ← eq u]

theorem gap_local (γ ε : ℝ) (o : ℤ) (ω : Disorder) (S : Region L)
    (s u : Config L) (agree : ∀ j ∉ S, s j = u j) :
    gap γ ε o ω s u =
      gap γ ε o ω (splice (pad 2 S) s 0) (splice (pad 2 S) u 0) :=
  gap_local_on γ ε o ω S (pad 2 S) le_rfl s u agree 0

theorem gap_local_ball (γ ε : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    LocalEnergyDifferences (energy γ ε o ω) (ball i 1) (ball i 3) := by
  apply gap_local_on
  intro k hk
  obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk ⊢
  omega

/-- The conditional field slope of the installed diagonal correction,
uniformly over all exterior spin labels and the volume. -/
theorem response (γ : ℝ) {ε : ℝ} (hε : 0 < ε) (o : ℤ) (L : ℕ) :
    GapResponse o (quadraticFootprints L o ε) (energy γ ε o) (4 * (|γ|/ε)^2) :=
  quadratic_gapResponse γ hε o L

/-- The actual dressed gap has a uniform single-transition window law.
Both pivot mask branches are included. -/
theorem law_gap_window (P : DisorderLaw) (γ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hγ : |γ| ≤ ε/2) (o : ℤ) (s u : Config L) (i : Fin L) (hit : s i ≠ u i)
    (c δ : ℝ) :
    law P {ω | |gap γ ε o ω s u - c| ≤ δ} ≤
      2 * ((2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal δ) :=
  law_quadratic_pair_window P γ hε hγ o s u i hit c δ

/-- On a clear pivot the conditional bound only uses the regular branch.
All remaining disorder coordinates can be held fixed. -/
theorem law_clear_gap_window (P : DisorderLaw) (γ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hγ : |γ| ≤ ε/2) (o : ℤ) (s u : Config L) (i : Fin L) (hit : s i ≠ u i)
    (c δ : ℝ) :
    law P {ω | Clear (quadraticFootprints L o ε ω) i ∧ |gap γ ε o ω s u - c| ≤ δ} ≤
      (2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal δ := by
  let j := o + (i.val : ℤ)
  let A := {ω | Clear (quadraticFootprints L o ε ω) i ∧ |gap γ ε o ω s u - c| ≤ δ}
  have meas_clear : MeasurableSet {ω | Clear (quadraticFootprints L o ε ω) i} := by
    simp only [clear_quadraticFootprints, Set.ofPred_and]
    exact (measurable_site_resonant _ _).compl.inter (measurableSet_le
      (by unfold transverse; fun_prop) measurable_const)
  have mA : MeasurableSet A := meas_clear.inter
    (measurableSet_le ((measurable_gap γ ε o s u).sub_const c).abs measurable_const)
  refine law_le_of_field_fibers P j A mA _ fun ω => ?_
  let F := {v : ℝ | vary ω j v ∈ A}
  change P.marginal (j, 0) F ≤ _
  refine ((marginal_le_uniform P (j, 0)) F).trans ?_
  rw [Measure.smul_apply, smul_eq_mul]
  apply mul_le_mul_right
  apply BoundedMBL.unif_le_of_diameter
  intro x hx y hy
  have hx' : Clear (quadraticFootprints L o ε (vary ω j x)) i ∧
      |gap γ ε o (vary ω j x) s u - c| ≤ δ := hx
  have hy' : Clear (quadraticFootprints L o ε (vary ω j y)) i ∧
      |gap γ ε o (vary ω j y) s u - c| ≤ δ := hy
  have rat : |γ|/ε ≤ 1/2 := (div_le_iff₀ hε).mpr (by linarith)
  have slope : 4 * (|γ|/ε)^2 ≤ 1 := by
    nlinarith only [mul_self_le_mul_self (div_nonneg (abs_nonneg γ) hε.le) rat]
  have sec := (response γ hε o L).lower_secant slope ω s u i hit x y hx'.1 hy'.1
  change |x-y| ≤ |gap γ ε o (vary ω j x) s u - gap γ ε o (vary ω j y) s u| at sec
  obtain ⟨xl, xu⟩ := abs_le.mp hx'.2
  obtain ⟨yl, yu⟩ := abs_le.mp hy'.2
  exact sec.trans (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- No division by a zero physical dressed gap is needed almost surely. -/
theorem ae_distinct (P : DisorderLaw) (γ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hγ : |γ| ≤ ε/2) (o : ℤ) (L : ℕ) :
    ∀ᵐ ω ∂law P, Function.Injective (energy (L:=L) γ ε o ω) := by
  unfold Function.Injective
  simp only [ae_all_iff]
  intro s u
  by_cases eq : s = u
  · exact Filter.Eventually.of_forall fun _ _ => eq
  · have hit : ∃ i, s i ≠ u i := by
      by_contra! no
      exact eq (funext no)
    obtain ⟨i, hi⟩ := hit
    have window := law_gap_window P γ hε hγ o s u i hi 0 0
    have null : law P {ω | energy γ ε o ω s = energy γ ε o ω u} = 0 := by
      apply le_antisymm _ bot_le
      simpa [gap, sub_eq_zero] using window
    simpa only [eq, imp_false, ae_iff, not_not] using null

/-- The first installed correction can change a physical gap. This
one-site box has its prescribed frozen exterior and a passing bare site. -/
theorem gap_ne_bare (γ : ℝ) (hγ : γ ≠ 0) :
    let ω : Disorder := (fun _ => 1, fun _ => 1, fun _ => 0)
    let s : Config 1 := fun _ => 0
    let u : Config 1 := fun _ => 1
    gap γ 1 0 ω s u = bareEnergy ω 0 s - bareEnergy ω 0 u + γ^2 ∧
      gap γ 1 0 ω s u ≠ bareEnergy ω 0 s - bareEnergy ω 0 u := by
  intro ω s u
  have regular (i : Fin 1) : ¬ SiteResonant 1 ω (0 + (i.val : ℤ)) := by
    norm_num [ω, SiteResonant, field, neighborShift, flipWindow]
  have f (v : Config 1) (i : Fin 1) :
      quadraticShift γ ω 0 v i = γ^2 / (2 * spinSign (v i)) := by
    rw [quadraticShift, bareEnergy_flip_sub]
    simp [ω, transverse, field, bond]
  have eq : gap γ 1 0 ω s u = bareEnergy ω 0 s - bareEnergy ω 0 u + γ^2 := by
    simp only [gap, energy_eq, correction, regular, ite_false, f, Fin.sum_univ_one]
    norm_num [s, u, spinSign]
    ring
  exact ⟨eq, fun h => hγ (by nlinarith only [eq, h, sq_pos_of_ne_zero hγ])⟩

end ImbrieModel.Multiscale.DressedQuadraticReference
