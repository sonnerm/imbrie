import imbrie.FirstGeneratorResponse
import imbrie.ClearSweep

/-! # The full nonlinear diagonal response of the first physical bulk rotation -/

noncomputable section
open MBL MeasureTheory Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FirstField
variable {L : ℕ}

abbrev passedFlips (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (L : ℕ) :=
  accepted (L:=L) γ ε o ω

def lie (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (L : ℕ) :=
  SweptPulledLie.correction (generator γ ε o ω) (bareFlips γ ω o L) (passedFlips γ ε o ω L)

/-- The nonlinear energy shift, including every order in the Lie series. -/
def shift (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (d : ℕ) (s : Config L) :=
  ClearDiagonalField.increment (generator γ ε o ω) (bareFlips γ ω o L) (passedFlips γ ε o ω L) d s

theorem generator_bound (γ ε μ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder)
    (hε : 0<ε) (hμ : 0≤μ) (amp : ∀ j, |transverse ω j| ≤ 1) :
    (generator (L:=L) γ ε o ω).Bounded μ (3*Real.exp (3*μ)*(|γ|/ε)) := by
  have bd := FirstRotation.centered_bound (generator (L:=L) γ ε o ω) 1 (fun _ => rfl)
    hμ (div_nonneg (abs_nonneg γ) hε.le) (fun i => ?_)
  · simpa [mul_comm μ] using bd
  · by_cases hi : i ∈ regularSites L o ε ω
    · have ok : ¬SiteResonant ε ω (o+(i.val:ℤ)) := (Finset.mem_filter.mp hi).2
      have cert := FirstRotation.spin_generator (bareEnergy ω o) (γ*transverse ω (o+(i.val:ℤ))) i
        (div_nonneg (abs_nonneg γ) hε.le) (pass_of_not_siteResonant γ hε ok (amp _))
      simpa [generator,hi,flipTerm] using cert.2.1
    · simpa [generator,hi] using div_nonneg (abs_nonneg γ) hε.le

/-- All volumes, origins, cutoffs, labels, and longitudinal field endpoints
share constants. Conditioning on the unchanged transverse stream costs no
exception for any longitudinal resampling. -/
theorem lie_response_at (ν : ℝ) (hν : 0≤ν) :
    ∃ z₀ C : ℝ, 0<z₀ ∧ 0<C ∧ ∀ {γ ε : ℝ}, 0 < |γ| → 0<ε →
      ε≤1 → |γ|/ε≤z₀ → ∀ (ω : ImbrieModel.Disorder), (∀ j, |transverse ω j|≤1) →
      ∀ (o : ℤ) (L : ℕ) (i : Fin L) (x y : ℝ),
      let z := o+(i.val:ℤ)
      let X := vary ω z x
      let Y := vary ω z y
      ¬SiteResonant ε X z → ¬SiteResonant ε Y z →
        responseMass ν (lie γ ε o X L) (lie γ ε o Y L) ≤ C*(|γ|^2/ε^3)*|x-y| := by
  let μ : ℝ := ν+1
  have hμ : 0≤μ := by dsimp [μ]; linarith
  have loss : ν<μ := by dsimp [μ]; linarith
  let M := 3*Real.exp (3*μ) + Real.exp μ
  have mpos : 0<M := by dsimp [M]; positivity
  let H := 4*Real.exp 1*M/(μ-ν)
  have hp : 0<H := div_pos (by positivity) (sub_pos.mpr loss)
  refine ⟨1/(2*H),18*M*H,by positivity,by positivity,?_⟩
  intro γ ε hg hε le1 small ω amp o L i x y z X Y hx hy
  let u := |γ|/ε
  have upos : 0<u := div_pos hg hε
  have gu : |γ| ≤ u := by
    apply (le_div_iff₀ hε).2
    exact mul_le_of_le_one_right hg.le le1
  have m₁ : 3*Real.exp (3*μ) ≤ M := le_add_of_nonneg_right (Real.exp_pos _).le
  have m₂ : Real.exp μ ≤ M := le_add_of_nonneg_left (by positivity)
  have gen (w : ℝ) : (generator (L:=L) γ ε o (vary ω z w)).Bounded μ (M*u) := by
    intro j
    exact (generator_bound (L:=L) γ ε μ o (vary ω z w) hε hμ amp j).trans
      (mul_le_mul_of_nonneg_right m₁ upos.le)
  have bank : (bareFlips γ X o L).Bounded μ (M*u) := fun j =>
    (bareFlips_bound γ μ X o L amp j).trans (mul_le_mul m₂ gu hg.le mpos.le)
  have vg : (passedFlips γ ε o X L).Bounded μ (M*u) := Interaction.bounded_select _ bank
  let h := (|γ|/ε^2)*|x-y|
  have h0 : 0≤h := by dsimp [h]; positivity
  have fee : 0≤M*h := mul_nonneg mpos.le h0
  have da := generator_response γ ε μ o ω i x y hε hμ (amp _) hx hy
  have ga : responseMass μ (generator (L:=L) γ ε o X) (generator γ ε o Y) ≤ M*h := by
    apply da.trans
    calc
      _ = (2*Real.exp (3*μ))*h := by dsimp [h]; ring
      _ ≤ M*h := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [Real.exp_pos (3*μ),Real.exp_pos μ]) h0
  have eqR : bareFlips γ X o L = bareFlips γ Y o L := rfl
  have eqV : passedFlips γ ε o X L = passedFlips γ ε o Y L := accepted_eq γ ε o ω i x y hx hy
  have zero (Q : Interaction L (Fin L)) : responseMass μ Q Q ≤ M*h := by
    simpa [responseMass] using fee
  have fit : H*u ≤ 1/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<2*H)).mp small
    dsimp [u]; linarith
  have out := ClearLiePrice.correction_price_variable (generator γ ε o X) (generator γ ε o Y)
    (bareFlips γ X o L) (bareFlips γ Y o L) (passedFlips γ ε o X L) (passedFlips γ ε o Y L)
    hν loss mpos upos h0 fit (gen x) (gen y) bank vg ga (by rw [eqR]; exact zero _) (by rw [eqV]; exact zero _)
  exact out.trans_eq (by dsimp [u,h,H]; ring)

theorem lie_response_of_bounded :
    ∃ z₀ C : ℝ, 0<z₀ ∧ 0<C ∧ ∀ {γ ε : ℝ}, 0 < |γ| → 0<ε →
      ε≤1 → |γ|/ε≤z₀ → ∀ (ω : ImbrieModel.Disorder), (∀ j, |transverse ω j|≤1) →
      ∀ (o : ℤ) (L : ℕ) (i : Fin L) (x y : ℝ),
      let z := o+(i.val:ℤ)
      let X := vary ω z x
      let Y := vary ω z y
      ¬SiteResonant ε X z → ¬SiteResonant ε Y z →
        responseMass (1/512) (lie γ ε o X L) (lie γ ε o Y L) ≤ C*(|γ|^2/ε^3)*|x-y| :=
  lie_response_at _ (by norm_num)

theorem lie_response :
    ∃ z₀ C : ℝ, 0<z₀ ∧ 0<C ∧ ∀ (P : DisorderLaw) {γ ε : ℝ}, 0 < |γ| → 0<ε →
      ε≤1 → |γ|/ε≤z₀ → ∀ᵐ ω ∂law P, ∀ (o : ℤ) (L : ℕ) (i : Fin L) (x y : ℝ),
      let z := o+(i.val:ℤ)
      let X := vary ω z x
      let Y := vary ω z y
      ¬SiteResonant ε X z → ¬SiteResonant ε Y z →
        responseMass (1/512) (lie γ ε o X L) (lie γ ε o Y L) ≤ C*(|γ|^2/ε^3)*|x-y| := by
  obtain ⟨z₀,C,h₀,hC,resp⟩ := lie_response_of_bounded
  exact ⟨z₀,C,h₀,hC,fun P _ _ hg hε he small =>
    (ae_transverse_bound P).mono fun ω amp => resp hg hε he small ω amp⟩

/-- At full cutoff this is the physical matrix diagonal of the Lie
correction. The estimate charges no factor depending on the volume. -/
theorem shift_field_secant :
    ∃ z₀ C : ℝ, 0<z₀ ∧ 0<C ∧ ∀ (P : DisorderLaw) {γ ε : ℝ}, 0 < |γ| → 0<ε →
      ε≤1 → |γ|/ε≤z₀ → ∀ᵐ ω ∂law P, ∀ (o : ℤ) (L : ℕ) (i : Fin L) (x y : ℝ),
      let z := o+(i.val:ℤ)
      let X := vary ω z x
      let Y := vary ω z y
      ¬SiteResonant ε X z → ¬SiteResonant ε Y z → ∀ s : Config L,
        |shift γ ε o X (L+1) s-shift γ ε o Y (L+1) s| ≤ C*(|γ|^2/ε^3)*|x-y| := by
  obtain ⟨z₀,C,h₀,hC,resp⟩ := lie_response
  refine ⟨z₀,C,h₀,hC,?_⟩
  intro P γ ε hg hε he small
  filter_upwards [resp P hg hε he small] with ω h
  intro o L i x y z X Y hx hy s
  simp only [shift,ClearSweep.increment_full]
  let D := (lie γ ε o X L).total - (lie γ ε o Y L).total
  have re : |(D s s).re| ≤ ‖D s s‖ := Complex.abs_re_le_norm _
  exact (show _ ≤ ‖D s s‖ from re).trans ((entry_le_norm D s s).trans
    ((responseMass_total (by norm_num : (0:ℝ)≤1/512) _ _).trans (h o L i x y hx hy)))

/-- Identifies the series whose secant is estimated above with the remainder
in the exponential of the actual first perturbative generator. -/
theorem bulk_form_with_bounds (γ t : ℝ) (ht : 1000≤t) (size : |γ|=Real.exp (-t))
    (o : ℤ) (L : ℕ) (ω : ImbrieModel.Disorder) (amp : ∀ j, |transverse ω j|≤1) :
    let ε := Real.exp (-t/20)
    let A := (generator (L:=L) γ ε o ω).total
    NormedSpace.exp A * boxHam γ ω o L * NormedSpace.exp (-A) =
      bareDiagonal ω o L + (∑ i ∈ (regularSites L o ε ω)ᶜ, flipTerm γ ω o i) +
        (lie γ ε o ω L).total ∧ (lie γ ε o ω L).Intervals ∧
        (lie γ ε o ω L).Bounded (t/40) (Real.exp (-(3*t/2))) := by
  intro ε A
  let G := generator (L:=L) γ ε o ω
  let R := bareFlips γ ω o L
  let V := passedFlips γ ε o ω L
  let μ := t/20
  let ν := t/40
  have ga := generator_bound (L:=L) γ ε μ o ω (Real.exp_pos _) (by dsimp [μ]; linarith) amp
  have rb := bareFlips_bound γ μ ω o L amp
  have vb := Interaction.bounded_select (fun i => i ∈ regularSites L o ε ω) rb
  have ir := bareFlips_intervals γ ω o L
  have sl := (first_scale_prices t ht).1
  rw [←size] at sl
  have out := SweptPulledLie.eliminate G R V (bareDiagonal ω o L) (generator_cancel γ ε o ω (Real.exp_pos _))
    (Interaction.intervals_of_balls id (fun _ => 1) (V:=G) (fun _ => rfl)) ir
    (Interaction.intervals_select ir _) (ν:=ν) (by dsimp [ν]; linarith) (by dsimp [ν,μ]; linarith)
    (by positivity) (by positivity) (by positivity) ga rb vb sl
  have keep : R.total - V.total = ∑ i ∈ (regularSites L o ε ω)ᶜ, flipTerm γ ω o i := by
    have eq : V.total = ∑ i ∈ regularSites L o ε ω, flipTerm γ ω o i := by
      simp [V,accepted,bareFlips,Interaction.total,Interaction.select]
    rw [eq]
    apply sub_eq_of_eq_add
    exact (Finset.sum_add_sum_compl _ _).symm.trans (add_comm ..)
  refine ⟨by rw [←keep]; exact out.1,out.2.1,?_⟩
  intro j
  apply (out.2.2 j).trans
  have cost := (first_scale_prices t ht).2
  rw [←size] at cost
  convert cost using 1; ring

theorem bulk_form (γ t : ℝ) (ht : 1000≤t) (size : |γ|=Real.exp (-t))
    (o : ℤ) (L : ℕ) (ω : ImbrieModel.Disorder) (amp : ∀ j, |transverse ω j|≤1) :
    let ε := Real.exp (-t/20)
    let A := (generator (L:=L) γ ε o ω).total
    NormedSpace.exp A * boxHam γ ω o L * NormedSpace.exp (-A) =
      bareDiagonal ω o L + (∑ i ∈ (regularSites L o ε ω)ᶜ, flipTerm γ ω o i) +
        (lie γ ε o ω L).total := (bulk_form_with_bounds γ t ht size o L ω amp).1

end ImbrieModel.Multiscale.FirstField
