import imbrie.ConnectorGradedReserve3

/-! # Final assembly of T1 on the connector-graded route, part a: certificate with the mark mask

* `ae_field_bound`, `ae_bond_bound`, `ae_streams_bound`: almost surely all three disorder
  streams are bounded by one (restated; the field and bond versions are private in
  `IntervalGradedGapBound.lean`).
* `certificate_of_reserve_superset`: `Reserve.certificate_of_reserve_explicit` with the mark set
  `Reserve.marks` replaced by any larger region `M` (the anchoring condition of the split only
  gets weaker).
* `certificate_schedule`: along the schedule (`η = seta t c`, `A = canonCap η γ`,
  `θ = stheta t c`, `|γ| = exp (-t)`, `t ≥ thresh a c`, every rotation below the depth `K`
  with `K ≤ a t / log (15/8) + 1`), at every sample with the three streams bounded by one,
  the surrogate frame has a terminal certificate with hulls
  `paid r (3·cut K) (mask of marksSchedule)` and the explicit error of the reserve.
-/

noncomputable section
open MBL Matrix NormedSpace Finset BoundedMBL.Interaction MeasureTheory
open BoundedMBL (pad Interaction)
open BoundedMBL.Multiscale (Region Frame)
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.GraphRotation.ConnectorGraded.Final
open GraphPhysicalClasses
open ImbrieModel.GraphRotation.ConnectorGraded.TailBound
open ImbrieModel.GraphRotation.ConnectorGraded.Exact
open ImbrieModel.GraphRotation.ConnectorGraded.Prof
open ImbrieModel.GraphRotation.ConnectorGraded.Bridge
open ImbrieModel.GraphRotation.ConnectorGraded.Reserve
open ImbrieModel.GraphRotation.ConnectorGraded.CountSharper (sharperBase one_le_sharperBase)
open ImbrieModel.Multiscale (FrozenEpoch.TerminalCertificate FiniteOrderSettlement.paid)

/-! ## Almost sure bounds on the three streams -/

theorem ae_field_bound (P : DisorderLaw) : ∀ᵐ ω ∂law P, ∀ x, |field ω x| ≤ 1 := by
  rw [ae_all_iff]
  intro x
  have h : MeasurePreserving (fun ω => field ω x) (law P) (P.marginal (x, 0)) :=
    (measurePreserving_eval_infinitePi (fun i => P.marginal (i, 0)) x).comp
      (measurePreserving_fst (μ := streamLaw P 0)
        (ν := (streamLaw P 1).prod (streamLaw P 2)))
  exact h.quasiMeasurePreserving.ae (P.supported (x,0))

theorem ae_bond_bound (P : DisorderLaw) : ∀ᵐ ω ∂law P, ∀ x, |bond ω x| ≤ 1 := by
  rw [ae_all_iff]
  intro x
  have h : MeasurePreserving (fun ω => bond ω x) (law P) (P.marginal (x, 2)) :=
    (measurePreserving_eval_infinitePi (fun i => P.marginal (i, 2)) x).comp
      ((measurePreserving_snd (μ := streamLaw P 1) (ν := streamLaw P 2)).comp
      (measurePreserving_snd (μ := streamLaw P 0)
        (ν := (streamLaw P 1).prod (streamLaw P 2))))
  exact h.quasiMeasurePreserving.ae (P.supported (x,2))

/-- Almost surely the three disorder streams are bounded by one. -/
theorem ae_streams_bound (P : DisorderLaw) : ∀ᵐ ω ∂law P,
    (∀ z, |transverse ω z| ≤ 1) ∧ (∀ x : ℤ, |field ω x| ≤ 1) ∧ (∀ x : ℤ, |bond ω x| ≤ 1) := by
  filter_upwards [ImbrieModel.ae_transverse_bound P, ae_field_bound P, ae_bond_bound P]
    with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ## The certificate for any mark region containing the reserve marks -/

variable {L N : ℕ}

/-- `Reserve.certificate_of_reserve` with the hull region built from any `M ⊇ marks`. -/
theorem certificate_of_reserve_superset {η A : ℕ → ℝ} {γ : ℝ} {ω : Disorder} {o : ℤ}
    (hA : ∀ j, 0 < A j) {θ : ℝ} (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (fields : ∀ x : ℤ, |field ω x| ≤ 1)
    (bonds : ∀ x : ℤ, |bond ω x| ≤ 1) (K : ℕ) (hθ : ∀ j < K, 2 * (3 * A j) ≤ θ)
    (small : 7 * sharperBase * (Real.exp 6 * θ) ≤ 1/2) (smallA : ∀ j < K, resC * A j ≤ 1/2)
    (budget : ∑ j ∈ range K, 4 * (bridgeC * A j) ^ cut j ≤ 1) (r : ℕ)
    (M : Region L) (sup : marks η A γ ω o L N K ⊆ M) :
    ∃ V : Frame L, FrozenEpoch.TerminalCertificate γ
      (2 * (7 * sharperBase * θ) ^ cut K + ‖(psnap η A γ ω o L N K).tail.value‖ +
        (2 * (r : ℝ) + 5) * Real.exp (-((r : ℝ) + 2)) * resMass θ A K) o ω
      (FiniteOrderSettlement.paid r (3 * cut K) M)
      (psurFrame η A γ ω o L N K) V := by
  have θ0 : 0 ≤ θ := (abs_nonneg γ).trans hγ
  have s1 := one_le_sharperBase
  have K0 : 0 ≤ 7 * sharperBase := by linarith
  have e6 : (1:ℝ) ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have small' : 7 * sharperBase * θ ≤ 1/2 :=
    le_trans (mul_le_mul_of_nonneg_left (by nlinarith) K0) small
  have smallB (j : ℕ) (hj : j < K) : bridgeC * A j ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right bridgeC_le_resC (hA j).le).trans (smallA j hj)
  obtain ⟨P, R₀, tot, hP, anch, bd⟩ := reserve_split (η := η) (o := o) (N := N) hA hγ hω fields
    bonds K hθ small smallA budget r
  let tailI : Interaction L Unit :=
    { region := fun _ => univ, term := fun _ => (psnap η A γ ω o L N K).tail.value,
      supported := fun _ j hj => absurd (mem_univ j) hj }
  have tb : tailI.Bounded 0 ‖(psnap η A γ ω o L N K).tail.value‖ := by
    intro i
    simp [tailI, Interaction.weight]
  have bound := bounded_append (bounded_append
    (rowBank_bounded (η := η) (o := o) (N := N) hA hγ hω K hθ small') tb) bd
  have anch' : ∀ c, P.term c ≠ 0 → ∃ i ∈ M, P.region c ⊆ ball i r := by
    intro c hc
    obtain ⟨i, hi, sub⟩ := anch c hc
    exact ⟨i, sup hi, sub⟩
  refine certificate_of_split hA K smallB budget M r P
    (((rowBank η A γ ω o L N hA K).append tailI).append R₀) hP anch' ?_ ?_ bound
  · rw [append_total, append_total, ← tot]
    have e : tailI.total = (psnap η A γ ω o L N K).tail.value := by simp [tailI, total]
    rw [e]
    abel
  · have := resMass_nonneg θ0 hA K
    positivity

/-- `Reserve.certificate_of_reserve_explicit` with the hull region built from any
`M ⊇ marks`. -/
theorem certificate_explicit_superset {η A : ℕ → ℝ} {γ : ℝ} {ω : Disorder} {o : ℤ}
    (hA : ∀ j, 0 < A j) {θ : ℝ} (hγ : |γ| ≤ θ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (fields : ∀ x : ℤ, |field ω x| ≤ 1)
    (bonds : ∀ x : ℤ, |bond ω x| ≤ 1) (K : ℕ) (hθ : ∀ j < K, 2 * (3 * A j) ≤ θ)
    (small : 7 * sharperBase * (Real.exp 6 * θ) ≤ 1/2) (smallA : ∀ j < K, resC * A j ≤ 1/2)
    (budget : ∑ j ∈ range K, 4 * (bridgeC * A j) ^ cut j ≤ 1) (r : ℕ)
    (M : Region L) (sup : marks η A γ ω o L N K ⊆ M) :
    ∃ V : Frame L, FrozenEpoch.TerminalCertificate γ
      (2 * (7 * sharperBase * θ) ^ cut K + ∑ j ∈ range K, pb A L N j +
        62 * ((2 * (r : ℝ) + 5) * Real.exp (-((r : ℝ) + 2)))) o ω
      (FiniteOrderSettlement.paid r (3 * cut K) M)
      (psurFrame η A γ ω o L N K) V := by
  have θ0 : 0 ≤ θ := (abs_nonneg γ).trans hγ
  have s1 := one_le_sharperBase
  have sh := shellBase_pos
  have e36 : Real.exp 3 ≤ Real.exp 6 := Real.exp_le_exp.mpr (by norm_num)
  have hθs : Real.exp 3 * sharperBase * θ ≤ 1/2 := by
    refine le_trans ?_ small
    nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans s1) θ0) (sub_nonneg.mpr e36),
      mul_nonneg (mul_nonneg (zero_le_one.trans s1) θ0) (Real.exp_pos 6).le]
  have e18 : 2 * Real.exp 3 ≤ Real.exp 18 := by
    have split : Real.exp 18 = Real.exp 3 * Real.exp 15 := by
      rw [← Real.exp_add]
      norm_num
    rw [split]
    nlinarith [Real.add_one_le_exp (15:ℝ), Real.exp_pos 3]
  have hAs (j : ℕ) (hj : j < K) : tailC * A j ≤ 1/4 := by
    have h := smallA j hj
    have a0 := (hA j).le
    have le : tailC ≤ resC / 2 := by
      unfold tailC resC
      nlinarith [mul_le_mul_of_nonneg_right e18 sh.le]
    nlinarith [mul_le_mul_of_nonneg_right le a0]
  obtain ⟨V, cert⟩ := certificate_of_reserve_superset (η := η) (o := o) (L := L) (N := N) hA hγ
    hω fields bonds K hθ small smallA budget r M sup
  have tail := psnap_tail_norm_unitary (η := η) (o := o) (L := L) (N := N) hγ hω hA K hθ hθs hAs
  have le := resMass_le θ0 hA K small smallA
  have E0 : 0 ≤ (2 * (r : ℝ) + 5) * Real.exp (-((r : ℝ) + 2)) := by positivity
  have mono := mul_le_mul_of_nonneg_left le E0
  exact ⟨V, certificate_mono (by linarith) cert⟩

end ImbrieModel.GraphRotation.ConnectorGraded.Final
