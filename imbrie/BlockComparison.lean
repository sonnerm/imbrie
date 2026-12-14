import imbrie.ScaleWindow
import imbrie.RadialBox
import imbrie.ParallelRepair
import imbrie.ext.bounded_mbl.OrderedHermitianWeyl

/-! # Physical spacing after the first block repair

All eigenvalues are compared in order with multiplicity. Interaction terms on
the empty support are removed as a common scalar before applying Weyl's bound.
-/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone MeasureTheory Matrix BoundedMBL
open Filter
open scoped Classical ENNReal Topology Matrix.Norms.L2Operator
namespace ImbrieModel.BlockComparison
open ParallelRepair
variable {L : ℕ}

/-- A Hermitian matrix supported on the empty set is a real scalar. -/
private theorem empty_scalar (A : Op L) (sa : A.IsHermitian) (empty : MFI.SupportedOn ∅ A) :
    ∃ c : ℝ, A = (c : ℂ) • 1 := by
  have loc := WeakLink.localize_eq_of_commute A ∅ fun i hi Q => (empty i hi Q).symm
  let c := A 0 0
  have eq (s : Config L) : A s s = c := by
    have hs := congrFun (congrFun loc s) s
    have hz := congrFun (congrFun loc 0) 0
    have sp (a b : Config L) : splice ∅ a b = b := by funext j; simp [splice]
    simp [localize, sp] at hs hz
    exact hs.symm.trans hz
  refine ⟨c.re, ?_⟩
  ext s t
  by_cases st : s = t
  · subst t
    simpa using (eq s).trans (sa.coe_re_apply_self 0).symm
  · have no : ¬∀ j, s j = t j := fun same => st (funext same)
    have hs := congrFun (congrFun loc s) t
    simpa [localize, no, Matrix.one_apply, st] using hs.symm

/-- Local strength controls the full operator norm modulo a real scalar.
Empty-support terms may be arbitrarily large. -/
theorem total_mod_scalar {ι : Type} [Fintype ι] (G : Interaction L ι)
    (sa : G.total.IsHermitian) {μ b : ℝ} (hμ : 0 ≤ μ) (bound : G.Bounded μ b) :
    ∃ c : ℝ, ‖G.total - (c : ℂ) • 1‖ ≤ L * b := by
  let R := G.hermitianPart
  have adj : IsSelfAdjoint G.total := sa
  have tot : R.total = G.total := by
    rw [show R.total = _ from Interaction.hermitianPart_total G, adj.coe_selfAdjointPart_apply ℝ]
  let S := Finset.univ.filter fun k => ¬ Disjoint (R.region k) Finset.univ
  have scalar (k) (hk : k ∈ Finset.univ \ S) : ∃ c : ℝ, R.term k = (c : ℂ) • 1 := by
    have empty : R.region k = ∅ := by
      have outside := (Finset.mem_sdiff.mp hk).2
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨j, hj⟩
      exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.not_disjoint_iff.mpr ⟨j, hj, Finset.mem_univ _⟩⟩)
    apply empty_scalar _ (G.hermitianPart_term k)
    simpa [empty] using R.supported k
  let c (k : ι) := if hk : k ∈ Finset.univ \ S then (scalar k hk).choose else 0
  have eq : (∑ k ∈ Finset.univ \ S, R.term k) = ((∑ k ∈ Finset.univ \ S, c k : ℝ) : ℂ) • 1 := by
    push_cast
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k hk
    change R.term k = ((if h : k ∈ Finset.univ \ S then (scalar k h).choose else 0 : ℝ) : ℂ) • 1
    rw [dite_eq_left hk]
    exact (scalar k hk).choose_spec
  refine ⟨∑ k ∈ Finset.univ \ S, c k, ?_⟩
  rw [← tot, ← eq]
  have split : (∑ k ∈ Finset.univ \ S, R.term k) + (∑ k ∈ S, R.term k) = R.total :=
    Finset.sum_sdiff (Finset.subset_univ S)
  rw [← split, add_sub_cancel_left]
  apply (norm_sum_le ..).trans
  simpa only [S, Finset.card_univ, Fintype.card_fin] using
    Interaction.touching_norm hμ bound.hermitianPart (Finset.univ : Finset (Fin L))

/-- Shifting every eigenvalue by the same scalar costs nothing in a spacing. -/
theorem ordered_gap_error {A B : Op L} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {c η : ℝ} (close : ‖A - B - (c : ℂ) • 1‖ ≤ η) (i j : Config L) :
    |(hA.eigenvalues i - hA.eigenvalues j) - (hB.eigenvalues i - hB.eigenvalues j)| ≤ 2 * η := by
  have hi := abs_le.mp ((OrderedHermitianWeyl.shifted_sub_le hA hB c i).trans close)
  have hj := abs_le.mp ((OrderedHermitianWeyl.shifted_sub_le hA hB c j).trans close)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The exact retained operator after isolated-site repairs. Adjacent rejected
sites retain their transverse operators. -/
def retained (γ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (bad : Finset (Fin L)) : Op L :=
  bareInstalled γ o ω (isolated bad) + ∑ i ∈ bad \ isolated bad, flipTerm γ ω o i

theorem retained_hermitian (γ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (bad : Finset (Fin L)) :
    (retained γ o ω bad).IsHermitian := by
  rw [retained, ← (bareFamily_form γ o ω bad).2]
  apply isHermitian_inEigenbasis
  apply (bareDiagonal_isHermitian ..).add
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (flipTerm_isHermitian γ ω o i).eq

/-- A local remainder in any unitary frame moves the minimum gap by at most
twice its extensive scalar-free price. -/
theorem gap_of_local_remainder {H K : Op L} (hK : K.IsHermitian)
    (U : unitaryGroup (Config L) ℂ) {ι : Type} [Fintype ι] (G : Interaction L ι)
    {δ μ b : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (bound : G.Bounded μ b)
    (form : inEigenbasis U H = K + G.total) (gap : HeavyTail.HasGap H δ) :
    HeavyTail.HasGap K (δ - 2 * (L * b)) := by
  obtain ⟨hA, sep⟩ := gap.of_unitary_frame hδ U (rfl : _ = inEigenbasis U H)
  have sub : inEigenbasis U H - K = G.total := by rw [form]; abel
  have hg : G.total.IsHermitian := sub ▸ hA.sub hK
  obtain ⟨c, hc⟩ := total_mod_scalar G hg hμ bound
  rw [← sub] at hc
  refine ⟨hK, fun i j ne => ?_⟩
  have he := ordered_gap_error hA hK hc i j
  have triangle := abs_sub_abs_le_abs_sub (hA.eigenvalues i-hA.eigenvalues j)
    (hK.eigenvalues i-hK.eigenvalues j)
  linarith [sep i j ne]

/-- The physical LLA price transfers to the retained block in every fixed box. -/
theorem law_retained_small_gap (P : DisorderLaw) {γ t ν C δ : ℝ} (ht : 1000 ≤ t)
    (size : |γ| = Real.exp (-t)) (lla : LLA P γ ν C) (hδ : 0 < δ) (o : ℤ) (L : ℕ) :
    law P {ω | ¬ HeavyTail.HasGap
      (retained γ o ω (regularSites L o (Real.exp (-t/20)) ω)ᶜ)
      (δ - 2 * (L * Real.exp (-(11*t/8))))} ≤ ENNReal.ofReal (δ ^ ν * C ^ L) := by
  refine le_trans (measure_mono_ae ?_) (lla o L δ hδ)
  filter_upwards [bare_parallel_repair_ae P γ t ht size] with ω step
  intro fail phys
  obtain ⟨W, F, G, _, _, form, _, _, bound⟩ := step o L
  exact fail (gap_of_local_remainder (retained_hermitian ..) _ G hδ (by linarith) bound form phys)

/-- On the samples where every rejected site is isolated, this estimates the
installed energies in their actual spin labels. The probability is unconditional. -/
theorem law_isolated_installed_small_gap (P : DisorderLaw) {γ t ν C δ : ℝ}
    (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t)) (lla : LLA P γ ν C)
    (hδ : 0 < δ) (o : ℤ) (L : ℕ) :
    law P {ω | let bad := (regularSites L o (Real.exp (-t/20)) ω)ᶜ
      let D := bareInstalled γ o ω (isolated bad)
      isolated bad = bad ∧ ∃ s u, s ≠ u ∧
        |(D s s).re - (D u u).re| < δ - 2 * (L * Real.exp (-(11*t/8)))} ≤
      ENNReal.ofReal (δ ^ ν * C ^ L) := by
  refine le_trans (measure_mono ?_) (law_retained_small_gap P ht size lla hδ o L)
  rintro ω ⟨onlyIso, s, u, ne, near⟩ ⟨h, sep⟩
  let bad := (regularSites L o (Real.exp (-t/20)) ω)ᶜ
  let D := bareInstalled γ o ω (isolated bad)
  change isolated bad = bad at onlyIso
  have eq : retained γ o ω bad = D := by simp [retained, D, onlyIso]
  have diag : D.IsDiag := (bareFamily_form γ o ω bad).1
  have form : ((1 : unitaryGroup (Config L) ℂ) : Op L) * retained γ o ω bad *
      star ((1 : unitaryGroup (Config L) ℂ) : Op L) = diagonal D.diag := by
    simpa [eq] using diag.diagonal_diag.symm
  have pos := (abs_nonneg _).trans_lt near
  obtain ⟨e, val, separated, _⟩ := HeavyTail.diag_levels h 1 _ form pos sep
  have entry (k) : e k = (D k k).re := congrArg Complex.re (val k)
  exact (not_lt_of_ge (by simpa only [entry] using separated s u ne)) near

private def masked (γ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (bad : Finset (Fin L)) : Op L :=
  bareDiagonal ω o L + ∑ i ∈ bad, flipTerm γ ω o i

private theorem masked_radial (γ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (bad : Finset (Fin L))
    (r : ℝ) : masked γ o (radialBox o L r ω) bad = (r : ℂ) • masked γ o ω bad := by
  unfold masked
  rw [smul_add, Finset.smul_sum]
  congr 1
  · unfold bareDiagonal
    rw [← diagonal_smul]
    congr 1
    funext s
    simp [bareEnergy_radialBox]
  · apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    have hs : o ≤ o + (i.val : ℤ) ∧ o + (i.val : ℤ) < o + L := by omega
    simp [flipTerm, transverse, radialBox, hs, mul_left_comm, smul_smul]

private theorem compose (U V : unitaryGroup (Config L) ℂ) (A : Op L) :
    inEigenbasis (U * V) A = inEigenbasis U (inEigenbasis V A) := by
  simp [inEigenbasis, mul_assoc]

private theorem unframe (U : unitaryGroup (Config L) ℂ) (A : Op L) :
    inEigenbasis (star U) (inEigenbasis U A) = A := by
  rw [← compose]
  simp [inEigenbasis]

/-- On a fixed set of rejected sites the repaired operator has exactly linear
eigenbranches along the entire box dilation, though its chosen gates may move. -/
theorem retained_radial_frame (γ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder)
    (bad : Finset (Fin L)) (r : ℝ) :
    ∃ U : unitaryGroup (Config L) ℂ, inEigenbasis U (retained γ o (radialBox o L r ω) bad) =
      diagonal fun i => ((r * (retained_hermitian γ o ω bad).eigenvalues i : ℝ) : ℂ) := by
  let S (η : ImbrieModel.Disorder) := ((isolated bad).toList.map (bareGate γ o η)).prod
  let η := radialBox o L r ω
  have form (ξ) : inEigenbasis (S ξ) (masked γ o ξ bad) = retained γ o ξ bad :=
    (bareFamily_form γ o ξ bad).2
  let h := retained_hermitian γ o ω bad
  have diag : inEigenbasis (star h.eigenvectorUnitary) (retained γ o ω bad) =
      diagonal fun i => (h.eigenvalues i : ℂ) := by
    simpa only [inEigenbasis, Unitary.coe_star, star_star,
      Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using h.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨star h.eigenvectorUnitary * (S ω * star (S η)), ?_⟩
  rw [compose, compose, ← form η, unframe, masked_radial]
  have scaled (U : unitaryGroup (Config L) ℂ) (A : Op L) :
      inEigenbasis U ((r : ℂ) • A) = (r : ℂ) • inEigenbasis U A := by
    simp [inEigenbasis]
  rw [scaled, form, scaled, diag, ← diagonal_smul]
  simp [Pi.smul_def]

private def denominator (ω : ImbrieModel.Disorder) (x : ℤ) (q : Neighbors) : ℝ :=
  |2 * (field ω x + neighborShift x q ω.2)|

private theorem denominator_radial (o : ℤ) (ω : ImbrieModel.Disorder) (i : Fin L)
    (q : Neighbors) (r : ℝ) :
    denominator (radialBox o L r ω) (o + (i.val:ℤ)) q = |r| * denominator ω (o + (i.val:ℤ)) q := by
  have hi := i.isLt
  have site : o ≤ o + (i.val : ℤ) ∧ o + (i.val : ℤ) < o + L := by omega
  have left : o-1 ≤ o + (i.val : ℤ)-1 ∧ o + (i.val : ℤ)-1 < o + L := by omega
  have right : o-1 ≤ o + (i.val : ℤ) ∧ o + (i.val : ℤ) < o + L := by omega
  simp only [denominator, neighborShift, field, radialBox, bond, site, left, right, and_self, ite_true]
  have alg (a b c l u : ℝ) : 2 * (r*a + (r*b*l+r*c*u)) = r*(2*(a+(b*l+c*u))) := by ring
  rw [alg, abs_mul]

private theorem regularSites_radial_of_tests (o : ℤ) (L : ℕ) (ε : ℝ) (ω : ImbrieModel.Disorder)
    (r : ℝ) (tests : ∀ (i : Fin L) (q : Neighbors),
      |r| * denominator ω (o + (i.val:ℤ)) q < ε ↔ denominator ω (o + (i.val:ℤ)) q < ε) :
    regularSites L o ε (radialBox o L r ω) = regularSites L o ε ω := by
  ext i
  have event : SiteResonant ε (radialBox o L r ω) (o + (i.val:ℤ)) ↔ SiteResonant ε ω (o + (i.val:ℤ)) := by
    unfold SiteResonant
    apply exists_congr
    intro q
    change denominator _ _ _ < ε ↔ denominator _ _ _ < ε
    rw [denominator_radial o ω i q r]
    exact tests i q
  simp only [regularSites, Finset.mem_filter, Finset.mem_univ, true_and, event]

/-- A finite set of strict bare tests is locally constant on the right of
scale one. A test sitting exactly at its cutoff stays on the regular side. -/
theorem regularSites_radial_right (o : ℤ) (L : ℕ) (ε : ℝ) (ω : ImbrieModel.Disorder) :
    ∀ᶠ r in 𝓝[≥] (1:ℝ), regularSites L o ε (radialBox o L r ω) = regularSites L o ε ω := by
  let d (i : Fin L) (q : Neighbors) := denominator ω (o + (i.val:ℤ)) q
  have one (i : Fin L) (q : Neighbors) :
      ∀ᶠ r in 𝓝[≥] (1:ℝ), r*d i q < ε ↔ d i q < ε := by
    by_cases h : d i q < ε
    · have conv : Tendsto (fun r : ℝ => r * d i q) (𝓝[≥] 1) (𝓝 (d i q)) := by
        have cont : Continuous (fun r : ℝ => r * d i q) := continuous_id.mul continuous_const
        simpa only [one_mul] using (cont.continuousAt (x := (1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [conv.eventually_lt_const h] with r hr using iff_of_true hr h
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have rge : (1:ℝ) ≤ r := hr
      have dn : 0 ≤ d i q := abs_nonneg _
      have le : d i q ≤ r * d i q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right rge dn
      exact iff_of_false (not_lt_of_ge ((not_lt.mp h).trans le)) h
  have allTests := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (one i))
  filter_upwards [allTests, self_mem_nhdsWithin] with r tests hr
  apply regularSites_radial_of_tests
  have positive : 0 ≤ r := le_trans zero_le_one (show 1 ≤ r from hr)
  simpa only [abs_of_nonneg positive] using tests

private theorem ae_avoid_cutoff (P : DisorderLaw) (ε : ℝ) :
    ∀ᵐ ω ∂law P, ∀ (x : ℤ) (q : Neighbors), denominator ω x q ≠ ε := by
  rw [ae_all_iff]
  intro x
  rw [ae_all_iff]
  intro q
  rw [ae_iff]
  simp only [not_not]
  apply le_antisymm _ bot_le
  apply law_le_of_field_fibers P x
  · apply measurableSet_eq_fun _ measurable_const
    unfold denominator field neighborShift
    fun_prop
  · intro ω
    let a := neighborShift x q ω.2
    let T : Set ℝ := {ε/2 - a, -ε/2 - a}
    have sub : {y : ℝ | denominator (Function.update ω.1 x y, ω.2) x q = ε} ⊆ T := by
      intro y hy
      change |2 * (Function.update ω.1 x y x + a)| = ε at hy
      rw [Function.update_self] at hy
      change y = ε/2-a ∨ y = -ε/2-a
      by_cases hn : 0 ≤ 2*(y+a)
      · rw [abs_of_nonneg hn] at hy
        left; linarith
      · rw [abs_of_neg (lt_of_not_ge hn)] at hy
        right; linarith
    refine (measure_mono sub).trans ((P.dominated (x,0) T).trans ?_)
    have fin : T.Finite := (Set.finite_singleton _).insert _
    simp [Measure.smul_apply, fin.measure_zero volume]

/-- Bounded field densities exclude exact cutoff hits, giving a two-sided
neighborhood on which every decision in the finite box is unchanged. -/
theorem ae_regularSites_radial (P : DisorderLaw) (ε : ℝ) :
    ∀ᵐ ω ∂law P, ∀ (o : ℤ) (L : ℕ),
      ∀ᶠ r in 𝓝 (1:ℝ), regularSites L o ε (radialBox o L r ω) = regularSites L o ε ω := by
  filter_upwards [ae_avoid_cutoff P ε] with ω avoid
  intro o L
  have one (i : Fin L) (q : Neighbors) :
      ∀ᶠ r in 𝓝 (1:ℝ), |r| * denominator ω (o+(i.val:ℤ)) q < ε ↔ denominator ω (o+(i.val:ℤ)) q < ε := by
    let d := denominator ω (o+(i.val:ℤ)) q
    have cont : Continuous (fun r : ℝ => |r| * d) := continuous_abs.mul continuous_const
    have conv : Tendsto (fun r : ℝ => |r| * d) (𝓝 1) (𝓝 d) := by
      simpa only [abs_one, one_mul] using (cont.continuousAt (x := (1:ℝ))).tendsto
    rcases lt_or_gt_of_ne (avoid (o+(i.val:ℤ)) q) with lt | gt
    · filter_upwards [conv.eventually_lt_const lt] with r h using iff_of_true h lt
    · filter_upwards [conv.eventually_const_lt gt] with r h using iff_of_false (not_lt.mpr h.le) (not_lt.mpr gt.le)
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (one i))] with r tests
  exact regularSites_radial_of_tests o L ε ω r tests

/-- The ray uses the actual disorder-dependent decisions at every point. The
coefficients give a common labeling by linear functions on a two-sided neighborhood. -/
def HasRadialBranches (γ ε : ℝ) (o : ℤ) (L : ℕ) (ω : ImbrieModel.Disorder) (δ : ℝ) : Prop :=
  ∃ e : Config L → ℝ,
    (∀ᶠ r in 𝓝 (1:ℝ), ∃ U : unitaryGroup (Config L) ℂ,
      let η := radialBox o L r ω
      inEigenbasis U (retained γ o η (regularSites L o ε η)ᶜ) =
        diagonal fun i => ((r * e i : ℝ) : ℂ)) ∧
    ∀ i j, i ≠ j → δ ≤ |deriv (fun r : ℝ => r * e i - r * e j) 1|

theorem radialBranches_of_retained_gap (γ ε : ℝ) (o : ℤ) (L : ℕ)
    (ω : ImbrieModel.Disorder) {δ : ℝ}
    (stable : ∀ᶠ r in 𝓝 (1:ℝ), regularSites L o ε (radialBox o L r ω) = regularSites L o ε ω)
    (gap : HeavyTail.HasGap (retained γ o ω (regularSites L o ε ω)ᶜ) δ) :
    HasRadialBranches γ ε o L ω δ := by
  obtain ⟨h, sep⟩ := gap
  refine ⟨h.eigenvalues, ?_, ?_⟩
  · filter_upwards [stable] with r same
    dsimp only
    rw [same]
    exact retained_radial_frame γ o ω _ r
  · intro i j ne
    simp_rw [← mul_sub]
    rw [deriv_mul_const_field (u := fun x : ℝ => x), (hasDerivAt_id' 1).deriv, one_mul]
    exact sep i j ne

/-- LLA pays the exceptional set where the repaired radial branch estimate fails. -/
theorem law_radialBranches_failure (P : DisorderLaw) {γ t ν C δ : ℝ} (ht : 1000 ≤ t)
    (size : |γ| = Real.exp (-t)) (lla : LLA P γ ν C) (hδ : 0 < δ) (o : ℤ) (L : ℕ) :
    law P {ω | ¬ HasRadialBranches γ (Real.exp (-t/20)) o L ω
      (δ - 2 * (L * Real.exp (-(11*t/8))))} ≤ ENNReal.ofReal (δ ^ ν * C ^ L) := by
  refine le_trans (measure_mono_ae ?_) (law_retained_small_gap P ht size lla hδ o L)
  filter_upwards [ae_regularSites_radial P (Real.exp (-t/20))] with ω stable
  intro fail gap
  exact fail (radialBranches_of_retained_gap _ _ _ _ _ (stable o L) gap)

end ImbrieModel.BlockComparison
