import imbrie.LLAStepConditional
import imbrie.LLAStepRestrict3
import imbrie.LLAStepRestrict2

/-! # QPRestrict (package CI1): the restriction estimate (CP2-I (12); MR O1)

For a finite family of interval generators `A j` (`j < m`), termwise skew, with
`(A j).Bounded μ (a j)`, `S = ∑ a j`, `2S ≤ μ`, an observable `O` supported on an interval
`I ⊆ Y`, every site of `I` at distance `≥ d` from every site outside `Y`:

* `restrict_heis`  `‖F* O F − FY* O FY‖ ≤ ‖O‖ (e^{2S|I|} − 1) e^{−(μ−2S) d}`  (`LLAStep.heis` form);
* `heis_rev`       rewrites the forward conjugation `F O F*` as `heis (rev A m) m O`;
* `restrictU`      the restricted clock unitaries `exp (restrictTo (A j) Y).total`.

Here `F = frameProduct U m`, `U j = exp (A j).total`, and `FY` the product of the restricted
exponentials `exp (restrictTo (A j) Y).total` (realized coefficients, no rerun).

The locality input is not a hypothesis: it is the anchored expansion of the conjugated observable
in commutator words (`Interaction.nested`, `hasSum_conjugation`) with the weight transport
`Interaction.conjugation_mass_transport` (mass at rate `μ − 2a` bounded by the mass at rate `μ`),
carried through the product with the restricted words tracked
(`LLAStep.pairExpansionHeis'`). New here: the sharp gap `gap_sharp`, which bounds the difference
by the mass of the *leaving* words only, and that mass by `e^{μ|I|}‖O‖ − e^{ν|I|}‖FY* O FY‖`;
skewness makes the second term `e^{ν|I|}‖O‖`, which gives the vanishing factor `e^{2S|I|} − 1`.
-/

open Matrix MBL MFI NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace QPRestrict

open BoundedMBL (Interaction frameProduct)
open ImbrieModel.LLAStep
open ImbrieModel.IntervalAverage (restrictTo restrictTo_term_of_subset
  restrictTo_term_of_not_subset total_sub_restrictTo)

variable {L : ℕ}

/-! ### The hypotheses on the generators -/

/-- The hypotheses of `PX.Local.frame_weak` on the first `m` generators, with termwise
skewness (CP2-I §4: `A_X^* = -A_X`). -/
structure Gens {κ : ℕ → Type} [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j))
    (a : ℕ → ℝ) (m : ℕ) (μ : ℝ) : Prop where
  intervals : ∀ j < m, (A j).Intervals
  nonneg : ∀ j < m, 0 ≤ a j
  bounded : ∀ j < m, (A j).Bounded μ (a j)
  skew : ∀ j < m, ∀ x, star ((A j).term x) = -(A j).term x

section
variable {κ : ℕ → Type} [∀ j, Fintype (κ j)] {A : (j : ℕ) → Interaction L (κ j)}
  {a : ℕ → ℝ} {m : ℕ} {μ : ℝ}

theorem Gens.restrict (h : Gens A a m μ) (Y : Finset (Fin L)) :
    Gens (restrictFamily A Y) a m μ := by
  refine ⟨?_, h.nonneg, fun j hj => ImbrieModel.IntervalAverage.restrictTo_bounded
    (h.bounded j hj) Y, ?_⟩
  · intro j hj x hx
    apply h.intervals j hj x
    intro hz
    apply hx
    simp [restrictFamily, restrictTo, hz]
  · intro j hj x
    by_cases hx : (A j).region x ⊆ Y
    · simp only [restrictFamily, restrictTo, hx, ↓reduceIte]
      exact h.skew j hj x
    · simp only [restrictFamily, restrictTo, hx, ↓reduceIte, star_zero, neg_zero]

theorem Gens.restrict_total_skew (h : Gens A a m μ) (Y : Finset (Fin L)) {j : ℕ} (hj : j < m) :
    star (restrictTo (A j) Y).total = -(restrictTo (A j) Y).total :=
  restrictSkew L _ (A j) Y (h.skew j hj)

end

/-! ### Unitary conjugation by the exponentials preserves the norm -/

theorem exp_mul_exp_neg (G : Op L) : exp G * exp (-G) = 1 := by
  simpa only [neg_neg] using exp_neg_mul_exp (-G)

local instance : NormedAlgebra ℚ (Op L) := NormedAlgebra.restrictScalars ℚ ℂ (Op L)

theorem exp_unitary {G : Op L} (h : star G = -G) : exp G ∈ unitary (Op L) :=
  exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr h)

theorem norm_exp_conj {G : Op L} (hG : star G = -G) (X : Op L) :
    ‖exp (-G) * X * exp G‖ = ‖X‖ := by
  have hu : exp G ∈ unitary (Op L) := exp_unitary hG
  have hs : exp (-G) = star (exp G) := by rw [star_exp, hG]
  rw [hs, CStarRing.norm_mul_mem_unitary _ hu,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)]

theorem norm_heis {κ : ℕ → Type} [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j))
    (m : ℕ) (hs : ∀ j < m, star (A j).total = -(A j).total) (X : Op L) :
    ‖heis A m X‖ = ‖X‖ := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih =>
    change ‖heis A m (exp (-(A m).total) * X * exp (A m).total)‖ = _
    rw [ih (fun j hj => hs j (by omega)), norm_exp_conj (hs m (by omega))]

/-! ### The sharp gap: only the words that leave `Y` are paid -/

/-- The difference of the two totals of a pair expansion is carried by the terms that leave `Y`;
their mass is the total mass minus the mass of the restricted terms, and the latter is at least
`e^{ν|I|}` times the norm of the restricted total. -/
theorem gap_sharp {Y I : Finset (Fin L)} {ν b : ℝ} {X X' : Op L} {d : ℕ}
    (hne : I.Nonempty) (hI : IsInterval I) (hIY : I ⊆ Y) (hfar : Far I Y d) (hν : 0 ≤ ν)
    (hp : PairExpansion Y I ν b X X') :
    ‖X - X'‖ ≤ Real.exp (-ν * (d + I.card)) * (b - Real.exp (ν * I.card) * ‖X'‖) := by
  classical
  obtain ⟨B, rfl, rfl, ib, root, hb⟩ := hp
  set c := Real.exp (-ν * (d + I.card)) with hc
  have cpos : 0 ≤ c := (Real.exp_pos _).le
  set bad := ∑ x ∈ Finset.univ.filter (fun x => ¬ Disjoint (B.region x) Yᶜ), B.weight ν x
  set good := ∑ x ∈ Finset.univ.filter (fun x => Disjoint (B.region x) Yᶜ), B.weight ν x
  have hsplit : good + bad = B.totalMass ν :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hX : ‖B.total - (restrictTo B Y).total‖ ≤ c * bad := by
    rw [total_sub_restrictTo]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    by_cases z : B.term x = 0
    · simp only [z, norm_zero]
      exact mul_nonneg cpos (B.weight_nonneg ν x)
    have hxf := (Finset.mem_filter.1 hx).2
    obtain ⟨y, hyR, hyY⟩ := Finset.not_disjoint_iff.1 hxf
    have hcard := card_ge_of_exit hne hI hIY hfar (ib x z) (fun i hi => root i hi x z) hyR
      (Finset.mem_compl.1 hyY)
    have hcast : ((d : ℝ) + I.card) ≤ ((B.region x).card : ℝ) := by exact_mod_cast hcard
    have h1 : 1 ≤ c * Real.exp (ν * (B.region x).card) := by
      rw [hc, ← Real.exp_add]
      apply Real.one_le_exp
      have := mul_nonneg hν (sub_nonneg.2 hcast)
      linarith
    calc ‖B.term x‖ = 1 * ‖B.term x‖ := (one_mul _).symm
      _ ≤ (c * Real.exp (ν * (B.region x).card)) * ‖B.term x‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = c * B.weight ν x := by unfold Interaction.weight; ring
  have hG : Real.exp (ν * I.card) * ‖(restrictTo B Y).total‖ ≤ good := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [Finset.mul_sum, show good = ∑ x, if Disjoint (B.region x) Yᶜ then B.weight ν x else 0
      from Finset.sum_filter _ _]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : B.region x ⊆ Y
    · have hd : Disjoint (B.region x) Yᶜ := disjoint_compl_right_iff.mpr hx
      rw [restrictTo_term_of_subset B hx]
      simp only [hd, ↓reduceIte]
      by_cases z : B.term x = 0
      · simp only [z, norm_zero, mul_zero]
        exact B.weight_nonneg ν x
      have hsub : I ⊆ B.region x := fun i hi => root i hi x z
      have hc' : (I.card : ℝ) ≤ (B.region x).card := by exact_mod_cast Finset.card_le_card hsub
      unfold Interaction.weight
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc' hν))
        (norm_nonneg _)
    · rw [restrictTo_term_of_not_subset B hx, norm_zero, mul_zero]
      split_ifs
      · exact B.weight_nonneg ν x
      · exact le_rfl
  calc ‖B.total - (restrictTo B Y).total‖ ≤ c * bad := hX
    _ ≤ c * (b - Real.exp (ν * I.card) * ‖(restrictTo B Y).total‖) :=
      mul_le_mul_of_nonneg_left (by unfold Interaction.totalMass at hsplit hb; linarith) cpos

/-! ### The restriction estimate, `F* O F` orientation (`LLAStep.heis`) -/

/-- **Restriction estimate** (CP2-I (12), sharp form in the repository's weights), for the
Heisenberg conjugation `heis A m O = F* O F`. -/
theorem restrict_heis {κ : ℕ → Type} [∀ j, Fintype (κ j)] {A : (j : ℕ) → Interaction L (κ j)}
    {a : ℕ → ℝ} {m : ℕ} {μ : ℝ} (h : Gens A a m μ)
    (room : 2 * ∑ j ∈ Finset.range m, a j ≤ μ)
    {Y I : Finset (Fin L)} {O : Op L} {d : ℕ}
    (hI : IsInterval I) (hIY : I ⊆ Y) (hO : SupportedOn I O) (hfar : Far I Y d) :
    ‖heis A m O - heis (restrictFamily A Y) m O‖ ≤
      ‖O‖ * (Real.exp (2 * (∑ j ∈ Finset.range m, a j) * I.card) - 1) *
        Real.exp (-(μ - 2 * ∑ j ∈ Finset.range m, a j) * d) := by
  set S := ∑ j ∈ Finset.range m, a j with hS
  have hν : 0 ≤ μ - 2 * S := by linarith only [room]
  rcases I.eq_empty_or_nonempty with rfl | hne
  · have hO' : O = ImbrieModel.IntervalAverage.normTrace O • (1 : Op L) := by
      rw [← ImbrieModel.IntervalAverage.localize_empty,
        ImbrieModel.IntervalAverage.localize_eq_of_supported hO]
    rw [hO', heis_smul_one, heis_smul_one, sub_self, norm_zero]
    simp
  have root := pairExpansionRoot' L Y I O μ hI hIY hO
  have hp := pairExpansionHeis' L κ A a m Y I μ _ O O hne root h.intervals h.nonneg h.bounded room
  have g := gap_sharp hne hI hIY hfar hν hp
  have hn : ‖heis (restrictFamily A Y) m O‖ = ‖O‖ :=
    norm_heis _ m (fun j hj => h.restrict_total_skew Y hj) O
  rw [hn] at g
  refine g.trans (le_of_eq ?_)
  have e1 : Real.exp (-(μ - 2 * S) * (d + I.card)) * Real.exp (μ * I.card) =
      Real.exp (2 * S * I.card) * Real.exp (-(μ - 2 * S) * d) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(μ - 2 * S) * (d + I.card)) * Real.exp ((μ - 2 * S) * I.card) =
      Real.exp (-(μ - 2 * S) * d) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(μ - 2 * S) * (d + I.card)) *
        (Real.exp (μ * I.card) * ‖O‖ - Real.exp ((μ - 2 * S) * I.card) * ‖O‖)
      = (Real.exp (-(μ - 2 * S) * (d + I.card)) * Real.exp (μ * I.card)) * ‖O‖ -
        (Real.exp (-(μ - 2 * S) * (d + I.card)) * Real.exp ((μ - 2 * S) * I.card)) * ‖O‖ := by
        ring
    _ = _ := by rw [e1, e2]; ring

/-! ### Products: the Heisenberg form as two products of exponentials -/

section Products
variable {κ : ℕ → Type} [∀ j, Fintype (κ j)]

/-- `exp (-B 0) ⋯ exp (-B (n-1))`. -/
def lprod (B : (j : ℕ) → Interaction L (κ j)) : ℕ → Op L
  | 0 => 1
  | n + 1 => lprod B n * exp (-(B n).total)

/-- `exp (B (n-1)) ⋯ exp (B 0)`. -/
def rprod (B : (j : ℕ) → Interaction L (κ j)) : ℕ → Op L
  | 0 => 1
  | n + 1 => exp (B n).total * rprod B n

theorem heis_eq_prod (B : (j : ℕ) → Interaction L (κ j)) (n : ℕ) (X : Op L) :
    heis B n X = lprod B n * X * rprod B n := by
  induction n generalizing X with
  | zero => simp [heis, lprod, rprod]
  | succ n ih =>
    change heis B n (exp (-(B n).total) * X * exp (B n).total) = _
    rw [ih]
    simp only [lprod, rprod, mul_assoc]

theorem rprod_mul_lprod (B : (j : ℕ) → Interaction L (κ j)) (n : ℕ) :
    rprod B n * lprod B n = 1 := by
  induction n with
  | zero => simp [lprod, rprod]
  | succ n ih =>
    simp only [lprod, rprod]
    rw [show exp (B n).total * rprod B n * (lprod B n * exp (-(B n).total)) =
      exp (B n).total * (rprod B n * lprod B n) * exp (-(B n).total) by simp only [mul_assoc],
      ih, mul_one, exp_mul_exp_neg]

end Products

/-- The reversed and negated family: rotation `j` is `-(A (m-1-j))`. Its Heisenberg
conjugation is the forward conjugation `F O F*`. -/
def rev {κ : ℕ → Type} (A : (j : ℕ) → Interaction L (κ j)) (m : ℕ) :
    (j : ℕ) → Interaction L (κ (m - 1 - j)) :=
  fun j => Interaction.scaled (-1) (A (m - 1 - j))

section Rev
variable {κ : ℕ → Type} [∀ j, Fintype (κ j)]

theorem rev_total (A : (j : ℕ) → Interaction L (κ j)) (m j : ℕ) :
    (rev A m j).total = -(A (m - 1 - j)).total := by
  simp [rev, Interaction.scaled_total]

theorem lprod_rev (A : (j : ℕ) → Interaction L (κ j)) (U : ℕ → unitaryGroup (Config L) ℂ)
    (m : ℕ) (frame : ∀ j < m, (U j : Op L) = exp (A j).total) :
    ∀ n ≤ m, lprod (rev A m) n * (frameProduct U (m - n) : Op L) = frameProduct U m := by
  intro n
  induction n with
  | zero => intro _; simp [lprod]
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hk : m - n = (m - 1 - n) + 1 := by omega
    have hk' : m - (n + 1) = m - 1 - n := by omega
    rw [hk] at ih'
    change lprod (rev A m) n * ((U (m - 1 - n) : Op L) * (frameProduct U (m - 1 - n) : Op L)) =
      _ at ih'
    simp only [lprod, rev_total, neg_neg, hk']
    rw [← frame (m - 1 - n) (by omega), mul_assoc]
    exact ih'

/-- The forward conjugation `F O F*` is the Heisenberg conjugation of `rev A m`. -/
theorem heis_rev (A : (j : ℕ) → Interaction L (κ j)) (U : ℕ → unitaryGroup (Config L) ℂ)
    (m : ℕ) (frame : ∀ j < m, (U j : Op L) = exp (A j).total) (X : Op L) :
    heis (rev A m) m X =
      (frameProduct U m : Op L) * X * star (frameProduct U m : Op L) := by
  have hl : lprod (rev A m) m = frameProduct U m := by
    have := lprod_rev A U m frame m le_rfl
    rwa [Nat.sub_self, show (frameProduct U 0 : Op L) = 1 from rfl, mul_one] at this
  have hr : rprod (rev A m) m = star (frameProduct U m : Op L) := by
    have h1 := rprod_mul_lprod (rev A m) m
    rw [hl] at h1
    have hu := Unitary.coe_mul_star_self (frameProduct U m)
    rw [Unitary.coe_star] at hu
    calc rprod (rev A m) m = rprod (rev A m) m * ((frameProduct U m : Op L) *
          star (frameProduct U m : Op L)) := by rw [hu, mul_one]
      _ = star (frameProduct U m : Op L) := by rw [← mul_assoc, h1, one_mul]
  rw [heis_eq_prod, hl, hr]

omit [∀ j, Fintype (κ j)] in
theorem restrictFamily_rev (A : (j : ℕ) → Interaction L (κ j)) (m : ℕ) (Y : Finset (Fin L)) :
    restrictFamily (rev A m) Y = rev (restrictFamily A Y) m := by
  funext j
  exact restrictTo_scaled (-1) (A (m - 1 - j)) Y

theorem sum_rev (a : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, a (m - 1 - j) = ∑ j ∈ Finset.range m, a j :=
  Finset.sum_range_reflect a m

theorem Gens.reverse {A : (j : ℕ) → Interaction L (κ j)} {a : ℕ → ℝ} {m : ℕ} {μ : ℝ}
    (h : Gens A a m μ) : Gens (rev A m) (fun j => a (m - 1 - j)) m μ := by
  refine ⟨fun j hj => Interaction.intervals_scaled (h.intervals _ (by omega)) _,
    fun j hj => h.nonneg _ (by omega), fun j hj => ?_, fun j hj x => ?_⟩
  · intro i
    have hb := h.bounded (m - 1 - j) (by omega) i
    have hw : ∀ x, (rev A m j).weight μ x = (A (m - 1 - j)).weight μ x := fun x => by
      simp only [rev, Interaction.weight, Interaction.scaled, norm_smul, Complex.norm_real,
        norm_neg, norm_one, one_mul]
    calc (∑ x, if i ∈ (rev A m j).region x then (rev A m j).weight μ x else 0)
        = ∑ x, if i ∈ (A (m - 1 - j)).region x then (A (m - 1 - j)).weight μ x else 0 :=
          Finset.sum_congr rfl fun x _ => by rw [hw]; rfl
      _ ≤ _ := hb
  · have hs := h.skew (m - 1 - j) (by omega) x
    simp only [rev, Interaction.scaled, star_smul, hs, Complex.star_def, Complex.conj_ofReal,
      smul_neg]

end Rev

/-- The restricted clock unitaries `exp (restrictTo (A j) Y).total`, for a family with skew
terms at every index. -/
def restrictU {κ : ℕ → Type} [∀ j, Fintype (κ j)] (A : (j : ℕ) → Interaction L (κ j))
    (Y : Finset (Fin L)) (hs : ∀ j x, star ((A j).term x) = -(A j).term x) (j : ℕ) :
    unitaryGroup (Config L) ℂ :=
  ⟨exp (restrictTo (A j) Y).total, exp_unitary (restrictSkew L _ (A j) Y (hs j))⟩

end QPRestrict
