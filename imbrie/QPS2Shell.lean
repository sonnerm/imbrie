import imbrie.PZT2g

/-! # QPS2Shell · the two-point (two-run) shell bound with the energy column (S2, ladder steps 2 and 5)

`QA_ROADMAP.md` item S2; log `QP_S2_log.md`. PS (`ps_item_invariant.md`) showed that the plan's C4(b)
(`QU_PLAN_INV.md` §6) is false as a local lemma: a shell reads the reset reference energies, i.e. positive
atoms that are in no connector list. Its corrected bound (1) adds an energy column `e_t`. Here (1) is proved
in Lean for the shells with one and two resolvents, at a common window `δ > 0`.

**§1. Matrix level** (dimension-free, any finite index type):
* `schur0_two`: `‖f_δ(ad g′)∘Y′ − f_δ(ad g)∘Y‖ ≤ c₀ δ⁻¹ ‖Y′ − Y‖ + 2 c₁ δ⁻² e ‖Y‖`, where
  `|g′ u − g u − c| ≤ e` for one constant `c` (the energy column modulo a scalar shift);
  This is (1) for `m = 0` before cap and averaging (exponents `δ⁻¹` on the numerator term,
  `δ⁻²` on the energy term: `R = m + 1`, `R + 1`). (The `m = 1` analogue `schur1_two` was removed as unused.)

**§2. Records** (`PX.State`, the shell `PZ.Ad` of `PX.Weak.A` at a common window):
* `ad_base_eq`: the base shell is `antisym (f_δ(gVal u − gVal v) · g^off)`;
* `ad_base_two`: (1) at `m = 0` for ANY two states and principals: numerator column `‖Δg^off‖`, energy
  column `e` bounding `gVal′ − gVal` modulo a constant;
* `aVal_const_of_disjoint`: an atom whose booking misses the window `win 0 0` has a constant reset value
  (PS's refinement: such atoms leave the base gap), and **`ad_base_pair`**: for two states with the same
  partition, ledger index, bookings and metadata (`mk2 X a′ e′`), the energy column is the sum of
  `‖Δ op‖` over the atoms whose booking MEETS the window only.

Not here: the two-connector shells (`m = 2`, energy term `δ⁻⁴`: needs a third Fourier moment, `c₃`, which
the repository does not define), the average over reset labels (`shellS`), and the crowded branch
(paper, PS). -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel.Birth.Stage ImbrieModel.RecordStage

namespace QPS2

/-! ## 1. Matrix level -/

section MatrixLevel
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal commutator multiplier with a function `d` bounded by `e`. -/
def dMul (d : n → ℝ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun u v => ((d u - d v : ℝ) : ℂ) * Y u v

theorem norm_dMul_le (d : n → ℝ) {e : ℝ} (he : 0 ≤ e) (hd : ∀ u, |d u| ≤ e) (Y : Matrix n n ℂ) :
    ‖dMul d Y‖ ≤ 2 * e * ‖Y‖ :=
  PZ.diagDiff_bound d he hd Y

/-- **(1) at `m = 0`, matrix level.** Two energy functions `g, g′` within `e` of each other modulo one
scalar `c`, two numerators `Y, Y′`: the base kernels differ by at most
`c₀ δ⁻¹ ‖Y′ − Y‖ + 2 c₁ δ⁻² e ‖Y‖`. -/
theorem schur0_two (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ) (g g' : n → ℝ) (Y Y' : Matrix n n ℂ)
    {e c : ℝ} (he : 0 ≤ e) (hg : ∀ u, |g' u - g u - c| ≤ e) :
    ‖Matrix.of (fun u v => (χ.fδ δ (g' u - g' v) : ℂ) * Y' u v) -
        Matrix.of (fun u v => (χ.fδ δ (g u - g v) : ℂ) * Y u v)‖ ≤
      PZ.c0 χ * δ⁻¹ * ‖Y' - Y‖ + 2 * PZ.c1 χ * (δ⁻¹) ^ 2 * e * ‖Y‖ := by
  set d : n → ℝ := fun u => g' u - g u - c with hd
  have hsplit : Matrix.of (fun u v => (χ.fδ δ (g' u - g' v) : ℂ) * Y' u v) -
        Matrix.of (fun u v => (χ.fδ δ (g u - g v) : ℂ) * Y u v) =
      Matrix.of (fun u v => (χ.fδ δ (g' u - g' v) : ℂ) * (Y' - Y) u v) +
        Matrix.of (fun u v => (first (χ.fδ δ) (g' u - g' v) (g u - g v) : ℂ) * dMul d Y u v) := by
    ext u v
    have hr := first_sub (χ.fδ δ) (g' u - g' v) (g u - g v)
    have hx : (g' u - g' v) - (g u - g v) = d u - d v := by simp only [hd]; ring
    rw [hx] at hr
    have hc : ((χ.fδ δ (g' u - g' v) : ℝ) : ℂ) - ((χ.fδ δ (g u - g v) : ℝ) : ℂ) =
        ((d u - d v : ℝ) : ℂ) * ((first (χ.fδ δ) (g' u - g' v) (g u - g v) : ℝ) : ℂ) := by
      exact_mod_cast hr.symm
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, dMul]
    linear_combination (Y u v) * hc
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 := PZ.schur0_bound χ hδ g' (Y' - Y)
  have h2 := PZ.schur1_bound χ hδ g' g (dMul d Y)
  have h3 := norm_dMul_le d he hg Y
  have hc1 : 0 ≤ PZ.c1 χ * (δ⁻¹) ^ 2 := mul_nonneg (PZ.c1_nonneg χ) (by positivity)
  have h4 : PZ.c1 χ * (δ⁻¹) ^ 2 * ‖dMul d Y‖ ≤ PZ.c1 χ * (δ⁻¹) ^ 2 * (2 * e * ‖Y‖) :=
    mul_le_mul_of_nonneg_left h3 hc1
  nlinarith

end MatrixLevel

/-! ## 2. Records -/

section Records
variable {L : ℕ}

theorem antisym_sub (A B : Op L) : PX.antisym A - PX.antisym B = PX.antisym (A - B) := by
  unfold PX.antisym
  rw [← smul_sub, Matrix.conjTranspose_sub]
  congr 1
  abel

theorem norm_antisym_sub_le (A B : Op L) : ‖PX.antisym A - PX.antisym B‖ ≤ ‖A - B‖ := by
  rw [antisym_sub]; exact PZ.norm_antisym_le _

/-- **The base shell on records** (the formula inside `PZ.norm_Ad_base`). -/
theorem ad_base_eq (χ : Cutoff) (δ : ℝ) (X : PX.State L) (i : X.ord.idx) :
    PZ.Ad χ δ X i .base = PX.antisym (Matrix.of fun u v =>
      (χ.fδ δ (PZ.gVal X i 0 0 u - PZ.gVal X i 0 0 v) : ℂ) * PX.Weak.goff X i u v) := by
  unfold PZ.Ad
  congr 1
  ext u v
  simp only [PX.ShellIx.pv, PV.Frame.base, PV.Frame.phi, PX.Transfer.pull_ofScalar_lift,
    PZ.gap_enc, Matrix.of_apply]

/-- **(1) at `m = 0` on records, any two states**: the base shells of `(X, i)` and `(X′, i′)` at a common
window `δ > 0` differ by at most `c₀ δ⁻¹ ‖Δg^off‖ + 2 c₁ δ⁻² e ‖g^off‖`, with `e` any bound on the motion
of the reset energy `gVal` modulo one scalar. -/
theorem ad_base_two (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ) (X X' : PX.State L) (i : X.ord.idx)
    (i' : X'.ord.idx) {e c : ℝ} (he : 0 ≤ e)
    (hg : ∀ u, |PZ.gVal X' i' 0 0 u - PZ.gVal X i 0 0 u - c| ≤ e) :
    ‖PZ.Ad χ δ X' i' .base - PZ.Ad χ δ X i .base‖ ≤
      PZ.c0 χ * δ⁻¹ * ‖PX.Weak.goff X' i' - PX.Weak.goff X i‖ +
        2 * PZ.c1 χ * (δ⁻¹) ^ 2 * e * ‖PX.Weak.goff X i‖ := by
  rw [ad_base_eq, ad_base_eq]
  exact (norm_antisym_sub_le _ _).trans
    (schur0_two χ hδ (PZ.gVal X i 0 0) (PZ.gVal X' i' 0 0) _ _ he hg)

/-- **An atom whose booking misses the reset window has a constant reset value** (PS's refinement: the
PV value of an atom reads only its own cells, and the reset puts `plus` on every cell off the window). -/
theorem aVal_const_of_disjoint (X : PX.State L) (i : X.ord.idx) (j : X.aIdx)
    (hj : Disjoint (X.atom j).book ((PX.Weak.frame X i).win 0 0)) (u v : Config L) :
    PZ.aVal X i j 0 0 u = PZ.aVal X i j 0 0 v := by
  unfold PZ.aVal
  apply ((PX.Weak.frame X i).atom j).reads
  intro c hc
  have hc' : c ∉ (PX.Weak.frame X i).win 0 0 := Finset.disjoint_left.1 hj hc
  simp only [PV.Frame.ev, PV.splice, hc', ↓reduceIte]

/-- The pair of states of a two-run comparison on one presentation: same clock, partition, gates, frame,
plus label and index types; atoms `a′` and ordinary records `e′` replaced. -/
def mk2 (X : PX.State L) (a' : X.aIdx → PX.Atom L X.part.n) (e' : X.ord.idx → PX.Record L X.part.n) :
    PX.State L :=
  { X with atom := a', ord := ⟨X.ord.idx, e'⟩ }

/-- The atoms whose booking meets the reset window of the base shell of `i`. -/
def meetW (X : PX.State L) (i : X.ord.idx) : Finset X.aIdx :=
  Finset.univ.filter fun j => ¬ Disjoint (X.atom j).book ((PX.Weak.frame X i).win 0 0)

theorem frame_mk2_win (X : PX.State L) (a' : X.aIdx → PX.Atom L X.part.n)
    (e' : X.ord.idx → PX.Record L X.part.n) (i : X.ord.idx) (hb : (e' i).book = (X.ord.entry i).book) :
    (PX.Weak.frame (mk2 X a' e') i).win 0 0 = (PX.Weak.frame X i).win 0 0 := by
  show (PX.State.pvFrame (mk2 X a' e') (e' i).book).win 0 0 = (X.pvFrame (X.ord.entry i).book).win 0 0
  rw [hb]
  rfl

theorem aVal_mk2_sub_le (X : PX.State L) (a' : X.aIdx → PX.Atom L X.part.n)
    (e' : X.ord.idx → PX.Record L X.part.n) (i : X.ord.idx) (hb : (e' i).book = (X.ord.entry i).book)
    (ha : ∀ j, (a' j).book = (X.atom j).book) (j : X.aIdx) (u : Config L) :
    |PZ.aVal (mk2 X a' e') i j 0 0 u - PZ.aVal X i j 0 0 u| ≤ ‖(a' j).op - (X.atom j).op‖ := by
  have hw := frame_mk2_win X a' e' i hb
  set c := (PX.Weak.frame X i).ev ((PX.Weak.frame X i).win 0 0) (PX.Transfer.enc X.part u)
  have h1 : PZ.aVal (mk2 X a' e') i j 0 0 u =
      ((a' j).op (PX.Transfer.dec X.part (PV.splice (X.atom j).book c fun _ => 0))
        (PX.Transfer.dec X.part (PV.splice (X.atom j).book c fun _ => 0))).re := by
    unfold PZ.aVal
    rw [hw]
    show ((a' j).op (PX.Transfer.dec X.part (PV.splice (a' j).book c fun _ => 0))
        (PX.Transfer.dec X.part (PV.splice (a' j).book c fun _ => 0))).re = _
    rw [ha j]
  have h2 : PZ.aVal X i j 0 0 u =
      ((X.atom j).op (PX.Transfer.dec X.part (PV.splice (X.atom j).book c fun _ => 0))
        (PX.Transfer.dec X.part (PV.splice (X.atom j).book c fun _ => 0))).re := rfl
  rw [h1, h2, ← Complex.sub_re, ← Matrix.sub_apply]
  exact (Complex.abs_re_le_norm _).trans (PZ.entry_norm_le _ _ _)

/-- **The localized energy column**: on the pair `mk2 X a′ e′` against `X` with the same bookings, the
reset energy of the base shell moves, modulo one scalar, by at most the sum of `‖Δ op‖` over the atoms
whose booking MEETS the window. -/
theorem gVal_mk2_sub_le (X : PX.State L) (a' : X.aIdx → PX.Atom L X.part.n)
    (e' : X.ord.idx → PX.Record L X.part.n) (i : X.ord.idx) (hb : (e' i).book = (X.ord.entry i).book)
    (ha : ∀ j, (a' j).book = (X.atom j).book) :
    ∃ c : ℝ, ∀ u, |PZ.gVal (mk2 X a' e') i 0 0 u - PZ.gVal X i 0 0 u - c| ≤
      ∑ j ∈ meetW X i, ‖(a' j).op - (X.atom j).op‖ := by
  have hw := frame_mk2_win X a' e' i hb
  -- the reset energies as sums of reset atom values
  have hsum : ∀ (Z : PX.State L) (k : Z.ord.idx) u, PZ.gVal Z k 0 0 u = ∑ j, PZ.aVal Z k j 0 0 u :=
    fun _ _ _ => rfl
  let u₀ : Config L := fun _ => 0
  refine ⟨∑ j ∈ (meetW X i)ᶜ, (PZ.aVal (mk2 X a' e') i j 0 0 u₀ - PZ.aVal X i j 0 0 u₀), fun u => ?_⟩
  have hoff : ∀ j ∈ (meetW X i)ᶜ, PZ.aVal (mk2 X a' e') i j 0 0 u - PZ.aVal X i j 0 0 u =
      PZ.aVal (mk2 X a' e') i j 0 0 u₀ - PZ.aVal X i j 0 0 u₀ := by
    intro j hj
    have hd : Disjoint (X.atom j).book ((PX.Weak.frame X i).win 0 0) := by
      simpa [meetW] using hj
    have hd' : Disjoint ((mk2 X a' e').atom j).book ((PX.Weak.frame (mk2 X a' e') i).win 0 0) := by
      rw [hw]; show Disjoint (a' j).book _; rw [ha j]; exact hd
    rw [aVal_const_of_disjoint X i j hd u u₀, aVal_const_of_disjoint (mk2 X a' e') i j hd' u u₀]
  have hsplit : PZ.gVal (mk2 X a' e') i 0 0 u - PZ.gVal X i 0 0 u -
      ∑ j ∈ (meetW X i)ᶜ, (PZ.aVal (mk2 X a' e') i j 0 0 u₀ - PZ.aVal X i j 0 0 u₀) =
      ∑ j ∈ meetW X i, (PZ.aVal (mk2 X a' e') i j 0 0 u - PZ.aVal X i j 0 0 u) := by
    have key : ∀ (F G K : X.aIdx → ℝ), (∀ j ∈ (meetW X i)ᶜ, F j - G j = K j) →
        (∑ j, F j) - (∑ j, G j) - ∑ j ∈ (meetW X i)ᶜ, K j = ∑ j ∈ meetW X i, (F j - G j) := by
      intro F G K hK
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl (meetW X i), Finset.sum_congr rfl hK]
      ring
    exact key (fun j => PZ.aVal (mk2 X a' e') i j 0 0 u) (fun j => PZ.aVal X i j 0 0 u) _ hoff
  rw [hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact aVal_mk2_sub_le X a' e' i hb ha j u

/-- **(1) at `m = 0` on records, with the localized energy column** (PS's bound (1) and its refinement,
proved): for two states on one presentation (same partition, bookings, index types; any atom and
record operators), the base shells at a common window `δ > 0` satisfy
`‖ΔA_base‖ ≤ c₀ δ⁻¹ ‖Δg^off‖ + 2 c₁ δ⁻² (Σ_{atoms meeting the window} ‖Δ op‖) ‖g^off‖`. -/
theorem ad_base_pair (χ : Cutoff) {δ : ℝ} (hδ : 0 < δ) (X : PX.State L)
    (a' : X.aIdx → PX.Atom L X.part.n) (e' : X.ord.idx → PX.Record L X.part.n) (i : X.ord.idx)
    (hb : (e' i).book = (X.ord.entry i).book) (ha : ∀ j, (a' j).book = (X.atom j).book) :
    ‖PZ.Ad χ δ (mk2 X a' e') i .base - PZ.Ad χ δ X i .base‖ ≤
      PZ.c0 χ * δ⁻¹ * ‖PX.Weak.goff (mk2 X a' e') i - PX.Weak.goff X i‖ +
        2 * PZ.c1 χ * (δ⁻¹) ^ 2 * (∑ j ∈ meetW X i, ‖(a' j).op - (X.atom j).op‖) *
          ‖PX.Weak.goff X i‖ := by
  obtain ⟨c, hc⟩ := gVal_mk2_sub_le X a' e' i hb ha
  exact ad_base_two χ hδ X (mk2 X a' e') i i
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) hc

end Records

end QPS2
