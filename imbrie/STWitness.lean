import imbrie.SJWitness
import imbrie.STSeries
import imbrie.SLAdm

/-! # ST · a record at the legal parameter set `PSJ`

**The stage-1 words on one hard site, in closed form.** With `x = Γ_0 γ X_0` the off part of the
leaf (`SJ.x1`), `g = f_δ(ad E_0) x` its generator (`SJ.g1`, row `r`, `r(s + e_0) = −r(s)`), and
`u_0 = x`, `u_{m+1} = [g, u_m]` (`uu`), the bracket rule
`row[g,y](s) = r(s) y(s + e_0) − y(s) r(s + f_y)` gives, by induction on `m`,

* `flip u_m = e_0` for `m` even, `0` for `m` odd (`uu_flip`);
* `row u_m = b_m · c · r^m`, `c = γ Γ_0`, `b_0 = 1`, `b_{m+1} = 2(−1)^m b_m` (`uu_row`), so
  `|b_m| = 2^m ≠ 0`;
* `visit u_m = {0}`, `degree u_m = m + 1`, and the depth-`m` layer of `[g]` on `[x]` is `[u_m]`.

The principal word of depth `k + 1` of stage 1 is `wd k = ((k+1)/(k+2)!) u_{k+1}` (`wd`), degree
`k + 2`. It is stored at stage 1 when `k < N` and is never chosen again (its degree `k + 2`
exceeds every later stage index `≤ N`), so it is in the regular list of the prefix's output for
**every** `N ≥ 1` with `k = N − 1` (`wd_mem_run`): no 15-stage computation is needed.

At `PSJ` (`a_0 = 16`, so `N = 15` stages) on the sample `SJ.ω1` (`h ≡ 1`, `Γ ≡ 1`, `J ≡ 0`,
`L = 1`) the record is `wd 14`, degree `16 = a_0`, flip `0` (diagonal), entry
`(15/16!)·b_{15}·γ·(γ/2)^{15} ≠ 0` at the all-up configuration (`wd14_entry_ne`).

`run_witness_SJ`: at the first state of the rule's run from the prefix at `withRq bp PSJ ω1 0`
with the rule's gate, the record is in the start's ordinary ledger, has nonzero operator,
grade `a_0`, is selected at clock 1, crowded, of cap 1 on every shell, not long, short, its
promoted atom `g^d` is nonzero, `τ_0 ≤ rq` and its window is positive; the state is
`HardBooked`.

**Weakness, stated:** the record is diagonal (`goff_eq_zero`: `g^off = 0`), so its `A_g` and its
residual vanish; the pass promotes it to the positive atom `g^d` and creates a zero origin. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.ST

open MBL ImbrieModel PX.PW PX.RS PX.RP PX.SB PX.RT PX.SL
open Birth.Stage (Numerics Cutoff)
open Birth.Geometry (Ival)
open ImbrieModel.Prefix (Regular)

/-! ## The stage-1 words on one site -/

section OneSite
variable (χ : Cutoff) (n : Numerics) (γ : ℝ) (ω : Disorder) (o : ℤ)

/-- `u_0 = x`, `u_{m+1} = [g, u_m]`. -/
def uu : ℕ → Regular 1
  | 0 => SJ.x1 γ ω o
  | m + 1 => Prefix.bracket (SJ.g1 χ n γ ω o) (uu m)

/-- `b_0 = 1`, `b_{m+1} = 2(−1)^m b_m`. -/
def bb : ℕ → ℝ
  | 0 => 1
  | m + 1 => 2 * (-1) ^ m * bb m

theorem bb_ne (m : ℕ) : bb m ≠ 0 := by
  induction m with
  | zero => simp [bb]
  | succ m ih =>
    simp only [bb]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))) ih

theorem uu_flip (m : ℕ) : (uu χ n γ ω o m).flip = if Even m then SJ.f0 else 0 := by
  induction m with
  | zero => simp [uu, SJ.x1_flip]
  | succ m ih =>
    show (SJ.g1 χ n γ ω o).flip + (uu χ n γ ω o m).flip = _
    rw [ih, SJ.g1_flip]
    by_cases h : Even m
    · have h' : ¬ Even (m + 1) := Nat.not_even_iff_odd.2 (Even.add_one h)
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_right_of_eq_false _ _ (eq_false h'), SJ.f0_f0]
    · have h' : Even (m + 1) := (Nat.not_even_iff_odd.1 h).add_one
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_left_of_eq_true _ _ (eq_true h'), add_zero]

theorem g1_shift (m : ℕ) (s : Config 1) :
    (SJ.g1 χ n γ ω o).row (s + (uu χ n γ ω o m).flip) = (-1) ^ (m + 1) * (SJ.g1 χ n γ ω o).row s := by
  rw [uu_flip]
  by_cases h : Even m
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), SJ.g1_paired, pow_succ, h.neg_one_pow]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), add_zero, pow_succ, (Nat.not_even_iff_odd.1 h).neg_one_pow]; ring

theorem uu_row (m : ℕ) (s : Config 1) :
    (uu χ n γ ω o m).row s =
      bb m * (γ * transverse ω (o + 0)) * (SJ.g1 χ n γ ω o).row s ^ m := by
  induction m generalizing s with
  | zero => simp [uu, bb, SJ.x1_row]
  | succ m ih =>
    show (SJ.g1 χ n γ ω o).row s * (uu χ n γ ω o m).row (s + (SJ.g1 χ n γ ω o).flip) -
      (uu χ n γ ω o m).row s * (SJ.g1 χ n γ ω o).row (s + (uu χ n γ ω o m).flip) = _
    rw [g1_shift, ih, ih, SJ.g1_flip, SJ.g1_paired, neg_pow]
    simp only [bb]
    ring

theorem uu_degree (m : ℕ) : (uu χ n γ ω o m).degree = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (SJ.g1 χ n γ ω o).degree + (uu χ n γ ω o m).degree = _
    rw [ih]
    show 1 + (m + 1) = m + 1 + 1
    omega

theorem hull_point : (Ival.point 0).hull (Ival.point 0) = Ival.point 0 := by
  simp [Ival.hull, Ival.ofEnds, Ival.point, Ival.hi]

theorem uu_visit (m : ℕ) : (uu χ n γ ω o m).visit = Ival.point 0 := by
  induction m with
  | zero => exact SJ.x1_visit γ ω o
  | succ m ih =>
    show (SJ.g1 χ n γ ω o).visit.hull (uu χ n γ ω o m).visit = _
    rw [ih, SJ.g1_visit, hull_point]

theorem layer_uu (m : ℕ) :
    Prefix.layer [SJ.g1 χ n γ ω o] [SJ.x1 γ ω o] m = [uu χ n γ ω o m] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hj : Prefix.Joins (SJ.g1 χ n γ ω o).visit (uu χ n γ ω o m).visit := by
      rw [SJ.g1_visit, uu_visit]; exact SJ.point_joins
    show List.flatMap _ [SJ.g1 χ n γ ω o] = _
    rw [ih]; simp [Prefix.children, hj, uu]

/-- **The principal word of depth `k + 1` of stage 1**: `((k+1)/(k+2)!) u_{k+1}`, degree `k+2`. -/
def wd (k : ℕ) : Regular 1 :=
  Prefix.scale (((k + 1 : ℕ) : ℝ) / ((k + 2).factorial : ℝ)) (uu χ n γ ω o (k + 1))

theorem wd_degree (k : ℕ) : (wd χ n γ ω o k).degree = k + 2 := uu_degree χ n γ ω o (k + 1)

theorem wd_flip (k : ℕ) : (wd χ n γ ω o k).flip = (uu χ n γ ω o (k + 1)).flip := rfl

theorem wd_visit (k : ℕ) : (wd χ n γ ω o k).visit = Ival.point 0 := uu_visit χ n γ ω o (k + 1)

theorem wd_row (k : ℕ) (s : Config 1) :
    (wd χ n γ ω o k).row s = (((k + 1 : ℕ) : ℝ) / ((k + 2).factorial : ℝ)) *
      (bb (k + 1) * (γ * transverse ω (o + 0)) * (SJ.g1 χ n γ ω o).row s ^ (k + 1)) := by
  show _ * (uu χ n γ ω o (k + 1)).row s = _
  rw [uu_row]

end OneSite

/-! ## Membership in the prefix's regular list, every `N` -/

/-- **The top stage-1 word survives the whole prefix**: for `k < N`, after stage `m + 1 ≤ k + 1`
the word `wd k` (degree `k + 2`) is in the regular list; with `k = N − 1`, `m + 1 = N`, it is in
the output. One site, hard, any cutoff, numbers, coupling, sample. -/
theorem wd_mem_run (χ : Cutoff) (n : Numerics) (mask : ℤ → Bool) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (hm : mask o = true) {N k : ℕ} (hk : k < N) :
    ∀ m, m ≤ k → wd χ n γ ω o k ∈ (Prefix.run χ n N mask γ ω o 1 (m + 1)).regular := by
  have h0 : (Prefix.run χ n N mask γ ω o 1 0).regular = [Prefix.leaf γ ω o 0] := by
    simp [Prefix.run, Prefix.initial, Prefix.leaves, Prefix.leaf, hm,
      Birth.Geometry.Ival.point]
  have hsel : ((Prefix.run χ n N mask γ ω o 1 0).regular.filter (Prefix.select 1)).map
      Prefix.offPart = [SJ.x1 γ ω o] := by
    rw [h0]; simp [Prefix.select, Prefix.leaf, SJ.x1]
  have hgen : Prefix.generators χ n ω o 1 (Prefix.run χ n N mask γ ω o 1 0) =
      [SJ.g1 χ n γ ω o] := by
    unfold Prefix.generators; rw [hsel]; rfl
  intro m
  induction m with
  | zero =>
    intro _
    show _ ∈ (Prefix.advance χ n ω o 1 (Prefix.run χ n N mask γ ω o 1 0)).regular
    apply SJ.mem_advance_word χ n ω o 1 _ (k := k) hk
    rw [hgen, hsel, layer_uu]; exact List.mem_singleton_self _
  | succ m ih =>
    intro hmk
    exact SJ.mem_advance_carry χ n ω o (m + 1 + 1) _ (ih (by omega))
      (by rw [wd_degree]; omega)

/-! ## The numbers at `PSJ` on `ω1` -/

open PX.SJ (ω1 ω1_unit)

theorem ω1_hardS : mask nSJ ω1 0 = true := by
  unfold mask Birth.Stage.hardMask
  have : nSJ.τ0 = 1 / 2 := rfl
  rw [this]
  have h : transverse ω1 0 = 1 := rfl
  simp only [h]
  norm_num

theorem γS_pos : 0 < PSJ.γ := by
  unfold Params.γ
  have : PSJ.ε = εS := rfl
  rw [this]; exact Real.rpow_pos_of_pos εS_pos _

theorem cutoff_ω1S :
    0 < Prefix.cutoff nSJ ω1 0 (Ival.point 0) ∧ Prefix.cutoff nSJ ω1 0 (Ival.point 0) ≤ 1 := by
  have hr : Birth.Records.radius ⟨0 + (Ival.point 0).lo, (Ival.point 0).span⟩ ω1 =
      Real.sqrt 2 := by
    unfold Birth.Records.radius
    simp only [Ival.sites, Ival.point, add_zero, Ival.hi, CharP.cast_eq_zero, Finset.Icc_self,
      field, ω1, one_pow, transverse, Finset.sum_const, Finset.card_singleton, smul_add,
      one_smul, zero_sub, Int.reduceNeg, bond, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    norm_num
  have he : nSJ.ε ^ nSJ.κpre = εS ^ (1 / 4 : ℝ) := rfl
  unfold Prefix.cutoff
  rw [hr, he]
  have hu0 : 0 < εS ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos εS_pos _
  have hut := u_le_tS
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt 2 := by positivity
  refine ⟨mul_pos hs0 hu0, ?_⟩
  exact (mul_le_mul hs2 (hut.trans tS_le) hu0.le (by norm_num)).trans (by norm_num)

theorem g1_row_zeroS : (SJ.g1 PSJ.χ nSJ PSJ.γ ω1 0).row 0 = PSJ.γ / 2 := by
  obtain ⟨hδ0, hδ1⟩ := cutoff_ω1S
  have hgap : Prefix.gap ω1 0 (SJ.x1 PSJ.γ ω1 0) 0 = 2 := by
    unfold Prefix.gap
    rw [SJ.x1_flip]
    simp only [bareEnergy, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, field, ω1,
      Fin.val_eq_zero, CharP.cast_eq_zero, add_zero, spinSign, Pi.zero_apply, ↓reduceIte,
      mul_one, Finset.sum_const, Finset.card_singleton, one_smul, Nat.reduceAdd, bond, zero_add,
      zero_mul, SJ.f0, Pi.add_apply, mul_ite, mul_neg, Finset.sum_singleton, Pi.single_eq_same,
      one_ne_zero]
    norm_num
  have hv : (SJ.x1 PSJ.γ ω1 0).visit = Ival.point 0 := SJ.x1_visit _ _ _
  show PSJ.χ.fδ (Prefix.cutoff nSJ ω1 0 (SJ.x1 PSJ.γ ω1 0).visit)
    (Prefix.gap ω1 0 (SJ.x1 PSJ.γ ω1 0) 0) * (SJ.x1 PSJ.γ ω1 0).row 0 = _
  rw [hgap, hv, SJ.x1_row]
  have hχ : PSJ.χ.χ (2 / Prefix.cutoff nSJ ω1 0 (Ival.point 0)) = 1 := by
    apply PSJ.χ.one
    rw [abs_div, abs_of_pos hδ0, le_div_iff₀ hδ0]; norm_num; linarith
  unfold Cutoff.fδ
  rw [hχ]
  have : transverse ω1 (0 + 0) = 1 := rfl
  rw [this]; ring

/-- The record: `wd 14` at `PSJ`, `nSJ`, `ω1`. -/
abbrev w16 : Regular 1 := wd PSJ.χ nSJ PSJ.γ ω1 0 14

theorem w16_flip : w16.flip = 0 := by
  rw [wd_flip, uu_flip, ite_eq_right_of_eq_false _ _ (eq_false (by decide))]

theorem w16_value_diag (s : Config 1) : w16.value s s = w16.row s := by
  simp [Prefix.Term.value, GraphRotation.op, w16_flip]

theorem w16_value_off (s t : Config 1) (h : s ≠ t) : w16.value s t = 0 := by
  simp [Prefix.Term.value, GraphRotation.op, w16_flip, Ne.symm h]

/-- **The record is nonzero**: its diagonal entry at the all-up configuration is
`(15/16!)·b_{15}·γ·(γ/2)^{15}`. -/
theorem wd14_entry_ne : w16.value 0 0 ≠ 0 := by
  rw [w16_value_diag, wd_row, g1_row_zeroS]
  have : transverse ω1 (0 + 0) = 1 := rfl
  rw [this]
  have hγ := γS_pos
  have hb := bb_ne 15
  have hf : (0 : ℝ) < ((14 + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hne : (((14 + 1 : ℕ) : ℝ) / ((14 + 2).factorial : ℝ)) *
      (bb (14 + 1) * (PSJ.γ * 1) * (PSJ.γ / 2) ^ (14 + 1)) ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (by norm_num) hf.ne') (mul_ne_zero (mul_ne_zero hb ?_) ?_)
    · positivity
    · positivity
  intro h
  exact hne (by exact_mod_cast h)

theorem w16_mem_out : w16 ∈ (out PSJ nSJ ω1 0 1).regular := by
  unfold out
  rw [K_PSJ]
  exact wd_mem_run _ _ _ _ _ _ ω1_hardS (N := 15) (k := 14) (by norm_num) 14 le_rfl

/-! ## The record in the start state at `PSJ` -/

section Start
variable (plus : Config 1)

/-- The start state at `PSJ` on `ω1`. -/
abbrev Y1S : GState 1 := start PSJ nSJ ω1 0 1 parS plus

theorem exists_idxS : ∃ i : (Y1S plus).st.ord.idx,
    ((Y1S plus).st.ord.entry i).op = w16.value ∧ ((Y1S plus).st.ord.entry i).grade = 16 := by
  obtain ⟨r, hr⟩ := List.mem_iff_get.1 w16_mem_out
  have hkeep : Keep ((ordFam PSJ nSJ ω1 0 1).term (Sum.inl r)) := by
    show Keep ((out PSJ nSJ ω1 0 1).regular.get r)
    rw [hr]
    refine ⟨fun h => wd14_entry_ne (by rw [h]; rfl), ⟨0, ?_⟩⟩
    rw [wd_visit]; rfl
  refine ⟨⟨Sum.inl r, hkeep⟩, ?_, ?_⟩
  · show ((out PSJ nSJ ω1 0 1).regular.get r).value = _
    rw [hr]
  · show ((out PSJ nSJ ω1 0 1).regular.get r).degree = 16
    rw [hr]; exact wd_degree _ _ _ _ _ 14

theorem Y1S_gf : (Y1S plus).st.GradedFinite :=
  (start_inv (o := 0) (L := 1) (plus := plus) (legal_params ω1 ω1_unit).1).inv.gf

theorem aS_two : aS 2 = 24 := by unfold aS; rw [SJ.aP_two]

/-- Selection at clock 1 reads only `P.a` (`16 ≤ grade < 24`): at every `P` with `P.a = aS`. -/
theorem sel_of_gradeS (P : Params) (hPa : P.a = aS) (i : (Y1S plus).st.ord.idx)
    (hg : ((Y1S plus).st.ord.entry i).grade = 16) : i ∈ Weak.sel P (Y1S plus).st := by
  have hk : (Y1S plus).st.k = 1 := rfl
  have hset : ∀ j, j ∈ Weak.selSet P (Y1S plus).st ↔
      16 ≤ ((Y1S plus).st.ord.entry j).grade ∧ ((Y1S plus).st.ord.entry j).grade < 24 := by
    intro j
    show P.a (Y1S plus).st.k ≤ _ ∧ _ < P.a ((Y1S plus).st.k + 1) ↔ _
    rw [hk, hPa, aS_one, aS_two]
  have hfin : (Weak.selSet P (Y1S plus).st).Finite := by
    refine ((Finset.range 24).finite_toSet.biUnion fun g _ => Y1S_gf plus g).subset
      fun j hj => ?_
    have := (hset j).1 hj
    exact Set.mem_iUnion₂.2 ⟨((Y1S plus).st.ord.entry j).grade,
      by simp only [Finset.coe_range, Set.mem_Iio]; omega, rfl⟩
  unfold Weak.sel
  split
  · rw [Set.Finite.mem_toFinset]
    exact (hset i).2 (by rw [hg]; omega)
  · contradiction

theorem goff_eq_zero (i : (Y1S plus).st.ord.idx)
    (hop : ((Y1S plus).st.ord.entry i).op = w16.value) : Weak.goff (Y1S plus).st i = 0 := by
  unfold Weak.goff Weak.gd pinch
  rw [hop]
  ext s t
  by_cases h : s = t
  · subst h; simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ h, w16_value_off s t h]

end Start

/-! ## The witness on the rule's run at `PSJ` -/

/-- **A record at the legal parameters.** At `withRq bp PSJ ω1 0`, `parS`, `nSJ`, the rule's
gate, the first state of the rule's run from the prefix (`SH.runX … 0`, PX clock 1) is
`HardBooked` and has an ordinary record with nonzero operator, grade `a_0 = 16`, selected,
crowded, uncapped on every shell, not long (admitted), short, with nonzero promoted atom `g^d`,
`τ_0 ≤ rq`, positive window; it is diagonal (`g^off = 0`). -/
theorem run_witness_SJ (bp : BoxPar) (plus : Config 1) (D : Diag 1) :
    let Pr := withRq bp PSJ ω1 0
    let X := SH.runX Pr parS D (ruleGate bp Pr ω1 0) nSJ ω1 0 plus 0
    RT.HardBooked nSJ.τ0 ω1 0 X.st ∧
    ∃ i : X.st.ord.idx,
      (X.st.ord.entry i).op ≠ 0 ∧ (X.st.ord.entry i).grade = Pr.a 1 ∧
      i ∈ Weak.sel Pr X.st ∧ Weak.Crowded Pr X.st i ∧ (∀ t, Weak.cap Pr X.st i t = 1) ∧
      ¬ Weak.IsLong Pr X.st i ∧ i ∈ Weak.short Pr X.st ∧
      Weak.gd X.st i ≠ 0 ∧ Weak.goff X.st i = 0 ∧
      nSJ.τ0 ≤ Pr.rq 1 X.st.part (X.st.ord.entry i).book X.st.k ∧
      0 < Weak.win Pr X.st i := by
  intro Pr X
  have hV : PSJ.Valid := (legal_params ω1 ω1_unit).2.1
  have hVr : Pr.Valid := SH.withRq_valid bp hV
  have hτ : 0 < nSJ.τ0 := by show (0 : ℝ) < 1 / 2; norm_num
  have h0 : X = start Pr nSJ ω1 0 1 parS plus := by
    simp only [X, SH.runX, runStW]
  have hX : X = Y1S plus := h0.trans (SJ.start_withRq bp PSJ ω1 0 nSJ 1 parS plus)
  have H := SH.hardBooked_ruleRun (plus := plus) (n := nSJ) (ω := ω1) (o := 0)
    (par := parS) D (ruleGate bp Pr ω1 0) hVr 0
  have R := fun i => SH.rq_ge_ruleRun (plus := plus) (n := nSJ) (ω := ω1) (o := 0)
    (par := parS) D (ruleGate bp Pr ω1 0) bp hV hτ 0 i
  have W := fun i => (SH.win_pos_ruleRun (plus := plus) (n := nSJ) (ω := ω1) (o := 0)
    (par := parS) D (ruleGate bp Pr ω1 0) bp hV hτ 0 i).2.1
  have NL := fun i => legal_not_isLong (o := 0) bp ω1 ω1_unit plus D 0 i
  change RT.HardBooked nSJ.τ0 ω1 0 X.st at H
  change ∀ i : X.st.ord.idx, nSJ.τ0 ≤ Pr.rq 1 X.st.part (X.st.ord.entry i).book X.st.k at R
  change ∀ i : X.st.ord.idx, 0 < Weak.win Pr X.st i at W
  change ∀ i : X.st.ord.idx, ¬ Weak.IsLong Pr X.st i at NL
  clear_value X
  subst hX
  obtain ⟨i, hop, hg⟩ := exists_idxS plus
  have hsel := sel_of_gradeS plus Pr rfl i hg
  have hk : 1 ≤ (Y1S plus).st.k := le_rfl
  have hcr := (one_site_crowded_PSJ bp ω1 0 (Y1S plus).st hk i (by rw [hg]; norm_num)).2
  refine ⟨H, i, ?_, ?_, hsel, hcr.1, hcr.2, NL i, Finset.mem_filter.2 ⟨hsel, NL i⟩, ?_,
    goff_eq_zero plus i hop, R i, W i⟩
  · rw [hop]; intro h; exact wd14_entry_ne (by rw [h]; rfl)
  · rw [hg]; show 16 = aS 1; rw [aS_one]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    unfold Weak.gd pinch at h00
    rw [Matrix.diagonal_apply_eq, hop] at h00
    exact wd14_entry_ne h00

end PX.ST
