import imbrie.I1ZRoster
import imbrie.I1ZSkel
import imbrie.I1ZDefs
import imbrie.I1YRoster
import imbrie.I1YSkel
import imbrie.I1YDefs
import imbrie.I1YInvA

/-! # I1YP2 · Proposition P2 for the prefix names, in Lean (stage Y-2)

Round `i1c`, worker Z2. Log `I1Y_log.md` §2. Source: `i1z_leftovers.md` §2 (Proposition P2: (c)
coefficient records, (a) inverses, (p) pending records, (M) the majorant `α Γ^w`), with its judge
`judge_i1z_leftovers.md` §7 (confirmed; the unit box enters only through `|Γ_k| ≤ 1`); BT §5 (the same
induction); `rule_spec.md` 1.3.3 (P6).

The bounds are proved for the **row amplitude** `amp F = sup_s |row_F(s)|` (`Prefix.Inventory.amp`),
which dominates the operator norm of a sector (`op_norm_le`), by the pair predicates of `I1YSkel`
along the prefix's constructors, at the paper's roster:
* (c) `QcB`: `amp F ≤ α (t/C) (C γ/t)^p |Γ_z|` for some site `z` of the visit (BT's anchor letter
  is replaced by "a site of the visit": that is all the inverse uses, `|Γ_z| ≤ r_I`);
* (a) `QgB`: `amp a ≤ α (C γ/t)^p` for the inverses;
* (p) `QpB`: `amp F ≤ α c₁ (t/C) (C γ/t)^p` for the pending records;
with `t = ε^{κ_pre}` (the prefix's threshold factor), `C ≥ sup |χ|` (the paper's `c_0`) and
`c₁ ≥ sup |1 − χ|`. (c), (a) hold at **every sample** (the Lean inverse is `0` on a zero radius, so
no hard domain is needed); (p) uses `|Γ| ≤ 1` (soft letters, residuals).

**(M)**: `c₁ (t/C)(Cγ/t)^p = Γ^p · c₁ε · (Cε/t)^{p−1}` (`γ = Γε`), so `‖F‖ ≤ α Γ^p` as soon as
`c₁ ε ≤ 1` and `C ε ≤ ε^{κ_pre}` (`p2mY_gen`). For the paper's cutoff `0 ≤ χ ≤ 1` (`C = c₁ = 1`) these
are `ε ≤ 1`, `κ_pre ≤ 1`; for any cutoff they follow from `SB.Hyp`'s (C-pre′) (`p2mY_of_hyp`): **P2 (M)
with the syntactic weights `c_0 = c_1 = 1` is a consequence of `SB.Hyp`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace I1YP2

open MBL ImbrieModel PX PX.SB I1ZRoster I1ZSkel I1ZDefs I1YRoster I1YSkel I1YDefs I1YInvA
open Birth.Stage (Numerics Cutoff)
open Birth.Geometry (Ival)
open ImbrieModel.Prefix.Inventory (amp abs_row_le_amp amp_le amp_nonneg amp_scale amp_bracket
  amp_invert)

variable {L : ℕ}

/-! ## The three bounds as pair predicates -/

section Pred
variable (g t C c1 : ℝ) (ω : Disorder) (o : ℤ)

/-- **(c)** for a coefficient record against its roster term. -/
def QcB (x : Prefix.Regular L) (y : RT L) : Prop :=
  0 ≤ y.wt ∧ ∃ z, x.visit.Mem z ∧
    amp x ≤ (y.wt : ℝ) * (t / C * (C * g / t) ^ x.degree * |transverse ω (o + z)|)

/-- **(a)** for an inverse against its roster term. -/
def QgB (x : Prefix.Generator L) (y : RT L) : Prop :=
  0 ≤ y.wt ∧ amp x ≤ (y.wt : ℝ) * (C * g / t) ^ x.degree

/-- **(p)** for a pending record against its roster term. -/
def QpB (x : Prefix.Regular L) (y : RT L) : Prop :=
  0 ≤ y.wt ∧ amp x ≤ (y.wt : ℝ) * (c1 * (t / C) * (C * g / t) ^ x.degree)

end Pred

/-! ## Elementary bounds -/

/-- A sector's operator norm is at most its row amplitude. -/
theorem norm_le_amp {b : Bool} (x : Prefix.Term L b) : ‖x.value‖ ≤ amp x :=
  GraphRotation.ConnectorGraded.TailBound.op_norm_le _ _ (abs_row_le_amp x)

theorem amp_leaf (γ : ℝ) (ω : Disorder) (o : ℤ) (i : Fin L) :
    amp (Prefix.leaf γ ω o i) ≤ |γ| * |transverse ω (o + i)| :=
  amp_le _ (fun s => by simp [Prefix.leaf, abs_mul])

/-- `|Γ_z| ≤ r_I` for a site `z` of the visit (`Prefix.Inventory.cutoff_lower`'s step). -/
theorem abs_transverse_le_radius (ω : Disorder) (o : ℤ) {I : Ival} {z : ℤ} (hz : I.Mem z) :
    |transverse ω (o + z)| ≤ Birth.Records.radius ⟨o + I.lo, I.span⟩ ω := by
  let J : Ival := ⟨o + I.lo, I.span⟩
  have zi : o + z ∈ J.sites := by
    apply Finset.mem_Icc.mpr
    obtain ⟨lo, hi⟩ := hz
    simp only [J, Ival.hi] at *
    constructor <;> omega
  have hs := Finset.single_le_sum (s := J.sites) (f := fun a => field ω a ^ 2 + transverse ω a ^ 2)
    (fun a _ => by positivity) zi
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith [sq_nonneg (field ω (o + z))]

theorem amp_scale_le (c : ℝ) (x : Prefix.Regular L) : amp (Prefix.scale c x) ≤ |c| * amp x :=
  amp_scale c x

/-- The split scalar of the prefix and of the paper's roster agree. -/
theorem diag_scalar {x : Prefix.Regular L} {y : RT L} (h : x.flip = y.flip) :
    (if x.flip = 0 then (1 : ℝ) else 0) = ((dFlag y : ℚ) : ℝ) := by
  unfold dFlag; rw [h]; split_ifs <;> simp

theorem off_scalar {x : Prefix.Regular L} {y : RT L} (h : x.flip = y.flip) :
    (if x.flip = 0 then (0 : ℝ) else 1) = ((oFlag y : ℚ) : ℝ) := by
  unfold oFlag; rw [h]; split_ifs <;> simp

/-- `amp (diagonalPart x) ≤ dFlag · amp x`. -/
theorem amp_diag {x : Prefix.Regular L} {y : RT L} (h : x.flip = y.flip) :
    amp (Prefix.diagonalPart x) ≤ ((dFlag y : ℚ) : ℝ) * amp x := by
  unfold Prefix.diagonalPart
  refine (amp_scale_le _ x).trans ?_
  rw [diag_scalar h, abs_of_nonneg]
  rw [← diag_scalar h]; split_ifs <;> norm_num

theorem amp_off {x : Prefix.Regular L} {y : RT L} (h : x.flip = y.flip) :
    amp (Prefix.offPart x) ≤ ((oFlag y : ℚ) : ℝ) * amp x := by
  unfold Prefix.offPart
  refine (amp_scale_le _ x).trans ?_
  rw [off_scalar h, abs_of_nonneg]
  rw [← off_scalar h]; split_ifs <;> norm_num

/-- The inverse at a zero radius is the zero sector. -/
theorem amp_invert_zero (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (x : Prefix.Regular L)
    (h : Prefix.cutoff n ω o x.visit = 0) : amp (Prefix.invert χ n ω o x) ≤ 0 := by
  apply amp_le
  intro s
  show |χ.fδ (Prefix.cutoff n ω o x.visit) (Prefix.gap ω o x s) * x.row s| ≤ 0
  rw [h]
  unfold Cutoff.fδ
  rw [div_zero, χ.zero 0 (by norm_num)]
  simp

/-- `amp (residual x) ≤ c₁ amp x` when `|1 − χ| ≤ c₁`. -/
theorem amp_residual (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (x : Prefix.Regular L)
    {c1 : ℝ} (hres : ∀ u, |1 - χ.χ u| ≤ c1) : amp (Prefix.residual χ n ω o x) ≤ c1 * amp x := by
  apply amp_le
  intro s
  rw [Prefix.residual_filter, abs_mul]
  exact mul_le_mul (hres _) (abs_row_le_amp x s) (abs_nonneg _)
    ((abs_nonneg _).trans (hres 0))

/-! ## Closure -/

/-- The constants of the bounds: the coupling `g = γ > 0`, `t = ε^{κ_pre} > 0`, `C ≥ sup|χ|`,
`c₁ ≥ sup|1 − χ|`. -/
structure Consts (χ : Cutoff) (n : Numerics) (g t C c1 : ℝ) : Prop where
  g_pos : 0 < g
  t_eq : t = n.ε ^ n.κpre
  t_pos : 0 < t
  C_pos : 0 < C
  prof : ∀ u, |χ.χ u| ≤ C
  res : ∀ u, |1 - χ.χ u| ≤ c1

theorem Consts.c1_one {χ : Cutoff} {n : Numerics} {g t C c1 : ℝ} (h : Consts χ n g t C c1) :
    1 ≤ c1 := by
  have := h.res 0
  rwa [χ.zero 0 (by norm_num), sub_zero, abs_one] at this

theorem E_nonneg {g t C : ℝ} (hg : 0 < g) (ht : 0 < t) (hC : 0 < C) : 0 ≤ C * g / t := by positivity

section Closed
variable {χ : Cutoff} {n : Numerics} {mask : ℤ → Bool} {ω : Disorder} {o : ℤ} {g t C c1 : ℝ}

theorem closedB (h : Consts χ n g t C c1) :
    RunClosed (L := L) χ n mask g ω o (QcB g t C ω o) (QgB g t C) where
  leaf := by
    intro i _
    refine ⟨by simp [rLeaf], i.val, ⟨le_rfl, by simp [Prefix.leaf, Ival.point, Ival.hi]⟩, ?_⟩
    refine (amp_leaf g ω o i).trans (le_of_eq ?_)
    have ht := h.t_pos.ne'
    have hC := h.C_pos.ne'
    show |g| * |transverse ω (o + i)| = ((1 : ℚ) : ℝ) * (t / C * (C * g / t) ^ 1 * |transverse ω (o + i)|)
    rw [abs_of_pos h.g_pos, Rat.cast_one, one_mul]
    field_simp
  diag := by
    intro x y hxy ⟨hw, z, hz, hb⟩
    have hf := (sk_eq_iff.mp hxy).2.2
    refine ⟨mul_nonneg (dFlag_nonneg y) hw, z, hz, ?_⟩
    refine (amp_diag hf).trans ?_
    have h0 : (0 : ℝ) ≤ ((dFlag y : ℚ) : ℝ) := by exact_mod_cast dFlag_nonneg y
    calc ((dFlag y : ℚ) : ℝ) * amp x
        ≤ ((dFlag y : ℚ) : ℝ) * ((y.wt : ℝ) * (t / C * (C * g / t) ^ x.degree *
          |transverse ω (o + z)|)) := mul_le_mul_of_nonneg_left hb h0
      _ = (((yDiag y).wt : ℚ) : ℝ) * (t / C * (C * g / t) ^ x.degree *
          |transverse ω (o + z)|) := by
        show _ = (((dFlag y * y.wt : ℚ)) : ℝ) * _
        push_cast; ring
  off := by
    intro x y hxy ⟨hw, z, hz, hb⟩
    have hf := (sk_eq_iff.mp hxy).2.2
    refine ⟨mul_nonneg (oFlag_nonneg y) hw, z, hz, ?_⟩
    refine (amp_off hf).trans ?_
    have h0 : (0 : ℝ) ≤ ((oFlag y : ℚ) : ℝ) := by exact_mod_cast oFlag_nonneg y
    calc ((oFlag y : ℚ) : ℝ) * amp x
        ≤ ((oFlag y : ℚ) : ℝ) * ((y.wt : ℝ) * (t / C * (C * g / t) ^ x.degree *
          |transverse ω (o + z)|)) := mul_le_mul_of_nonneg_left hb h0
      _ = (((yOff y).wt : ℚ) : ℝ) * (t / C * (C * g / t) ^ x.degree *
          |transverse ω (o + z)|) := by
        show _ = (((oFlag y * y.wt : ℚ)) : ℝ) * _
        push_cast; ring
  gen := by
    intro x y hxy ⟨hw, z, hz, hb⟩
    have hf := (sk_eq_iff.mp hxy).2.2
    have hw' : 0 ≤ (yOff y).wt := mul_nonneg (oFlag_nonneg y) hw
    refine ⟨hw', ?_⟩
    have hR : (0 : ℝ) ≤ (((yOff y).wt : ℚ) : ℝ) * (C * g / t) ^ (Prefix.offPart x).degree :=
      mul_nonneg (by exact_mod_cast hw') (pow_nonneg (E_nonneg h.g_pos h.t_pos h.C_pos) _)
    show amp (Prefix.invert χ n ω o (Prefix.offPart x)) ≤ _
    have hcut : Prefix.cutoff n ω o (Prefix.offPart x).visit =
        Birth.Records.radius ⟨o + x.visit.lo, x.visit.span⟩ ω * t := by
      rw [h.t_eq]; rfl
    by_cases hr : Birth.Records.radius ⟨o + x.visit.lo, x.visit.span⟩ ω = 0
    · have hc0 : Prefix.cutoff n ω o (Prefix.offPart x).visit = 0 := by rw [hcut, hr, zero_mul]
      exact (amp_invert_zero χ n ω o _ hc0).trans hR
    · have hr0 : 0 < Birth.Records.radius ⟨o + x.visit.lo, x.visit.span⟩ ω :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      have hδ : 0 < Prefix.cutoff n ω o (Prefix.offPart x).visit := by
        rw [hcut]; exact mul_pos hr0 h.t_pos
      have hinv := amp_invert χ n ω o (Prefix.offPart x) h.C_pos.le h.prof hδ le_rfl
      have hoff := amp_off (y := y) hf
      have h0 : (0 : ℝ) ≤ ((oFlag y : ℚ) : ℝ) := by exact_mod_cast oFlag_nonneg y
      have hΓ := abs_transverse_le_radius ω o hz
      have hE := pow_nonneg (E_nonneg h.g_pos h.t_pos h.C_pos) x.degree
      have hwr : (0 : ℝ) ≤ (y.wt : ℝ) := by exact_mod_cast hw
      refine hinv.trans ?_
      rw [hcut]
      have key : C / (Birth.Records.radius ⟨o + x.visit.lo, x.visit.span⟩ ω * t) *
          (((oFlag y : ℚ) : ℝ) * ((y.wt : ℝ) * (t / C * (C * g / t) ^ x.degree *
            |transverse ω (o + z)|))) =
          ((oFlag y : ℚ) : ℝ) * (y.wt : ℝ) * (C * g / t) ^ x.degree *
            (|transverse ω (o + z)| / Birth.Records.radius ⟨o + x.visit.lo, x.visit.span⟩ ω) := by
        have ht0 := h.t_pos.ne'
        have hC0 := h.C_pos.ne'
        have hr1 := hr0.ne'
        field_simp
      calc C / (Birth.Records.radius ⟨o + x.visit.lo, x.visit.span⟩ ω * t) *
            amp (Prefix.offPart x)
          ≤ C / (Birth.Records.radius ⟨o + x.visit.lo, x.visit.span⟩ ω * t) *
            (((oFlag y : ℚ) : ℝ) * ((y.wt : ℝ) * (t / C * (C * g / t) ^ x.degree *
              |transverse ω (o + z)|))) := by
            exact mul_le_mul_of_nonneg_left (hoff.trans (mul_le_mul_of_nonneg_left hb h0))
              (div_nonneg h.C_pos.le (mul_pos hr0 h.t_pos).le)
        _ = ((oFlag y : ℚ) : ℝ) * (y.wt : ℝ) * (C * g / t) ^ x.degree *
            (|transverse ω (o + z)| / Birth.Records.radius ⟨o + x.visit.lo, x.visit.span⟩ ω) := key
        _ ≤ ((oFlag y : ℚ) : ℝ) * (y.wt : ℝ) * (C * g / t) ^ x.degree * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one hr0]; exact hΓ
        _ = (((yOff y).wt : ℚ) : ℝ) * (C * g / t) ^ x.degree := by
            show _ = (((oFlag y * y.wt : ℚ)) : ℝ) * _
            push_cast; ring
  br := by
    intro gg g' x y _ ⟨hgw, hg⟩ _ ⟨hw, z, hz, hb⟩
    refine ⟨mul_nonneg (mul_nonneg zero_le_two hgw) hw, z,
      ⟨(Ival.right_le_hull gg.visit x.visit).1.trans hz.1,
        hz.2.trans (Ival.right_le_hull gg.visit x.visit).2⟩, ?_⟩
    refine (amp_bracket gg x).trans ?_
    have hga := amp_nonneg gg
    have hxa := amp_nonneg x
    have hB : (0 : ℝ) ≤ (g'.wt : ℝ) * (C * g / t) ^ gg.degree := hga.trans hg
    calc 2 * amp gg * amp x
        ≤ 2 * ((g'.wt : ℝ) * (C * g / t) ^ gg.degree) *
          ((y.wt : ℝ) * (t / C * (C * g / t) ^ x.degree * |transverse ω (o + z)|)) := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hg hb hxa hB) zero_le_two
      _ = (((rBracket g' y).wt : ℚ) : ℝ) * (t / C * (C * g / t) ^ (gg.degree + x.degree) *
          |transverse ω (o + z)|) := by
          show _ = (((2 * g'.wt * y.wt : ℚ)) : ℝ) * (t / C * (C * g / t) ^ (gg.degree + x.degree) * _)
          push_cast; rw [pow_add]; ring
  sc := by
    intro c x y hc ⟨hw, z, hz, hb⟩
    refine ⟨mul_nonneg hc hw, z, hz, ?_⟩
    refine (amp_scale_le _ x).trans ?_
    have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    rw [abs_of_nonneg hc']
    calc (c : ℝ) * amp x ≤ (c : ℝ) * ((y.wt : ℝ) * (t / C * (C * g / t) ^ x.degree *
          |transverse ω (o + z)|)) := mul_le_mul_of_nonneg_left hb hc'
      _ = (((rScale c y).wt : ℚ) : ℝ) * (t / C * (C * g / t) ^ x.degree *
          |transverse ω (o + z)|) := by
          show _ = (((c * y.wt : ℚ)) : ℝ) * _
          push_cast; ring

theorem pclosedB (h : Consts χ n g t C c1) (hΓ : ∀ z, |transverse ω z| ≤ 1) :
    PendClosed (L := L) χ n mask g ω o (QcB g t C ω o) (QgB g t C) (QpB g t C c1) where
  soft := by
    intro i _
    refine ⟨by simp [rLeaf], ?_⟩
    refine (amp_leaf g ω o i).trans ?_
    have hc1 := h.c1_one
    have ht := h.t_pos.ne'
    have hC := h.C_pos.ne'
    have e : ((1 : ℚ) : ℝ) * (c1 * (t / C) * (C * g / t) ^ (Prefix.leaf g ω o i).degree) =
        c1 * g := by
      show ((1 : ℚ) : ℝ) * (c1 * (t / C) * (C * g / t) ^ 1) = c1 * g
      rw [Rat.cast_one, one_mul]
      field_simp
    show |g| * |transverse ω (o + i)| ≤ ((1 : ℚ) : ℝ) * (c1 * (t / C) * (C * g / t) ^ (Prefix.leaf g ω o i).degree)
    rw [e, abs_of_pos h.g_pos]
    calc g * |transverse ω (o + i)| ≤ g * 1 := mul_le_mul_of_nonneg_left (hΓ _) h.g_pos.le
      _ = 1 * g := by ring
      _ ≤ c1 * g := mul_le_mul_of_nonneg_right hc1 h.g_pos.le
  res := by
    intro x y hxy ⟨hw, z, hz, hb⟩
    have hf := (sk_eq_iff.mp hxy).2.2
    have hw' : 0 ≤ (yOff y).wt := mul_nonneg (oFlag_nonneg y) hw
    refine ⟨hw', ?_⟩
    have hc1 := h.c1_one
    have h0 : (0 : ℝ) ≤ ((oFlag y : ℚ) : ℝ) := by exact_mod_cast oFlag_nonneg y
    have hwr : (0 : ℝ) ≤ (y.wt : ℝ) := by exact_mod_cast hw
    have hE := pow_nonneg (E_nonneg h.g_pos h.t_pos h.C_pos) x.degree
    have htc : 0 ≤ t / C := div_nonneg h.t_pos.le h.C_pos.le
    calc amp (Prefix.residual χ n ω o (Prefix.offPart x))
        ≤ c1 * amp (Prefix.offPart x) := amp_residual χ n ω o _ h.res
      _ ≤ c1 * (((oFlag y : ℚ) : ℝ) * ((y.wt : ℝ) * (t / C * (C * g / t) ^ x.degree *
          |transverse ω (o + z)|))) :=
          mul_le_mul_of_nonneg_left ((amp_off hf).trans (mul_le_mul_of_nonneg_left hb h0))
            (by linarith)
      _ ≤ c1 * (((oFlag y : ℚ) : ℝ) * ((y.wt : ℝ) * (t / C * (C * g / t) ^ x.degree * 1))) := by
          gcongr
          exact hΓ _
      _ = (((yOff y).wt : ℚ) : ℝ) * (c1 * (t / C) * (C * g / t) ^ x.degree) := by
          show _ = (((oFlag y * y.wt : ℚ)) : ℝ) * (c1 * (t / C) * (C * g / t) ^ x.degree)
          push_cast; ring
  br := by
    intro gg g' x y _ ⟨hgw, hg⟩ _ ⟨hw, hb⟩
    refine ⟨mul_nonneg (mul_nonneg zero_le_two hgw) hw, ?_⟩
    refine (amp_bracket gg x).trans ?_
    have hga := amp_nonneg gg
    have hxa := amp_nonneg x
    have hB : (0 : ℝ) ≤ (g'.wt : ℝ) * (C * g / t) ^ gg.degree := hga.trans hg
    calc 2 * amp gg * amp x
        ≤ 2 * ((g'.wt : ℝ) * (C * g / t) ^ gg.degree) *
          ((y.wt : ℝ) * (c1 * (t / C) * (C * g / t) ^ x.degree)) := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hg hb hxa hB) zero_le_two
      _ = (((rBracket g' y).wt : ℚ) : ℝ) * (c1 * (t / C) * (C * g / t) ^ (gg.degree + x.degree)) := by
          show _ = (((2 * g'.wt * y.wt : ℚ)) : ℝ) * (c1 * (t / C) * (C * g / t) ^ (gg.degree + x.degree))
          push_cast; rw [pow_add]; ring
  sc := by
    intro c x y hc ⟨hw, hb⟩
    refine ⟨mul_nonneg hc hw, ?_⟩
    refine (amp_scale_le _ x).trans ?_
    have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    rw [abs_of_nonneg hc']
    calc (c : ℝ) * amp x ≤ (c : ℝ) * ((y.wt : ℝ) * (c1 * (t / C) * (C * g / t) ^ x.degree)) :=
          mul_le_mul_of_nonneg_left hb hc'
      _ = (((rScale c y).wt : ℚ) : ℝ) * (c1 * (t / C) * (C * g / t) ^ x.degree) := by
          show _ = (((c * y.wt : ℚ)) : ℝ) * _
          push_cast; ring

end Closed

/-! ## The bounds for the names of `startY` -/

section Names
variable (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)

/-- **(c) for every ordinary name** (live or not), at every sample. -/
theorem ordTermY_bound {C c1 : ℝ} (h : Consts P.χ n P.γ (n.ε ^ n.κpre) C c1)
    (i : OrdIdxR (sOutY P n ω o L)) :
    QcB P.γ (n.ε ^ n.κpre) C ω o (ordTermY P n ω o L i) (ordRT _ i) := by
  have hc := closedB (L := L) (mask := mask n ω) (ω := ω) (o := o) h
  have hR := run_Q hc (K P) (K P)
  have hH : HoldsF (QcB P.γ (n.ε ^ n.κpre) C ω o) (ordIsoY P n ω o L) :=
    holds_add (holds_ofList hR.reg) (tailIso_holds hc.br hc.sc _ _ hR.tail)
  exact hH.symm i.1

/-- **(c) for every diagonal record** (positive atom), at every sample. -/
theorem posTermY_bound {C c1 : ℝ} (h : Consts P.χ n P.γ (n.ε ^ n.κpre) C c1)
    (i : PosIdxR (sOutY P n ω o L)) :
    QcB P.γ (n.ε ^ n.κpre) C ω o (posTermY P n ω o L i) (posRT _ i) := by
  have hc := closedB (L := L) (mask := mask n ω) (ω := ω) (o := o) h
  have hR := run_Q hc (K P) (K P)
  exact (lq_get hR.diag (Fin.cast (outRelY P n ω o L).diag.length.symm i.1)).2

/-- **(p) for every pending name**, on the unit box. -/
theorem pendTermY_bound {C c1 : ℝ} (h : Consts P.χ n P.γ (n.ε ^ n.κpre) C c1)
    (hΓ : ∀ z, |transverse ω z| ≤ 1) (q : PendIdxR (sOrigsY P n ω o L)) :
    QpB P.γ (n.ε ^ n.κpre) C c1 (pendTermY P n ω o L q) (pendRT _ q) := by
  have hc := closedB (L := L) (mask := mask n ω) (ω := ω) (o := o) h
  have hp := pclosedB (L := L) (mask := mask n ω) (ω := ω) (o := o) h hΓ
  have hA := prun_Q hc hp (K P) (K P)
  exact (hA.get _ (origIdxY P n ω o L q.1)).2.symm q.2.1

end Names

/-! ## (M) -/

/-- **The majorant**: `c₁ (t/C)(C g/t)^w = Γ^w · c₁ε · (Cε/t)^{w−1} ≤ Γ^w` for `g = Γ ε`, `w ≥ 1`. -/
theorem majorant {ε g t C c1 Γ : ℝ} (hε : 0 < ε) (hg : g = Γ * ε) (hΓ0 : 0 ≤ Γ) (ht : 0 < t)
    (hC : 0 < C) (hc1 : 0 ≤ c1) (hs1 : c1 * ε ≤ 1) (hs2 : C * ε ≤ t) {w : ℕ} (hw : 1 ≤ w) :
    c1 * (t / C) * (C * g / t) ^ w ≤ Γ ^ w := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  have e : c1 * (t / C) * (C * g / t) ^ (m + 1) = Γ ^ (m + 1) * (c1 * ε) * (C * ε / t) ^ m := by
    rw [hg, pow_succ, pow_succ]
    field_simp
    ring
  rw [e]
  have h1 : (C * ε / t) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one ht]; exact hs2)
  have h2 : 0 ≤ c1 * ε := mul_nonneg hc1 hε.le
  have h3 : 0 ≤ Γ ^ (m + 1) := pow_nonneg hΓ0 _
  calc Γ ^ (m + 1) * (c1 * ε) * (C * ε / t) ^ m ≤ Γ ^ (m + 1) * 1 * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hs1 h3) h1 (by positivity)
        simpa using h3
    _ = Γ ^ (m + 1) := by ring

theorem gamma_eq (P : Params) (hε : 0 < P.ε) : P.γ = P.Γ * P.ε := by
  unfold Params.γ Params.Γ
  rw [Real.rpow_sub_one hε.ne']
  field_simp

/-- From (c) to (M). -/
theorem M_of_QcB {P : Params} {ω : Disorder} {o : ℤ} {C c1 : ℝ} {t : ℝ} (hε : 0 < P.ε)
    (ht : 0 < t) (hC : 0 < C) (hc1 : 1 ≤ c1) (hs1 : c1 * P.ε ≤ 1) (hs2 : C * P.ε ≤ t)
    (hΓ : ∀ z, |transverse ω z| ≤ 1) {x : Prefix.Regular L} {y : RT L}
    (hq : QcB P.γ t C ω o x y) : ‖x.value‖ ≤ P.M (y.wt : ℝ) x.degree := by
  obtain ⟨hw, z, -, hb⟩ := hq
  have hwr : (0 : ℝ) ≤ (y.wt : ℝ) := by exact_mod_cast hw
  have hg : 0 ≤ P.Γ := by unfold Params.Γ; exact Real.rpow_nonneg hε.le _
  have hE := pow_nonneg (E_nonneg (Real.rpow_pos_of_pos hε P.B) ht hC) x.degree
  have hmaj := majorant hε (gamma_eq P hε) hg ht hC (by linarith) hs1 hs2 x.positive
  refine (norm_le_amp x).trans (hb.trans ?_)
  unfold Params.M
  apply mul_le_mul_of_nonneg_left _ hwr
  calc t / C * (C * P.γ / t) ^ x.degree * |transverse ω (o + z)|
      ≤ t / C * (C * P.γ / t) ^ x.degree * 1 :=
        mul_le_mul_of_nonneg_left (hΓ _) (mul_nonneg (div_nonneg ht.le hC.le) hE)
    _ ≤ c1 * (t / C) * (C * P.γ / t) ^ x.degree := by
        rw [mul_one, mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg (div_nonneg ht.le hC.le) hE) hc1
    _ ≤ P.Γ ^ x.degree := hmaj

/-- From (p) to (M). -/
theorem M_of_QpB {P : Params} {C c1 : ℝ} {t : ℝ} (hε : 0 < P.ε) (ht : 0 < t) (hC : 0 < C)
    (hc1 : 0 ≤ c1) (hs1 : c1 * P.ε ≤ 1) (hs2 : C * P.ε ≤ t) {x : Prefix.Regular L} {y : RT L}
    (hq : QpB P.γ t C c1 x y) : ‖x.value‖ ≤ P.M (y.wt : ℝ) x.degree := by
  obtain ⟨hw, hb⟩ := hq
  have hwr : (0 : ℝ) ≤ (y.wt : ℝ) := by exact_mod_cast hw
  have hg : 0 ≤ P.Γ := by unfold Params.Γ; exact Real.rpow_nonneg hε.le _
  have hmaj := majorant hε (gamma_eq P hε) hg ht hC hc1 hs1 hs2 x.positive
  refine (norm_le_amp x).trans (hb.trans ?_)
  unfold Params.M
  exact mul_le_mul_of_nonneg_left hmaj hwr

/-! ## Proposition P2 (M) for the names of `startY` -/

/-- **P2 (M) for the live names of `startY`** under explicit hypotheses: the prefix's `ε` is the
run's, `|χ| ≤ C`, `|1 − χ| ≤ c₁`, `c₁ε ≤ 1`, `Cε ≤ ε^{κ_pre}`, and `|Γ_z| ≤ 1` (the unit box enters
only here). No hard domain: (c), (a) hold at every sample. -/
theorem p2mY_gen {P : Params} {n : Numerics} {ω : Disorder} {o : ℤ} {L : ℕ} {C c1 : ℝ}
    (hε : n.ε = P.ε) (hε0 : 0 < P.ε) (hprof : ∀ u, |P.χ.χ u| ≤ C)
    (hres : ∀ u, |1 - P.χ.χ u| ≤ c1) (hs1 : c1 * P.ε ≤ 1) (hs2 : C * P.ε ≤ n.ε ^ n.κpre)
    (hΓ : ∀ z, |transverse ω z| ≤ 1) : P2MY P n ω o L := by
  have ht : 0 < n.ε ^ n.κpre := by rw [hε]; exact Real.rpow_pos_of_pos hε0 _
  have hC1 : 1 ≤ C := by
    have := hprof 2
    rwa [P.χ.one 2 (by norm_num), abs_one] at this
  have hC : 0 < C := by linarith
  have hK : Consts P.χ n P.γ (n.ε ^ n.κpre) C c1 :=
    ⟨Real.rpow_pos_of_pos hε0 _, rfl, ht, hC, hprof, hres⟩
  have hc1 := hK.c1_one
  refine ⟨fun i => ?_, fun i => ?_, fun q => ?_⟩
  · have := M_of_QcB hε0 ht hC hc1 hs1 hs2 hΓ (ordTermY_bound P n ω o L hK i.1)
    rwa [(ord_metaY P n ω o L i.1).1]
  · have := M_of_QcB hε0 ht hC hc1 hs1 hs2 hΓ (posTermY_bound P n ω o L hK i.1)
    rwa [(pos_metaY P n ω o L i.1).1]
  · have := M_of_QpB hε0 ht hC (by linarith) hs1 hs2 (pendTermY_bound P n ω o L hK hΓ q.1)
    rwa [(pend_metaY P n ω o L q.1).1]

/-- **P2 (M) is a consequence of `SB.Hyp`** (for any cutoff): `|χ| ≤ C` (`Hyp.profile`),
`|1 − χ| ≤ 1 + C`, and (C-pre′) `8 G^{a_0} ε ≤ τ_0 ε^{κ_pre}` with `G = 8e^{12C} ≥ 1 + C` gives
`(1 + C) ε ≤ 1` and `C ε ≤ ε^{κ_pre}`; the unit box is `Hyp.unit`. -/
theorem p2mY_of_hyp {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
    {o : ℤ} {L : ℕ} (h : Hyp P par n C ω) : P2MY P n ω o L := by
  have hε0 := h.valid.ε_pos
  have hε1 := h.valid.ε_lt_one.le
  have hC := h.C_nonneg
  have ha1 : 1 ≤ P.a 1 := by
    have := h.valid.a_mono (show 0 < 1 by norm_num)
    have := h.valid.one_le_a0
    omega
  have hG1 : 1 + C ≤ ImbrieModel.Prefix.Inventory.growth C := by
    unfold ImbrieModel.Prefix.Inventory.growth
    have := Real.add_one_le_exp (12 * C)
    linarith
  have hG0 : 1 ≤ ImbrieModel.Prefix.Inventory.growth C := by linarith
  have hGa : ImbrieModel.Prefix.Inventory.growth C ≤
      ImbrieModel.Prefix.Inventory.growth C ^ P.a 1 := by
    calc ImbrieModel.Prefix.Inventory.growth C = ImbrieModel.Prefix.Inventory.growth C ^ 1 :=
          (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hG0 ha1
  have hsm := h.small
  have ht : n.ε ^ n.κpre ≤ 1 := by
    rw [h.eps]; exact Real.rpow_le_one hε0.le hε1 h.kpre
  have hδ : ImbrieModel.Prefix.Inventory.δstar n ≤ n.ε ^ n.κpre := by
    unfold ImbrieModel.Prefix.Inventory.δstar
    have := Real.rpow_nonneg (show 0 ≤ n.ε by rw [h.eps]; exact hε0.le) n.κpre
    exact mul_le_of_le_one_left this h.tau_le
  have key : (1 + C) * P.ε ≤ n.ε ^ n.κpre := by
    calc (1 + C) * P.ε ≤ 8 * ImbrieModel.Prefix.Inventory.growth C ^ P.a 1 * P.ε := by
          apply mul_le_mul_of_nonneg_right _ hε0.le
          linarith
      _ ≤ _ := hsm.trans hδ
  refine p2mY_gen (C := C) (c1 := 1 + C) h.eps hε0 h.profile (fun u => ?_) (key.trans ht) ?_
    h.unit.1
  · calc |1 - P.χ.χ u| ≤ |(1 : ℝ)| + |P.χ.χ u| := abs_sub _ _
      _ ≤ 1 + C := by rw [abs_one]; linarith [h.profile u]
  · calc C * P.ε ≤ (1 + C) * P.ε := mul_le_mul_of_nonneg_right (by linarith) hε0.le
      _ ≤ _ := key

end I1YP2
