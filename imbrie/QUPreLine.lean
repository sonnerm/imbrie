import imbrie.QUT1Zero
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUPreLine · the prefix along a field line: every record is `C¹`; constant at a soft site

Round QA (against upstream `b1d5d4d`), goal 12 (`dr`), prefix `QUPre`. Log: `QU_PRE_log.md`.
Target: the fields `lip` and `der` of upstream's a.e. row data `QPDRAe.FreeRowAe` at the first clock,
where the row value is `bareD + prefD` (`QUT1Zero.Fe_clock0`) and `prefD` is the prefix part.

**Setting.** A *line* `ω : ℝ → Disorder` along which every transverse field `Γ_y` is constant and
every field `h_y` and bond `J_y` is `C¹` (`Line`); the pivot line `u ↦ ofBox e (update z k₀ u)` of
a field coordinate `k₀ = (d, h)` is one (`line_pivot`).

**The invariant** (`Good ω o μ t`, a family `u ↦ t u` of prefix sectors `ImbrieModel.Prefix.Term`
of the run with mask `μ`): degree, flip and visit do not move; every row `u ↦ (t u).row s` is `C¹`;
the row vanishes identically unless some site of the visit has `Γ ≠ 0`; every site of the visit is
hard for `μ`; and if the line moves only the field of one soft site (bonds fixed), every row is
constant. It holds for the hard letters (`good_leaf`), scalings and the two parts of a sector
(`good_scale`, `good_diag`, `good_off`), words of joined visits (`good_bracket`) and the prefix
inverse (`good_invert`): when a site `i` of the visit has `Γ_i ≠ 0`, the window `δ = r_I ε^{κ_pre}`
is `≥ |Γ_i| ε^{κ_pre} > 0` along the whole line (`r_I` is a Euclidean norm containing `Γ_i`), so
`f_δ(gap)` is `C¹` (`contDiff_fδ_comp`: also at a zero gap, since `χ` vanishes on `[-1, 1]`);
otherwise the inverted row is identically `0`. At a soft site nothing of the record reads the
field: the window's box and the flipped sites are hard sites.

**The induction over `Prefix.run`** (`lift_run`): the regular and the diagonal lists of every stage
are, at every point of the line, the evaluation of ONE fixed list of `Good` families (`Lift`): the
filters (`select`, the hard mask) and the attachment test `Joins` read only degrees and visits,
which do not move. The tails (`Tail`, `defectSum`) never enter the diagonal list: the diagonal
atoms of the start are diagonal parts of finite words, so no series has to be differentiated.

**Consequences** (first-clock rows, `QUT1Zero.prefD` the prefix part of the row value):
* `contDiff_prefE`, `prefE_still`: the prefix part of the reference energy of the canonical start
  is `C¹` along every line, and constant along a line moving only the field of a soft site;
* `contDiff_prefD_line`: `prefD` is `C¹` along every pivot line, for
  every `z` (no domain condition), every pivot, every row;
* **`prefLine_lip`**: Lipschitz on every segment (the field `lip` of upstream's `QPDRAe.FreeRowAe`,
  see `QUPreAe.lip_clock0`);
* **`deriv_prefD_soft`**: at a pivot `d ∈ Q` outside the row's hard set `μ_Q`, `prefD` is constant
  along the pivot line, so its derivative vanishes.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open Set MBL ImbrieModel ImbrieModel.Prefix
open Birth.Geometry (Ival)
open Birth.Stage (Numerics Cutoff)

namespace QUPreLine

variable {L : ℕ}

/-! ## 1. Lines and the invariant -/

/-- A line in the sample space: transverse fields constant, fields and bonds `C¹`. -/
structure Line (ω : ℝ → Disorder) : Prop where
  tr : ∀ u y, transverse (ω u) y = transverse (ω 0) y
  fd : ∀ y, ContDiff ℝ 1 (fun u => field (ω u) y)
  bd : ∀ y, ContDiff ℝ 1 (fun u => bond (ω u) y)

/-- The line moves only the field of the site `y₀` (bonds fixed; transverse fields are fixed on
every `Line`). -/
def OnlyField (ω : ℝ → Disorder) (y₀ : ℤ) : Prop :=
  (∀ u y, y ≠ y₀ → field (ω u) y = field (ω 0) y) ∧ ∀ u y, bond (ω u) y = bond (ω 0) y

/-- **The invariant of a family of prefix sectors along the line** (run with mask `μ`). -/
structure Good (ω : ℝ → Disorder) (o : ℤ) (μ : ℤ → Bool) {b : Bool} (f : ℝ → Term L b) :
    Prop where
  deg : ∀ u, (f u).degree = (f 0).degree
  flip : ∀ u, (f u).flip = (f 0).flip
  visit : ∀ u, (f u).visit = (f 0).visit
  smooth : ∀ s, ContDiff ℝ 1 (fun u => (f u).row s)
  vanish : ∀ u s, (f u).row s ≠ 0 → ∃ i : ℤ, (f 0).visit.Mem i ∧ transverse (ω 0) (o + i) ≠ 0
  hardv : ∀ i : ℤ, (f 0).visit.Mem i → μ (o + i) = true
  still : ∀ y₀ : ℤ, μ y₀ = false → OnlyField ω y₀ → ∀ u s, (f u).row s = (f 0).row s

variable {ω : ℝ → Disorder} {o : ℤ} {μ : ℤ → Bool}

theorem contDiff_bareEnergy (hω : Line ω) (o : ℤ) (s : Config L) :
    ContDiff ℝ 1 (fun u => bareEnergy (ω u) o s) := by
  unfold bareEnergy
  refine ContDiff.add (ContDiff.sum fun i _ => ?_) (ContDiff.sum fun k _ => ?_)
  · exact (hω.fd _).mul contDiff_const
  · exact ((hω.bd _).mul contDiff_const).mul contDiff_const

/-- **The gap does not move along a line that moves only the field of a site the flip does not
touch.** -/
theorem gap_still {y₀ : ℤ} (hf : OnlyField ω y₀) (o : ℤ) (fl : Config L)
    (hfl : ∀ i : Fin L, o + (i.val : ℤ) = y₀ → fl i = 0) (s : Config L) (u : ℝ) :
    bareEnergy (ω u) o s - bareEnergy (ω u) o (s + fl) =
      bareEnergy (ω 0) o s - bareEnergy (ω 0) o (s + fl) := by
  unfold bareEnergy
  have hb : ∀ k : Fin (L + 1),
      bond (ω u) (o + (k.val : ℤ) - 1) = bond (ω 0) (o + (k.val : ℤ) - 1) :=
    fun k => hf.2 u _
  simp only [hb]
  have hfield : ∀ i : Fin L,
      field (ω u) (o + (i.val : ℤ)) * spinSign (s i) -
          field (ω u) (o + (i.val : ℤ)) * spinSign ((s + fl) i) =
        field (ω 0) (o + (i.val : ℤ)) * spinSign (s i) -
          field (ω 0) (o + (i.val : ℤ)) * spinSign ((s + fl) i) := by
    intro i
    by_cases hi : o + (i.val : ℤ) = y₀
    · have h0 : (s + fl) i = s i := by simp [hfl i hi]
      rw [h0, sub_self, sub_self]
    · rw [hf.1 u _ hi]
  have e1 : ∀ ω' : Disorder, (∑ i : Fin L, field ω' (o + (i.val : ℤ)) * spinSign (s i)) -
      ∑ i : Fin L, field ω' (o + (i.val : ℤ)) * spinSign ((s + fl) i) =
      ∑ i : Fin L, (field ω' (o + (i.val : ℤ)) * spinSign (s i) -
        field ω' (o + (i.val : ℤ)) * spinSign ((s + fl) i)) := fun ω' =>
    (Finset.sum_sub_distrib ..).symm
  have key : (∑ i : Fin L, field (ω u) (o + (i.val : ℤ)) * spinSign (s i)) -
      ∑ i : Fin L, field (ω u) (o + (i.val : ℤ)) * spinSign ((s + fl) i) =
      (∑ i : Fin L, field (ω 0) (o + (i.val : ℤ)) * spinSign (s i)) -
      ∑ i : Fin L, field (ω 0) (o + (i.val : ℤ)) * spinSign ((s + fl) i) := by
    rw [e1, e1]
    exact Finset.sum_congr rfl fun i _ => hfield i
  linarith

/-! ## 2. The constructors preserve the invariant -/

theorem good_leaf (hω : Line ω) (γ : ℝ) (o : ℤ) (i : Fin L) (hm : μ (o + (i.val : ℤ)) = true) :
    Good ω o μ (fun u => leaf γ (ω u) o i) where
  deg _ := rfl
  flip _ := rfl
  visit _ := rfl
  smooth s := by
    have e : (fun u => (leaf γ (ω u) o i).row s) = fun _ => γ * transverse (ω 0) (o + i.val) := by
      funext u
      show γ * transverse (ω u) (o + i.val) = _
      rw [hω.tr]
    rw [e]
    exact contDiff_const
  vanish u s h := by
    refine ⟨i.val, ?_, fun h0 => h ?_⟩
    · show (i.val : ℤ) ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ (i.val : ℤ) + ((0 : ℕ) : ℤ)
      simp
    show γ * transverse (ω u) (o + i.val) = 0
    rw [hω.tr, h0, mul_zero]
  hardv j hj := by
    have h1 : (i.val : ℤ) ≤ j ∧ j ≤ (i.val : ℤ) + ((0 : ℕ) : ℤ) := hj
    have : j = i.val := by simp at h1; omega
    rw [this]
    exact hm
  still _ _ _ u s := by
    show γ * transverse (ω u) (o + i.val) = γ * transverse (ω 0) (o + i.val)
    rw [hω.tr]

theorem good_scale (c : ℝ) {f : ℝ → Regular L} (hf : Good ω o μ f) :
    Good ω o μ (fun u => scale c (f u)) where
  deg u := hf.deg u
  flip u := hf.flip u
  visit u := hf.visit u
  smooth s := contDiff_const.mul (hf.smooth s)
  vanish u s h := by
    have h' : (f u).row s ≠ 0 := fun h0 => h (by show c * (f u).row s = 0; rw [h0, mul_zero])
    exact hf.vanish u s h'
  hardv := hf.hardv
  still y₀ hy hfo u s := by
    show c * (f u).row s = c * (f 0).row s
    rw [hf.still y₀ hy hfo u s]

theorem good_diag {f : ℝ → Regular L} (hf : Good ω o μ f) :
    Good ω o μ (fun u => diagonalPart (f u)) := by
  have e : (fun u => diagonalPart (f u)) =
      fun u => scale (if (f 0).flip = 0 then 1 else 0) (f u) := by
    funext u
    show scale (if (f u).flip = 0 then 1 else 0) (f u) = _
    rw [hf.flip u]
  rw [e]
  exact good_scale _ hf

theorem good_off {f : ℝ → Regular L} (hf : Good ω o μ f) :
    Good ω o μ (fun u => offPart (f u)) := by
  have e : (fun u => offPart (f u)) =
      fun u => scale (if (f 0).flip = 0 then 0 else 1) (f u) := by
    funext u
    show scale (if (f u).flip = 0 then 0 else 1) (f u) = _
    rw [hf.flip u]
  rw [e]
  exact good_scale _ hf

theorem mem_of_le {I J : Ival} (h : I ≤ J) {i : ℤ} (hi : I.Mem i) : J.Mem i :=
  ⟨h.1.trans hi.1, hi.2.trans h.2⟩

/-- **Words**: the bracket of two `Good` families whose visits are joined. -/
theorem good_bracket {g : ℝ → Generator L} {x : ℝ → Regular L} (hg : Good ω o μ g)
    (hx : Good ω o μ x) (hj : Joins (g 0).visit (x 0).visit) :
    Good ω o μ (fun u => bracket (g u) (x u)) where
  deg u := by
    show (g u).degree + (x u).degree = (g 0).degree + (x 0).degree
    rw [hg.deg u, hx.deg u]
  flip u := by
    show (g u).flip + (x u).flip = (g 0).flip + (x 0).flip
    rw [hg.flip u, hx.flip u]
  visit u := by
    show (g u).visit.hull (x u).visit = (g 0).visit.hull (x 0).visit
    rw [hg.visit u, hx.visit u]
  smooth s := by
    have e : (fun u => (bracket (g u) (x u)).row s) = fun u =>
        (g u).row s * (x u).row (s + (g 0).flip) - (x u).row s * (g u).row (s + (x 0).flip) := by
      funext u
      show (g u).row s * (x u).row (s + (g u).flip) - (x u).row s * (g u).row (s + (x u).flip) = _
      rw [hg.flip u, hx.flip u]
    rw [e]
    exact ((hg.smooth s).mul (hx.smooth _)).sub ((hx.smooth s).mul (hg.smooth _))
  vanish u s h := by
    have hrow : (bracket (g u) (x u)).row s =
        (g u).row s * (x u).row (s + (g u).flip) - (x u).row s * (g u).row (s + (x u).flip) := rfl
    have hgv : ∀ s', (g u).row s' ≠ 0 →
        ∃ i : ℤ, ((g 0).visit.hull (x 0).visit).Mem i ∧ transverse (ω 0) (o + i) ≠ 0 := by
      intro s' hs'
      obtain ⟨i, hi, hΓ⟩ := hg.vanish u s' hs'
      exact ⟨i, mem_of_le (Ival.left_le_hull _ _) hi, hΓ⟩
    show ∃ i : ℤ, ((g 0).visit.hull (x 0).visit).Mem i ∧ transverse (ω 0) (o + i) ≠ 0
    by_cases h1 : (g u).row s = 0
    · by_cases h2 : (g u).row (s + (x u).flip) = 0
      · exact absurd (by rw [hrow, h1, h2]; ring) h
      · exact hgv _ h2
    · exact hgv _ h1
  hardv i hi := by
    rcases Inventory.hull_covers _ _ hj hi with h | h
    · exact hg.hardv i h
    · exact hx.hardv i h
  still y₀ hy hfo u s := by
    show (g u).row s * (x u).row (s + (g u).flip) - (x u).row s * (g u).row (s + (x u).flip) =
      (g 0).row s * (x 0).row (s + (g 0).flip) - (x 0).row s * (g 0).row (s + (x 0).flip)
    rw [hg.flip u, hx.flip u, hg.still y₀ hy hfo u, hg.still y₀ hy hfo u,
      hx.still y₀ hy hfo u, hx.still y₀ hy hfo u]

/-! ## 3. The prefix inverse -/

/-- **`f_δ(g) = χ(g/δ)/g` composed with `C¹` functions is `C¹`** where `δ` never vanishes, also
through zeros of `g` (`χ` vanishes on `[-1, 1]`). -/
theorem contDiff_fδ_comp (χ : Cutoff) {δ g : ℝ → ℝ} (hδ : ContDiff ℝ 1 δ) (hδ0 : ∀ u, δ u ≠ 0)
    (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (fun u => χ.fδ (δ u) (g u)) := by
  rw [contDiff_iff_contDiffAt]
  intro u₀
  by_cases h0 : g u₀ = 0
  · have hq : ContinuousAt (fun u => |g u / δ u|) u₀ :=
      ((hg.continuous.continuousAt).div (hδ.continuous.continuousAt) (hδ0 u₀)).abs
    have hlt : ∀ᶠ u in nhds u₀, |g u / δ u| < 1 := by
      have : |g u₀ / δ u₀| < 1 := by rw [h0, zero_div, abs_zero]; exact one_pos
      exact hq.eventually (Iio_mem_nhds this)
    have he : (fun u => χ.fδ (δ u) (g u)) =ᶠ[nhds u₀] fun _ => (0 : ℝ) := by
      filter_upwards [hlt] with u hu
      show χ.χ (g u / δ u) / g u = 0
      rw [χ.zero _ hu.le, zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hχ : ContDiff ℝ 1 χ.χ := χ.smooth.of_le (by exact_mod_cast le_top)
    have hq : ContDiff ℝ 1 (fun u => g u / δ u) := hg.div hδ hδ0
    have h1 : ContDiffAt ℝ 1 (fun u => χ.χ (g u / δ u)) u₀ := (hχ.comp hq).contDiffAt
    exact h1.div hg.contDiffAt h0

/-- The squared radius of a box (the argument of the square root in `Birth.Records.radius`). -/
def rad2 (Q : Ival) (ω : Disorder) : ℝ :=
  ∑ x ∈ Q.sites, (field ω x ^ 2 + transverse ω x ^ 2) +
    ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2

theorem radius_eq (Q : Ival) (ω : Disorder) : Birth.Records.radius Q ω = Real.sqrt (rad2 Q ω) :=
  rfl

theorem contDiff_rad2 (hω : Line ω) (Q : Ival) : ContDiff ℝ 1 (fun u => rad2 Q (ω u)) := by
  unfold rad2
  refine ContDiff.add (ContDiff.sum fun x _ => ?_) (ContDiff.sum fun k _ => ?_)
  · refine ((hω.fd x).pow 2).add ?_
    have e : (fun u => transverse (ω u) x ^ 2) = fun _ => transverse (ω 0) x ^ 2 := by
      funext u; rw [hω.tr]
    rw [e]; exact contDiff_const
  · exact (hω.bd k).pow 2

theorem sq_le_rad2 (Q : Ival) (ω : Disorder) {x : ℤ} (hx : x ∈ Q.sites) :
    transverse ω x ^ 2 ≤ rad2 Q ω := by
  unfold rad2
  have h1 : transverse ω x ^ 2 ≤ field ω x ^ 2 + transverse ω x ^ 2 :=
    le_add_of_nonneg_left (sq_nonneg _)
  have h2 : field ω x ^ 2 + transverse ω x ^ 2 ≤
      ∑ y ∈ Q.sites, (field ω y ^ 2 + transverse ω y ^ 2) :=
    Finset.single_le_sum (f := fun y => field ω y ^ 2 + transverse ω y ^ 2)
      (fun y _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hx
  have h3 : 0 ≤ ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith

/-- The site `o + i` of a site `i` of the visit `I` lies in the window's box `⟨o + I.lo, I.span⟩`. -/
theorem mem_sites_shift {I : Ival} {i : ℤ} (hi : I.Mem i) (o : ℤ) :
    o + i ∈ (⟨o + I.lo, I.span⟩ : Ival).sites := by
  obtain ⟨h1, h2⟩ := hi
  simp only [Ival.sites, Ival.hi, Finset.mem_Icc] at h2 ⊢
  constructor <;> omega

/-- Conversely every site of the window's box is `o + i` for a site `i` of the visit. -/
theorem mem_visit_of_sites {I : Ival} {o y : ℤ} (hy : y ∈ (⟨o + I.lo, I.span⟩ : Ival).sites) :
    I.Mem (y - o) := by
  simp only [Ival.sites, Ival.hi, Finset.mem_Icc] at hy
  show I.lo ≤ y - o ∧ y - o ≤ I.lo + I.span
  constructor <;> omega

/-- The window does not move along a line that moves only the field of a site outside its box. -/
theorem rad2_still {y₀ : ℤ} (hω : Line ω) (hf : OnlyField ω y₀) {Q : Ival}
    (hQ : y₀ ∉ Q.sites) (u : ℝ) : rad2 Q (ω u) = rad2 Q (ω 0) := by
  unfold rad2
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ y₀ := fun h => hQ (h ▸ hx)
    rw [hf.1 u x hne, hω.tr]
  · exact Finset.sum_congr rfl fun k _ => by rw [hf.2 u k]

theorem good_invert (hω : Line ω) (χ : Cutoff) (n : Numerics) (o : ℤ) {x : ℝ → Regular L}
    (hx : Good ω o μ x) : Good ω o μ (fun u => invert χ n (ω u) o (x u)) where
  deg u := hx.deg u
  flip u := hx.flip u
  visit u := hx.visit u
  smooth s := by
    have e : (fun u => (invert χ n (ω u) o (x u)).row s) = fun u =>
        χ.fδ (cutoff n (ω u) o (x 0).visit)
          (bareEnergy (ω u) o s - bareEnergy (ω u) o (s + (x 0).flip)) * (x u).row s := by
      funext u
      show χ.fδ (cutoff n (ω u) o (x u).visit)
          (bareEnergy (ω u) o s - bareEnergy (ω u) o (s + (x u).flip)) * (x u).row s = _
      rw [hx.visit u, hx.flip u]
    rw [e]
    have hgap : ContDiff ℝ 1
        (fun u => bareEnergy (ω u) o s - bareEnergy (ω u) o (s + (x 0).flip)) :=
      (contDiff_bareEnergy hω o s).sub (contDiff_bareEnergy hω o _)
    by_cases hΓ : ∃ i : ℤ, (x 0).visit.Mem i ∧ transverse (ω 0) (o + i) ≠ 0
    · obtain ⟨i, hi, hΓi⟩ := hΓ
      by_cases he : n.ε ^ n.κpre = 0
      · have hz : (fun u => χ.fδ (cutoff n (ω u) o (x 0).visit)
            (bareEnergy (ω u) o s - bareEnergy (ω u) o (s + (x 0).flip)) * (x u).row s) =
            fun _ => 0 := by
          funext u
          simp only [cutoff, he, mul_zero, Cutoff.fδ, div_zero, χ.zero 0 (by norm_num), zero_div,
            zero_mul]
        rw [hz]; exact contDiff_const
      · have hpos : ∀ u, 0 < rad2 ⟨o + (x 0).visit.lo, (x 0).visit.span⟩ (ω u) := by
          intro u
          have h1 := sq_le_rad2 ⟨o + (x 0).visit.lo, (x 0).visit.span⟩ (ω u)
            (mem_sites_shift hi o)
          rw [hω.tr] at h1
          exact lt_of_lt_of_le (pow_pos (abs_pos.mpr hΓi) 2 |>.trans_eq (sq_abs _)) h1
        have hδ : ContDiff ℝ 1 (fun u => cutoff n (ω u) o (x 0).visit) := by
          unfold cutoff
          simp only [radius_eq]
          exact ((contDiff_rad2 hω _).sqrt fun u => (hpos u).ne').mul contDiff_const
        have hδ0 : ∀ u, cutoff n (ω u) o (x 0).visit ≠ 0 := by
          intro u
          unfold cutoff
          rw [radius_eq]
          exact mul_ne_zero (Real.sqrt_pos.mpr (hpos u)).ne' he
        exact (contDiff_fδ_comp χ hδ hδ0 hgap).mul (hx.smooth s)
    · have hz : ∀ u, (x u).row s = 0 := by
        intro u
        by_contra h
        exact hΓ (hx.vanish u s h)
      have e2 : (fun u => χ.fδ (cutoff n (ω u) o (x 0).visit)
          (bareEnergy (ω u) o s - bareEnergy (ω u) o (s + (x 0).flip)) * (x u).row s) =
          fun _ => 0 := by
        funext u; rw [hz u, mul_zero]
      rw [e2]; exact contDiff_const
  vanish u s h := by
    have h' : (x u).row s ≠ 0 := fun h0 => h (by
      show χ.fδ _ _ * (x u).row s = 0
      rw [h0, mul_zero])
    exact hx.vanish u s h'
  hardv := hx.hardv
  still y₀ hy hfo u s := by
    show χ.fδ (cutoff n (ω u) o (x u).visit)
        (bareEnergy (ω u) o s - bareEnergy (ω u) o (s + (x u).flip)) * (x u).row s =
      χ.fδ (cutoff n (ω 0) o (x 0).visit)
        (bareEnergy (ω 0) o s - bareEnergy (ω 0) o (s + (x 0).flip)) * (x 0).row s
    have hsoft : ∀ i : ℤ, (x 0).visit.Mem i → o + i ≠ y₀ := by
      intro i hi h
      have := hx.hardv i hi
      rw [h, hy] at this
      exact Bool.false_ne_true this
    have hQ : y₀ ∉ (⟨o + (x 0).visit.lo, (x 0).visit.span⟩ : Ival).sites := by
      intro hm
      have := hsoft (y₀ - o) (mem_visit_of_sites hm)
      exact this (by ring)
    have hfl : ∀ i : Fin L, o + (i.val : ℤ) = y₀ → (x 0).flip i = 0 := by
      intro i hi
      by_contra hne
      have hm : (x 0).visit.Mem i.val := by
        by_contra hm
        exact hne ((x 0).inside i hm)
      exact hsoft i.val hm hi
    rw [hx.visit u, hx.flip u, hx.still y₀ hy hfo u s, gap_still hfo o _ hfl s u]
    unfold cutoff
    rw [radius_eq, radius_eq, rad2_still hω hfo hQ u]


/-! ## 4. Lists of families along the line -/

/-- A list of sectors along the line is **lifted** if at every point it is the evaluation of one
fixed list of `Good` families. -/
def Lift (ω : ℝ → Disorder) (o : ℤ) (μ : ℤ → Bool) {b : Bool} (xs : ℝ → List (Term L b)) :
    Prop :=
  ∃ F : List (ℝ → Term L b), (∀ f ∈ F, Good ω o μ f) ∧ ∀ u, xs u = F.map (fun f => f u)

theorem lift_nil {b : Bool} : Lift ω o μ (fun _ => ([] : List (Term L b))) :=
  ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ => rfl⟩

theorem lift_single {b : Bool} {f : ℝ → Term L b} (hf : Good ω o μ f) :
    Lift ω o μ (fun u => [f u]) :=
  ⟨[f], fun g hg => by rw [List.mem_singleton.mp hg]; exact hf, fun _ => rfl⟩

theorem lift_append {b : Bool} {xs ys : ℝ → List (Term L b)} (hx : Lift ω o μ xs)
    (hy : Lift ω o μ ys) : Lift ω o μ (fun u => xs u ++ ys u) := by
  obtain ⟨F, hF, hxs⟩ := hx
  obtain ⟨G, hG, hys⟩ := hy
  refine ⟨F ++ G, fun f hf => ?_, fun u => ?_⟩
  · rcases List.mem_append.mp hf with h | h
    · exact hF f h
    · exact hG f h
  · show xs u ++ ys u = _
    rw [hxs u, hys u, List.map_append]

theorem lift_flatMap {α : Type} {b : Bool} (A : List α) (h : α → ℝ → List (Term L b))
    (hh : ∀ a ∈ A, Lift ω o μ (h a)) : Lift ω o μ (fun u => A.flatMap (fun a => h a u)) := by
  induction A with
  | nil =>
    simp only [List.flatMap_nil]
    exact lift_nil
  | cons a A ih =>
    have h1 := hh a List.mem_cons_self
    have h2 := ih (fun a' ha' => hh a' (List.mem_cons_of_mem _ ha'))
    simp only [List.flatMap_cons]
    exact lift_append h1 h2

theorem lift_flatMap_lift {b b' : Bool} {xs : ℝ → List (Term L b)} (hx : Lift ω o μ xs)
    (h : ℝ → Term L b → List (Term L b'))
    (hh : ∀ f : ℝ → Term L b, Good ω o μ f → Lift ω o μ (fun u => h u (f u))) :
    Lift ω o μ (fun u => (xs u).flatMap (h u)) := by
  obtain ⟨F, hF, hxs⟩ := hx
  have e : (fun u => (xs u).flatMap (h u)) = fun u => F.flatMap (fun f => h u (f u)) := by
    funext u
    rw [hxs u, List.flatMap_map]
  rw [e]
  exact lift_flatMap F (fun f u => h u (f u)) (fun f hf => hh f (hF f hf))

theorem lift_map {b b' : Bool} {xs : ℝ → List (Term L b)} (hx : Lift ω o μ xs)
    (G : ℝ → Term L b → Term L b') (hG : ∀ f, Good ω o μ f → Good ω o μ (fun u => G u (f u))) :
    Lift ω o μ (fun u => (xs u).map (G u)) := by
  obtain ⟨F, hF, hxs⟩ := hx
  refine ⟨F.map (fun f u => G u (f u)), fun g hg => ?_, fun u => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact hG f (hF f hf)
  · show (xs u).map (G u) = _
    rw [hxs u, List.map_map, List.map_map]
    rfl

theorem lift_filter {b : Bool} {xs : ℝ → List (Term L b)} (hx : Lift ω o μ xs)
    (p : Term L b → Bool) (hp : ∀ f, Good ω o μ f → ∀ u, p (f u) = p (f 0)) :
    Lift ω o μ (fun u => (xs u).filter p) := by
  obtain ⟨F, hF, hxs⟩ := hx
  refine ⟨F.filter (fun f => p (f 0)), fun f hf => hF f (List.mem_filter.mp hf).1, fun u => ?_⟩
  show (xs u).filter p = _
  rw [hxs u, List.filter_map]
  congr 1
  exact List.filter_congr fun f hf => hp f (hF f hf) u

theorem lift_children {g : ℝ → Generator L} (hg : Good ω o μ g) {xs : ℝ → List (Regular L)}
    (hx : Lift ω o μ xs) : Lift ω o μ (fun u => children (g u) (xs u)) := by
  dsimp only [children]
  refine lift_flatMap_lift hx _ fun f hf => ?_
  by_cases hj : Joins (g 0).visit (f 0).visit
  · have e : (fun u => if Joins (g u).visit (f u).visit then [bracket (g u) (f u)] else []) =
        fun u => [bracket (g u) (f u)] := by
      funext u
      have hj' : Joins (g u).visit (f u).visit := by rw [hg.visit u, hf.visit u]; exact hj
      exact ite_eq_left hj'
    rw [e]
    exact lift_single (good_bracket hg hf hj)
  · have e : (fun u => if Joins (g u).visit (f u).visit then [bracket (g u) (f u)] else []) =
        fun _ => [] := by
      funext u
      have hj' : ¬ Joins (g u).visit (f u).visit := by rw [hg.visit u, hf.visit u]; exact hj
      exact ite_eq_right hj'
    rw [e]
    exact lift_nil

theorem lift_layer {gs : ℝ → List (Generator L)} (hgs : Lift ω o μ gs)
    {xs : ℝ → List (Regular L)} (hx : Lift ω o μ xs) (p : ℕ) :
    Lift ω o μ (fun u => layer (gs u) (xs u) p) := by
  induction p with
  | zero => exact hx
  | succ p ih =>
    show Lift ω o μ (fun u => (gs u).flatMap fun g => children g (layer (gs u) (xs u) p))
    exact lift_flatMap_lift hgs _ fun f hf => lift_children hf ih

theorem lift_correction {gs : ℝ → List (Generator L)} (hgs : Lift ω o μ gs)
    {off ord : ℝ → List (Regular L)} (hoff : Lift ω o μ off) (hord : Lift ω o μ ord) (k : ℕ) :
    Lift ω o μ (fun u => correction (gs u) (off u) (ord u) k) :=
  lift_append (lift_map (lift_layer hgs hoff _) (fun _ => scale _) fun _ hf => good_scale _ hf)
    (lift_map (lift_layer hgs hord _) (fun _ => scale _) fun _ hf => good_scale _ hf)

theorem lift_finiteWords (N : ℕ) {f : ℝ → ℕ → List (Regular L)}
    (hf : ∀ k, Lift ω o μ (fun u => f u k)) : Lift ω o μ (fun u => finiteWords N (f u)) :=
  lift_flatMap (List.range N) (fun k u => f u k) fun k _ => hf k

/-! ## 5. The induction over `Prefix.run` -/

/-- **One stage of the prefix along the line.** -/
theorem lift_advance (hω : Line ω) (χ : Cutoff) (n : Numerics) (o : ℤ) (j : ℕ) {N : ℕ}
    {S : ℝ → State L N} (hr : Lift ω o μ (fun u => (S u).regular))
    (hd : Lift ω o μ (fun u => (S u).diagonal)) :
    Lift ω o μ (fun u => (advance χ n (ω u) o j (S u)).regular) ∧
      Lift ω o μ (fun u => (advance χ n (ω u) o j (S u)).diagonal) := by
  have hsel : ∀ f : ℝ → Regular L, Good ω o μ f → ∀ u, select j (f u) = select j (f 0) := by
    intro f hf u
    simp only [select, hf.deg u]
  have hnsel : ∀ f : ℝ → Regular L, Good ω o μ f → ∀ u,
      (fun x => !select j x) (f u) = (fun x => !select j x) (f 0) := by
    intro f hf u
    simp only [select, hf.deg u]
  have hch := lift_filter hr (select j) hsel
  have hca := lift_filter hr (fun x => !select j x) hnsel
  have hds := lift_append hd (lift_map hch (fun _ => diagonalPart) fun _ hf => good_diag hf)
  have hoff := lift_map hch (fun _ => offPart) fun _ hf => good_off hf
  have hgs := lift_map hoff (fun u => invert χ n (ω u) o) fun _ hf => good_invert hω χ n o hf
  refine ⟨?_, hds⟩
  show Lift ω o μ (fun u => (S u).regular.filter (fun x => !select j x) ++
    finiteWords N (correction ((((S u).regular.filter (select j)).map offPart).map
      (invert χ n (ω u) o)) (((S u).regular.filter (select j)).map offPart)
      (((S u).diagonal ++ ((S u).regular.filter (select j)).map diagonalPart) ++
        (S u).regular.filter (fun x => !select j x))))
  exact lift_append hca (lift_finiteWords N fun k => lift_correction hgs hoff (lift_append hds hca) k)

/-- **The induction over `Prefix.run`**: at every stage the regular and the diagonal lists along
the line are evaluations of fixed lists of `Good` families. -/
theorem lift_run (hω : Line ω) (χ : Cutoff) (n : Numerics) (N : ℕ) (μ : ℤ → Bool) (γ : ℝ)
    (o : ℤ) (L : ℕ) (k : ℕ) :
    Lift ω o μ (fun u => (run χ n N μ γ (ω u) o L k).regular) ∧
      Lift ω o μ (fun u => (run χ n N μ γ (ω u) o L k).diagonal) := by
  induction k with
  | zero =>
    refine ⟨?_, lift_nil⟩
    show Lift ω o μ (fun u => (leaves γ (ω u) o L).filter (fun x => μ (o + x.visit.lo)))
    refine ⟨(List.ofFn (fun i : Fin L => fun u => leaf γ (ω u) o i)).filter
      (fun f => μ (o + (f 0).visit.lo)), fun f hf => ?_, fun u => ?_⟩
    · obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
      rw [List.mem_ofFn] at hf1
      obtain ⟨i, rfl⟩ := hf1
      exact good_leaf hω γ o i hf2
    · have e : leaves γ (ω u) o L =
          (List.ofFn (fun i : Fin L => fun u => leaf γ (ω u) o i)).map (fun f => f u) := by
        simp only [leaves, List.map_ofFn]
        rfl
      show (leaves γ (ω u) o L).filter (fun x => μ (o + x.visit.lo)) = _
      rw [e, List.filter_map]
      congr 1
      refine List.filter_congr fun f hf => ?_
      rw [List.mem_ofFn] at hf
      obtain ⟨i, rfl⟩ := hf
      rfl
  | succ k ih => exact lift_advance hω χ n o (k + 1) ih.1 ih.2

theorem lift_get {b : Bool} {xs : ℝ → List (Term L b)} (h : Lift ω o μ xs) (k : ℕ)
    (hk : ∀ u, k < (xs u).length) :
    ∃ f : ℝ → Term L b, Good ω o μ f ∧ ∀ u, (xs u)[k]'(hk u) = f u := by
  obtain ⟨F, hF, hxs⟩ := h
  have hkF : k < F.length := by
    have := hk 0
    rw [hxs 0, List.length_map] at this
    exact this
  refine ⟨F[k], hF _ (List.getElem_mem hkF), fun u => ?_⟩
  simp only [hxs u, List.getElem_map]

/-! ## 6. The atoms of the canonical start -/

theorem re_value_diag {b : Bool} (x : Term L b) (w : Config L) :
    (x.value w w).re = if w = w + x.flip then x.row w else 0 := by
  simp only [Term.value, GraphRotation.op]
  split_ifs <;> simp

theorem contDiff_value {b : Bool} {f : ℝ → Term L b} (hf : Good ω o μ f) (w : Config L) :
    ContDiff ℝ 1 (fun u => ((f u).value w w).re) := by
  by_cases h : w = w + (f 0).flip
  · have e : (fun u => ((f u).value w w).re) = fun u => (f u).row w := by
      funext u
      rw [re_value_diag, hf.flip u]
      exact ite_eq_left h
    rw [e]
    exact hf.smooth w
  · have e : (fun u => ((f u).value w w).re) = fun _ => 0 := by
      funext u
      rw [re_value_diag, hf.flip u]
      exact ite_eq_right h
    rw [e]
    exact contDiff_const

/-- **Every prefix atom of the canonical start at the mask `μ` is a `Good` family.** -/
theorem good_posTermYm (hω : Line ω) (P : PX.Params) (nm : Numerics) (μ : ℤ → Bool) (o : ℤ)
    (L : ℕ) (i : I1ZDefs.PosIdxR (PX.FC.sOutYm P μ o L)) :
    ∃ f : ℝ → Regular L, Good ω o μ f ∧ ∀ u, PX.FC.posTermYm P nm μ (ω u) o L i = f u := by
  obtain ⟨-, hd⟩ := lift_run hω P.χ nm (PX.SB.K P) μ P.γ o L (PX.SB.K P)
  have hk : ∀ u, i.1.val < (PX.FC.outYm P nm μ (ω u) o L).diagonal.length := fun u =>
    (Fin.cast (PX.FC.outRelYm P nm μ (ω u) o L).diag.length.symm i.1).isLt
  obtain ⟨f, hf, hfu⟩ := lift_get hd i.1.val hk
  exact ⟨f, hf, fun u => (List.get_eq_getElem ..).trans (hfu u)⟩

/-- **The prefix part of the reference energy of the canonical start is `C¹` along every line.** -/
theorem contDiff_prefE (hω : Line ω) (P : PX.Params) (nm : Numerics) (μ : ℤ → Bool) (o : ℤ)
    (L : ℕ) (w : Config L) : ContDiff ℝ 1 (fun u => QUT1Zero.prefE P nm μ (ω u) o L w) := by
  unfold QUT1Zero.prefE
  refine ContDiff.sum fun p _ => ?_
  obtain ⟨f, hf, hfu⟩ := good_posTermYm hω P nm μ o L p.1
  have e : (fun u => ((PX.FC.posTermYm P nm μ (ω u) o L p.1).value w w).re) =
      fun u => ((f u).value w w).re := by
    funext u
    rw [hfu u]
  rw [e]
  exact contDiff_value hf w

/-- **The prefix part does not move along a line that moves only the field of a soft site.** -/
theorem prefE_still (hω : Line ω) (P : PX.Params) (nm : Numerics) (μ : ℤ → Bool) (o : ℤ)
    (L : ℕ) (w : Config L) {y₀ : ℤ} (hy : μ y₀ = false) (hf : OnlyField ω y₀) (u : ℝ) :
    QUT1Zero.prefE P nm μ (ω u) o L w = QUT1Zero.prefE P nm μ (ω 0) o L w := by
  unfold QUT1Zero.prefE
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨f, hf', hfu⟩ := good_posTermYm hω P nm μ o L p.1
  rw [hfu u, hfu 0, re_value_diag, re_value_diag, hf'.flip u, hf'.still y₀ hy hf u w]


/-! ## 7. The pivot line of a row: `prefD` is `C¹`, Lipschitz on segments, constant at a soft pivot -/

section Pivot
open QPT1Price QPRLT1 QUT1Zero

theorem transverse_ofBox_mem (e : CD.Key) (x : coords e → ℝ) {y : ℤ} (hy : y ∈ CD.box e) :
    transverse (ofBox e x) y = x ⟨(y, 1), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩ := by
  have h := QPDRA.rd_ofBox e x ⟨(y, 1), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩
  simpa [QPT2Moment.rd] using h

theorem transverse_ofBox_not_mem (e : CD.Key) (x : coords e → ℝ) {y : ℤ} (hy : y ∉ CD.box e) :
    transverse (ofBox e x) y = 1 := by
  simp [transverse, ofBox, QPT2Cat.ofSample, hy]

theorem transverse_line (e : CD.Key) (z : coords e → ℝ) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (t : ℝ) (y : ℤ) :
    transverse (ofBox e (Function.update z (kOf e d hd) t)) y =
      transverse (ofBox e (Function.update z (kOf e d hd) 0)) y := by
  by_cases hy : y ∈ CD.box e
  · rw [transverse_ofBox_mem e _ hy, transverse_ofBox_mem e _ hy]
    have hne : (⟨(y, 1), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩ : coords e) ≠
        kOf e d hd := fun heq => by
      have := congrArg (fun k : coords e => k.1.2) heq
      simp [kOf] at this
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
  · rw [transverse_ofBox_not_mem e _ hy, transverse_ofBox_not_mem e _ hy]

/-- **The pivot line of a field coordinate is a `Line`.** -/
theorem line_pivot (e : CD.Key) (z : coords e → ℝ) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) :
    Line (fun u => ofBox e (Function.update z (kOf e d hd) u)) where
  tr u y := transverse_line e z d hd u y
  fd y := by
    have e1 : (fun u => field (ofBox e (Function.update z (kOf e d hd) u)) y) =
        fun u => if y = ((d : ℕ) : ℤ) then u
          else field (ofBox e (Function.update z (kOf e d hd) 0)) y :=
      funext fun u => field_line e z d hd u y
    rw [e1]
    by_cases h : y = ((d : ℕ) : ℤ)
    · have e2 : (fun u : ℝ => if y = ((d : ℕ) : ℤ) then u
          else field (ofBox e (Function.update z (kOf e d hd) 0)) y) = fun u => u :=
        funext fun u => ite_eq_left h
      rw [e2]
      exact contDiff_id
    · have e2 : (fun u : ℝ => if y = ((d : ℕ) : ℤ) then u
          else field (ofBox e (Function.update z (kOf e d hd) 0)) y) =
          fun _ => field (ofBox e (Function.update z (kOf e d hd) 0)) y :=
        funext fun u => ite_eq_right h
      rw [e2]
      exact contDiff_const
  bd y := by
    have e1 : (fun u => bond (ofBox e (Function.update z (kOf e d hd) u)) y) =
        fun _ => bond (ofBox e (Function.update z (kOf e d hd) 0)) y :=
      funext fun u => bond_line e z d hd u y
    rw [e1]
    exact contDiff_const

/-- The pivot line moves only the field of the pivot. -/
theorem onlyField_pivot (e : CD.Key) (z : coords e → ℝ) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) :
    OnlyField (fun u => ofBox e (Function.update z (kOf e d hd) u)) ((d : ℕ) : ℤ) :=
  ⟨fun u y hy => (field_line e z d hd u y).trans (ite_eq_right hy), fun u y => bond_line e z d hd u y⟩

variable (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **The prefix part of a first-clock row value is `C¹` along the pivot line** (every `z`). -/
theorem contDiff_prefD_line (z : coords e → ℝ) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) :
    ContDiff ℝ 1 (fun u => prefD F γ L e r (Function.update z (kOf e d hd) u)) := by
  have hω := line_pivot e z d hd
  show ContDiff ℝ 1 (fun u =>
    prefE (F.P γ) (F.n γ) (maskL e r) (ofBox e (Function.update z (kOf e d hd) u)) 0 L
        (labL r.2.2.1) -
      prefE (F.P γ) (F.n γ) (maskL e r) (ofBox e (Function.update z (kOf e d hd) u)) 0 L
        (labL r.2.2.2))
  exact (contDiff_prefE hω _ _ _ _ _ _).sub (contDiff_prefE hω _ _ _ _ _ _)

/-- **`lip` for the prefix part**: Lipschitz on every segment, every `z` (no domain condition). -/
theorem prefLine_lip (z : coords e → ℝ) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (s t : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun u => prefD F γ L e r (Function.update z (kOf e d hd) u)) (uIcc s t) :=
  (contDiff_prefD_line F γ L e r z d hd).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_uIcc s t) isCompact_uIcc

/-- **At a soft pivot the prefix part does not move**: if the pivot `d ∈ Q` is not in the row's
hard set `μ_Q`, no prefix record reads `h_d`. -/
theorem prefD_line_soft (z : coords e → ℝ) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (hdQ : ((d : ℕ) : ℤ) ∈ QPT1Def.resBox e) (hsoft : ((d : ℕ) : ℤ) ∉ r.2.1) (u : ℝ) :
    prefD F γ L e r (Function.update z (kOf e d hd) u) =
      prefD F γ L e r (Function.update z (kOf e d hd) 0) := by
  have hω := line_pivot e z d hd
  have hf := onlyField_pivot e z d hd
  have hy : maskL e r ((d : ℕ) : ℤ) = false := by
    simp [maskL, hsoft, hdQ]
  show prefE (F.P γ) (F.n γ) (maskL e r) (ofBox e (Function.update z (kOf e d hd) u)) 0 L
        (labL r.2.2.1) -
      prefE (F.P γ) (F.n γ) (maskL e r) (ofBox e (Function.update z (kOf e d hd) u)) 0 L
        (labL r.2.2.2) =
    prefE (F.P γ) (F.n γ) (maskL e r) (ofBox e (Function.update z (kOf e d hd) 0)) 0 L
        (labL r.2.2.1) -
      prefE (F.P γ) (F.n γ) (maskL e r) (ofBox e (Function.update z (kOf e d hd) 0)) 0 L
        (labL r.2.2.2)
  have h1 := prefE_still hω (F.P γ) (F.n γ) (maskL e r) 0 L (labL r.2.2.1)
    (y₀ := ((d : ℕ) : ℤ)) (by simpa using hy) (by simpa using hf) u
  have h2 := prefE_still hω (F.P γ) (F.n γ) (maskL e r) 0 L (labL r.2.2.2)
    (y₀ := ((d : ℕ) : ℤ)) (by simpa using hy) (by simpa using hf) u
  rw [h1, h2]

theorem deriv_prefD_soft (z : coords e → ℝ) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (hdQ : ((d : ℕ) : ℤ) ∈ QPT1Def.resBox e) (hsoft : ((d : ℕ) : ℤ) ∉ r.2.1) (s : ℝ) :
    deriv (fun u => prefD F γ L e r (Function.update z (kOf e d hd) u)) s = 0 := by
  have e1 : (fun u => prefD F γ L e r (Function.update z (kOf e d hd) u)) =
      fun _ => prefD F γ L e r (Function.update z (kOf e d hd) 0) :=
    funext fun u => prefD_line_soft F γ L e r z d hd hdQ hsoft u
  rw [e1, deriv_const]

end Pivot

end QUPreLine
