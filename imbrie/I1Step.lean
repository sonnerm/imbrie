import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# I1Step: the counting core of the rewritten steps 09 (c) and 17 of `radial_envelope.md`

Paper statements (line numbers at commit `a929821`):
* `i1_bounds.md` 6.3, "09 (rule)" (c2), (c3) = **(67″)**, l.1170–1184, proof l.1199–1227; Notation
  l.1153–1162; the counterexample to the first version l.1141–1151 (`judge_ext_i1_iso2.md` F2).
  It is BW's (67), `radial_envelope.md` 09, l.154.
* `i1_bounds.md` 6.4, **(68)** with the bond halo l.1263–1265 and "17 (rule)" = **(70′)**, l.1276–1279,
  proof l.1281–1308. It is BW's (68), (70), `radial_envelope.md` 17, l.312–316.
* `i1_repairs.md` item 2 (l.43–46); `envelope_delta_audit.md` 4.1, l.390–398.

## The model
A chain of blocks indexed by `ℤ`; block `i` carries the coordinates `h_i, Γ_i, J_i`, so the bond
`(i, i+1)` belongs to block `i`. A **roster** (`Roster ι X`) is a finite family `ι` of raw items over
coordinates `X` (`blk x` the block of `x`). An item `β` is a bare site term (`Kind.site i`, support
`{i}`, coordinate in block `i`), a bare bond (`Kind.bond i`, support `{i, i+1}`, coordinate in block
`i`), or a positive atom / pending name of grade `p ≥ 1` (`Kind.graded p`) with support `Y β` (sites)
and box `[lo β, hi β]` (blocks) such that (W10, as 6.3 Notation uses it): the box has at most `C_♯ p`
blocks (`box_len`), every site `y ∈ Y β` has its own block or its left neighbour's block in the box
(`box_cover`), and `∂_x β ≠ 0` only for `x` in the box (`box_dep`). `nrm β x = ‖∂_x β‖`.
`R.Pi x p` is the pointed sum `Π_x(p)` and `R.tail x t = Σ_{p ≥ t} Π_x(p)`, written as a sum over the
items of grade `≥ t`; `tail_eq_tsum` identifies it with `∑' k, Π_x(max 1 ⌈t⌉ + k)`, the form consumed
by `I1G1` (`ordinary_upper`, `two_tail_le_rpow`, `G1c_cancel`).

A difference `F = 𝔈_t(z) − 𝔈_t(z′)` enters through `Change R S⁰ con D`: `D x = ∂_x F` at the sample,
`con β x` the contribution of the raw item `β`, with
* `bound`: `|D x| ≤ Σ_β con β x` (the decomposition of `𝔈_t` by SP′, each raw item once; for an item
  of `ℛ_1(C)` the contribution is `2‖∂_x β‖` if the label or context of `C` differs, else `0`);
* `con_le`: `con β x ≤ 2‖∂_x β‖` (the table lemmas, at `z` and at `z′`);
* `con_supp`: `con β x ≠ 0` only if `Y β` meets `S⁰` (Lemma P and (c1); SP′ (iii) with `K_C ⊂ S⁰`;
  step 1 of 6.3 for the bare items).
These three are what the paper supplies (IB 6.2, 6.3 steps 1 and 2 up to the thresholds); they are
hypotheses here. What is proved is the part where the two readers found the errors: which items
survive at a coordinate, and with which threshold.

## Statements
* `step09` = (67″) (c3): for `blk x ∉ S* = halo S⁰` and `d ≤ d(x, S⁰)`,
  `|∂_x F| ≤ 2 Σ_{p ≥ max(1, d/C_♯)} Π_x(p)`.
  `step09_tsum`: the form `2 ∑' k, Π_x(max 1 ⌈d/C_♯⌉ + k)`.
* `step17` = (70′): under (68) with the halo (`d(Q_B, halo S⁰_{≠B}) ≥ d_* m > 0`), for `blk x ∈ Q_B`,
  `|∂_x G_B| ≤ 2 Σ_{p ≥ τ m} Π_x(p)`, `τ = min(1, d_*/C_♯)`; the alternative "`β` reads `B`, hence
  `p_β > m`" is Lemma F′ and is a clause of `ChangeAt.con_supp`. `step17_tsum`: the consumer form.

## A wording finding (IB 6.3 Notation, l.1157–1158)
"`Q(β)` is an interval of blocks that contains every block `i` with `i ∈ Y_β` or `i + 1 ∈ Y_β`" is false
as written for the prefix names of the next sentence (box `[a−1, b]`, support `[a−1, b+1]`): the
blocks `b+1` (`∈ Y_β`) and `a−2` (`a−1 ∈ Y_β`) are not in the box. What both proofs use, and what
`box_cover` states, is: for every site `y ∈ Y_β` the box contains the block `y` or the block `y − 1`.
No bound changes.
-/

set_option autoImplicit false

namespace I1Step

/-- The kind of a raw item: a bare site term `h_i Z_i`, a bare bond `J_i Z_i Z_{i+1}`, or a positive
atom / pending name of grade `p`. -/
inductive Kind
  | site (i : ℤ)
  | bond (i : ℤ)
  | graded (p : ℕ)
  deriving DecidableEq

/-- The weight of an item in the tail at threshold `t`: `v` if it is graded with `t ≤ p`, else `0`. -/
noncomputable def Kind.tw (t v : ℝ) : Kind → ℝ
  | Kind.graded p => if t ≤ (p : ℝ) then v else 0
  | _ => 0

theorem Kind.tw_nonneg {t v : ℝ} (hv : 0 ≤ v) (k : Kind) : 0 ≤ k.tw t v := by
  cases k with
  | site i => simp [Kind.tw]
  | bond i => simp [Kind.tw]
  | graded p =>
      simp only [Kind.tw]
      split_ifs
      · exact hv
      · exact le_rfl

/-- The bond halo `S* = S⁰ ∪ {i : i + 1 ∈ S⁰}` (block `i` carries the bond `(i, i+1)`). -/
def halo (S : Set ℤ) : Set ℤ := S ∪ {i | i + 1 ∈ S}

theorem subset_halo (S : Set ℤ) : S ⊆ halo S := Set.subset_union_left

theorem pred_mem_halo {S : Set ℤ} {y : ℤ} (h : y ∈ S) : y - 1 ∈ halo S :=
  Or.inr (by show y - 1 + 1 ∈ S; rwa [sub_add_cancel])

/-- A finite family of raw items on the chain, with the locality facts of W10. -/
structure Roster (ι X : Type*) where
  /-- the block of a coordinate -/
  blk : X → ℤ
  kind : ι → Kind
  /-- the support (sites) -/
  Y : ι → Set ℤ
  /-- the box `Q(β)` is the interval of blocks `[lo, hi]` -/
  lo : ι → ℤ
  hi : ι → ℤ
  /-- `‖∂_x β‖` -/
  nrm : ι → X → ℝ
  /-- `C_♯` -/
  C : ℝ
  C_pos : 0 < C
  nrm_nonneg : ∀ β x, 0 ≤ nrm β x
  site_Y : ∀ β i, kind β = Kind.site i → Y β ⊆ {i}
  bond_Y : ∀ β i, kind β = Kind.bond i → Y β ⊆ {i, i + 1}
  site_dep : ∀ β i x, kind β = Kind.site i → nrm β x ≠ 0 → blk x = i
  bond_dep : ∀ β i x, kind β = Kind.bond i → nrm β x ≠ 0 → blk x = i
  grade_pos : ∀ β p, kind β = Kind.graded p → 1 ≤ p
  box_len : ∀ β p, kind β = Kind.graded p → ((hi β - lo β + 1 : ℤ) : ℝ) ≤ C * p
  box_cover : ∀ β p, kind β = Kind.graded p → ∀ y ∈ Y β,
    (lo β ≤ y ∧ y ≤ hi β) ∨ (lo β ≤ y - 1 ∧ y - 1 ≤ hi β)
  box_dep : ∀ β p x, kind β = Kind.graded p → nrm β x ≠ 0 → lo β ≤ blk x ∧ blk x ≤ hi β

variable {ι X : Type*} [Fintype ι]

/-- The pointed sum `Π_x(p)`. -/
noncomputable def Roster.Pi (R : Roster ι X) (x : X) (p : ℕ) : ℝ :=
  ∑ β, if R.kind β = Kind.graded p then R.nrm β x else 0

/-- `Σ_{p ≥ t} Π_x(p)`, as a sum over the items of grade `≥ t`. -/
noncomputable def Roster.tail (R : Roster ι X) (x : X) (t : ℝ) : ℝ :=
  ∑ β, (R.kind β).tw t (R.nrm β x)

/-- What the paper supplies for `F = 𝔈_t(z) − 𝔈_t(z′)` (step 09): see the header. -/
structure Change (R : Roster ι X) (S0 : Set ℤ) (con : ι → X → ℝ) (D : X → ℝ) : Prop where
  con_le : ∀ β x, con β x ≤ 2 * R.nrm β x
  con_supp : ∀ β x, con β x ≠ 0 → ∃ y ∈ R.Y β, y ∈ S0
  bound : ∀ x, |D x| ≤ ∑ β, con β x

/-- What the paper supplies for `G_B = F − F_B^{birth}` (step 17): an item contributes only if it reads
`B` (then `p_β > m`, Lemma F′) or its support meets `S⁰_{≠B}`. -/
structure ChangeAt (R : Roster ι X) (S0 : Set ℤ) (m : ℕ) (con : ι → X → ℝ) (D : X → ℝ) : Prop where
  con_le : ∀ β x, con β x ≤ 2 * R.nrm β x
  con_supp : ∀ β x, con β x ≠ 0 →
    (∃ p, R.kind β = Kind.graded p ∧ m < p) ∨ ∃ y ∈ R.Y β, y ∈ S0
  bound : ∀ x, |D x| ≤ ∑ β, con β x

theorem core (R : Roster ι X) {con : ι → X → ℝ} {D : X → ℝ} {x : X} {t : ℝ}
    (hb : |D x| ≤ ∑ β, con β x) (hc : ∀ β, con β x ≤ 2 * (R.kind β).tw t (R.nrm β x)) :
    |D x| ≤ 2 * R.tail x t := by
  unfold Roster.tail
  rw [Finset.mul_sum]
  exact hb.trans (Finset.sum_le_sum (fun β _ => hc β))

/-! ## Step 09: (67″) -/

/-- One item at a coordinate, step 09: a graded item that contributes has `p ≥ max(1, d/C_♯)`. -/
private theorem item09 (R : Roster ι X) {S0 : Set ℤ} {con : ι → X → ℝ} {D : X → ℝ}
    (h : Change R S0 con D) {x : X} {d : ℝ}
    (hd : ∀ s ∈ S0, d ≤ |((R.blk x - s : ℤ) : ℝ)|) (β : ι)
    (hbare : (∀ p, R.kind β ≠ Kind.graded p) → con β x ≤ 0) :
    con β x ≤ 2 * (R.kind β).tw (max 1 (d / R.C)) (R.nrm β x) := by
  have hn := R.nrm_nonneg β x
  have hw : 0 ≤ 2 * (R.kind β).tw (max 1 (d / R.C)) (R.nrm β x) :=
    mul_nonneg zero_le_two (Kind.tw_nonneg hn _)
  by_cases hc0 : con β x = 0
  · rw [hc0]; exact hw
  by_cases hn0 : R.nrm β x = 0
  · have := h.con_le β x
    rw [hn0] at this
    linarith
  obtain ⟨y, hyY, hyS⟩ := h.con_supp β x hc0
  cases hk : R.kind β with
  | site i => exact (hbare (fun p hp => by rw [hk] at hp; cases hp)).trans (by rw [hk] at hw; exact hw)
  | bond i => exact (hbare (fun p hp => by rw [hk] at hp; cases hp)).trans (by rw [hk] at hw; exact hw)
  | graded p =>
      have hp := R.grade_pos β p hk
      obtain ⟨hlo, hhi⟩ := R.box_dep β p x hk hn0
      have hlen := R.box_len β p hk
      have hdist : |((R.blk x - y : ℤ) : ℝ)| ≤ ((R.hi β - R.lo β + 1 : ℤ) : ℝ) := by
        have : |R.blk x - y| ≤ R.hi β - R.lo β + 1 := by
          rcases R.box_cover β p hk y hyY with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      have hthr : max 1 (d / R.C) ≤ (p : ℝ) := by
        refine max_le (by exact_mod_cast hp) ?_
        rw [div_le_iff₀ R.C_pos]
        calc d ≤ |((R.blk x - y : ℤ) : ℝ)| := hd y hyS
          _ ≤ ((R.hi β - R.lo β + 1 : ℤ) : ℝ) := hdist
          _ ≤ R.C * p := hlen
          _ = p * R.C := mul_comm _ _
      simp only [Kind.tw, hthr, ↓reduceIte]
      exact h.con_le β x

omit [Fintype ι] in
/-- A bare item does not contribute at a coordinate whose block is outside the halo. -/
private theorem bare_zero (R : Roster ι X) {S0 : Set ℤ} {con : ι → X → ℝ}
    (hle : ∀ β x, con β x ≤ 2 * R.nrm β x)
    (hsupp : ∀ β, (∀ p, R.kind β ≠ Kind.graded p) → ∀ x, con β x ≠ 0 → ∃ y ∈ R.Y β, y ∈ S0)
    {x : X} (hx : R.blk x ∉ halo S0) (β : ι) (hb : ∀ p, R.kind β ≠ Kind.graded p) :
    con β x ≤ 0 := by
  by_contra hpos
  have hc0 : con β x ≠ 0 := fun h0 => hpos (le_of_eq h0)
  have hn0 : R.nrm β x ≠ 0 := by
    intro h0
    have := hle β x
    rw [h0] at this
    exact hpos (by linarith)
  obtain ⟨y, hyY, hyS⟩ := hsupp β hb x hc0
  cases hk : R.kind β with
  | site i =>
      have hbx := R.site_dep β i x hk hn0
      have hy : y = i := by simpa using R.site_Y β i hk hyY
      exact hx (Or.inl (by rw [hbx, ← hy]; exact hyS))
  | bond i =>
      have hbx := R.bond_dep β i x hk hn0
      have hy : y = i ∨ y = i + 1 := by simpa using R.bond_Y β i hk hyY
      rcases hy with hy | hy
      · exact hx (Or.inl (by rw [hbx, ← hy]; exact hyS))
      · exact hx (Or.inr (by show R.blk x + 1 ∈ S0; rw [hbx, ← hy]; exact hyS))
  | graded p => exact hb p hk

/-- **(67″) (c3)** (`i1_bounds.md` 6.3, l.1181–1182): for a coordinate whose block is outside
`S* = halo S⁰`, and `d ≤ d(x, S⁰)`: `|∂_x F| ≤ 2 Σ_{p ≥ max(1, d/C_♯)} Π_x(p)`. -/
theorem step09 (R : Roster ι X) {S0 : Set ℤ} {con : ι → X → ℝ} {D : X → ℝ}
    (h : Change R S0 con D) {x : X} (hx : R.blk x ∉ halo S0) {d : ℝ}
    (hd : ∀ s ∈ S0, d ≤ |((R.blk x - s : ℤ) : ℝ)|) :
    |D x| ≤ 2 * R.tail x (max 1 (d / R.C)) :=
  core R (h.bound x) (fun β => item09 R h hd β
    (bare_zero R h.con_le (fun β _ x hc => h.con_supp β x hc) hx β))

/-! ## Step 17: (70′) under (68) with the halo -/

/-- **(70′)** (`i1_bounds.md` 6.4, l.1276–1279). `h68` is (68) with its bond halo:
`d(Q_B, halo S⁰_{≠B}) ≥ d_* m`, and `d_* m > 0`. -/
theorem step17 (R : Roster ι X) {S0 QB : Set ℤ} {m : ℕ} {con : ι → X → ℝ} {D : X → ℝ}
    (h : ChangeAt R S0 m con D) {dstar : ℝ} (hpos : 0 < dstar * m)
    (h68 : ∀ q ∈ QB, ∀ s ∈ halo S0, dstar * m ≤ |((q - s : ℤ) : ℝ)|)
    {x : X} (hx : R.blk x ∈ QB) :
    |D x| ≤ 2 * R.tail x (min 1 (dstar / R.C) * m) := by
  have hxh : R.blk x ∉ halo S0 := by
    intro hmem
    have := h68 _ hx _ hmem
    simp at this
    linarith
  refine core R (h.bound x) (fun β => ?_)
  have hn := R.nrm_nonneg β x
  have hw : 0 ≤ 2 * (R.kind β).tw (min 1 (dstar / R.C) * m) (R.nrm β x) :=
    mul_nonneg zero_le_two (Kind.tw_nonneg hn _)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  by_cases hc0 : con β x = 0
  · rw [hc0]; exact hw
  by_cases hn0 : R.nrm β x = 0
  · have := h.con_le β x
    rw [hn0] at this
    linarith
  have hbz := bare_zero R h.con_le (S0 := S0)
    (fun β hb x hc => (h.con_supp β x hc).resolve_left (fun ⟨p, hp, _⟩ => hb p hp)) hxh β
  cases hk : R.kind β with
  | site i => exact (hbz (fun p hp => by rw [hk] at hp; cases hp)).trans (by rw [hk] at hw; exact hw)
  | bond i => exact (hbz (fun p hp => by rw [hk] at hp; cases hp)).trans (by rw [hk] at hw; exact hw)
  | graded p =>
      have hthr : min 1 (dstar / R.C) * m ≤ (p : ℝ) := by
        rcases h.con_supp β x hc0 with ⟨p', hp', hmp⟩ | ⟨y, hyY, hyS⟩
        · rw [hk] at hp'
          cases hp'
          have h1 : min 1 (dstar / R.C) * m ≤ 1 * m :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hm0
          have h2 : (m : ℝ) ≤ p := by exact_mod_cast hmp.le
          linarith
        · obtain ⟨hlo, hhi⟩ := R.box_dep β p x hk hn0
          have hlen := R.box_len β p hk
          obtain ⟨i, hi_h, hi_lo, hi_hi⟩ : ∃ i, i ∈ halo S0 ∧ R.lo β ≤ i ∧ i ≤ R.hi β := by
            rcases R.box_cover β p hk y hyY with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨y, subset_halo S0 hyS, h1, h2⟩
            · exact ⟨y - 1, pred_mem_halo hyS, h1, h2⟩
          have hdist : |((R.blk x - i : ℤ) : ℝ)| ≤ ((R.hi β - R.lo β + 1 : ℤ) : ℝ) := by
            have : |R.blk x - i| ≤ R.hi β - R.lo β + 1 := abs_le.mpr ⟨by omega, by omega⟩
            exact_mod_cast this
          have h1 : dstar * m ≤ R.C * p := (h68 _ hx _ hi_h).trans (hdist.trans hlen)
          have h2 : dstar / R.C * m ≤ p := by
            rw [div_mul_eq_mul_div, div_le_iff₀ R.C_pos]
            linarith
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0).trans h2
      simp only [Kind.tw, hthr, ↓reduceIte]
      exact h.con_le β x

/-! ## The tail as a series over grades -/

theorem tail_max_one (R : Roster ι X) (x : X) (t : ℝ) : R.tail x (max 1 t) = R.tail x t := by
  unfold Roster.tail
  refine Finset.sum_congr rfl (fun β _ => ?_)
  cases hk : R.kind β with
  | site i => rfl
  | bond i => rfl
  | graded p =>
      have hp : (1 : ℝ) ≤ p := by exact_mod_cast R.grade_pos β p hk
      simp only [Kind.tw, max_le_iff, hp, true_and]

omit [Fintype ι] in
private theorem tsum_tw (R : Roster ι X) (x : X) (t : ℝ) (β : ι) :
    ∑' k : ℕ, (if R.kind β = Kind.graded (max 1 ⌈t⌉₊ + k) then R.nrm β x else 0)
      = (R.kind β).tw t (R.nrm β x) := by
  cases hk : R.kind β with
  | site i => simp [Kind.tw]
  | bond i => simp [Kind.tw]
  | graded q =>
      have hq := R.grade_pos β q hk
      by_cases hN : max 1 ⌈t⌉₊ ≤ q
      · have htq : t ≤ (q : ℝ) :=
          (Nat.le_ceil t).trans (by exact_mod_cast (le_max_right 1 ⌈t⌉₊).trans hN)
        rw [tsum_eq_single (q - max 1 ⌈t⌉₊)]
        · have hq' : max 1 ⌈t⌉₊ + (q - max 1 ⌈t⌉₊) = q := by omega
          rw [hq']
          simp [Kind.tw, htq]
        · intro k hk'
          have hne : q ≠ max 1 ⌈t⌉₊ + k := by omega
          simp [hne]
      · have htq : ¬ t ≤ (q : ℝ) := by
          have h1 : q < ⌈t⌉₊ := by omega
          exact not_le.mpr (Nat.lt_ceil.mp h1)
        have hne : ∀ k, q ≠ max 1 ⌈t⌉₊ + k := fun k => by omega
        simp [Kind.tw, hne, htq]

/-- `Σ_{p ≥ t} Π_x(p) = ∑' k, Π_x(max 1 ⌈t⌉ + k)` (grades are integers `≥ 1`). -/
theorem tail_eq_tsum (R : Roster ι X) (x : X) (t : ℝ) :
    R.tail x t = ∑' k : ℕ, R.Pi x (max 1 ⌈t⌉₊ + k) := by
  unfold Roster.tail Roster.Pi
  rw [Summable.tsum_finsetSum]
  · exact Finset.sum_congr rfl (fun β _ => (tsum_tw R x t β).symm)
  · intro β _
    cases hk : R.kind β with
    | site i => simp
    | bond i => simp
    | graded q =>
        refine summable_of_ne_finset_zero (s := Finset.range (q + 1)) (fun k hk' => ?_)
        have hne : q ≠ max 1 ⌈t⌉₊ + k := by
          have := Finset.mem_range.not.mp hk'
          omega
        simp [hne]

/-- (67″) in the form consumed by `I1G1.ordinary_upper` and `I1G1.two_tail_le_rpow`. -/
theorem step09_tsum (R : Roster ι X) {S0 : Set ℤ} {con : ι → X → ℝ} {D : X → ℝ}
    (h : Change R S0 con D) {x : X} (hx : R.blk x ∉ halo S0) {d : ℝ}
    (hd : ∀ s ∈ S0, d ≤ |((R.blk x - s : ℤ) : ℝ)|) :
    |D x| ≤ 2 * ∑' k : ℕ, R.Pi x (max 1 ⌈d / R.C⌉₊ + k) := by
  rw [← tail_eq_tsum, ← tail_max_one]
  exact step09 R h hx hd

/-- (70′) in the form consumed by `I1G1.G1c_cancel` (`τ = min 1 (d_*/C_♯)`). -/
theorem step17_tsum (R : Roster ι X) {S0 QB : Set ℤ} {m : ℕ} {con : ι → X → ℝ} {D : X → ℝ}
    (h : ChangeAt R S0 m con D) {dstar : ℝ} (hpos : 0 < dstar * m)
    (h68 : ∀ q ∈ QB, ∀ s ∈ halo S0, dstar * m ≤ |((q - s : ℤ) : ℝ)|)
    {x : X} (hx : R.blk x ∈ QB) :
    |D x| ≤ 2 * ∑' k : ℕ, R.Pi x (max 1 ⌈min 1 (dstar / R.C) * m⌉₊ + k) := by
  rw [← tail_eq_tsum]
  exact step17 R h hpos h68 hx

end I1Step
