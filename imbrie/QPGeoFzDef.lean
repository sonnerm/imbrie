import imbrie.QPBXTCCertPL
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPBXTCCert

/-! # QPGeoFzDef · the frozen geometry `geo F γ : DRGeoP`

Round 1 of `QA_ROADMAP.md`, item 4 (M10; 2026-12-08). Log: `QP_GEOFZ_log.md`. New file; no existing file edited.

The four fields of `QPBXTCCertP.DRGeoP`, fixed. Everything is syntax of the class (`c.hist`, the row's window
and labels) and of the schedule `a` of `F.P γ`; nothing reads a sample or the volume `L` (the geometry is
quantified before `L` in `QPGateC.SelInputsC`).

* `S0 c h`: the AFFECTED SET of the row `h`: the changed sites `act h`, closed under "add the quantum interval
  of every birth before `h.t` whose guard meets the set" (`QU_PLAN_LINES.md` A4; a sample-free superset of DR's
  `S⁰`). `act_sub_S0`, `S0_sub_of_closed` (it is the least closed set), `affStep_mono`.
* `dS S x`: the distance of the site `x` to `S` (`0` if `S = ∅`); `dS_eq_zero`, `one_le_dS`, `le_dS`.
* **`distK c h (x, ch)`** (`G.dist`): `dS (S0 c h) x` on the field and transverse channels, and
  `min (dS … x) (dS … (x+1))` on the bond channel `ch = 2` (the bond `(x, 2)` couples `x` and `x + 1`).
  `distK_nonneg`, `distK_eq_zero_of_mem`, `distK_bond_halo` (D4: the bond channel of a halo site is at
  distance `0`), `one_le_distK_field` (… while its field channel is at distance `≥ 1`), `one_le_distK_of_pos`.
* `padK F γ k`, `boxU F γ b`: the UNCLIPPED birth box (the guard padded by the pad of `I1WRun.boxS` at PX clock
  `k + 1`); `bbox_sub_boxU`.
* **`safeK F γ d* c h b`** (`G.safe`, DR (9.1) = BW (68)): `b` is not superseded before `h.t`; `d* a_{b.k+1} > 0`;
  every site of `S0 c h` outside the quantum interval of `b` is at distance `≥ d* a_{b.k+1} + 1` from the
  unclipped box of `b`. `safeK_halo` (the paper's halo form).
* **`inertK F γ mI c h b`** (`G.inert`, geometric): the guard of `b` is at distance `≥ mI · a_{h.t+1}` from the
  row's window. `not_inertK_of_meets` (a birth whose guard meets the window is not inert).
* **`geo F γ`**: `⟨distK, 1, safeK F γ 2, inertK F γ 12⟩`; `geo_cg`.
* Non-vacuity: `ownOK_core_exA` (a core own-block witness that is `safe` at `geo F γ`), `inert_exA`
  (an inert birth), `readCov_exA`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat

namespace QPGeoFz

open QPBXTCCert QPBXTCCertP

/-! ## 1. The affected set of a row -/

/-- The sites of the quantum interval of a birth. -/
def qS (b : PX.FH.BirthRec) : Finset ℤ := Finset.Icc b.B.lo b.B.hi

/-- The sites of the guard of a birth. -/
def gS (b : PX.FH.BirthRec) : Finset ℤ := Finset.Icc b.S.lo b.S.hi

/-- The sites of the window of a row. -/
def win (h : KRow) : Finset ℤ := Finset.Icc h.I.lo h.I.hi

/-- One closure step: add the quantum interval of every birth before clock `t` whose guard meets `W`. -/
def affStep (c : T2Class) (t : ℕ) (W : Finset ℤ) : Finset ℤ :=
  W ∪ (c.hist.toFinset.filter fun b => b.k < t ∧ ¬ Disjoint (gS b) W).biUnion qS

/-- **The affected set** of the row `h` in the class `c`. -/
def S0 (c : T2Class) (h : KRow) : Finset ℤ := (affStep c h.t)^[c.hist.length] (act h)

theorem subset_affStep (c : T2Class) (t : ℕ) (W : Finset ℤ) : W ⊆ affStep c t W :=
  Finset.subset_union_left

theorem affStep_mono (c : T2Class) (t : ℕ) {W W' : Finset ℤ} (h : W ⊆ W') :
    affStep c t W ⊆ affStep c t W' := by
  intro x hx
  rcases Finset.mem_union.1 hx with hx | hx
  · exact Finset.mem_union_left _ (h hx)
  · obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.1 hb
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_filter.2 ⟨hb1, hb2, ?_⟩, hxb⟩)
    exact fun hd => hb3 (Finset.disjoint_of_subset_right h hd)

theorem subset_iterate (c : T2Class) (t : ℕ) (W : Finset ℤ) (n : ℕ) : W ⊆ (affStep c t)^[n] W := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_affStep c t _)

/-- The changed sites are affected. -/
theorem act_sub_S0 (c : T2Class) (h : KRow) : act h ⊆ S0 c h := subset_iterate c h.t _ _

/-- **`S0` lies in every closed set containing the changed sites.** -/
theorem S0_sub_of_closed {c : T2Class} {h : KRow} {W : Finset ℤ} (hact : act h ⊆ W)
    (hcl : affStep c h.t W ⊆ W) : S0 c h ⊆ W := by
  have key : ∀ n : ℕ, (affStep c h.t)^[n] (act h) ⊆ W := by
    intro n
    induction n with
    | zero => exact hact
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (affStep_mono c h.t ih).trans hcl
  exact key _

/-! ## 2. The distance -/

/-- The distance of the site `x` to the finite set `S` (`0` when `S` is empty). -/
def dS (S : Finset ℤ) (x : ℤ) : ℕ :=
  if h : S.Nonempty then S.inf' h (fun y => (x - y).natAbs) else 0

theorem dS_le {S : Finset ℤ} {x y : ℤ} (hy : y ∈ S) : dS S x ≤ (x - y).natAbs := by
  have hne : S.Nonempty := ⟨y, hy⟩
  simp only [dS, hne, ↓reduceDIte]
  exact Finset.inf'_le _ hy

theorem dS_eq_zero {S : Finset ℤ} {x : ℤ} (hx : x ∈ S) : dS S x = 0 := by
  have := dS_le (x := x) hx
  simpa using this

theorem le_dS {S : Finset ℤ} (hne : S.Nonempty) {x : ℤ} {m : ℕ}
    (h : ∀ y ∈ S, m ≤ (x - y).natAbs) : m ≤ dS S x := by
  simp only [dS, hne, ↓reduceDIte]
  exact (Finset.le_inf'_iff _ _).2 h

theorem one_le_dS {S : Finset ℤ} (hne : S.Nonempty) {x : ℤ} (hx : x ∉ S) : 1 ≤ dS S x :=
  le_dS hne fun y hy => by
    have : x ≠ y := fun e => hx (e ▸ hy)
    omega

/-- **The channel-aware distance of the coordinate `k = (site, channel)` to the affected set of `h`**
(`G.dist`). Channels `0` (field) and `1` (transverse) sit on the site; channel `2` is the bond between `x` and
`x + 1`. -/
def distK (c : T2Class) (h : KRow) (k : ℤ × Fin 3) : ℝ :=
  if k.2 = 2 then ((min (dS (S0 c h) k.1) (dS (S0 c h) (k.1 + 1)) : ℕ) : ℝ) else (dS (S0 c h) k.1 : ℝ)

theorem distK_nonneg (c : T2Class) (h : KRow) (k : ℤ × Fin 3) : 0 ≤ distK c h k := by
  unfold distK
  split_ifs <;> exact Nat.cast_nonneg _

/-- A coordinate on an affected site is at distance `0` (every channel). -/
theorem distK_eq_zero_of_mem {c : T2Class} {h : KRow} {x : ℤ} (hx : x ∈ S0 c h) (ch : Fin 3) :
    distK c h (x, ch) = 0 := by
  unfold distK
  split_ifs
  · simp [dS_eq_zero hx]
  · simp [dS_eq_zero hx]

/-- **D4, the bond halo**: the bond channel of a site whose right neighbour is affected is at distance `0`. -/
theorem distK_bond_halo {c : T2Class} {h : KRow} {x : ℤ} (hx : x + 1 ∈ S0 c h) :
    distK c h (x, 2) = 0 := by
  unfold distK
  simp [dS_eq_zero hx]

/-- … while the site channels of an unaffected site are at distance `≥ 1`. -/
theorem one_le_distK_site {c : T2Class} {h : KRow} {x : ℤ} (hne : (S0 c h).Nonempty)
    (hx : x ∉ S0 c h) {ch : Fin 3} (hch : ch ≠ 2) : 1 ≤ distK c h (x, ch) := by
  simp only [distK, hch, ↓reduceIte]
  exact_mod_cast one_le_dS hne hx

/-- The distance is integral: positive means `≥ 1`. -/
theorem one_le_distK_of_pos {c : T2Class} {h : KRow} {k : ℤ × Fin 3} (hk : 0 < distK c h k) :
    1 ≤ distK c h k := by
  unfold distK at hk ⊢
  split_ifs at hk ⊢
  · exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hk.ne')
  · exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hk.ne')

/-! ## 3. The unclipped birth box, `safe`, `inert` -/

section Geo
variable (F : RuleFam) (γ : ℝ)

/-- The pad of the birth box of a birth recorded at step `k` (the radius in `I1WRun.boxS` at PX clock
`k + 1`). -/
def padK (k : ℕ) : ℕ :=
  F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3)

/-- **The unclipped birth box**: the guard padded by `padK` (no cut to `Λ`). -/
def boxU (b : PX.FH.BirthRec) : Finset ℤ :=
  Finset.Icc (b.S.lo - padK F γ b.k) (b.S.hi + padK F γ b.k)

/-- **The birth box lies in the unclipped box**, unless the padded guard lies entirely to the left of `Λ`
(then the clip degenerates to the site `0`). -/
theorem bbox_sub_boxU (L : ℕ) (b : PX.FH.BirthRec) (h0 : 0 ≤ b.S.hi + padK F γ b.k) :
    QUBxRowsRef.bbox F γ L b.k b.S ⊆ boxU F γ b := by
  have e : I1WRun.boxS F.bp (F.P γ) 0 L (b.k + 1) b.S = boxOf 0 L b.S (padK F γ b.k) := rfl
  intro x hx
  unfold QUBxRowsRef.bbox at hx
  rw [e] at hx
  unfold boxU
  generalize padK F γ b.k = r at hx h0 ⊢
  have hle := b.S.le
  simp only [boxOf, absIv, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.pad,
    Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi,
    Finset.mem_Icc] at hx
  rw [Finset.mem_Icc]
  omega

/-- **The safe-pivot condition** (`G.safe`; DR (9.1) = BW (68)): (i) no later birth before the row's clock
overlaps the quantum interval of `b`; (ii) `d* m_b > 0`; (iii) every affected site outside the quantum interval
of `b` is at distance `≥ d* m_b + 1` from the unclipped box of `b` (`m_b = a_{b.k+1}`; the `+ 1` is the bond
halo). -/
def safeK (dstar : ℝ) (c : T2Class) (h : KRow) (b : PX.FH.BirthRec) : Prop :=
  (∀ b' ∈ c.hist, b.k < b'.k → b'.k < h.t → Disjoint (qS b') (qS b)) ∧
  0 < dstar * ((F.P γ).a (b.k + 1) : ℝ) ∧
  ∀ q ∈ boxU F γ b, ∀ y ∈ S0 c h \ qS b,
    dstar * ((F.P γ).a (b.k + 1) : ℝ) + 1 ≤ |((q - y : ℤ) : ℝ)|

/-- **The geometric inertness** (`G.inert`): every site of the guard of `b` is at distance `≥ mI · a_{h.t+1}`
from every site of the row's window. -/
def inertK (mI : ℝ) (_c : T2Class) (h : KRow) (b : PX.FH.BirthRec) : Prop :=
  ∀ q ∈ gS b, ∀ y ∈ win h, mI * ((F.P γ).a (h.t + 1) : ℝ) ≤ |((q - y : ℤ) : ℝ)|

/-- **The frozen geometry**: channel-aware distance to the affected set, `cg = 1`, safe pivots at `d* = 2`,
inertness at the margin `12 a_{h.t+1}`. -/
def geo : DRGeoP := ⟨distK, 1, safeK F γ 2, inertK F γ 12⟩

theorem geo_cg : (geo F γ).cg = 1 := rfl
variable {F γ}

/-- **The paper's halo form of (iii)**: a site `y` with `y` or `y + 1` affected outside `qS b` is at distance
`≥ d* m_b` from the unclipped box. -/
theorem safeK_halo {dstar : ℝ} {c : T2Class} {h : KRow} {b : PX.FH.BirthRec}
    (hs : safeK F γ dstar c h b) {q y : ℤ} (hq : q ∈ boxU F γ b)
    (hy : y ∈ S0 c h \ qS b ∨ y + 1 ∈ S0 c h \ qS b) :
    dstar * ((F.P γ).a (b.k + 1) : ℝ) ≤ |((q - y : ℤ) : ℝ)| := by
  rcases hy with hy | hy
  · linarith [hs.2.2 q hq y hy]
  · have h1 := hs.2.2 q hq (y + 1) hy
    have h2 : |((q - (y + 1) : ℤ) : ℝ)| ≤ |((q - y : ℤ) : ℝ)| + 1 := by
      push_cast
      have : (q : ℝ) - (y + 1) = (q - y) + (-1) := by ring
      rw [this]
      calc |(q : ℝ) - y + -1| ≤ |(q : ℝ) - y| + |(-1 : ℝ)| := abs_add_le _ _
        _ = |(q : ℝ) - y| + 1 := by norm_num
    linarith

/-- A safe pivot sees no other affected site in its unclipped box. -/
theorem safeK_disjoint {dstar : ℝ} {c : T2Class} {h : KRow} {b : PX.FH.BirthRec}
    (hs : safeK F γ dstar c h b) : Disjoint (boxU F γ b) (S0 c h \ qS b) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  have h1 := hs.2.2 q hq q hq'
  have h2 := hs.2.1
  simp at h1
  linarith

/-- **A birth whose guard meets the row's window is not inert** (`mI a_{h.t+1} > 0`): inert births and births
with a site in the window are exclusive. -/
theorem not_inertK_of_meets {mI : ℝ} {c : T2Class} {h : KRow} {b : PX.FH.BirthRec} {x : ℤ}
    (hm : 0 < mI * ((F.P γ).a (h.t + 1) : ℝ)) (hg : x ∈ gS b) (hw : x ∈ win h) :
    ¬ inertK F γ mI c h b := by
  intro hi
  have := hi x hg x hw
  simp at this
  linarith

end Geo

/-! ## 4. Non-vacuity -/

section Example

/-- A row at clock `5`, window `[0, 10]`, the two labels differing at the site `0` only. -/
def rowA : KRow := ⟨5, ⟨0, 10, by norm_num⟩, {0}, ∅⟩

/-- A birth at step `2`: core `{0}`, quantum interval `[-1, 1]`, guard `[-2, 2]`. -/
def bA : PX.FH.BirthRec := ⟨2, ⟨0, 0, le_rfl⟩, ⟨-1, 1, by norm_num⟩, ⟨-2, 2, by norm_num⟩⟩

/-- A far birth at step `1` (guard `[g, g]`). -/
def bFar (g : ℤ) : PX.FH.BirthRec := ⟨1, ⟨g, g, le_rfl⟩, ⟨g, g, le_rfl⟩, ⟨g, g, le_rfl⟩⟩

/-- The record with history `[bA]`, pivot `bA`, one row `rowA`. -/
def recA : T2Class := ⟨∅, [bA], [rowA], [bA]⟩

theorem act_rowA : act rowA = {0} := by
  ext x
  simp only [act, rowA, Finset.sdiff_empty, Finset.empty_sdiff, Finset.union_empty, Finset.mem_filter,
    Finset.mem_singleton]
  omega

theorem S0_recA_sub : S0 recA rowA ⊆ qS bA := by
  refine S0_sub_of_closed ?_ ?_
  · rw [act_rowA]
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    simp [qS, bA]
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hx
    · obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 hx
      have hb' : b = bA := by
        have := (Finset.mem_filter.1 hb).1
        simpa [recA] using this
      rw [hb'] at hxb
      exact hxb

variable (F : RuleFam) (γ : ℝ)

/-- **`safe` is satisfiable at the frozen geometry**: `bA` is a safe pivot of `rowA` in `recA`, as soon as the
tag `a_3` is positive. -/
theorem safe_exA (ha : 1 ≤ (F.P γ).a 3) : (geo F γ).safe recA rowA bA := by
  refine ⟨fun b' hb' hk _ => ?_, ?_, fun q _ y hy => ?_⟩
  · have : b' = bA := by simpa [recA] using hb'
    rw [this] at hk
    exact absurd hk (lt_irrefl _)
  · have : (1 : ℝ) ≤ ((F.P γ).a (bA.k + 1) : ℝ) := by exact_mod_cast ha
    linarith
  · exfalso
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hy
    exact h2 (S0_recA_sub h1)

/-- **A core own-block witness at the frozen geometry** (`OwnOK`, the plan-free part of `CoreOwnAtP`). -/
theorem ownOK_core_exA (ha : 1 ≤ (F.P γ).a 3) : OwnOK (geo F γ) recA rowA (.core bA) := by
  refine ⟨by simp [recA], by simp [bA, rowA], ⟨0, ?_, ?_⟩, safe_exA F γ ha⟩
  · rw [act_rowA]; simp
  · simp [InQ, bA]

/-- **`inert` is satisfiable**: a birth whose guard is the single site `g` beyond `10 + 12 a_6` is inert for
`rowA`. -/
theorem inert_exA (c : T2Class) {g : ℤ} (hg : 10 + 12 * ((F.P γ).a 6 : ℤ) ≤ g) :
    (geo F γ).inert c rowA (bFar g) := by
  intro q hq y hy
  have hq' : q = g := by
    have := Finset.mem_Icc.1 hq
    simp only [bFar] at this
    omega
  have hy' : 0 ≤ y ∧ y ≤ 10 := by
    have := Finset.mem_Icc.1 hy
    simpa [rowA] using this
  subst hq'
  have h1 : (12 : ℝ) * ((F.P γ).a (rowA.t + 1) : ℝ) ≤ ((q - y : ℤ) : ℝ) := by
    have : (12 : ℤ) * ((F.P γ).a 6 : ℤ) ≤ q - y := by omega
    have h2 : ((12 * ((F.P γ).a 6 : ℤ) : ℤ) : ℝ) ≤ ((q - y : ℤ) : ℝ) := by exact_mod_cast this
    simpa [rowA] using h2
  exact h1.trans (le_abs_self _)

/-- **`ReadCov` at the frozen geometry, non-vacuous**: the record with history `[bFar g, bA]`, pivot `bA` and
the row `rowA` reads a pivot and an inert birth. -/
theorem readCov_exA {g : ℤ} (hg : 10 + 12 * ((F.P γ).a 6 : ℤ) ≤ g) :
    ReadCov (geo F γ) ⟨∅, [bFar g, bA], [rowA], [bA]⟩ := by
  intro h hh b hb _
  have hh' : h = rowA := by simpa using hh
  subst hh'
  have hb' : b = bFar g ∨ b = bA := by simpa using hb
  rcases hb' with rfl | rfl
  · exact Or.inr (inert_exA F γ _ hg)
  · exact Or.inl (by simp)

end Example

end QPGeoFz
