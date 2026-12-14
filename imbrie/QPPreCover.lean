import imbrie.QPPreDefs
import imbrie.QPObs

/-! # QPPreCover · the prefix cover `preObs ⊆ pre` (CC S1, S2 on the Lean prefix)

Round QA (2026-12-07), package PRE of `QP_workorder.md`; log `QP_PRE_log.md`.

The prefix seeds of the run (`QPRun.RuleFam.seedsAt _ _ _ 0 = SB.seeds`) are the origins
`SB.origs = SB.prun … (K P)` of `Prefix.run`, read through `SB.origOf`: interval
`ivOf (I^{±1} ∩ Λ)` of the origin record's visit `I`, `nz` iff the record is nonzero. Re-derived here
from the definitions (`mem_prun`), an origin record is

* a **soft letter** `Prefix.leaf γ ω 0 i` with `mask i = false`, i.e. `|Γ_i| < τ_0 = (F.n γ).τ0`
  (`SB.pinit`, `SB.mask`): S1, the soft event at `i`, and `|i − x| ≤ 1` for the prefix point `x`;
* or a **residual** `Prefix.residual χ n ω 0 (offPart c)` of a record `c` of degree `j`,
  `1 ≤ j ≤ K = a_0 − 1`, of the regular list of `Prefix.run … (j − 1)` (`SB.pstep`).
  Its row is `(1 − χ(gap/δ_I)) · (offPart c).row` (`Prefix.residual_filter`), `δ_I = cutoff n ω 0 I`.
  If it is nonzero, some row `s` has `χ(gap_s/δ_I) ≠ 1`, so `|gap_s| < 2δ_I` (`Cutoff.one`), and
  `flip c ≠ 0`. `c` is short and anchored (`Prefix.Inventory.run_geometry`), so `|I| ≤ j < a_0` and
  `δ_I ≥ τ_0 ε^{κ_pre} > 0` (`cutoff_lower`); on the unit box `r_I ≤ √(3|I| + 1)`, so
  `2δ_I ≤ t_pre`. The gap reads only the buffer of `I` (`Prefix.gap_reads`), so the context can be
  cut to `I^{(1)}`; the flip set is `supp (flip c) ⊂ I`, nonempty. This is S2 on the Lean prefix.

The prefix point `x = max(min J, 0)`, `J = ivOf (I^{±1} ∩ Λ)`, satisfies `I.lo − 1 ≤ x ≤ i` for every
site `i` of `I ∩ Λ` (`ivOf_buf`), hence `dist(x, I) ≤ 1` (log D7).

Hypotheses: `0 < τ_0`, `0 < ε` of the prefix's numerics `F.n γ` (they make `δ_I > 0`; without them
`δ_I = 0` is possible, and then `χ(gap/0) = χ 0 = 0` and the residual is the record itself). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX
open Birth.Geometry (Ival)
open Birth.Stage (Numerics Cutoff)

namespace QPPre

/-! ## The origins of the prefix -/

/-- Every pending origin of `SB.prun … k` is a soft letter or the residual of a selected record of
degree `j ∈ [1, k]` of `Prefix.run … (j − 1)`. -/
theorem mem_prun {L : ℕ} (χ : Cutoff) (n : Numerics) (N : ℕ) (mask : ℤ → Bool) (γ' : ℝ)
    (ω : Disorder) (o : ℤ) : ∀ k : ℕ, ∀ p ∈ SB.prun χ n N mask γ' ω o L k,
      (∃ i : Fin L, mask (o + (i.val : ℤ)) = false ∧ p.seed = Prefix.leaf γ' ω o i) ∨
      (∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ ∃ c ∈ (Prefix.run χ n N mask γ' ω o L (j - 1)).regular,
        c.degree = j ∧ p.seed = Prefix.residual χ n ω o (Prefix.offPart c))
  | 0, p, hp => by
    left
    simp only [SB.prun, SB.pinit, List.mem_map, List.mem_filter] at hp
    obtain ⟨x, ⟨hx, hm⟩, rfl⟩ := hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    refine ⟨i, ?_, rfl⟩
    simpa [Prefix.leaf, Ival.point] using hm
  | k + 1, p, hp => by
    simp only [SB.prun, SB.pstep, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨x, ⟨c, hc, rfl⟩, rfl⟩
    · rcases mem_prun χ n N mask γ' ω o k q hq with h | ⟨j, h1, h2, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, h1, by omega, h⟩
    · right
      obtain ⟨hc, hs⟩ := List.mem_filter.mp hc
      simp only [Prefix.select, decide_eq_true_eq] at hs
      exact ⟨k + 1, by omega, le_rfl, c, hc, hs, rfl⟩

/-! ## The prefix point of a buffered visit -/

/-- `ivOf (I^{±1} ∩ Λ)` starts at a site `≥ I.lo − 1` and at or before every buffered site. -/
theorem ivOf_buf {L : ℕ} {I : Ival} {i : Fin L} (hi : Prefix.InBuffer I i) :
    I.lo - 1 ≤ (RS.ivOf (SB.buf (L := L) I)).lo ∧ (RS.ivOf (SB.buf (L := L) I)).lo ≤ i ∧
      0 ≤ (RS.ivOf (SB.buf (L := L) I)).lo := by
  have hmem : i ∈ SB.buf (L := L) I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hne : (SB.buf (L := L) I).Nonempty := ⟨i, hmem⟩
  simp only [RS.ivOf, hne, ↓reduceDIte]
  have h1 := (Finset.mem_filter.mp ((SB.buf (L := L) I).min'_mem hne)).2
  have h2 := (SB.buf (L := L) I).min'_le i hmem
  unfold Prefix.InBuffer at h1
  refine ⟨by omega, by exact_mod_cast h2, by positivity⟩

/-! ## The radius on the unit box -/

theorem radius_le {ω : Disorder} (hω : AJGood.UnitBox ω) (I : Ival) :
    Birth.Records.radius I ω ≤ Real.sqrt (3 * (I.len : ℝ) + 1) := by
  unfold Birth.Records.radius
  apply Real.sqrt_le_sqrt
  have hs : ∑ x ∈ I.sites, (field ω x ^ 2 + transverse ω x ^ 2) ≤ I.sites.card • (2 : ℝ) := by
    apply Finset.sum_le_card_nsmul
    intro x _
    have a := hω.2.1 x
    have b := hω.1 x
    have a' : field ω x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) a
    have b' : transverse ω x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) b
    linarith
  have hb : ∑ k ∈ Finset.Icc (I.lo - 1) I.hi, bond ω k ^ 2 ≤
      (Finset.Icc (I.lo - 1) I.hi).card • (1 : ℝ) := by
    apply Finset.sum_le_card_nsmul
    intro k _
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hω.2.2 k)
  have c1 : I.sites.card = I.len := by
    simp only [Ival.sites, Int.card_Icc, Ival.hi, Ival.len]
    omega
  have c2 : (Finset.Icc (I.lo - 1) I.hi).card = I.len + 1 := by
    simp only [Int.card_Icc, Ival.hi, Ival.len]
    omega
  rw [c1, nsmul_eq_mul] at hs
  rw [c2, nsmul_eq_mul] at hb
  push_cast at hs hb
  linarith

/-! ## The cover -/

/-- A nonzero residual `(1 − χ(gap/δ))·offPart c` has a row `s` with `χ(gap_s/δ) ≠ 1`, and
`flip c ≠ 0` (else `offPart c = 0`). -/
theorem residual_row {L : ℕ} (χ : Cutoff) (n : Numerics) (ω : Disorder) (c : Prefix.Regular L)
    (hne : (Prefix.residual χ n ω 0 (Prefix.offPart c)).value ≠ 0) :
    ∃ s, χ.χ (Prefix.gap ω 0 (Prefix.offPart c) s /
      Prefix.cutoff n ω 0 (Prefix.offPart c).visit) ≠ 1 ∧ c.flip ≠ 0 := by
  obtain ⟨s, hs⟩ : ∃ s, (Prefix.residual χ n ω 0 (Prefix.offPart c)).row s ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext a b
    simp [Prefix.Term.value, GraphRotation.op, h]
  rw [Prefix.residual_filter] at hs
  refine ⟨s, fun h => hs (by rw [h]; ring), fun h => hs ?_⟩
  simp [Prefix.offPart, Prefix.scale, h]

variable (F : QPRun.RuleFam) (γ : ℝ)

/-- S1 on the Lean prefix: a soft letter at `i` puts the sample in `B′_x`. -/
theorem soft_mem {L : ℕ} {ω : Disorder} {i : Fin L} {x : ℤ}
    (hm : SB.mask (F.n γ) ω (0 + (i.val : ℤ)) = false) (hx1 : (i.val : ℤ) - 1 ≤ x)
    (hx2 : x ≤ i) : ω ∈ Bx F γ L x := by
  left
  refine Set.mem_biUnion (x := (i.val : ℤ)) ?_ ?_
  · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by
      exact_mod_cast i.isLt⟩
  · simp only [SB.mask, Birth.Stage.hardMask, zero_add, decide_eq_false_iff_not, not_le] at hm
    exact hm

/-- S2 on the Lean prefix: a nonzero residual of a selected record puts the sample in `B′_x`. -/
theorem residual_mem (hτ : 0 < (F.n γ).τ0) (hε : 0 < (F.n γ).ε) {L : ℕ} {ω : Disorder}
    (hω : AJGood.UnitBox ω) (χ : Cutoff) (γ' : ℝ) {j : ℕ} (hj : j ≤ (F.P γ).a 1 - 1)
    {c : Prefix.Regular L}
    (hc : c ∈ (Prefix.run χ (F.n γ) (SB.K (F.Pr γ ω)) (SB.mask (F.n γ) ω) γ' ω 0 L (j - 1)).regular)
    (hdeg : c.degree = j)
    (hne : (Prefix.residual χ (F.n γ) ω 0 (Prefix.offPart c)).value ≠ 0) :
    ω ∈ Bx F γ L (max (RS.ivOf (SB.buf (L := L) c.visit)).lo 0) := by
  obtain ⟨hshort, hanch⟩ := (Prefix.Inventory.run_geometry χ (F.n γ) (SB.K (F.Pr γ ω))
    (SB.mask (F.n γ) ω) γ' ω 0 L (j - 1)).2 c hc
  obtain ⟨s, hχ, hflip⟩ := residual_row χ (F.n γ) ω c hne
  -- the cutoff
  set δ := Prefix.cutoff (F.n γ) ω 0 c.visit with hδ
  have hδpos : 0 < δ := by
    have hm : ∀ z, SB.mask (F.n γ) ω z = true → (F.n γ).τ0 ≤ |transverse ω z| := by
      intro z hz
      simpa [SB.mask, Birth.Stage.hardMask] using hz
    exact (by unfold Prefix.Inventory.δstar; positivity : 0 < Prefix.Inventory.δstar (F.n γ)).trans_le
      (Prefix.Inventory.cutoff_lower (F.n γ) hanch hm hε)
  have hgap : |Prefix.gap ω 0 (Prefix.offPart c) s| < 2 * δ := by
    by_contra h
    push Not at h
    apply hχ
    apply χ.one
    change 2 ≤ |Prefix.gap ω 0 (Prefix.offPart c) s / δ|
    rw [abs_div, abs_of_pos hδpos, le_div_iff₀ hδpos]
    exact h
  have hlen : c.visit.len ≤ (F.P γ).a 1 - 1 := hshort.trans (hdeg ▸ hj)
  have hδle : 2 * δ ≤ tpre F γ := by
    unfold tpre
    rw [hδ, Prefix.cutoff, zero_add]
    have hrad := radius_le hω ⟨c.visit.lo, c.visit.span⟩
    have hsq : Real.sqrt (3 * ((⟨c.visit.lo, c.visit.span⟩ : Ival).len : ℝ) + 1) ≤
        Real.sqrt (3 * ((F.P γ).a 1 : ℝ) + 1) := by
      apply Real.sqrt_le_sqrt
      have : ((⟨c.visit.lo, c.visit.span⟩ : Ival).len : ℝ) ≤ ((F.P γ).a 1 : ℝ) := by
        exact_mod_cast (show (⟨c.visit.lo, c.visit.span⟩ : Ival).len ≤ (F.P γ).a 1 by
          change c.visit.len ≤ _; omega)
      linarith
    have hpow : 0 ≤ (F.n γ).ε ^ (F.n γ).κpre := Real.rpow_nonneg hε.le _
    have hmul := mul_le_mul_of_nonneg_right (hrad.trans hsq) hpow
    linarith
  -- the flip set and the prefix point
  obtain ⟨i, hi⟩ : ∃ i, c.flip i ≠ 0 := by
    by_contra h; push Not at h; exact hflip (funext h)
  have hiI : c.visit.Mem i.val := by
    by_contra h; exact hi (c.inside i h)
  have hib : Prefix.InBuffer c.visit i := by
    unfold Prefix.InBuffer; unfold Ival.Mem at hiI; omega
  obtain ⟨hx1, hx2, hx0⟩ := ivOf_buf (L := L) hib
  set x := (RS.ivOf (SB.buf (L := L) c.visit)).lo with hx
  rw [max_eq_left hx0]
  right
  have hspan : c.visit.span < (F.P γ).a 1 - 1 := by
    have : c.visit.len = c.visit.span + 1 := rfl
    omega
  have hhi := hiI.2
  unfold Ival.hi at hhi
  refine Set.mem_biUnion (Finset.mem_range.mpr hspan) ?_
  refine Set.mem_biUnion (x := c.visit.lo) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_
  refine Set.mem_biUnion (x := c.flip) ?_ ?_
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip, fun k hk => c.inside k hk⟩
  let s' : Config L := fun k => if Prefix.InBuffer c.visit k then s k else 0
  refine Set.mem_biUnion (x := s') ?_ ?_
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_⟩
    change (if Prefix.InBuffer _ k then s k else 0) = 0
    simp only [hk, ↓reduceIte]
  · have hread : Prefix.gap ω 0 c s' = Prefix.gap ω 0 c s :=
      Prefix.gap_reads ω 0 c s' s (fun k hk => by
        change (if Prefix.InBuffer _ k then s k else 0) = s k
        simp only [hk, ↓reduceIte])
    change |gapF ω c.flip s'| < tpre F γ
    change |Prefix.gap ω 0 c s'| < _
    rw [hread]
    exact (show |Prefix.gap ω 0 c s| < 2 * δ from hgap).trans_le hδle

/-- **The prefix cover** (`SeedPrices.pre_cover`; CC S1, S2 on the Lean prefix). -/
theorem pre_cover (hτ : 0 < (F.n γ).τ0) (hε : 0 < (F.n γ).ε) :
    ∀ L e, QPObs.preObs F γ L e ⊆ pre F γ L e := by
  intro L e ω hω
  obtain ⟨hU, -, sd, hsd, hnz, rfl⟩ := hω
  simp only [QPRun.RuleFam.seedsAt, SB.seeds, List.mem_map] at hsd
  obtain ⟨p, hp, rfl⟩ := hsd
  simp only [SB.origOf, decide_eq_true_eq] at hnz
  rw [preKey_eq]
  rcases mem_prun _ _ _ _ _ _ _ _ p hp with ⟨i, hm, hseed⟩ | ⟨j, hj1, hj2, c, hc, hdeg, hseed⟩
  · -- a soft letter
    have hib : Prefix.InBuffer p.seed.visit i := by
      rw [hseed]; simp [Prefix.InBuffer, Prefix.leaf, Ival.point, Ival.hi]
    obtain ⟨hx1, hx2, hx0⟩ := ivOf_buf (L := L) hib
    change ω ∈ pre F γ L (keyAt F γ L (max (RS.ivOf (SB.buf (L := L) p.seed.visit)).lo 0))
    rw [max_eq_left hx0]
    have hlo : p.seed.visit.lo = i := by rw [hseed]; rfl
    refine Set.mem_biUnion (x := (RS.ivOf (SB.buf (L := L) p.seed.visit)).lo) ?_
      (soft_mem F γ hm (by omega) hx2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx0, ?_⟩, rfl⟩
    have := i.isLt
    omega
  · -- a residual
    have hK : SB.K (F.Pr γ ω) = (F.P γ).a 1 - 1 := rfl
    rw [hseed] at hnz
    have hmem := residual_mem F γ hτ hε hU _ _ (hj2.trans hK.le) hc hdeg hnz
    obtain ⟨-, -, hflip⟩ := residual_row _ _ _ c hnz
    obtain ⟨i, hi⟩ : ∃ i, c.flip i ≠ 0 := by
      by_contra h; push Not at h; exact hflip (funext h)
    have hiI : c.visit.Mem i.val := by
      by_contra h; exact hi (c.inside i h)
    have hib : Prefix.InBuffer c.visit i := by
      unfold Prefix.InBuffer; unfold Ival.Mem at hiI; omega
    obtain ⟨hx1, hx2, hx0⟩ := ivOf_buf (L := L) hib
    rw [max_eq_left hx0] at hmem
    have hv : p.seed.visit = c.visit := by rw [hseed]; rfl
    change ω ∈ pre F γ L (keyAt F γ L (max (RS.ivOf (SB.buf (L := L) p.seed.visit)).lo 0))
    rw [hv, max_eq_left hx0]
    refine Set.mem_biUnion ?_ hmem
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx0, ?_⟩, rfl⟩
    have := i.isLt
    omega

end QPPre
