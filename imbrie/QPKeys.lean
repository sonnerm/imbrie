import imbrie.QPLadder
import imbrie.QPRun
import imbrie.QPEvents

/-! # QPKeys · the canonical seed keys own the seeds (`QPLadder.SeedGeom`)

Round QA (2026-12-07), package **KEYS** of `QP_workorder.md` (design `QP_design.md` §2, row R7).
Log: `QP_KEYS_log.md`.

**Statement** (`seedGeom`): on the hard unit sector every nonzero seed of stage `j` has a canonical
key `e ∈ seedKeysAt j` with `KeyOK M j e` and `MeetsIv e s.iv`.

* Stage `0` (prefix seeds, `preKey`): the seed interval is `ivOf (I_o)` of a set of sites of `Λ`, so
  it lies in `Λ = [0, L−1]` (`L ≥ 1` on the hard sector); `|Q_x^pre| ≤ 2a_0 + 5 ≤ d·a_pre`
  (`Consts.d_pre`). Proved outright.
* Stage `j+1` (regular seeds, `regKey`): `Q̂_g = [min Q_g − 1, max Q_g]`,
  `Q_g = clip(I_g^{(h_{k−1}+1)})`. `|Q̂_g| ≤ |I_g| + 2h_{k−1} + 3`; the reach is geometric,
  `(q_- − 1)·h_{k−1} ≤ (C_inv + K_cmp + 3)·a_k` (proved here from `CD.Params.lo_ratio`); the context
  bound `|I_g| ≤ C_inv a_k` (RS 1.2 (X8): "by (U) and (R1) of 1.1") is the one field of the
  hypothesis structure `CtxBound`. The meeting is proved: a site of `Σ_g ⊆ B_g` (or the site `0`
  when the booking is empty) lies in the seed interval `snap(I(B_g))`, in the context and in `Λ`,
  hence in `Q_g`.

The constant condition (`SeedConsts.d_seed`) is RS 1.1 step 3's `d ≥ C_seed + 1` with
`C_seed = C_inv + 2(C_inv + K_cmp + 3)/(q_- − 1) + 2` (RS (C-box) with `H_par` at its least value
allowed by (R3)). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPEvents QPLadder

namespace QPKeys

/-! ## Interval arithmetic -/

theorem ivOf_mem {L : ℕ} {S : Finset (Fin L)} {x : Fin L} (hx : x ∈ S) :
    (ivOf S).lo ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ (ivOf S).hi := by
  have h : S.Nonempty := ⟨x, hx⟩
  unfold ivOf
  simp only [h, ↓reduceDIte]
  exact ⟨by exact_mod_cast Fin.le_def.1 (S.min'_le x hx),
    by exact_mod_cast Fin.le_def.1 (S.le_max' x hx)⟩

theorem ivOf_empty {L : ℕ} : (ivOf (∅ : Finset (Fin L))).lo = 0 ∧ (ivOf (∅ : Finset (Fin L))).hi = 0 := by
  unfold ivOf
  simp

theorem snap_lo_le (cells : List PP.Iv) (I : PP.Iv) : (PP.snap cells I).lo ≤ I.lo :=
  PP.foldl_min_le _ _

theorem le_snap_hi (cells : List PP.Iv) (I : PP.Iv) : I.hi ≤ (PP.snap cells I).hi :=
  PP.le_foldl_max _ _

theorem toNat_cast (z : ℤ) : ((z.toNat : ℕ) : ℤ) = max z 0 := by
  omega

/-- The left end of a box `boxOf 0 L J r`. -/
theorem boxOf_lo (L : ℕ) (J : PP.Iv) (r : ℕ) : (boxOf 0 L J r).lo = max (J.lo - r) 0 := by
  simp [boxOf, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.pad,
    absIv]

/-- The right end of a box `boxOf 0 L J r`. -/
theorem boxOf_hi (L : ℕ) (J : PP.Iv) (r : ℕ) :
    (boxOf 0 L J r).hi = max (J.lo - r) 0 + max (min (J.hi + r) ((L : ℤ) - 1) - max (J.lo - r) 0) 0 := by
  have hJ := J.le
  simp only [boxOf, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.pad,
    absIv, Birth.Geometry.Ival.hi, zero_add, toNat_cast]
  push_cast
  rw [toNat_cast]
  have h : J.lo - (r : ℤ) + (max (J.hi - J.lo) 0 + 2 * (r : ℤ)) = J.hi + (r : ℤ) := by
    rw [max_eq_left (sub_nonneg.mpr hJ)]
    ring
  rw [h]

/-- The box of a register interval meets every point of the interval inside `Λ`. -/
theorem mem_boxOf {L : ℕ} {J : PP.Iv} {r : ℕ} {x : ℤ} (h1 : J.lo ≤ x) (h2 : x ≤ J.hi) (h0 : 0 ≤ x)
    (hL : x ≤ (L : ℤ) - 1) : (boxOf 0 L J r).lo ≤ x ∧ x ≤ (boxOf 0 L J r).hi := by
  rw [boxOf_lo, boxOf_hi]
  constructor <;> omega

/-- The width of a box: at most the interval plus the two collars. -/
theorem boxOf_width (L : ℕ) (J : PP.Iv) (r : ℕ) :
    (boxOf 0 L J r).hi - (boxOf 0 L J r).lo ≤ J.hi - J.lo + 2 * r := by
  have hJ := J.le
  rw [boxOf_lo, boxOf_hi]
  omega

/-- A box of an interval meeting `Λ` lies in `Λ`. -/
theorem boxOf_sub {L : ℕ} {J : PP.Iv} (r : ℕ) (hL : 1 ≤ L) (h1 : J.lo ≤ (L : ℤ) - 1) :
    0 ≤ (boxOf 0 L J r).lo ∧ (boxOf 0 L J r).hi ≤ (L : ℤ) - 1 := by
  have hJ := J.le
  rw [boxOf_lo, boxOf_hi]
  constructor <;> omega

/-! ## The reach is geometric -/

/-- `(q_- − 1) Σ_{i<k} a_i ≤ a_k` (`CD.Params.lo_ratio`). -/
theorem sum_lt_le (M : CD.Params) (k : ℕ) :
    (M.qm - 1) * ∑ i ∈ Finset.range k, (M.a i : ℝ) ≤ M.a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h := M.lo_ratio k
    linarith

/-- **The reach is geometric**: `(q_- − 1)·h_{k−1} ≤ (C_inv + K_cmp + 3)·a_k`. -/
theorem reach_le (M : CD.Params) (bp : BoxPar) (P : PX.Params) (hP : ∀ n, P.a n = M.a n) (k : ℕ) :
    (M.qm - 1) * (reach bp P k : ℝ) ≤ ((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) * M.a k := by
  have hq : 0 ≤ M.qm - 1 := by linarith [M.hqm]
  have h1 : (reach bp P k : ℝ) ≤ ((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) *
      ∑ i ∈ Finset.range k, (M.a i : ℝ) := by
    unfold reach
    push_cast
    rw [Finset.mul_sum]
    have hsub : Finset.Ico bp.k0 k ⊆ Finset.range k := by
      intro i hi
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
      exact hi.2
    calc ∑ i ∈ Finset.Ico bp.k0 k, ((bp.Cinv : ℝ) + bp.Kcmp + 3) * (P.a i : ℝ)
        ≤ ∑ i ∈ Finset.range k, ((bp.Cinv : ℝ) + bp.Kcmp + 3) * (P.a i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ i ∈ Finset.range k, ((bp.Cinv : ℝ) + bp.Kcmp + 3) * (M.a i : ℝ) := by
          simp only [hP]
  have h2 := sum_lt_le M k
  have hc : (0 : ℝ) ≤ ((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (M.qm - 1) * (reach bp P k : ℝ)
      ≤ (M.qm - 1) * (((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) * ∑ i ∈ Finset.range k, (M.a i : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hq
    _ = ((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) * ((M.qm - 1) * ∑ i ∈ Finset.range k, (M.a i : ℝ)) := by
        ring
    _ ≤ ((bp.Cinv + bp.Kcmp + 3 : ℕ) : ℝ) * M.a k := mul_le_mul_of_nonneg_left h2 hc

/-! ## The run's clock -/

/-- The state after `j` steps of the canonical run is at PX clock `j + 1`. -/
theorem clock (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    (F.runAt γ ω L j).1.st.k = j + 1 := by
  unfold RuleFam.runAt
  rw [runStW_clock]
  show 1 + j = j + 1
  omega

/-! ## Hypotheses -/

/-- **The context bound** (RS 1.2 (X8): "`|I_g| ≤ C_inv a_k` by (U) and (R1) of 1.1"; CC D10;
MR §7 rows S3/S4 "(C-box)"): the context `I_g` of a selected record with a nonzero residual has at
most `C_inv a_k` sites, `a_k = a (j+1)` at step `j`. Not proved here: it rests on the cell count of
the booking (`J3`, `|Σ_g| ≤ s p_g < 3q_+ a_k` cells), the quotient collar of `12 a_k` cells and
the unfolding bound (U) of RS 3.a.3 (`PP.A3_Uprime`) for the stored cells of the run's register,
whose transfer to the partition cells of the state is `RT.boxP_eq_boxG`. -/
structure CtxBound (F : RuleFam) (γ : ℝ) : Prop where
  ctx_len : ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ j,
    ∀ i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st,
      Weak.R (F.Pr γ ω) (F.runAt γ ω L j).1.st i ≠ 0 →
      ((ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i).len : ℝ) ≤
        F.bp.Cinv * (F.P γ).a (j + 1)

/-- **The seed constant** (RS 1.1 step 3: `d ≥ C_dep ≥ C_seed`, `C_seed + 1 ≤ d` for the canonical
box `Q̂_g`; (C-box) with `H_par = (C_inv + K_cmp + 3) q_- / (q_- − 1)`, the least value (R3) allows). -/
structure SeedConsts (M : CD.Params) (F : RuleFam) : Prop where
  d_seed : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (M.qm - 1) + 3 ≤ M.d

/-! ## Stage 0: the prefix keys -/

theorem L_pos_of_hard {F : RuleFam} {L : ℕ} {ω : Disorder} (hh : F.HardIn L ω) : 1 ≤ L := by
  obtain ⟨x, hx, -⟩ := hh
  omega

/-- A prefix seed interval lies in `Λ`. -/
theorem seedsAt_zero_iv {F : RuleFam} {γ : ℝ} {ω : Disorder} {L : ℕ} (hL : 1 ≤ L)
    {s : PP.Seed} (hs : s ∈ F.seedsAt γ ω L 0) :
    0 ≤ s.iv.lo ∧ s.iv.hi ≤ (L : ℤ) - 1 := by
  simp only [RuleFam.seedsAt, PX.SB.seeds, List.mem_map] at hs
  obtain ⟨p, -, rfl⟩ := hs
  rcases RT.ivOf_bounds (PX.SB.origOf L p).I with h | h
  · exact h
  · omega

theorem keyOK_pre {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {lam γ : ℝ}
    (hC : Consts M F P lam) {L : ℕ} {I : PP.Iv} (h0 : 0 ≤ I.lo) (h1 : I.hi ≤ (L : ℤ) - 1) :
    CD.KeyOK M 0 (preKey (F.P γ) L I) ∧ MeetsIv (preKey (F.P γ) L I) I := by
  have hI := I.le
  have ha1 : (F.P γ).a 1 = F.par.a 1 := hC.sched_P γ 1
  have hpre := hC.d_pre
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show (F.P γ).a 0 = M.a 0
    rw [hC.sched_P, hC.sched_M]
  · simp only [preKey, CD.lo, CD.hi]
    omega
  · simp only [preKey, CD.lo, CD.hi]
    rw [ha1, hC.sched_M]
    have hw : (min (max I.lo 0 + (F.par.a 1 : ℤ) + 2) ((L : ℤ) - 1) -
        max (max I.lo 0 - (F.par.a 1 : ℤ) - 2) (-1) + 1) ≤ 2 * (F.par.a 1 : ℤ) + 5 := by omega
    have hw' : ((min (max I.lo 0 + (F.par.a 1 : ℤ) + 2) ((L : ℤ) - 1) -
        max (max I.lo 0 - (F.par.a 1 : ℤ) - 2) (-1) + 1 : ℤ) : ℝ) ≤ 2 * (F.par.a 1 : ℝ) + 5 := by
      exact_mod_cast hw
    linarith
  · simp only [preKey, CD.hi]
    omega
  · simp only [preKey, CD.lo]
    omega

/-! ## Stage `j+1`: the regular keys -/

section Regular

variable {L : ℕ} (P : PX.Params) (Y : GState L) (R : PP.Reg)

/-- A common site of the seed interval, the context and `Λ`. -/
theorem common_site (hL : 1 ≤ L) (i : Y.st.ord.idx) :
    ∃ x : ℤ, 0 ≤ x ∧ x ≤ (L : ℤ) - 1 ∧
      (ivOf (Y.st.part.phys (Y.st.ord.entry i).book)).lo ≤ x ∧
      x ≤ (ivOf (Y.st.part.phys (Y.st.ord.entry i).book)).hi ∧
      (ivOf (Y.st.part.phys (Weak.base Y.st i))).lo ≤ x ∧
      x ≤ (ivOf (Y.st.part.phys (Weak.base Y.st i))).hi := by
  by_cases hb : ((Y.st.ord.entry i).book).Nonempty
  · obtain ⟨c, hc⟩ := hb
    obtain ⟨y, hy⟩ := Y.st.part.cell_nonempty c
    have hy1 : y ∈ Y.st.part.phys (Y.st.ord.entry i).book := by
      rw [Partition.mem_phys, Y.st.part.cellOf_eq hy]
      exact hc
    have hsub : (Y.st.ord.entry i).book ⊆ Weak.base Y.st i := by
      unfold Weak.base Weak.layer
      exact (Finset.subset_union_left).trans Finset.subset_union_left
    have hy2 : y ∈ Y.st.part.phys (Weak.base Y.st i) := by
      rw [Partition.mem_phys, Y.st.part.cellOf_eq hy]
      exact hsub hc
    have := y.isLt
    obtain ⟨a1, a2⟩ := ivOf_mem hy1
    obtain ⟨b1, b2⟩ := ivOf_mem hy2
    exact ⟨y.val, by omega, by omega, a1, a2, b1, b2⟩
  · have he : (Y.st.ord.entry i).book = ∅ := Finset.not_nonempty_iff_eq_empty.mp hb
    have hbase : Weak.base Y.st i = ∅ := by
      unfold Weak.base Weak.layer
      simp [he]
    have hp1 : Y.st.part.phys (Y.st.ord.entry i).book = ∅ := by
      rw [he]; simp [Partition.phys]
    have hp2 : Y.st.part.phys (Weak.base Y.st i) = ∅ := by
      rw [hbase]; simp [Partition.phys]
    rw [hp1, hp2]
    obtain ⟨e1, e2⟩ := ivOf_empty (L := L)
    refine ⟨0, le_rfl, by omega, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The regular key meets the seed interval.** -/
theorem meets_reg (bp : BoxPar) (hL : 1 ≤ L) (j : ℕ) (i : Y.st.ord.idx) :
    MeetsIv (regKey bp P j R Y.st i) (seedOf P Y R i).iv := by
  obtain ⟨x, h0, hL', a1, a2, b1, b2⟩ := common_site Y hL i
  have hc1 := RT.preimage_lo_le R.cells (ivOf (Y.st.part.phys (Y.st.ord.entry i).book))
    (12 * P.a Y.st.k)
  have hc2 := RT.le_preimage_hi R.cells (ivOf (Y.st.part.phys (Y.st.ord.entry i).book))
    (12 * P.a Y.st.k)
  obtain ⟨m1, m2⟩ := mem_boxOf (L := L) (r := reach bp P Y.st.k + 1)
    (J := ctxG P R Y.st i) (x := x) (by unfold ctxG; omega) (by unfold ctxG; omega) h0 hL'
  have s1 := snap_lo_le R.cells (ivOf (Y.st.part.phys (Weak.base Y.st i)))
  have s2 := le_snap_hi R.cells (ivOf (Y.st.part.phys (Weak.base Y.st i)))
  simp only [MeetsIv, regKey, CD.lo, CD.hi, seedOf, boxG]
  constructor <;> omega

end Regular

/-- The width of the canonical box `Q̂_g` (as a key): `≤ |I_g| + 2h + 3`. -/
theorem regKey_width (bp : BoxPar) (P : PX.Params) {L : ℕ} (j : ℕ) (R : PP.Reg) (X : State L)
    (i : X.ord.idx) :
    CD.hi (regKey bp P j R X i) - CD.lo (regKey bp P j R X i) + 1 ≤
      ((ctxG P R X i).len : ℤ) + 2 * (reach bp P X.k : ℤ) + 3 := by
  have hw := boxOf_width L (ctxG P R X i) (reach bp P X.k + 1)
  have hle := (ctxG P R X i).le
  have hcl : (((ctxG P R X i).len : ℕ) : ℤ) = (ctxG P R X i).hi - (ctxG P R X i).lo + 1 := by
    unfold PP.Iv.len
    omega
  simp only [regKey, CD.lo, CD.hi, boxG]
  push_cast at hw
  omega

/-- **The regular key is `KeyOK`** at stage `j + 1`, from the context bound. -/
theorem keyOK_reg {M : CD.Params} {F : RuleFam} (hS : SeedConsts M F) (P : PX.Params)
    (hPa : ∀ n, P.a n = M.a n) {L : ℕ} (j : ℕ) (R : PP.Reg) (X : State L) (hk : X.k = j + 1)
    (i : X.ord.idx) (hctx : ((ctxG P R X i).len : ℝ) ≤ F.bp.Cinv * M.a (j + 1)) :
    CD.KeyOK M (j + 1) (regKey F.bp P j R X i) := by
  refine ⟨?_, ?_, ?_⟩
  · show P.a (j + 1) = M.a (j + 1)
    exact hPa _
  · show (boxG F.bp P 0 R X i).lo - 1 ≤ (boxG F.bp P 0 R X i).hi
    unfold Birth.Geometry.Ival.hi
    omega
  · have hwZ := regKey_width F.bp P j R X i
    have hwR : ((CD.hi (regKey F.bp P j R X i) - CD.lo (regKey F.bp P j R X i) + 1 : ℤ) : ℝ) ≤
        ((ctxG P R X i).len : ℝ) + 2 * (reach F.bp P X.k : ℝ) + 3 := by exact_mod_cast hwZ
    have hreach := reach_le M F.bp P hPa X.k
    rw [hk] at hreach hwR
    have hq : 0 < M.qm - 1 := by linarith [M.hqm]
    have ha1 : (1 : ℝ) ≤ M.a (j + 1) := by
      have h0 := M.a0
      have h1 : M.a 0 < M.a (j + 1) := M.mono (by omega)
      exact_mod_cast (show 1 ≤ M.a (j + 1) by omega)
    have hr : (reach F.bp P (j + 1) : ℝ) ≤
        ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (M.qm - 1) * M.a (j + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq]
      linarith
    have hd := hS.d_seed
    calc _ ≤ ((ctxG P R X i).len : ℝ) + 2 * (reach F.bp P (j + 1) : ℝ) + 3 := hwR
      _ ≤ F.bp.Cinv * M.a (j + 1) +
          2 * (((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (M.qm - 1) * M.a (j + 1)) +
          3 * M.a (j + 1) := by linarith
      _ = (F.bp.Cinv + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (M.qm - 1) + 3) *
          M.a (j + 1) := by ring
      _ ≤ M.d * M.a (j + 1) := mul_le_mul_of_nonneg_right hd (by linarith)

/-! ## The theorem -/

/-- **`SeedGeom`** (row R7): on the hard unit sector every nonzero seed of stage `j` has a canonical
key of stage `j` that is `KeyOK` and meets the seed interval. From the constants (`Consts`,
`SeedConsts`) and the context bound (`CtxBound`). -/
theorem seedGeom {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {lam γ : ℝ}
    (hC : Consts M F P lam) (hS : SeedConsts M F) (hX : CtxBound F γ) : SeedGeom M F γ := by
  refine ⟨fun L ω hu hh j s hs hnz => ?_⟩
  have hL := L_pos_of_hard hh
  cases j with
  | zero =>
    obtain ⟨h0, h1⟩ := seedsAt_zero_iv hL hs
    exact ⟨preKey (F.P γ) L s.iv, ⟨s, hs, hnz, rfl⟩, keyOK_pre hC h0 h1⟩
  | succ j =>
    simp only [RuleFam.seedsAt, seedList, List.mem_map, Finset.mem_toList] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    have hR : Weak.R (F.Pr γ ω) (F.runAt γ ω L j).1.st i ≠ 0 := by
      simpa [seedOf] using hnz
    have hPa : ∀ n, (F.Pr γ ω).a n = M.a n := fun n => by
      rw [RuleFam.Pr_a, hC.sched_P, hC.sched_M]
    have hctx := hX.ctx_len L ω hu hh j i hi hR
    rw [hC.sched_P, ← hC.sched_M] at hctx
    refine ⟨_, ⟨i, hi, hR, rfl⟩,
      keyOK_reg hS (F.Pr γ ω) hPa j _ _ (clock F γ ω L j) i hctx,
      meets_reg (F.Pr γ ω) (F.runAt γ ω L j).1 (F.runAt γ ω L j).2 F.bp hL j i⟩

end QPKeys
