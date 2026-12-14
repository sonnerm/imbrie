import imbrie.QUT1Zero
import imbrie.QULdBox
import imbrie.QFEcRq

/-! # QFRlBox · local window and gate boxes, stage 0 (new definitions and their facts; nothing existing changed)

Round ten, tag `radius`. Design: `.lake/qa-fable-inbox/rule-r9.md` §3, §5; log `imbrie/QF_RD_log_r10.md`.

**The local boxes** (collar `12 a_k` sites; the geometric boxes `boxG`, `boxS`, `boxB`, `ctxG`, `reach`, keys and the
mask clause `hardB` are NOT changed):
* window box `boxPL P o L Q book k = boxOf o L (ivOf (Q.phys book)) (12 · a k)`; register form `boxGL` (the same term at
  the state's partition and clock, so M1 is `rfl` and needs no `RInv`);
* gate-scale box `boxSL P o L k S = boxOf o L S (12 · a k)` (formal run, guard of the history) and `boxBL P o Z R B =
  boxOf o L (guardIv Z R B) (12 · a_k)` (rule, guard read from the state);
* `rqWL`, `withRqL`, `thrGL`, `gBL`, `thrBL`, `ruleGateL` (mask clause kept, plus `0 < thrBL`), `GapOKL`.

**Stage 1: the exact one-line edits** (each body becomes the body of the corresponding definition here, so every
statement below transfers by `rfl`):
1. `RTBox.lean` `rqW`: `rad ω (boxP bp P o L Q book k)` ↦ `rad ω (boxOf o L (ivOf (Q.phys book)) (12 * P.a k))`.
2. `RPDefs.lean` `thrG`: `rad ω (boxG bp P o R X i) * …` ↦
   `rad ω (boxOf o L (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)) * P.δ (X.ord.entry i).grade`.
3. `RPDefs.lean` `thrB`: `rad ω (boxB bp P o Z R B) * …` ↦
   `rad ω (boxOf o L (guardIv Z R B) (12 * P.a Z.st.k)) * P.ε ^ (bp.κB * P.a Z.st.k)`.
4. `RPDefs.lean` `ruleGate`: `gapGate P (thrB bp P ω o Z R) (hardB bp P ω o Z R) Z R C B` ↦
   `gapGate P (thrB bp P ω o Z R) (fun B' => hardB bp P ω o Z R B' && decide (0 < thrB bp P ω o Z R B')) Z R C B`.
5. `I1WRun.lean` `gB`: `rad ω (boxS W.bp W.P o L k S) * …` ↦ `rad ω (boxOf o L S (12 * W.P.a k)) * W.P.ε ^ (W.bp.κB * W.P.a k) / 2`.
First declarations expected to break (inventory `rule-r9.md` §4): `RTBox.boxP_eq_boxG`, `rqW_mul_eq_thrG`,
`RInv.boxP_eq_boxG`, `RInv.rqW_mul_eq_thrG` (replace by `boxPL_part_eq_boxGL`, `win_withRqL_eq_thrGL`); `RTWindow`
(`winG_eq_thrG`, `win_withRq_eq_thrG`, `rqW_ge_of_hard`); `RPDefs.ruleGate_pass` (one more conjunct);
`I1WAgree.gapOK_rule_step` (replace by `gapOK_rule_stepL`); `QFGeoConsLink.gB_smul`; then the C/E lists of rule-r9 §4
(QULiWin, QULiZero, QULqWin, QULtWin, QRLEFactsRq, QRLEFactsRadPf, QPT1Cover, QPCI, `gap_norm_*`, QPRLVGate,
`GFOp.gpos_wRunC`).

**Proved here:** M1 by `rfl` (`boxPL_part_eq_boxGL`, `win_withRqL_eq_thrGL`, `gB_eq_thrB_half`); inclusions
`boxSL_sub_boxS`, `boxBL_sub_boxB` (at `12 ≤ Kcmp`), `boxPL_sub_boxP`; the booking inside the window box
(`phys_mem_boxPL`); the sites of the window box within `12 a_k` of the booking's hull (`boxPL_sites_sub`); locality
(`radius_congr`, `rqWL_congr`, `gBL_congr`, `thrBL_congr`); homogeneity (`radius_scale`, `radius_ofBox_dil` for
Type I's `dil S u`); gate positivity from the new clause (`rad_pos_of_ruleGateL`) and the local Theorem-A step
(`gapOK_rule_stepL : GapOKRuleStepLStmt`).

**Stated, not proved:** `RadFloorLawStmt` (the law of the radius of a box near `0`), with the union bound of a
radius-floor clause over finitely many boxes proved from it (`radFloor_compl_le`).

**[paper] only:** distance from the record's ANCHOR `≤ 183 p + 12 a_k` for short records: here `≤ span (ivOf (phys
Σ_g)) + 12 a_k` [Lean, `boxPL_sites_sub`]; `span ≤ C_ph p` needs `phys` of a booking (`IsBooking`: an interval of cells)
to be an interval of sites, not shown here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QFRlBox

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1OpStart I1WPass I1WPrim I1WRun

variable {L : ℕ}

/-! ## 1. Definitions -/

section Defs
variable (P : PX.Params)

/-- **The local window box** read from the volume, the partition, the booking and the clock. -/
def boxPL (o : ℤ) (L : ℕ) (Q : Partition L) (book : Finset (Fin Q.n)) (k : ℕ) : Birth.Geometry.Ival :=
  boxOf o L (ivOf (Q.phys book)) (12 * P.a k)

/-- **The local window box of a record** (register form; no register is read). -/
def boxGL (o : ℤ) (X : State L) (i : X.ord.idx) : Birth.Geometry.Ival :=
  boxOf o L (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)

/-- The local window radius. -/
def rqWL (ω : Disorder) (o : ℤ) (L : ℕ) (Q : Partition L) (book : Finset (Fin Q.n)) (k : ℕ) : ℝ :=
  rad ω (boxPL P o L Q book k)

/-- The rule's parameters with the local window radius. -/
def withRqL (ω : Disorder) (o : ℤ) : PX.Params := { P with rq := rqWL P ω o }

/-- The local pass threshold `r_{Q^loc_g} ε^{κ p_g}`. -/
def thrGL (ω : Disorder) (o : ℤ) (X : State L) (i : X.ord.idx) : ℝ :=
  rad ω (boxGL P o X i) * P.δ (X.ord.entry i).grade

/-- **The local gate-scale box** of a birth with guard `S` at PX clock `k` (formal run). -/
def boxSL (o : ℤ) (L k : ℕ) (S : PP.Iv) : Birth.Geometry.Ival := boxOf o L S (12 * P.a k)

/-- **The local gate-scale box** of a birth at the state `Z` (rule; guard read from the state). -/
def boxBL (o : ℤ) (Z : GState L) (R : PP.Reg) (B : PP.Iv) : Birth.Geometry.Ival :=
  boxOf o L (guardIv Z R B) (12 * P.a Z.st.k)

/-- The local gate threshold `r_{Q^loc_B} ε^{κ_B a}`. -/
def thrBL (bp : BoxPar) (ω : Disorder) (o : ℤ) (Z : GState L) (R : PP.Reg) (B : PP.Iv) : ℝ :=
  rad ω (boxBL P o Z R B) * P.ε ^ (bp.κB * P.a Z.st.k)

/-- **The rule's gate with the local scale**: the mask clause `hardB` (wide box, unchanged) and `0 < thrBL`. -/
def ruleGateL (bp : BoxPar) (ω : Disorder) (o : ℤ) : GateRule L := fun Z R C B =>
  gapGate P (thrBL P bp ω o Z R) (fun B' => hardB bp P ω o Z R B' && decide (0 < thrBL P bp ω o Z R B')) Z R C B

end Defs

/-- `g_B` with the local box. -/
def gBL (W : WPar) (ω : Disorder) (o : ℤ) (L k : ℕ) (S : PP.Iv) : ℝ :=
  rad ω (boxSL W.P o L k S) * W.P.ε ^ (W.bp.κB * W.P.a k) / 2

/-- `I1WAgree.GapOK` with the local `g_B`. -/
def GapOKL (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) (q : PP.Iv × PP.Iv × PP.Iv) : Prop :=
  0 < gBL W ω o L Z.st.k q.2.2 ∧
    ∀ y a a', a ≠ a' → 2 * gBL W ω o L Z.st.k q.2.2 ≤
      |lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) y a -
        lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) y a'|

/-! ## 2. The bodies stage 1 pastes (the one-line edits are `rfl`) and M1 -/

theorem rqWL_body (P : PX.Params) (ω : Disorder) (o : ℤ) (Q : Partition L) (book : Finset (Fin Q.n)) (k : ℕ) :
    rqWL P ω o L Q book k = rad ω (boxOf o L (ivOf (Q.phys book)) (12 * P.a k)) := rfl

theorem gBL_body (W : WPar) (ω : Disorder) (o : ℤ) (k : ℕ) (S : PP.Iv) :
    gBL W ω o L k S = rad ω (boxOf o L S (12 * W.P.a k)) * W.P.ε ^ (W.bp.κB * W.P.a k) / 2 := rfl

/-- **M1 for the local window box, by definition** (the old `RTBox.boxP_eq_boxG` needed `RInv`). -/
theorem boxPL_part_eq_boxGL (P : PX.Params) (o : ℤ) (X : State L) (i : X.ord.idx) :
    boxPL P o L X.part (X.ord.entry i).book X.k = boxGL P o X i := rfl

/-- **M1, the window**: the shared pass at `withRqL` reads `thrGL`, for every record of every state. -/
theorem win_withRqL_eq_thrGL (P : PX.Params) (ω : Disorder) (o : ℤ) (X : State L) (i : X.ord.idx) :
    Weak.win (withRqL P ω o) X i = thrGL P ω o X i := rfl

/-- The formal-run scale is half the rule's threshold when the guards agree. -/
theorem gB_eq_thrB_half (P : PX.Params) (par : PP.RegParams) (bp : BoxPar) (ϑ : ℝ → ℝ) (ω : Disorder) (o : ℤ)
    (Z : GState L) (R : PP.Reg) (B : PP.Iv) :
    2 * gBL ⟨P, par, bp, ϑ⟩ ω o L Z.st.k (guardIv Z R B) = thrBL P bp ω o Z R B := by
  unfold gBL thrBL boxSL boxBL
  ring

/-! ## 3. Boxes as sets of sites (any origin) -/

theorem mem_boxOf_iff {J : PP.Iv} {r : ℕ} {o y : ℤ} (hL : 1 ≤ L) (h1 : J.lo - r ≤ (L : ℤ) - 1)
    (h2 : 0 ≤ J.hi + r) :
    y ∈ (boxOf o L J r).sites ↔ max (o + J.lo - r) o ≤ y ∧ y ≤ min (o + J.hi + r) (o + L - 1) := by
  have hJ := J.le
  unfold boxOf Birth.Geometry.Ival.clip Birth.Geometry.Ival.sites absIv Birth.Geometry.Ival.ofEnds
    Birth.Geometry.Ival.pad Birth.Geometry.Ival.hi
  simp only [Finset.mem_Icc]
  push_cast
  omega

/-- **Boxes are monotone** in the interval and the collar (the smaller box meets `Λ`). -/
theorem boxOf_sites_sub {J J' : PP.Iv} {r r' : ℕ} {o : ℤ} (hL : 1 ≤ L) (h1 : J.lo - r ≤ (L : ℤ) - 1)
    (h2 : 0 ≤ J.hi + r) (hlo : J'.lo - r' ≤ J.lo - r) (hhi : J.hi + r ≤ J'.hi + r') :
    (boxOf o L J r).sites ⊆ (boxOf o L J' r').sites := by
  intro y hy
  rw [mem_boxOf_iff hL h1 h2] at hy
  rw [mem_boxOf_iff hL (by omega) (by omega)]
  omega

theorem sites_boxOf_sub_Icc {J : PP.Iv} {r : ℕ} {o : ℤ} (hL : 1 ≤ L) (h1 : J.lo - r ≤ (L : ℤ) - 1)
    (h2 : 0 ≤ J.hi + r) :
    (boxOf o L J r).sites ⊆ Finset.Icc (o + J.lo - r) (o + J.hi + r) := by
  intro y hy
  rw [mem_boxOf_iff hL h1 h2] at hy
  rw [Finset.mem_Icc]
  omega

/-! ## 4. Inclusions in the wide boxes; the booking in the window box; the dependency range -/

/-- **The local gate-scale box lies in `boxS`** when `12 ≤ K_cmp` (the guard meets `Λ`). -/
theorem boxSL_sub_boxS (bp : BoxPar) (P : PX.Params) (o : ℤ) (k : ℕ) (S : PP.Iv) (hK : 12 ≤ bp.Kcmp)
    (hL : 1 ≤ L) (h1 : S.lo ≤ (L : ℤ) - 1) (h2 : 0 ≤ S.hi) :
    (boxSL P o L k S).sites ⊆ (boxS bp P o L k S).sites := by
  unfold boxSL boxS
  have hr : 12 * P.a k ≤ bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) := by
    have := Nat.mul_le_mul_right (P.a k) hK
    omega
  have hr' : ((12 * P.a k : ℕ) : ℤ) ≤ ((bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) : ℕ) : ℤ) := by
    exact_mod_cast hr
  exact boxOf_sites_sub hL (by omega) (by omega) (by omega) (by omega)

/-- **The local gate-scale box of the rule lies in `boxB`** when `12 ≤ K_cmp`. -/
theorem boxBL_sub_boxB (bp : BoxPar) (P : PX.Params) (o : ℤ) (Z : GState L) (R : PP.Reg) (B : PP.Iv)
    (hK : 12 ≤ bp.Kcmp) (hL : 1 ≤ L) (h1 : (guardIv Z R B).lo ≤ (L : ℤ) - 1) (h2 : 0 ≤ (guardIv Z R B).hi) :
    (boxBL P o Z R B).sites ⊆ (boxB bp P o Z R B).sites := by
  unfold boxBL boxB
  have hr : 12 * P.a Z.st.k ≤ bp.Kcmp * P.a Z.st.k + (reach bp P Z.st.k + bp.Cinv * P.a Z.st.k + 3) := by
    have := Nat.mul_le_mul_right (P.a Z.st.k) hK
    omega
  have hr' : ((12 * P.a Z.st.k : ℕ) : ℤ) ≤
      ((bp.Kcmp * P.a Z.st.k + (reach bp P Z.st.k + bp.Cinv * P.a Z.st.k + 3) : ℕ) : ℤ) := by
    exact_mod_cast hr
  exact boxOf_sites_sub hL (by omega) (by omega) (by omega) (by omega)

/-- **The local window box lies in the old window box `boxP`** (the context contains the `12 a_k` collar of the
booking's hull, `QULd.preimage_lo_le_sub`, `le_preimage_hi_add`). -/
theorem boxPL_sub_boxP (bp : BoxPar) (P : PX.Params) (o : ℤ) (Q : Partition L) (book : Finset (Fin Q.n)) (k : ℕ)
    (hL : 1 ≤ L) : (boxPL P o L Q book k).sites ⊆ (RT.boxP bp P o L Q book k).sites := by
  unfold boxPL RT.boxP RT.ctxP
  have a1 := QULd.preimage_lo_le_sub (RT.pcells Q) (ivOf (Q.phys book)) (12 * P.a k)
  have a2 := QULd.le_preimage_hi_add (RT.pcells Q) (ivOf (Q.phys book)) (12 * P.a k)
  have hJ := (ivOf (Q.phys book)).le
  rcases RT.ivOf_bounds (Q.phys book) with ⟨h0, h1⟩ | ⟨-, -, hL0⟩
  · exact boxOf_sites_sub hL (by omega) (by omega) (by omega) (by omega)
  · omega

/-- **The physical booking lies in the local window box.** -/
theorem phys_mem_boxPL (P : PX.Params) (o : ℤ) (Q : Partition L) (book : Finset (Fin Q.n)) (k : ℕ)
    {y : Fin L} (hy : y ∈ Q.phys book) : o + ((y : ℕ) : ℤ) ∈ (boxPL P o L Q book k).sites := by
  have hL : 1 ≤ L := Fin.pos y
  have hne : (Q.phys book).Nonempty := ⟨y, hy⟩
  have hlo : (ivOf (Q.phys book)).lo ≤ ((y : ℕ) : ℤ) := by
    have h := Fin.le_def.1 ((Q.phys book).min'_le y hy)
    simp only [ivOf, hne, ↓reduceDIte]
    exact_mod_cast h
  have hhi : ((y : ℕ) : ℤ) ≤ (ivOf (Q.phys book)).hi := by
    have h := Fin.le_def.1 ((Q.phys book).le_max' y hy)
    simp only [ivOf, hne, ↓reduceDIte]
    exact_mod_cast h
  have hyL : ((y : ℕ) : ℤ) ≤ (L : ℤ) - 1 := by have := y.2; omega
  unfold boxPL
  rw [mem_boxOf_iff hL (by omega) (by omega)]
  omega

/-- **Dependency range of the window [Lean part]**: every site of the local window box lies within `12 a_k` of the
hull of the physical booking. -/
theorem boxPL_sites_sub (P : PX.Params) (o : ℤ) (Q : Partition L) (book : Finset (Fin Q.n)) (k : ℕ)
    (hL : 1 ≤ L) :
    (boxPL P o L Q book k).sites ⊆
      Finset.Icc (o + (ivOf (Q.phys book)).lo - (12 * P.a k : ℕ)) (o + (ivOf (Q.phys book)).hi + (12 * P.a k : ℕ)) := by
  unfold boxPL
  have hJ := (ivOf (Q.phys book)).le
  rcases RT.ivOf_bounds (Q.phys book) with ⟨h0, h1⟩ | ⟨-, -, hL0⟩
  · exact sites_boxOf_sub_Icc hL (by omega) (by omega)
  · omega

/-- **Dependency range of the gate scale [Lean]**: within `12 a_k` of the guard. -/
theorem boxSL_sites_sub (P : PX.Params) (o : ℤ) (k : ℕ) (S : PP.Iv) (hL : 1 ≤ L) (h1 : S.lo ≤ (L : ℤ) - 1)
    (h2 : 0 ≤ S.hi) :
    (boxSL P o L k S).sites ⊆ Finset.Icc (o + S.lo - (12 * P.a k : ℕ)) (o + S.hi + (12 * P.a k : ℕ)) := by
  unfold boxSL
  exact sites_boxOf_sub_Icc hL (by omega) (by omega)

/-! ## 5. Locality and homogeneity of the radius -/

/-- **The radius of a box reads only the disorder on the box.** -/
theorem radius_congr {Q : Birth.Geometry.Ival} {ω ω' : Disorder} (h : Birth.Records.AgreeOn Q ω ω') :
    Birth.Records.radius Q ω = Birth.Records.radius Q ω' := by
  unfold Birth.Records.radius
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hm : Q.Mem x := by
      simp only [Birth.Geometry.Ival.sites, Finset.mem_Icc] at hx
      exact hx
    rw [(h.1 x hm).1, (h.1 x hm).2]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [h.2 k hk.1 hk.2]

theorem rqWL_congr (P : PX.Params) {ω ω' : Disorder} (o : ℤ) (Q : Partition L) (book : Finset (Fin Q.n)) (k : ℕ)
    (h : Birth.Records.AgreeOn (boxPL P o L Q book k) ω ω') : rqWL P ω o L Q book k = rqWL P ω' o L Q book k :=
  radius_congr h

theorem gBL_congr (W : WPar) {ω ω' : Disorder} (o : ℤ) (k : ℕ) (S : PP.Iv)
    (h : Birth.Records.AgreeOn (boxSL W.P o L k S) ω ω') : gBL W ω o L k S = gBL W ω' o L k S := by
  unfold gBL rad
  rw [radius_congr h]

theorem thrBL_congr (P : PX.Params) (bp : BoxPar) {ω ω' : Disorder} (o : ℤ) (Z : GState L) (R : PP.Reg) (B : PP.Iv)
    (h : Birth.Records.AgreeOn (boxBL P o Z R B) ω ω') : thrBL P bp ω o Z R B = thrBL P bp ω' o Z R B := by
  unfold thrBL rad
  rw [radius_congr h]

/-- **Homogeneity**: if every coordinate read by the box is multiplied by `t ≥ 0`, so is the radius. -/
theorem radius_scale {Q : Birth.Geometry.Ival} {ω ω' : Disorder} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ y ∈ Q.sites, field ω' y = t * field ω y) (htr : ∀ y ∈ Q.sites, transverse ω' y = t * transverse ω y)
    (hb : ∀ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω' k = t * bond ω k) :
    Birth.Records.radius Q ω' = t * Birth.Records.radius Q ω := by
  unfold Birth.Records.radius
  have h : (∑ y ∈ Q.sites, (field ω' y ^ 2 + transverse ω' y ^ 2) + ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω' k ^ 2) =
      t ^ 2 * (∑ y ∈ Q.sites, (field ω y ^ 2 + transverse ω y ^ 2) +
        ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [hf y hy, htr y hy]
      ring
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [hb k hk]
      ring
  rw [h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- **Homogeneity under Type I's radial dilation `dil S u`** (`SLPolar.dil`): for a box inside `box e` all of whose
coordinates lie in `S`. -/
theorem radius_ofBox_dil (e : CD.Key) (S : Finset (QPT1Price.coords e)) {u : ℝ} (hu : 0 ≤ u)
    (x : QPT1Price.coords e → ℝ) (Q : Birth.Geometry.Ival) (hs : Q.sites ⊆ CD.box e)
    (hb : Finset.Icc (Q.lo - 1) Q.hi ⊆ CD.box e)
    (hS : ∀ c : QPT1Price.coords e, c.1.1 ∈ Q.sites ∨ c.1.1 ∈ Finset.Icc (Q.lo - 1) Q.hi → c ∈ S) :
    Birth.Records.radius Q (QPRLT1.ofBox e (ImbrieModel.SLPolar.dil S u x)) =
      u * Birth.Records.radius Q (QPRLT1.ofBox e x) := by
  apply radius_scale hu
  · intro y hy
    have hc := hS ⟨(y, 0), Finset.mem_product.2 ⟨hs hy, Finset.mem_univ _⟩⟩ (Or.inl hy)
    rw [QUT1Zero.field_ofBox_mem e _ (hs hy), QUT1Zero.field_ofBox_mem e _ (hs hy)]
    simp only [ImbrieModel.SLPolar.dil, hc, ↓reduceIte]
  · intro y hy
    have hc := hS ⟨(y, 1), Finset.mem_product.2 ⟨hs hy, Finset.mem_univ _⟩⟩ (Or.inl hy)
    rw [QFEcRq.transverse_ofBox_mem e _ (hs hy), QFEcRq.transverse_ofBox_mem e _ (hs hy)]
    simp only [ImbrieModel.SLPolar.dil, hc, ↓reduceIte]
  · intro k hk
    have hc := hS ⟨(k, 2), Finset.mem_product.2 ⟨hb hk, Finset.mem_univ _⟩⟩ (Or.inr hk)
    rw [QUT1Zero.bond_ofBox_mem e _ (hb hk), QUT1Zero.bond_ofBox_mem e _ (hb hk)]
    simp only [ImbrieModel.SLPolar.dil, hc, ↓reduceIte]

/-! ## 6. The gate: positivity from the new clause, and the local step of Theorem A -/

/-- **The new clause of `ruleGateL` gives a positive local gate radius.** -/
theorem rad_pos_of_ruleGateL (P : PX.Params) (bp : BoxPar) {ω : Disorder} {o : ℤ} {Z : GState L} {R : PP.Reg}
    {C B : PP.Iv} (hε : 0 < P.ε) (h : ruleGateL P bp ω o Z R C B = true) : 0 < rad ω (boxBL P o Z R B) := by
  simp only [ruleGateL, gapGate, Bool.and_eq_true, decide_eq_true_eq] at h
  have hpos := h.1.2
  unfold thrBL at hpos
  have he : 0 < P.ε ^ (bp.κB * P.a Z.st.k) := Real.rpow_pos_of_pos hε _
  by_contra hle
  have hle' := not_lt.1 hle
  nlinarith

/-- **(OBLIGATION 1, Theorem A's step at local boxes)**: a birth of the rule's step at `ruleGateL` satisfies `GapOKL`
at the state after the pass. Proved below (`gapOK_rule_stepL`). -/
def GapOKRuleStepLStmt : Prop :=
  ∀ {L : ℕ} (bp : BoxPar) (P : PX.Params) (par : PP.RegParams) (ϑ : ℝ → ℝ) (ω : Disorder) (o : ℤ),
    0 < P.ε → ∀ (Y : GState L) (R : PP.Reg) {q : PP.Iv × PP.Iv × PP.Iv},
      q ∈ bsG P par (ruleGateL P bp ω o) (gpassZ P) Y R → GapOKL ⟨P, par, bp, ϑ⟩ ω o (gpassZ P Y) q

theorem gapOK_rule_stepL : GapOKRuleStepLStmt := by
  intro L bp P par ϑ ω o hε Y R q hq
  have hmem : q ∈ births (PP.strongRegLog (cfg par Y.st.k)
      (oracleG P (ruleGateL P bp ω o) (gpassZ P) Y R) R).2 := hq
  have hgate := I1ActGate.strongRegLog_gate _ _ _ q.1 q.2.1 q.2.2 (I1ActGate.mem_births hmem)
  have hS := I1WAgree.births_guard _ _ _ hmem
  rw [oracleG_eq] at hgate hS
  have hrad := rad_pos_of_ruleGateL P bp hε hgate
  simp only [ruleGateL, gapGate, Bool.and_eq_true, decide_eq_true_eq] at hgate
  obtain ⟨-, hgap⟩ := hgate
  have hS' : q.2.2 = guardIv (gpassZ P Y) R q.2.1 := hS
  have h2g : 2 * gBL ⟨P, par, bp, ϑ⟩ ω o L (gpassZ P Y).st.k q.2.2 = thrBL P bp ω o (gpassZ P Y) R q.2.1 := by
    rw [hS']
    exact gB_eq_thrB_half P par bp ϑ ω o (gpassZ P Y) R q.2.1
  refine ⟨?_, fun y a a' haa => ?_⟩
  · have h1 : 0 < thrBL P bp ω o (gpassZ P Y) R q.2.1 :=
      mul_pos hrad (Real.rpow_pos_of_pos hε _)
    linarith
  · rw [h2g]
    obtain ⟨hh, hgap'⟩ := hgap (ctxOut (clip L q.2.1) (clip L q.2.2) y)
    have hl : lam (birthOp P (gpassZ P Y) q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) y = hh.eigenvalues := by
      unfold lam
      simp only [hh, ↓reduceDIte]
    rw [hl]
    exact hgap' a a' haa

/-! ## 7. (OBLIGATION 2) The radius floor on local boxes -/

/-- **(OBLIGATION 2, stated, not proved)**: the law of the radius of a box near `0`. A radius `< ρ` forces every one
of its `3 |Q| + 1` coordinates into `(−ρ, ρ)`; with marginal densities `≤ d` each has probability `≤ 2 d ρ`. -/
def RadFloorLawStmt (P : DisorderLaw) : Prop :=
  ∀ (Q : Birth.Geometry.Ival) (ρ : ℝ), 0 ≤ ρ →
    law P {ω | Birth.Records.radius Q ω < ρ} ≤ ENNReal.ofReal ((2 * (P.densityBound : ℝ) * ρ) ^ (3 * Q.len + 1))

/-- **The radius-floor clause** on a finite family of (local) boxes. -/
def RadFloor (ρ : ℝ) (Qs : Finset Birth.Geometry.Ival) : Set Disorder :=
  {ω | ∀ Q ∈ Qs, ρ ≤ Birth.Records.radius Q ω}

/-- **Its price** (union bound, from `RadFloorLawStmt`). -/
theorem radFloor_compl_le (P : DisorderLaw) (hP : RadFloorLawStmt P) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Qs : Finset Birth.Geometry.Ival) :
    law P (RadFloor ρ Qs)ᶜ ≤ ∑ Q ∈ Qs, ENNReal.ofReal ((2 * (P.densityBound : ℝ) * ρ) ^ (3 * Q.len + 1)) := by
  have hsub : (RadFloor ρ Qs)ᶜ ⊆ ⋃ Q ∈ Qs, {ω | Birth.Records.radius Q ω < ρ} := by
    intro ω hω
    simp only [RadFloor, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨Q, hQ, h⟩ := hω
    exact Set.mem_biUnion hQ h
  calc law P (RadFloor ρ Qs)ᶜ ≤ law P (⋃ Q ∈ Qs, {ω | Birth.Records.radius Q ω < ρ}) := MeasureTheory.measure_mono hsub
    _ ≤ ∑ Q ∈ Qs, law P {ω | Birth.Records.radius Q ω < ρ} := MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun Q _ => hP Q ρ hρ

end QFRlBox
