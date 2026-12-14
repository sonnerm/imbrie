import imbrie.QPMR2Cert
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCSel
import imbrie.QPBXTCCert
import imbrie.QPDRCert
import imbrie.QUBxRowsDR

/-! # QPBXTCCertB · SEL-CERT's open inputs `YPlanStmt`, `LinesStmt`: R1 verdict, repair, reduction

Round of 2026-12-08 after `QPBXTCCert` (log `QP_CERTB_log.md`). Target: the field
`QUFinO.RemainingNowOG.sel_cert` at `qStar`.

**R1 (mixed-stage groups): fine.** Nothing in the Lean certificate reads stages or an order of
the rows: `QPDR.CertSplit.ClassSplit` asks for weights `w` with
`Σ_{k ∈ group v, k ≠ v} blk v k · w k ≤ η_J · slope v · w v`, nothing else; `GeoOK` fixes the kind
of an off-block coordinate by `G.dist` alone, and `rate (up d) ≤ 3 = rate low` for `d > 0`, so the
classification never hurts. On paper the triangular bound is BW (77)
(`radial_envelope.md` 19, KC (3.9)): rows of a group ordered by their assigned components at the
root snapshot, valid for rows of any stage because of CP2-P §6.1's common snapshot (every cell of a
kept row's context is born by the row's clock, else the prebirth rule (57) erased the row).

**Interface defect found (D0, repaired here).** `QPBXTCCert.DRGeo.dist : KRow → ℤ → ℝ` cannot read
the class. But the row function `rowVal T F γ L Q c h` and its changed-and-affected region `S_h^*`
(BW (77), DR (8.6)) depend on the history `c.hist` (the affected cores), and `LinesStmt` asks `Pres67`
at `G.dist h x` for every `GeoOK` plan of every record, while `YPlanStmt` needs `G.dist h x ≳ D_ij`
for its own plans. A fixed `KRow`-only distance must be `≤ d_c(x, S_h^*)` for every record `c`
containing `h`; for records with a large affected core near `x` this forces `G.dist h x ≤ 0` where
another record's plan needs it large (unverified as a theorem, but no argument for a history-blind
`dist` exists). **Repair**: `DRGeoC` with `dist : T2Class → KRow → ℤ → ℝ`. This is a strict
generalisation (`geoOKC_ofGeo` is `Iff.rfl`; `yPlanC_of_yPlan`, `linesC_of_lines`): nothing is
weakened.

**Proved here:**
* `selCert_of_partsC`, **`selCert_F3OC`**: the field from `SpineStmt`, `CoincStmt`, `YPlanStmtC`,
  `LinesStmtC`, `0 < C.bt` (MEAS discharged by `QPMR2.measStmt_F3O`);
* CP2-P §6.3's weighted-matrix step, in the form the certificate needs, for groups with arbitrary
  distinct positions: `band_weights` (weights `w_v = b_v ∏_{ℓ before v} b_ℓ² / ρ^{pos v}`);
* `TriPlan` (a plan with triangular entry bounds in place of weights) and `TriPlan.toPlan`;
  `YTriStmtC` and `yPlanC_of_yTri`; **`selCert_F3OB`**, the headline from `SpineStmt`, `CoincStmt`,
  `YTriStmtC`, `LinesStmtC`;
* `blk_off_le`: under `GeoOK` an off-block entry is at most `3 · dim k` (the analytic half of
  KC (3.8));
* R3 (non-vacuity): `freeTri`, `geoOKC_freeTri`: a geometrically admissible plan for every record
  whose rows (at least one, at most `G_H`) have free active sites; `geoPlan_exists_T3`: a concrete
  one-row record at the actual constants `T3 P q`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop

namespace QPBXTCCertB

open CLEx QPBXTCSel QPBXTCCert

/-! ## 1. The repaired geometry: a class-dependent distance -/

section Geo

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- **DR's geometric parameters, reading the class** (repair of `QPBXTCCert.DRGeo`): the distance
`dist c h x` at which the upper entry of row `h` of the class `c` at site `x` is presented (DR (8.6),
`Pres67`; `≤ 0` means a lower entry, `Pres66`); on paper `d(x, S_h^*)` with `S_h^*` the changed
sites of `h` and the supports of the cores of `c.hist` affected by them (BW (77)); and the normalised
core gap `cg`. -/
structure DRGeoC where
  dist : T2Class → KRow → ℤ → ℝ
  cg : ℝ

/-- A history-blind geometry as a class-dependent one. -/
def DRGeoC.ofGeo (G : DRGeo) : DRGeoC := ⟨fun _ => G.dist, G.cg⟩

/-- **The geometric admissibility of a plan** at `G : DRGeoC` (as `QPBXTCCert.GeoOK`, the distance
reading the class). -/
def GeoOKC (G : DRGeoC) {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar) : Prop :=
  ∀ v : Fin c.rows.length, (FreeOwn P v ∨ CoreOwn G.cg P v) ∧
    ∀ k w, P.d.pivot (P.d.group v) k = some w → w ≠ v →
      P.kind v k =
        if 0 < G.dist c (c.rows.get v) k.1.1 then .up (G.dist c (c.rows.get v) k.1.1) else .low

/-- The repair is a strict generalisation: at a history-blind geometry it is `GeoOK`. -/
theorem geoOKC_ofGeo {G : DRGeo} {C : I1BRun.Consts} {dstar : ℝ}
    {P : Plan T F γ L e n c C dstar} : GeoOKC (DRGeoC.ofGeo G) P ↔ GeoOK G P := Iff.rfl

end Geo

/-! ## 2. The repaired frozen statements and the assembly -/

section Frozen
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (k : QUY2Erase.YConsts)
  (dR : DRGeoC) (C : I1BRun.Consts) (dstar : ℝ)

/-- **Y-PLAN, repaired geometry** (as `QPBXTCCert.YPlanStmt`, with `GeoOKC`). -/
def YPlanStmtC : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          Nonempty (QUY2Erase.YCert (copiesOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))
            (grade F γ ω L j i) k) ∧
          ∃ P : Plan T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ) C dstar,
            GeoOKC dR P

/-- **DR-LINES, repaired geometry** (as `QPBXTCCert.LinesStmt`, with `GeoOKC`). Paper route (DR
round, D0/D1): product box `A ⊇ D_c` (gates of `c.piv` only); M4 leading parts (`Lead.free` for
`FreeOwn` rows, gap `|a| ≥ g'`; `Lead.core` from the birth matrix `K_B`, BW 17, (76)); M2 Lipschitz
on segments; M1 presentations: `PresFree` (DR (8.3)), `Pres70` (DR (10.1), BW (70) with the safe
pivot (68)), `Pres67` at `dR.dist c h x = d(x, S_h^*)` (DR (8.6), BW (67), (77)), `Pres66`
(DR (8.4), BW (66)). -/
def LinesStmtC : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ (keep : SInfo L → Bool)
          (P : Plan T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ) C dstar),
          GeoOKC dR P → Nonempty (Lines P)

variable {F γ cut T2 k dR C dstar}

/-- The old Y-PLAN is the repaired one at the history-blind geometry. -/
theorem yPlanC_of_yPlan {G : DRGeo} (h : YPlanStmt F γ cut T2 k G C dstar) :
    YPlanStmtC F γ cut T2 k (DRGeoC.ofGeo G) C dstar := h

/-- The old DR-LINES is the repaired one at the history-blind geometry. -/
theorem linesC_of_lines {G : DRGeo} (h : LinesStmt F γ cut T2 G C dstar) :
    LinesStmtC F γ cut T2 (DRGeoC.ofGeo G) C dstar := h

/-- **SEL-CERT from its parts, repaired geometry** (the proof of `QPBXTCCert.selCert_of_parts`). -/
theorem selCert_of_partsC (hbt : 0 < C.bt)
    (hrows : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, ∀ keep : SInfo L → Bool,
          ((recC F γ L ω j i pv keep τ).rows.length : ℝ) ≤ (kOf T2 F γ).V * grade F γ ω L j i)
    (hco : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ((crd (QuC (key F γ ω L j i))).card : ℝ) ≤ (kOf T2 F γ).Cκ * grade F γ ω L j i)
    (hY : YPlanStmtC F γ cut T2 k dR C dstar) (hL : LinesStmtC F γ cut T2 dR C dstar)
    (hM : MeasStmt F γ cut T2) : SelCertStmt F γ cut T2 k := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hY L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, hYc, P, hG⟩ := hpv hf τ hτ hne
  obtain ⟨H⟩ := hL L ω j i t hf pv τ hτ hne keep P hG
  obtain ⟨hmd, hmr⟩ := hM L ω j i t hf pv τ hτ hne keep
  exact ⟨keep, hYc, keptRowsDR_of_plan hbt P H hmd hmr (hrows L ω j i t hf pv τ hτ keep)
    (hco L ω j i t hf)⟩

end Frozen

section F3
variable {P : DisorderLaw}

/-- **The field `sel_cert` of `QUFinO.RemainingNowOG` at `γ`** from `SpineStmt`, `CoincStmt`
(TREE-LINK, for the row clause), the repaired Y-PLAN and DR-LINES, and `0 < b̃`. MEAS is
`QPMR2.measStmt_F3O`, the coordinate clause `coords_F3`. -/
theorem selCert_F3OC (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    (hSp : QPBXTCLink.SpineStmt (QXFinal3.F3 P QUConst.qStar) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
    {dR : DRGeoC} {C : I1BRun.Consts} {dstar : ℝ} (hbt : 0 < C.bt)
    (hY : YPlanStmtC (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT dR C dstar)
    (hL : LinesStmtC (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) dR C
        dstar) :
    SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT := by
  have hTL := QPBXTCLink.treeLink_F3O_of γ hγ hSp hC
  refine selCert_of_partsC hbt ?_ ?_ hY hL (QPMR2.measStmt_F3O P γ)
  · intro L ω j i t hf pv τ hτ keep
    exact recRows_lex hγ hf (hTL L ω j i t hf) hτ pv keep
  · intro L ω j i t hf
    exact coords_F3 P QUConst.qStar (QUConst.condQ_qStar P).S_pos hγ L ω j i t hf

end F3

/-! ## 3. CP2-P §6.3: weights from triangular entry bounds (groups with arbitrary positions) -/

section Band
open Finset

variable {r g : ℕ} (grp : Fin r → Fin g) (pos : Fin r → ℕ) (b : Fin r → ℝ)

/-- `∏_{ℓ in the group of v, before v} b_ℓ²`. -/
def preP (v : Fin r) : ℝ :=
  ∏ l ∈ univ.filter (fun l => grp l = grp v ∧ pos l < pos v), b l ^ 2

/-- `∏_{ℓ in the group of v, strictly between v and k} b_ℓ²`. -/
def midP (v k : Fin r) : ℝ :=
  ∏ l ∈ univ.filter (fun l => grp l = grp v ∧ pos v < pos l ∧ pos l < pos k), b l ^ 2

/-- **The weights of CP2-P §6.3**: `w_v = b_v ∏_{ℓ before v} b_ℓ² / ρ^{pos v}` (`ρ = √ξ`). -/
def wOf (ρ : ℝ) (v : Fin r) : ℝ := b v * preP grp pos b v / ρ ^ pos v

variable {grp pos b}

theorem prod_sq_ge_one (hb : ∀ v, 1 ≤ b v) (s : Finset (Fin r)) : 1 ≤ ∏ l ∈ s, b l ^ 2 := by
  exact Finset.prod_induction (fun l => b l ^ 2) (fun x => 1 ≤ x)
    (fun _ _ ha hb' => one_le_mul_of_one_le_of_one_le ha hb') le_rfl
    (fun l _ => one_le_pow₀ (hb l))

theorem wOf_pos (hb : ∀ v, 1 ≤ b v) {ρ : ℝ} (hρ : 0 < ρ) (v : Fin r) : 0 < wOf grp pos b ρ v := by
  unfold wOf preP
  have h1 := prod_sq_ge_one hb (univ.filter (fun l => grp l = grp v ∧ pos l < pos v))
  have h2 : 0 < b v := lt_of_lt_of_le one_pos (hb v)
  positivity

/-- The products before `v` split at an earlier `k` of the same group. -/
theorem preP_split (hinj : ∀ v k, grp v = grp k → pos v = pos k → v = k) {k v : Fin r}
    (hg : grp k = grp v) (hlt : pos k < pos v) :
    preP grp pos b v = preP grp pos b k * b k ^ 2 * midP grp pos b k v := by
  unfold preP midP
  have hS : univ.filter (fun l => grp l = grp v ∧ pos l < pos v) =
      univ.filter (fun l => grp l = grp k ∧ pos l < pos k) ∪
        ({k} ∪ univ.filter (fun l => grp l = grp k ∧ pos k < pos l ∧ pos l < pos v)) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy (pos l) (pos k) with h | h | h
      · exact Or.inl ⟨h1.trans hg.symm, h⟩
      · exact Or.inr (Or.inl (hinj l k (h1.trans hg.symm) h))
      · exact Or.inr (Or.inr ⟨h1.trans hg.symm, h, h2⟩)
    · rintro (⟨h1, h2⟩ | rfl | ⟨h1, -, h3⟩)
      · exact ⟨h1.trans hg, h2.trans hlt⟩
      · exact ⟨hg, hlt⟩
      · exact ⟨h1.trans hg, h3⟩
  have d1 : Disjoint ({k} : Finset (Fin r))
      (univ.filter (fun l => grp l = grp k ∧ pos k < pos l ∧ pos l < pos v)) := by
    rw [Finset.disjoint_left]
    intro l hl h2
    rw [mem_singleton] at hl
    rw [hl] at h2
    exact lt_irrefl _ (mem_filter.mp h2).2.2.1
  have d2 : Disjoint (univ.filter (fun l => grp l = grp k ∧ pos l < pos k))
      ({k} ∪ univ.filter (fun l => grp l = grp k ∧ pos k < pos l ∧ pos l < pos v)) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton] at h1 h2
    rcases h2 with rfl | h2
    · exact lt_irrefl _ h1.2
    · exact lt_asymm h1.2 h2.2.1
  rw [hS, prod_union d2, prod_union d1, prod_singleton, mul_assoc]

/-- `Σ_{d ∈ D} ρ^d ≤ ρ/(1 − ρ)` for exponents `d ≥ 1`. -/
theorem sum_pow_le_of_one_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 1 ≤ d) : ∑ d ∈ D, ρ ^ d ≤ ρ / (1 - ρ) := by
  have hsub : D ⊆ Finset.Ico 1 (D.sup id + 1) := by
    intro d hd
    rw [Finset.mem_Ico]
    exact ⟨hD d hd, Nat.lt_succ_of_le (Finset.le_sup (f := id) hd)⟩
  calc ∑ d ∈ D, ρ ^ d ≤ ∑ d ∈ Finset.Ico 1 (D.sup id + 1), ρ ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg h0 _
    _ ≤ ρ ^ 1 / (1 - ρ) := geom_sum_Ico_le_of_lt_one h0 h1
    _ = ρ / (1 - ρ) := by rw [pow_one]

/-- One side of a group: distinct exponents `≥ 1`. -/
theorem sum_side_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (S : Finset (Fin r)) (f : Fin r → ℕ)
    (hf : ∀ k ∈ S, 1 ≤ f k) (hfi : ∀ k ∈ S, ∀ k' ∈ S, f k = f k' → k = k') :
    ∑ k ∈ S, ρ ^ f k ≤ ρ / (1 - ρ) := by
  rw [← Finset.sum_image (f := fun d => ρ ^ d) hfi]
  refine sum_pow_le_of_one_le h0 h1 _ fun d hd => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
  exact hf k hk

/-- **CP2-P §6.3 (the weighted-matrix step), for a group with distinct positions**: lower entries
`J v k ≤ B s_v b_v b_k` (`k` before `v`, KC (3.8)) and upper entries
`J v k · b_v b_k ∏_{between} b_ℓ² ≤ B s_v ρ^{2(pos k − pos v)}` (`k` after `v`, KC (3.9)–(3.10)) give
`Σ_{k ≠ v} J v k w_k ≤ (2Bρ/(1 − ρ)) s_v w_v` at the weights `wOf`. -/
theorem band_weights (hinj : ∀ v k, grp v = grp k → pos v = pos k → v = k)
    (hb : ∀ v, 1 ≤ b v) {B ρ : ℝ} (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (J : Fin r → Fin r → ℝ) (s : Fin r → ℝ) (hs : ∀ v, 0 ≤ s v)
    (hlow : ∀ v k, grp k = grp v → pos k < pos v → J v k ≤ B * s v * (b v * b k))
    (hup : ∀ v k, grp k = grp v → pos v < pos k →
      J v k * (b v * b k * midP grp pos b v k) ≤ B * s v * ρ ^ (2 * (pos k - pos v)))
    (v : Fin r) :
    ∑ k ∈ (univ.filter (grp · = grp v)).erase v, J v k * wOf grp pos b ρ k ≤
      2 * B * ρ / (1 - ρ) * (s v * wOf grp pos b ρ v) := by
  set S := (univ.filter (grp · = grp v)).erase v with hSdef
  have hmemS : ∀ k ∈ S, k ≠ v ∧ grp k = grp v := fun k hk => by
    rw [hSdef, mem_erase, mem_filter] at hk
    exact ⟨hk.1, hk.2.2⟩
  have hbpos : ∀ l, 0 < b l := fun l => lt_of_lt_of_le one_pos (hb l)
  have hmid : ∀ l l', 1 ≤ midP grp pos b l l' := fun l l' => prod_sq_ge_one hb _
  set W := B * s v * wOf grp pos b ρ v with hW
  have hW0 : 0 ≤ W := mul_nonneg (mul_nonneg hB (hs v)) (wOf_pos hb hρ0 v).le
  let δ : Fin r → ℕ := fun k => if pos k < pos v then pos v - pos k else pos k - pos v
  -- each term
  have hterm : ∀ k ∈ S, J v k * wOf grp pos b ρ k ≤ W * ρ ^ δ k := by
    intro k hk
    obtain ⟨hkv, hg⟩ := hmemS k hk
    by_cases hlt : pos k < pos v
    · have hδ : δ k = pos v - pos k := by simp only [δ, hlt, ↓reduceIte]
      rw [hδ]
      have hsplit := preP_split (b := b) hinj hg hlt
      have hpw : ρ ^ pos v = ρ ^ pos k * ρ ^ (pos v - pos k) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      have hX : 0 ≤ b k * preP grp pos b k / ρ ^ pos k := (wOf_pos hb hρ0 k).le
      have hc : 0 ≤ B * s v * (b v * b k) :=
        mul_nonneg (mul_nonneg hB (hs v)) (mul_nonneg (hbpos v).le (hbpos k).le)
      have hρd : 0 < ρ ^ (pos v - pos k) := pow_pos hρ0 _
      have heq : W * ρ ^ (pos v - pos k) =
          B * s v * (b v * b k) * midP grp pos b k v * (b k * preP grp pos b k / ρ ^ pos k) := by
        rw [hW]; unfold wOf; rw [hsplit, hpw]
        rw [div_mul_eq_div_div, ← mul_div_assoc, div_mul_cancel₀ _ hρd.ne',
          ← mul_div_assoc, ← mul_div_assoc, sq]
        congr 1
        ac_rfl
      rw [heq]
      unfold wOf
      calc J v k * (b k * preP grp pos b k / ρ ^ pos k)
          ≤ B * s v * (b v * b k) * (b k * preP grp pos b k / ρ ^ pos k) :=
            mul_le_mul_of_nonneg_right (hlow v k hg hlt) hX
        _ ≤ B * s v * (b v * b k) * midP grp pos b k v * (b k * preP grp pos b k / ρ ^ pos k) := by
            refine mul_le_mul_of_nonneg_right ?_ hX
            exact le_mul_of_one_le_right hc (hmid k v)
    · have hgt : pos v < pos k := by
        rcases lt_or_eq_of_le (not_lt.mp hlt) with h | h
        · exact h
        · exact absurd (hinj k v hg h.symm) hkv
      have hδ : δ k = pos k - pos v := by simp only [δ, hlt, ↓reduceIte]
      rw [hδ]
      have hsplit := preP_split (b := b) hinj hg.symm hgt
      have hpw : ρ ^ pos k = ρ ^ pos v * ρ ^ (pos k - pos v) := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le]
      have hρd : 0 < ρ ^ (pos k - pos v) := pow_pos hρ0 _
      have hY : 0 ≤ b v * preP grp pos b v / (ρ ^ pos v * ρ ^ (pos k - pos v)) := by
        rw [div_mul_eq_div_div]
        exact div_nonneg (wOf_pos hb hρ0 v).le hρd.le
      have h2 : ρ ^ (2 * (pos k - pos v)) = ρ ^ (pos k - pos v) * ρ ^ (pos k - pos v) := by
        rw [two_mul, pow_add]
      have hl : J v k * wOf grp pos b ρ k =
          J v k * (b v * b k * midP grp pos b v k) *
            (b v * preP grp pos b v / (ρ ^ pos v * ρ ^ (pos k - pos v))) := by
        unfold wOf; rw [hsplit, hpw]
        rw [← mul_div_assoc, ← mul_div_assoc, sq]
        congr 1
        ac_rfl
      have hr : W * ρ ^ (pos k - pos v) =
          B * s v * ρ ^ (2 * (pos k - pos v)) *
            (b v * preP grp pos b v / (ρ ^ pos v * ρ ^ (pos k - pos v))) := by
        rw [hW, h2]; unfold wOf
        rw [div_mul_eq_div_div, ← mul_div_assoc (B * s v * _), ← mul_assoc (B * s v),
          mul_right_comm _ (ρ ^ (pos k - pos v)) (b v * _ / _),
          mul_div_cancel_right₀ _ hρd.ne']
        ac_rfl
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_right (hup v k hg hgt) hY
  -- the geometric sum
  have hgeo : ∑ k ∈ S, ρ ^ δ k ≤ 2 * (ρ / (1 - ρ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k => pos k < pos v)]
    have e1 : ∑ k ∈ S.filter (fun k => pos k < pos v), ρ ^ δ k =
        ∑ k ∈ S.filter (fun k => pos k < pos v), ρ ^ (pos v - pos k) :=
      Finset.sum_congr rfl fun k hk => by
        have h := (mem_filter.mp hk).2
        rw [show δ k = pos v - pos k by simp only [δ, h, ↓reduceIte]]
    have e2 : ∑ k ∈ S.filter (fun k => ¬ pos k < pos v), ρ ^ δ k =
        ∑ k ∈ S.filter (fun k => ¬ pos k < pos v), ρ ^ (pos k - pos v) :=
      Finset.sum_congr rfl fun k hk => by
        have h := (mem_filter.mp hk).2
        rw [show δ k = pos k - pos v by simp only [δ, h, ↓reduceIte]]
    rw [e1, e2, two_mul]
    refine add_le_add (sum_side_le hρ0.le hρ1 _ _ ?_ ?_) (sum_side_le hρ0.le hρ1 _ _ ?_ ?_)
    · intro k hk; have := (mem_filter.mp hk).2; omega
    · intro k hk k' hk' he
      have h1 := (mem_filter.mp hk).2
      have h2 := (mem_filter.mp hk').2
      exact hinj k k' ((hmemS k (mem_filter.mp hk).1).2.trans (hmemS k' (mem_filter.mp hk').1).2.symm)
        (by omega)
    · intro k hk
      have h1 := (mem_filter.mp hk).2
      have hm := hmemS k (mem_filter.mp hk).1
      have : pos k ≠ pos v := fun h => hm.1 (hinj k v hm.2 h)
      omega
    · intro k hk k' hk' he
      have h1 := (mem_filter.mp hk).2
      have h2 := (mem_filter.mp hk').2
      exact hinj k k' ((hmemS k (mem_filter.mp hk).1).2.trans (hmemS k' (mem_filter.mp hk').1).2.symm)
        (by omega)
  calc ∑ k ∈ S, J v k * wOf grp pos b ρ k ≤ ∑ k ∈ S, W * ρ ^ δ k := Finset.sum_le_sum hterm
    _ = W * ∑ k ∈ S, ρ ^ δ k := by rw [Finset.mul_sum]
    _ ≤ W * (2 * (ρ / (1 - ρ))) := mul_le_mul_of_nonneg_left hgeo hW0
    _ = 2 * B * ρ / (1 - ρ) * (s v * wOf grp pos b ρ v) := by rw [hW]; ring

end Band

/-! ## 4. Triangular plans: `Plan` with KC's entry bounds in place of the weights -/

section Tri
open QPDR QUBxRowsDR

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class)

/-- **A triangular plan** (Y-PLAN's numeric part in the paper's form, CP2-P §6.3, KC (3.7)–(3.10)):
the fields of `QPBXTCCert.Plan` except the weights, plus a position of every row inside its group
(distinct within a group: BW 19 orders a group by its assigned components), factors `b_v ≥ 1`
(KC (3.7): `b_v = exp((κ_B log(1/ε) + c₁) m_v)`; `1` for free rows), constants `B ≥ 0`,
`0 < ρ < 1` (`ρ = √ξ`) with `2Bρ/(1 − ρ) ≤ η_J` ((6.4)), and the entry bounds at the plan's rates:
lower entries `≤ B s_v b_v b_k` (KC (3.8)), upper entries
`≤ B s_v ρ^{2(pos k − pos v)} / (b_v b_k ∏_{between} b_ℓ²)` (KC (3.9)–(3.10), BW (77)). -/
structure TriPlan (C : I1BRun.Consts) (dstar : ℝ) where
  d : CertData (QuC e) c.rows.length
  kind : Fin c.rows.length → (cc T F γ L e n c d).coords → PK
  g' : Fin c.rows.length → ℝ
  hblk : ∀ j k i, d.pivot j k = some i → d.group i = j
  groups_pos : 0 < d.groups
  groups_le : d.groups ≤ (kOf T F γ).GH
  pivot_ne : ∀ i, ∃ k, d.pivot (d.group i) k = some i
  tags_le : ((∑ i, d.tag i : ℕ) : ℝ) ≤ (kOf T F γ).Csig * n
  dim_le : ∀ i, ((cc T F γ L e n c d).dim i : ℝ) ≤ (kOf T F γ).CR * max 1 (d.tag i : ℝ)
  slope_ge : ∀ i, (kOf T F γ).g0 * (F.P γ).ε ^ ((kOf T F γ).κB * d.tag i) ≤ d.slope i
  slope_le : ∀ v, d.slope v ≤ g' v - blk (d.pivot (d.group v)) (fun v k => (kind v k).rate C dstar) v v
  slope_nonneg : ∀ v, 0 ≤ d.slope v
  pos : Fin c.rows.length → ℕ
  pos_inj : ∀ v k, d.group v = d.group k → pos v = pos k → v = k
  b : Fin c.rows.length → ℝ
  b_ge : ∀ v, 1 ≤ b v
  B : ℝ
  ρ : ℝ
  B_nonneg : 0 ≤ B
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  eta_le : 2 * B * ρ / (1 - ρ) ≤ (kOf T F γ).ηJ
  lower : ∀ v k, d.group k = d.group v → pos k < pos v →
    blk (d.pivot (d.group v)) (fun v k => (kind v k).rate C dstar) v k ≤ B * d.slope v * (b v * b k)
  upper : ∀ v k, d.group k = d.group v → pos v < pos k →
    blk (d.pivot (d.group v)) (fun v k => (kind v k).rate C dstar) v k *
        (b v * b k * midP d.group pos b v k) ≤ B * d.slope v * ρ ^ (2 * (pos k - pos v))

variable {T F γ L e n c}

/-- **The plan of a triangular plan** (weights `wOf`, `band_weights`). -/
def TriPlan.toPlan {C : I1BRun.Consts} {dstar : ℝ} (P : TriPlan T F γ L e n c C dstar) :
    Plan T F γ L e n c C dstar where
  d := P.d
  kind := P.kind
  g' := P.g'
  w := wOf P.d.group P.pos P.b P.ρ
  hblk := P.hblk
  groups_pos := P.groups_pos
  groups_le := P.groups_le
  pivot_ne := P.pivot_ne
  tags_le := P.tags_le
  dim_le := P.dim_le
  slope_ge := P.slope_ge
  slope_le := P.slope_le
  w_pos := wOf_pos P.b_ge P.ρ_pos
  weights := fun v =>
    (band_weights P.pos_inj P.b_ge P.B_nonneg P.ρ_pos P.ρ_lt _ _ P.slope_nonneg P.lower P.upper v).trans
      (mul_le_mul_of_nonneg_right P.eta_le
        (mul_nonneg (P.slope_nonneg v) (wOf_pos P.b_ge P.ρ_pos v).le))

/-- `rate (up d) ≤ 3` for `d > 0`, `rate low = 3`: the kinds `GeoOK` gives off the own block. -/
theorem rate_geo_le (C : I1BRun.Consts) (dstar D : ℝ) :
    (if 0 < D then PK.up D else PK.low).rate C dstar ≤ 3 := by
  split_ifs with h
  · show 3 * C.bt ^ (D / C.Cbox) ≤ 3
    have h1 : C.bt ^ (D / C.Cbox) ≤ 1 :=
      Real.rpow_le_one C.hbt.1 (by linarith [C.hbt.2]) (div_nonneg h.le C.hCbox.le)
    linarith
  · show (3 : ℝ) ≤ 3
    exact le_rfl

theorem blk_le_three {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι] (b : κ → Option ι)
    (β : ι → κ → ℝ) (v k : ι) (h : ∀ x, b x = some k → β v x ≤ 3) :
    blk b β v k ≤ 3 * ((Finset.univ.filter fun x => b x = some k).card : ℝ) := by
  unfold blk
  calc ∑ x ∈ Finset.univ.filter (fun x => b x = some k), β v x
      ≤ ∑ _x ∈ Finset.univ.filter (fun x => b x = some k), (3 : ℝ) :=
        Finset.sum_le_sum fun x hx => h x (Finset.mem_filter.mp hx).2
    _ = 3 * ((Finset.univ.filter fun x => b x = some k).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **The analytic half of KC (3.8)**: with `GeoOK`'s kinds off the own block, the entry of row `v`
on the block of another row `k` of its group is at most `3 · dim k` (so `lower` follows from the
numeric `3 C_R max(1, m_k) ≤ B s_v b_v b_k`). -/
theorem blk_off_le (G : DRGeoC) {C : I1BRun.Consts} {dstar : ℝ}
    (d : CertData (QuC e) c.rows.length) (kind : Fin c.rows.length → (cc T F γ L e n c d).coords → PK)
    (hoff : ∀ v x w, d.pivot (d.group v) x = some w → w ≠ v →
      kind v x = if 0 < G.dist c (c.rows.get v) x.1.1 then .up (G.dist c (c.rows.get v) x.1.1) else .low)
    {v k : Fin c.rows.length} (hkv : k ≠ v) (hg : d.group k = d.group v) :
    blk (d.pivot (d.group v)) (fun v x => (kind v x).rate C dstar) v k ≤
      3 * ((cc T F γ L e n c d).dim k : ℝ) := by
  refine (blk_le_three _ _ v k fun x hx => ?_).trans (le_of_eq ?_)
  · show (kind v x).rate C dstar ≤ 3
    rw [hoff v x k hx hkv]
    exact rate_geo_le C dstar _
  · congr 2
    show _ = SMTypeII.dim d.group d.pivot k
    unfold SMTypeII.dim
    rw [hg]

end Tri

/-! ## 5. Y-PLAN as a triangular plan; the headline -/

section FrozenTri
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (k : QUY2Erase.YConsts)
  (dR : DRGeoC) (C : I1BRun.Consts) (dstar : ℝ)

/-- **Y-TRI (Opus; CP2-B §§4–9, KC (3.7)–(3.10), BW 18–19, 22)**: per capped shell a pivot rule
(paper: every BoxOK birth); per surviving term a selection (paper: erase the seven deletion sets of
(9.1), keep the rest) whose erased copies carry a Y certificate and whose record has a triangular
plan (groups = side × Hall slot × pivot kind, `G_H = 4D` (8.3); each component at most once per group;
rows ordered by their assigned components; own blocks by §8.4; tags `≤ C_Σ n` by (8.6)) that is
geometrically admissible at DR's parameters `dR`. The weights are no longer asked: `TriPlan.toPlan`
builds them (`band_weights`). -/
def YTriStmtC : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          Nonempty (QUY2Erase.YCert (copiesOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))
            (grade F γ ω L j i) k) ∧
          ∃ P : TriPlan T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ)
            C dstar, GeoOKC dR P.toPlan

variable {F γ cut T2 k dR C dstar}

/-- **Y-PLAN from Y-TRI** (the weights by CP2-P §6.3, `band_weights`). -/
theorem yPlanC_of_yTri (h : YTriStmtC F γ cut T2 k dR C dstar) : YPlanStmtC F γ cut T2 k dR C dstar := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := h L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, hY, P, hG⟩ := hpv hf τ hτ hne
  exact ⟨keep, hY, P.toPlan, hG⟩

end FrozenTri

section F3B

/-- **Headline: the field `sel_cert` of `QUFinO.RemainingNowO` at `γ`** (exactly
`SelCertStmt (F3 P qStar) γ (cutYO (F3 P qStar) γ (2/3)) (T3 P qStar) kT`) from `SpineStmt`,
`CoincStmt` and the two residuals Y-TRI (`YTriStmtC`) and DR-LINES (`LinesStmtC`) at one choice of
DR's parameters `dR`, `C` (with `0 < b̃`), `d*`. -/
theorem selCert_F3OB (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    (hSp : QPBXTCLink.SpineStmt (QXFinal3.F3 P QUConst.qStar) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
    {dR : DRGeoC} {C : I1BRun.Consts} {dstar : ℝ} (hbt : 0 < C.bt)
    (hY : YTriStmtC (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT dR C dstar)
    (hL : LinesStmtC (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) dR C
        dstar) :
    SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT :=
  selCert_F3OC P hγ hSp hC hbt (yPlanC_of_yTri hY) hL

/-- **The field itself, for all `γ`** (the type of `QUFinO.RemainingNowOG.sel_cert`), from the
parts at every `γ` in range. -/
theorem selCert_field_B (P : DisorderLaw)
    (hSp : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCLink.SpineStmt (QXFinal3.F3 P QUConst.qStar) γ)
    (hC : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCLink.CoincStmt (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
    (hYL : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      ∃ (dR : DRGeoC) (C : I1BRun.Consts) (dstar : ℝ), 0 < C.bt ∧
        YTriStmtC (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
          QPBXY.kT dR C dstar ∧
        LinesStmtC (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
          dR C dstar) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
        (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
        QPBXY.kT := by
  intro γ hγ
  obtain ⟨dR, C, dstar, hbt, hY, hL⟩ := hYL γ hγ
  exact selCert_F3OB P hγ (hSp γ hγ) (hC γ hγ) hbt hY hL

end F3B

/-! ## 6. R3: geometrically admissible plans with rows exist -/

section Free
open QUBxRowsDR

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- The free data: every row its own group, its pivot the field coordinate `(s v, 0)`, slope `g₀`,
tag `0`. -/
def freeData (s : Fin c.rows.length → ℤ) (g0 : ℝ) : CertData (QuC e) c.rows.length :=
  ⟨c.rows.length, id, fun j x => if x.1 = (s j, 0) then some j else none, fun _ => g0, fun _ => 0⟩

theorem freeData_piv_iff (s : Fin c.rows.length → ℤ) (g0 : ℝ) (j i : Fin c.rows.length)
    (x : crd (QuC e)) :
    (freeData (e := e) s g0).pivot j x = some i ↔ x.1 = (s j, 0) ∧ i = j := by
  show (if x.1 = (s j, 0) then some j else none) = some i ↔ _
  split_ifs with h
  · simp only [Option.some.injEq, h, true_and]; exact eq_comm
  · simp [h]

theorem freeData_filter (s : Fin c.rows.length → ℤ) (hs : ∀ v, s v ∈ QuC e) (g0 : ℝ)
    (v : Fin c.rows.length) :
    Finset.univ.filter (fun x : crd (QuC e) => (freeData (e := e) s g0).pivot v x = some v) =
      {⟨(s v, 0), by simp [crd, hs v]⟩} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    freeData_piv_iff, and_true]
  constructor
  · intro h; exact Subtype.ext h
  · rintro rfl; rfl

/-- **A free plan** (R3): for a record whose rows (at least one, at most `G_H`) have active sites
`s v` in the sample box that lie in no quantum interval of an earlier birth, every row in its own
group with the free own block `(s v, 0)` (`a = 2`, tag `0`, slope `g₀`). Singleton groups: no
off-block entries, so the triangle is empty. Needs `g₀ ≤ 2 − rate(free)`, `rate(free) = max (2b̃/(1 − b̃)) (2/5)` (true at `b̃ ≤ 1/3`). -/
def freeTri (C : I1BRun.Consts) (dstar : ℝ) (s : Fin c.rows.length → ℤ) (hs : ∀ v, s v ∈ QuC e)
    (hr : 0 < c.rows.length) (hG : c.rows.length ≤ (kOf T F γ).GH) (hS : 0 ≤ (kOf T F γ).Csig)
    (hR : 1 ≤ (kOf T F γ).CR) (hg0 : 0 ≤ (kOf T F γ).g0)
    (hg1 : (kOf T F γ).g0 ≤ 2 - max (2 * (C.bt / (1 - C.bt))) (2 / 5)) (hη : 0 ≤ (kOf T F γ).ηJ) :
    TriPlan T F γ L e n c C dstar where
  d := freeData s (kOf T F γ).g0
  kind := fun v x => if x.1 = (s v, 0) then .free 2 else .low
  g' := fun _ => 2
  hblk := by
    intro j k i h
    exact ((freeData_piv_iff s _ j i k).mp h).2
  groups_pos := hr
  groups_le := hG
  pivot_ne := fun i => ⟨⟨(s i, 0), by simp [crd, hs i]⟩, (freeData_piv_iff s _ i i _).mpr ⟨rfl, rfl⟩⟩
  tags_le := by
    have h0 : ((∑ i, (freeData (e := e) s (kOf T F γ).g0).tag i : ℕ) : ℝ) = 0 := by
      simp [freeData]
    rw [h0]; exact mul_nonneg hS (Nat.cast_nonneg n)
  dim_le := by
    refine fun (i : Fin c.rows.length) => ?_
    have hd : ((cc T F γ L e n c (freeData s (kOf T F γ).g0)).dim i : ℝ) = 1 := by
      have h1 : (cc T F γ L e n c (freeData s (kOf T F γ).g0)).dim i = 1 := by
        exact Finset.card_eq_one.mpr ⟨_, freeData_filter s hs (kOf T F γ).g0 i⟩
      simp [h1]
    rw [hd]
    have ht : ((freeData (e := e) s (kOf T F γ).g0).tag i : ℝ) = 0 := by simp [freeData]
    rw [ht, max_eq_left zero_le_one, mul_one]
    exact_mod_cast hR
  slope_ge := by
    intro i
    have ht : ((freeData (e := e) s (kOf T F γ).g0).tag i : ℝ) = 0 := by simp [freeData]
    rw [ht, mul_zero, Real.rpow_zero, mul_one]
    exact le_rfl
  slope_le := by
    intro v
    show (kOf T F γ).g0 ≤ 2 - ∑ x ∈ Finset.univ.filter
      (fun x => (freeData (e := e) s (kOf T F γ).g0).pivot v x = some v),
        (if x.1 = (s v, 0) then PK.free 2 else PK.low).rate C dstar
    rw [freeData_filter s hs, Finset.sum_singleton]
    simp only [↓reduceIte]
    show (kOf T F γ).g0 ≤ 2 - max (2 * (C.bt / (1 - C.bt))) (2 / 5)
    exact hg1
  slope_nonneg := fun _ => hg0
  pos := fun _ => 0
  pos_inj := fun _ _ h _ => h
  b := fun _ => 1
  b_ge := fun _ => le_rfl
  B := 0
  ρ := 1 / 2
  B_nonneg := le_rfl
  ρ_pos := by norm_num
  ρ_lt := by norm_num
  eta_le := by norm_num; exact hη
  lower := fun _ _ _ h => absurd h (lt_irrefl 0)
  upper := fun _ _ _ h => absurd h (lt_irrefl 0)

/-- **The free plan is geometrically admissible** at every `G`, given the free sites. -/
theorem geoOKC_freeTri (G : DRGeoC) (C : I1BRun.Consts) (dstar : ℝ) (s : Fin c.rows.length → ℤ)
    (hs : ∀ v, s v ∈ QuC e) (hact : ∀ v, s v ∈ act (c.rows.get v))
    (hfree : ∀ v, ∀ b ∈ c.hist, b.k < (c.rows.get v).t → ¬ InQ b (s v))
    (hr : 0 < c.rows.length) (hG : c.rows.length ≤ (kOf T F γ).GH) (hS : 0 ≤ (kOf T F γ).Csig)
    (hR : 1 ≤ (kOf T F γ).CR) (hg0 : 0 ≤ (kOf T F γ).g0)
    (hg1 : (kOf T F γ).g0 ≤ 2 - max (2 * (C.bt / (1 - C.bt))) (2 / 5)) (hη : 0 ≤ (kOf T F γ).ηJ) :
    GeoOKC G (freeTri (L := L) (n := n) C dstar s hs hr hG hS hR hg0 hg1 hη).toPlan := by
  intro v
  refine ⟨Or.inl ⟨s v, 2, by norm_num, hact v, hfree v, fun k => ?_, by rfl, fun k hk => ?_, le_of_eq ?_⟩,
    fun k w hk hw => ?_⟩
  · show (freeData (e := e) s (kOf T F γ).g0).pivot v k = some v ↔ k.1 = (s v, 0)
    rw [freeData_piv_iff]; simp
  · have h := ((freeData_piv_iff (e := e) s (kOf T F γ).g0 v v k).mp hk).1
    show (if k.1 = (s v, 0) then PK.free 2 else PK.low) = PK.free 2
    simp only [h, ↓reduceIte]
  · show (2 : ℝ) = |(2 : ℝ)|
    norm_num
  · exact absurd ((freeData_piv_iff (e := e) s (kOf T F γ).g0 v w k).mp hk).2 hw

/-- A one-row record: one kept row at stage `0`, window `[x, x]`, labels `{x}` and `∅`; empty
mask, history and pivots. -/
def oneRow (x : ℤ) : T2Class :=
  ⟨∅, [], [⟨0, ⟨x, x, le_rfl⟩, {x}, ∅⟩], []⟩

/-- **R3 at the actual constants**: for every key `e` and site `x ∈ QuC e`, every `G`, `C`, `d*`, the
one-row record has a triangular plan at `T3 P q`, `F3 P q` that is geometrically admissible. So
`YTriStmtC`'s DR half is satisfiable with a row, and `LinesStmtC` has content at it (the own-block
lines of a free label). -/
theorem geoPlan_exists_T3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    {x : ℤ} (hx : x ∈ QuC e) (G : DRGeoC) (C : I1BRun.Consts) (dstar : ℝ) :
    0 < (oneRow x).rows.length ∧
      ∃ TP : TriPlan (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ L e n (oneRow x) C dstar,
        GeoOKC G TP.toPlan := by
  have hbt := C.hbt
  have hq : C.bt / (1 - C.bt) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hg1 : (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).g0 ≤
      2 - max (2 * (C.bt / (1 - C.bt))) (2 / 5) := by
    have hmx : max (2 * (C.bt / (1 - C.bt))) (2 / 5) ≤ 1 := max_le (by linarith) (by norm_num)
    have hg : QPConstEx.g0T2 = 4 / 5 := by norm_num [QPConstEx.g0T2]
    show QPConstEx.g0T2 ≤ _
    rw [hg]; linarith
  have hr : 0 < (oneRow x).rows.length := by simp [oneRow]
  refine ⟨hr, freeTri C dstar (fun _ => x) (fun _ => hx) hr
    (by show 1 ≤ QPConstEx.GHT2; norm_num [QPConstEx.GHT2])
    (by show (0 : ℝ) ≤ QPConstEx.CsigT2; norm_num [QPConstEx.CsigT2])
    (by show (1 : ℝ) ≤ QPConstEx.CRT2; norm_num [QPConstEx.CRT2])
    (by show (0 : ℝ) ≤ QPConstEx.g0T2; norm_num [QPConstEx.g0T2]) hg1
    (by show (0 : ℝ) ≤ QPConstEx.ηJT2; norm_num [QPConstEx.ηJT2]), ?_⟩
  refine geoOKC_freeTri G C dstar _ _ (fun v => ?_) (fun v b hb => ?_) _ _ _ _ _ _ _
  · have hv : (oneRow x).rows.get v = ⟨0, ⟨x, x, le_rfl⟩, {x}, ∅⟩ := by
      have : v = ⟨0, hr⟩ := Fin.ext (by have := v.2; simp [oneRow] at this ⊢; omega)
      subst this; rfl
    rw [hv]
    simp [act]
  · simp [oneRow] at hb

end Free

end QPBXTCCertB
