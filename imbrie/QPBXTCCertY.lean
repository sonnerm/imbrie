import imbrie.QPBXTCCertPL
import imbrie.QUNCWin
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTCStopRule
import imbrie.QUCovWeight
import imbrie.QPBXTCSel
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertB
import imbrie.QPBXTCCertP
import imbrie.QPDRCert
import imbrie.QUBxRowsDR
import imbrie.QCBud

/-! # QPBXTCCertY · Y-TRI (the Y half of SEL-CERT, Type II): content check, slot data, ladder

Round of 2026-12-08, package Y-TRI. Log: `QP_CERTY_log.md`. Target: `QPBXTCCertP.YTriStmtP`.

**§1 Content check (proved).** At a capped shell, given the open pieces of the no-cap route and
TREE-LINK at the rule `YRuleF3CO` (whose cut is `cutYO`, the cut of `YTriStmtP` at `F3`), some surviving
term `τ` (in `ltYCx … cutYO`, `lEvalC τ ≠ 0`) has total copy grade `> C_E n`
(`QUNCWin.capFail_budSum_gt`). For that `τ`, `content_check` proves both claims below.
* The erase-all selection has no `YCert` at `kT`.
* Every selection with a `YCert` keeps copies of total grade `≥ Σ − C_E(kT, V_T) n`
  and strictly greater than `124 n`. Its record has at least 125 rows since each copy has grade `≤ n`.

Thus erase-all never witnesses `YTriStmtP` at such a shell. The theorem assumes `CapFail`.

**§2 Slot data → admissible triangular plan (proved, no residual).** `Slots` (= `Good`, via `GoodS`):
groups, positions, own-block witnesses (`OwnW`: free site / safe recorded pivot), disjoint blocks,
tags, block sizes, slopes, factors `b`, `B`, `ρ`, and the entry bounds at the distance's kinds.
`Slots.toTri`, `Slots.geoOKP_toTri`, **`yPlanR_goodS`**: `YPlanR (GoodS …)`.

**§3 KC's numerics (proved).** `SlotsG` (structural slots, no numerics), `DistLin` (the frozen distance
bound `u m_v + v' m_k + 2K Σ m_ℓ + δ₀ Δ`), `KCNum` (numeric conditions), **`SlotsG.ofKC`**: slots with
`b_v = e^{λ m_v}`, `s_v = g₀ ε^{κ_B m_v}` from the three; `kc310` (KC (3.10)), `kc38` (KC (3.8)),
`entW_le_dist`, `slotsG_oneRow` (non-vacuity).

**§4 Hall (proved).** `hall_groups`: groups (side, kind, slot) and positions from
`EndpointPivot.exists_endpoint_assignment`.

**§5–6 Frozen and headline.** `YCertR sel` (CP2-B §§4–9), `YSlotsR sel u v' K δ₀` (B4–B7),
`YInertR` (from `QPBXTCCertPL`); `yTriStmtP_of_parts`; at `F3`: `kcNum_T3` (`B = 4`, `ρ = 1/12`,
`c₁ = 14`), `drConsts_T3`, `YThrF3`, **`yTri_F3`**, **`selCert_field_Y`**.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop

namespace QPBXTCCertY

open CLEx QUCovWeight QPBXTCSel QPBXTCCert QPBXTCCertB QPBXTCCertP

/-! ## 1. The content check: erase-all fails at capped shells; a lower bound on the kept grade -/

section Content

/-- Total grade of a list of copies. -/
def totN (cs : List Copy) : ℕ := (cs.map Copy.nh).sum

/-- Kept grade of a list of copies. -/
def keptN (cs : List Copy) : ℕ := ((cs.filter fun c => c.kept).map Copy.nh).sum

theorem totN_eq (cs : List Copy) : totN cs = (erasedN cs).sum + keptN cs := by
  induction cs with
  | nil => simp [totN, keptN, erasedN]
  | cons a l ih =>
    unfold totN keptN erasedN at ih ⊢
    cases h : a.kept <;> simp [h] <;> omega

/-- **The kept grade of a selection with a Y certificate** is at least the total grade minus
`C_E(k, V) n` (`QUY2Erase.erased_sum_le`). -/
theorem kept_ge {cs : List Copy} {n : ℕ} {k : QUY2Erase.YConsts} {V : ℝ} (Y : QUY2Erase.YCert cs n k)
    (hV : (cs.length : ℝ) ≤ V * n) :
    (totN cs : ℝ) - QUY2Erase.CE k V * n ≤ keptN cs := by
  have h := QUY2Erase.erased_sum_le Y hV
  have e : (totN cs : ℝ) = ((erasedN cs).sum : ℕ) + (keptN cs : ℝ) := by
    rw [totN_eq]; push_cast; ring
  linarith

variable {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ)

theorem map_nh_nodeCopies (keep : SInfo L → Bool) :
    ∀ l : List (SInfo L × List KRow),
      (nodeCopies val keep l).map Copy.nh = l.flatMap fun p => p.2.map fun _ => p.1.grade
  | [] => rfl
  | p :: l => by
      have ih := map_nh_nodeCopies keep l
      unfold nodeCopies at ih ⊢
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
      simp [Function.comp_def]

/-- At erase-all, the erased grades are all the grades. -/
theorem erasedN_false (τ : LEx L) :
    (erasedN (copiesOf plusAt val (fun _ => false) τ)).sum = totN (copiesOf plusAt val (fun _ => false) τ) := by
  unfold copiesOf totN
  rw [erasedN_nodeCopies, map_nh_nodeCopies]
  simp

theorem keptN_false (τ : LEx L) : keptN (copiesOf plusAt val (fun _ => false) τ) = 0 := by
  have h1 := totN_eq (copiesOf plusAt val (fun _ => false) τ)
  rw [erasedN_false] at h1
  omega

/-- The kept copies are the kept rows (one copy per transferred row). -/
theorem length_keptRowsOf_eq (keep : SInfo L → Bool) (τ : LEx L) :
    (keptRowsOf plusAt val (fun σ _ => keep σ) τ).length =
      ((copiesOf plusAt val keep τ).filter fun c => c.kept).length := by
  unfold keptRowsOf copiesOf
  generalize shellRows plusAt val τ = l
  induction l with
  | nil => rfl
  | cons p l ih =>
      unfold nodeCopies at ih ⊢
      rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, List.length_append,
        List.length_append, ih]
      congr 1
      cases hk : keep p.1 <;> simp [hk, List.filter_map, Function.comp_def]

/-- Positive kept grade gives a kept copy. -/
theorem kept_len_pos {cs : List Copy} (h : 0 < keptN cs) : 0 < (cs.filter fun c => c.kept).length := by
  unfold keptN at h
  rcases hl : cs.filter (fun c => c.kept) with _ | ⟨a, l⟩
  · rw [hl] at h; simp at h
  · rw [hl, List.length_cons]; omega

/-- Copies of grade at most `n`: kept count `≥ keptN / n`. -/
theorem keptN_le_len_mul {cs : List Copy} {n : ℕ} (h : ∀ c ∈ cs, c.nh ≤ n) :
    keptN cs ≤ (cs.filter fun c => c.kept).length * n := by
  unfold keptN
  have h' : ∀ x ∈ (cs.filter fun c => c.kept).map Copy.nh, x ≤ n := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact h c (List.mem_of_mem_filter hc)
  have := List.sum_le_length_nsmul _ n h'
  simpa [mul_comm] using this

end Content

section ContentF3
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- Surviving terms of `YRuleF3CO` are the surviving terms of `ltYCx … cutYO`. -/
theorem mem_ltsC_iff {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx} {τ : CLEx L} :
    τ ∈ ltsC (toLExpC (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ)) L ω j i t ↔
      τ ∈ ltYCx (QXFinal3.F3 P q) γ (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2 / 3)) L ω j i t ∧
        lEvalC τ ≠ 0 := by
  unfold ltsC
  rw [List.mem_filter, decide_eq_true_iff]
  rfl

/-- `C_E(k_T, V_T) ≤ C_E` of `cBX` (`124` of slack). -/
theorem CE_kT_le_cBX (q : QXFinal3.Par) :
    QUY2Erase.CE QPBXY.kT QUY2Count.VcT ≤ (QXFinal3.cBX q).CE - 124 := by
  rw [(cBX_CE_V q).1]; exact CE_VcT_slack

variable (P q γ) in
/-- The copies of a term at `F3` under a selection. -/
abbrev csF3 {L : ℕ} (ω : Disorder) (keep : SInfo L → Bool) (τ : CLEx L) : List Copy :=
  copiesOf (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep (toL τ)

/-- **The content check.** At a capped shell, given the open pieces and TREE-LINK at `YRuleF3CO`,
some surviving term of `YTriStmtP`'s term set has total copy grade `> C_E n`; for it the erase-all
selection has no `YCert` at `kT`, and every selection with a `YCert` keeps grade
`≥ Σ − C_E(kT,V_T) n > 124 n` and its record (any pivot rule) has at least one row. -/
theorem content_check (hS : 0 < q.S) (hq : q.cO = 2000 ∧ q.cB = 100000 ∧ q.cW = 150000)
    (hγ : (QXFinal3.F3 P q).InRange γ)
    (hOP : QUNCWin.OpenPieces (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ)) {θ : ℝ}
    (hTL : QUNCWin.TreeLinkY (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) θ)
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx} (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) :
    ∃ τ ∈ ltYCx (QXFinal3.F3 P q) γ (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2 / 3)) L ω j i t,
      lEvalC τ ≠ 0 ∧
      (QXFinal3.cBX q).CE * grade (QXFinal3.F3 P q) γ ω L j i <
        (totN (csF3 P q γ ω (fun _ => false) τ) : ℝ) ∧
      IsEmpty (QUY2Erase.YCert (csF3 P q γ ω (fun _ => false) τ) (grade (QXFinal3.F3 P q) γ ω L j i)
        QPBXY.kT) ∧
      ∀ keep : SInfo L → Bool,
        Nonempty (QUY2Erase.YCert (csF3 P q γ ω keep τ) (grade (QXFinal3.F3 P q) γ ω L j i) QPBXY.kT) →
          (totN (csF3 P q γ ω keep τ) : ℝ) -
              QUY2Erase.CE QPBXY.kT QUY2Count.VcT * grade (QXFinal3.F3 P q) γ ω L j i ≤
            keptN (csF3 P q γ ω keep τ) ∧
          124 * (grade (QXFinal3.F3 P q) γ ω L j i : ℝ) < keptN (csF3 P q γ ω keep τ) ∧
          ∀ pv : PX.FH.BirthRec → Bool,
            0 < (recC (QXFinal3.F3 P q) γ L ω j i pv keep τ).rows.length ∧
            124 * grade (QXFinal3.F3 P q) γ ω L j i <
              (recC (QXFinal3.F3 P q) γ L ω j i pv keep τ).rows.length *
                grade (QXFinal3.F3 P q) γ ω L j i := by
  obtain ⟨τ, hτ, hgt⟩ := QUNCWin.capFail_budSum_gt hS hq hγ hOP hTL hf
  have hτ' := mem_ltsC_iff.mp hτ
  have hτl : τ ∈ labelingsC (stdPlanC ((QPBXTCLink.YRuleF3CO (P := P) (q := q) γ).cut L ω j i t))
      (texShellAtC (QXFinal3.F3 P q) γ ω L j i t) := hτ'.1
  have hers : ∀ keep : SInfo L → Bool,
      ((ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ).sum : ℕ) =
        totN (csF3 P q γ ω keep τ) := by
    intro keep
    rw [QUNCWin.ersOfC_false]
    unfold totN csF3 copiesOf
    rw [map_nh_nodeCopies]
  have hn0 : (0 : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := Nat.cast_nonneg _
  have hCE := CE_kT_le_cBX q
  have hmain : ∀ keep : SInfo L → Bool,
      Nonempty (QUY2Erase.YCert (csF3 P q γ ω keep τ) (grade (QXFinal3.F3 P q) γ ω L j i) QPBXY.kT) →
        (totN (csF3 P q γ ω keep τ) : ℝ) -
            QUY2Erase.CE QPBXY.kT QUY2Count.VcT * grade (QXFinal3.F3 P q) γ ω L j i ≤
          keptN (csF3 P q γ ω keep τ) ∧
        124 * (grade (QXFinal3.F3 P q) γ ω L j i : ℝ) < keptN (csF3 P q γ ω keep τ) := by
    intro keep ⟨Y⟩
    have hlen := QUNCWin.copies_len_le_of_TL_cut (hTL L ω j i t hf) (plusRun (QXFinal3.F3 P q) γ ω L)
      (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep τ hτl
    have hV := QUY2Count.copies_le_F3_of_len P q hγ hf hlen
    have h1 := kept_ge Y hV
    have h2 : (QXFinal3.cBX q).CE * grade (QXFinal3.F3 P q) γ ω L j i <
        (totN (csF3 P q γ ω keep τ) : ℝ) := by
      rw [← hers keep]; exact hgt
    have h3 := mul_le_mul_of_nonneg_right hCE hn0
    refine ⟨h1, ?_⟩
    linarith only [h1, h2, h3]
  refine ⟨τ, hτ'.1, hτ'.2, by rw [← hers]; exact hgt, ⟨fun Y => ?_⟩, fun keep hY => ?_⟩
  · have h := (hmain _ ⟨Y⟩).2
    rw [keptN_false] at h
    simp only [CharP.cast_eq_zero] at h
    linarith
  · obtain ⟨h1, h2⟩ := hmain keep hY
    refine ⟨h1, h2, fun pv => ?_⟩
    have hk : 0 < keptN (csF3 P q γ ω keep τ) := by
      have : (0 : ℝ) < keptN (csF3 P q γ ω keep τ) :=
        lt_of_le_of_lt (mul_nonneg (by norm_num) hn0) h2
      exact_mod_cast this
    have hp := hRecRowsCC (QXFinal3.F3 P q) γ L ω j i t
      (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2 / 3) L ω j i t)
      (fun σ _ => keep σ) (QPBXY.pivOf (QXFinal3.F3 P q) γ L ω j i pv) τ hτ'.1
    have e1 : (recC (QXFinal3.F3 P q) γ L ω j i pv keep τ).rows.length =
        (keptRowsOf (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω)
          (fun σ _ => keep σ) (toL τ)).length := hp.length_eq
    rw [e1, length_keptRowsOf_eq]
    refine ⟨kept_len_pos hk, ?_⟩
    have hle : ∀ c ∈ csF3 P q γ ω keep τ, c.nh ≤ grade (QXFinal3.F3 P q) γ ω L j i := by
      intro c hc
      have hg := QUNCWin.ers_false_le_grade _ hf hτ
      rw [QUNCWin.ersOfC_false] at hg
      apply hg
      have hm : c.nh ∈ (csF3 P q γ ω keep τ).map Copy.nh := List.mem_map_of_mem hc
      unfold csF3 copiesOf at hm
      rwa [map_nh_nodeCopies] at hm
    have h3 := keptN_le_len_mul hle
    have h4 : (124 * grade (QXFinal3.F3 P q) γ ω L j i : ℝ) <
        (((csF3 P q γ ω keep τ).filter fun c => c.kept).length * grade (QXFinal3.F3 P q) γ ω L j i : ℕ) := by
      push_cast
      exact h2.trans_le (by exact_mod_cast h3)
    exact_mod_cast h4

end ContentF3

/-! ## 2. Slot data and the admissible triangular plan (`Good`, `YPlanR Good`) -/

section Slots
open QPDR QUBxRowsDR

/-- Coordinate `k` lies in the own block of a witness: the field coordinate `(s, 0)` of a free site;
every coordinate of a site of the birth box of a core pivot, and the left boundary bond `(−1, 2)` when the box
contains site `0` (repair R1, `QR_M11W_log.md`: `K_B` reads `J_{−1}` there). -/
def InBlk (F : RuleFam) (γ : ℝ) (L : ℕ) {e : CD.Key} : OwnW → crd (QuC e) → Prop
  | .free s, k => k.1 = (s, 0)
  | .core b, k => k.1.1 ∈ QUBxRowsRef.bbox F γ L b.k b.S ∨
      (k.1 = ((-1 : ℤ), 2) ∧ (0 : ℤ) ∈ QUBxRowsRef.bbox F γ L b.k b.S)

/-- The own block of a witness, as a finset of sample coordinates. -/
def blkS (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (o : OwnW) : Finset (crd (QuC e)) :=
  Finset.univ.filter fun k => InBlk F γ L o k

/-- The tag of a witness: `0` (free), `a_{k+1}` (core). -/
def tagW (F : RuleFam) (γ : ℝ) : OwnW → ℕ
  | .free _ => 0
  | .core b => (F.P γ).a (b.k + 1)

/-- The kind of the own block: `free 2`, `core m`. -/
def kindW (F : RuleFam) (γ : ℝ) : OwnW → PK
  | .free _ => .free 2
  | .core b => .core ((F.P γ).a (b.k + 1))

/-- The leading gap of the own block: `2` (free), `cg ε^{κ_B m}` (core). -/
def gW (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) : OwnW → ℝ
  | .free _ => 2
  | .core b => G.cg * (F.P γ).ε ^ ((kOf T F γ).κB * ((F.P γ).a (b.k + 1) : ℕ))

/-- The off-block kind read from the channel-aware distance (`GeoOKP`'s second clause). -/
def offK (G : DRGeoP) (c : T2Class) (h : KRow) {e : CD.Key} (k : crd (QuC e)) : PK :=
  if 0 < G.dist c h k.1 then .up (G.dist c h k.1) else .low

/-- The entry of row `h` on a block `S` of another row of its group (off-block kinds). -/
def entW (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (c : T2Class) (h : KRow) {e : CD.Key}
    (S : Finset (crd (QuC e))) : ℝ :=
  ∑ x ∈ S, (offK G c h x).rate C dstar

/-- **Slot data of a record** (`Good`; the paper's `SlotData`, CP2-B §8, KC (3.7)–(3.10), CP2-P §6.3).
Structural: `D` groups (`≤ G_H`), the group `grp` and position `pos` of each row (distinct within a
group: BW 19 orders a group by its assigned components), the own-block witness `own` of each row (a
free active site, or a recorded SAFE pivot birth: `OwnOK`), nonempty blocks, disjoint within a group.
Counting: tags `≤ C_Σ n` (CP2-B (8.6)), block sizes `≤ C_R max(1, m)` (box count).
Numeric: slopes `s v ∈ [g₀ ε^{κ_B m}, g'_v − |own block| · rate(own)]`, factors `b_v ≥ 1`, `B ≥ 0`,
`0 < ρ < 1` with `2Bρ/(1−ρ) ≤ η_J`, and the entry bounds (KC (3.8) lower, (3.9)–(3.10) upper) at the
off-block kinds of the distance `G.dist` (geometric input: the distance; numeric: the inequality). -/
structure Slots (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class)
    (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) where
  D : ℕ
  D_pos : 0 < D
  D_le : D ≤ (kOf T F γ).GH
  grp : Fin c.rows.length → Fin D
  pos : Fin c.rows.length → ℕ
  pos_inj : ∀ v k, grp v = grp k → pos v = pos k → v = k
  own : Fin c.rows.length → OwnW
  own_ok : ∀ v, OwnOK G c (c.rows.get v) (own v)
  blk_ne : ∀ v, (blkS F γ L e (own v)).Nonempty
  disj : ∀ v w, grp v = grp w → v ≠ w → ∀ k : crd (QuC e), InBlk F γ L (own v) k →
    ¬ InBlk F γ L (own w) k
  tags : ((∑ v, tagW F γ (own v) : ℕ) : ℝ) ≤ (kOf T F γ).Csig * n
  dims : ∀ v, ((blkS F γ L e (own v)).card : ℝ) ≤ (kOf T F γ).CR * max 1 (tagW F γ (own v) : ℝ)
  s : Fin c.rows.length → ℝ
  s_ge : ∀ v, (kOf T F γ).g0 * (F.P γ).ε ^ ((kOf T F γ).κB * (tagW F γ (own v) : ℕ)) ≤ s v
  s_le : ∀ v, s v ≤ gW T F γ G (own v) - (blkS F γ L e (own v)).card * (kindW F γ (own v)).rate C dstar
  s_nonneg : ∀ v, 0 ≤ s v
  b : Fin c.rows.length → ℝ
  b_ge : ∀ v, 1 ≤ b v
  B : ℝ
  ρ : ℝ
  B_nonneg : 0 ≤ B
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  eta_le : 2 * B * ρ / (1 - ρ) ≤ (kOf T F γ).ηJ
  lower : ∀ v k, grp k = grp v → pos k < pos v →
    entW G C dstar c (c.rows.get v) (blkS F γ L e (own k)) ≤ B * s v * (b v * b k)
  upper : ∀ v k, grp k = grp v → pos v < pos k →
    entW G C dstar c (c.rows.get v) (blkS F γ L e (own k)) * (b v * b k * midP grp pos b v k) ≤
      B * s v * ρ ^ (2 * (pos k - pos v))

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
  {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}

namespace Slots

variable (S : Slots T F γ L e n c G C dstar)

/-- The pivot map: the row of group `j` whose own block contains `x`. -/
def piv (j : Fin S.D) (x : crd (QuC e)) : Option (Fin c.rows.length) :=
  if h : ∃ v, S.grp v = j ∧ InBlk F γ L (S.own v) x then some (Classical.choose h) else none

theorem piv_iff (j : Fin S.D) (x : crd (QuC e)) (v : Fin c.rows.length) :
    S.piv j x = some v ↔ S.grp v = j ∧ InBlk F γ L (S.own v) x := by
  unfold piv
  split_ifs with h
  · have hs := Classical.choose_spec h
    constructor
    · intro he
      rw [Option.some.injEq] at he
      rw [← he]; exact hs
    · rintro ⟨hv, hx⟩
      rw [Option.some.injEq]
      by_contra hne
      exact S.disj _ _ (hs.1.trans hv.symm) hne x hs.2 hx
  · simp only [false_iff]
    exact fun hv => h ⟨v, hv⟩

/-- The certificate data of slot data. -/
def data : CertData (QuC e) c.rows.length :=
  ⟨S.D, S.grp, S.piv, S.s, fun v => tagW F γ (S.own v)⟩

/-- The kinds: own kind on the own block, the distance's kind elsewhere. -/
def kind (v : Fin c.rows.length) (x : crd (QuC e)) : PK :=
  if InBlk F γ L (S.own v) x then kindW F γ (S.own v) else offK G c (c.rows.get v) x

theorem filter_eq {v k : Fin c.rows.length} (hg : S.grp k = S.grp v) :
    Finset.univ.filter (fun x => S.piv (S.grp v) x = some k) = blkS F γ L e (S.own k) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, piv_iff, blkS, hg]

theorem blk_own (v : Fin c.rows.length) :
    blk (S.piv (S.grp v)) (fun v x => (S.kind v x).rate C dstar) v v =
      (blkS F γ L e (S.own v)).card * (kindW F γ (S.own v)).rate C dstar := by
  unfold blk
  rw [S.filter_eq rfl, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : InBlk F γ L (S.own v) x := (Finset.mem_filter.mp hx).2
  simp only [kind, hx', ↓reduceIte]

theorem blk_off {v k : Fin c.rows.length} (hg : S.grp k = S.grp v) (hkv : k ≠ v) :
    blk (S.piv (S.grp v)) (fun v x => (S.kind v x).rate C dstar) v k =
      entW G C dstar c (c.rows.get v) (blkS F γ L e (S.own k)) := by
  unfold blk entW
  rw [S.filter_eq hg]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : InBlk F γ L (S.own k) x := (Finset.mem_filter.mp hx).2
  have hnv : ¬ InBlk F γ L (S.own v) x := fun h => S.disj v k hg.symm (Ne.symm hkv) x h hx'
  simp only [kind, hnv, ↓reduceIte]

theorem ne_of_pos_lt {v k : Fin c.rows.length} (h : S.pos k < S.pos v) : k ≠ v := by
  rintro rfl; exact lt_irrefl _ h

/-- **The triangular plan of slot data.** -/
def toTri : TriPlan T F γ L e n c C dstar where
  d := S.data
  kind := S.kind
  g' := fun v => gW T F γ G (S.own v)
  hblk := fun j k i h => ((S.piv_iff j k i).mp h).1
  groups_pos := S.D_pos
  groups_le := S.D_le
  pivot_ne := fun i => by
    obtain ⟨x, hx⟩ := S.blk_ne i
    exact ⟨x, (S.piv_iff _ x i).mpr ⟨rfl, (Finset.mem_filter.mp hx).2⟩⟩
  tags_le := S.tags
  dim_le := fun (i : Fin c.rows.length) => by
    have h : (cc T F γ L e n c S.data).dim i = (blkS F γ L e (S.own i)).card := by
      show (Finset.univ.filter fun k => S.piv (S.grp i) k = some i).card = _
      rw [S.filter_eq rfl]
    rw [h]; exact S.dims i
  slope_ge := S.s_ge
  slope_le := fun v => by
    show S.s v ≤ gW T F γ G (S.own v) - blk (S.piv (S.grp v)) (fun v x => (S.kind v x).rate C dstar) v v
    rw [S.blk_own]; exact S.s_le v
  slope_nonneg := S.s_nonneg
  pos := S.pos
  pos_inj := S.pos_inj
  b := S.b
  b_ge := S.b_ge
  B := S.B
  ρ := S.ρ
  B_nonneg := S.B_nonneg
  ρ_pos := S.ρ_pos
  ρ_lt := S.ρ_lt
  eta_le := S.eta_le
  lower := fun v k hg hp => by
    show blk (S.piv (S.grp v)) (fun v x => (S.kind v x).rate C dstar) v k ≤ _
    rw [S.blk_off hg (S.ne_of_pos_lt hp)]; exact S.lower v k hg hp
  upper := fun v k hg hp => by
    show blk (S.piv (S.grp v)) (fun v x => (S.kind v x).rate C dstar) v k * _ ≤ _
    rw [S.blk_off hg (fun h => by rw [h] at hp; exact lt_irrefl _ hp)]; exact S.upper v k hg hp

/-- **The plan of slot data is geometrically admissible** (`GeoOKP`): own blocks free or safe core
(from `own_ok`), off-block kinds from `G.dist` (by construction). -/
theorem geoOKP_toTri : GeoOKP G S.toTri.toPlan := by
  intro v
  refine ⟨?_, fun k w hk hw => ?_⟩
  · have hok := S.own_ok v
    rcases ho : S.own v with s | b
    · rw [ho] at hok
      obtain ⟨hs, hq⟩ := hok
      refine Or.inl ⟨s, 2, by norm_num, hs, hq, fun k => ?_, ?_, fun k hk => ?_, ?_⟩
      · show S.piv (S.grp v) k = some v ↔ _
        rw [S.piv_iff, ho]; simp [InBlk]
      · show tagW F γ (S.own v) = 0
        rw [ho]; rfl
      · have hk' := ((S.piv_iff _ k v).mp hk).2
        show S.kind v k = _
        simp only [kind, hk', ↓reduceIte]
        rw [ho]; rfl
      · show gW T F γ G (S.own v) ≤ |(2 : ℝ)|
        rw [ho]; simp [gW]
    · rw [ho] at hok
      obtain ⟨h1, h2, h3, h4⟩ := hok
      refine Or.inr ⟨b, h1, h2, h3, h4, fun k => ?_, ?_, fun k hk => ?_, ?_⟩
      · show S.piv (S.grp v) k = some v ↔ _
        rw [S.piv_iff, ho]; simp [InBlk]
      · show tagW F γ (S.own v) = _
        rw [ho]; rfl
      · have hk' := ((S.piv_iff _ k v).mp hk).2
        show S.kind v k = .core (tagW F γ (S.own v))
        simp only [kind, hk', ↓reduceIte]
        rw [ho]; rfl
      · show gW T F γ G (S.own v) ≤ _
        rw [ho]
        show G.cg * (F.P γ).ε ^ ((kOf T F γ).κB * ((F.P γ).a (b.k + 1) : ℕ)) ≤
          G.cg * (F.P γ).ε ^ ((kOf T F γ).κB * (tagW F γ (S.own v) : ℕ))
        rw [ho]; rfl
  · have ⟨hgw, hkw⟩ := (S.piv_iff _ k w).mp hk
    have hnv : ¬ InBlk F γ L (S.own v) k := fun h => S.disj v w hgw.symm (Ne.symm hw) k h hkw
    show S.kind v k = _
    simp only [kind, hnv, ↓reduceIte, offK]

end Slots

/-- **`Good`**: the record has slot data at `(T, F, γ, G, C, d*)`. -/
def GoodS (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) :
    (L : ℕ) → CD.Key → ℕ → T2Class → Prop :=
  fun L e n c => Nonempty (Slots T F γ L e n c G C dstar)

/-- **Y-PLAN from slot data (proved, no residual)**: `YPlanR (GoodS …)`. -/
theorem yPlanR_goodS (F : RuleFam) (γ : ℝ) (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) :
    YPlanR F γ T G C dstar (GoodS T F γ G C dstar) :=
  fun _ _ _ _ ⟨S⟩ => ⟨S.toTri, S.geoOKP_toTri⟩

end Slots

/-! ## 3. KC's numerics: slot data from structural slots, a distance bound and constants -/

section KC
open QUBxRowsDR

/-- **Structural slot data** (no numerics): groups, positions, own-block witnesses (free site / safe
recorded pivot), nonempty blocks disjoint within a group, the tag sum and the block sizes. On paper:
Hall (B4: `grp`, `pos`), pivots (B5: `own`, `own_ok`, `disj`, `dims`), tags (B6). -/
structure SlotsG (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class)
    (G : DRGeoP) where
  D : ℕ
  D_pos : 0 < D
  D_le : D ≤ (kOf T F γ).GH
  grp : Fin c.rows.length → Fin D
  pos : Fin c.rows.length → ℕ
  pos_inj : ∀ v k, grp v = grp k → pos v = pos k → v = k
  own : Fin c.rows.length → OwnW
  own_ok : ∀ v, OwnOK G c (c.rows.get v) (own v)
  blk_ne : ∀ v, (blkS F γ L e (own v)).Nonempty
  disj : ∀ v w, grp v = grp w → v ≠ w → ∀ k : crd (QuC e), InBlk F γ L (own v) k →
    ¬ InBlk F γ L (own w) k
  tags : ((∑ v, tagW F γ (own v) : ℕ) : ℝ) ≤ (kOf T F γ).Csig * n
  dims : ∀ v, ((blkS F γ L e (own v)).card : ℝ) ≤ (kOf T F γ).CR * max 1 (tagW F γ (own v) : ℝ)

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} {G : DRGeoP}

/-- The tag sum of the rows strictly between `v` and `k` in `v`'s group. -/
def SlotsG.mid (S : SlotsG T F γ L e n c G) (v k : Fin c.rows.length) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l => S.grp l = S.grp v ∧ S.pos v < S.pos l ∧ S.pos l < S.pos k),
    (tagW F γ (S.own l) : ℝ)

/-- **DIST (KC (3.9), BW (77); geometric, frozen per record)**: for `v` before `k` in a group, every
coordinate of `k`'s own block is at channel-aware distance at least
`u m_v + v' m_k + 2K Σ_{between} m_ℓ + δ₀ (pos k − pos v)` from row `v` (`G.dist`). Paper:
`u = K_A − c₀`, `v' = K_A − K_Q`, `K = K_A`; `δ₀` is the unit spacing of free pivot sites (for core
groups it is absorbed by the tags, `m ≥ 1`). -/
def SlotsG.DistLin (S : SlotsG T F γ L e n c G) (u v' K δ0 : ℝ) : Prop :=
  ∀ v k, S.grp k = S.grp v → S.pos v < S.pos k → ∀ x ∈ blkS F γ L e (S.own k),
    u * (tagW F γ (S.own v) : ℝ) + v' * (tagW F γ (S.own k) : ℝ) + 2 * K * S.mid v k +
      δ0 * ((S.pos k - S.pos v : ℕ) : ℝ) ≤ G.dist c (c.rows.get v) x.1

/-- **KC's numeric conditions** (KC (3.7)–(3.10), DR (10.3), CP2-P (6.4)) at a family, `γ`, constants `C`,
`d*`, `cg`, with `ℓ = log(1/ε)`, `β = log(1/b̃)/C_♯`, `λ = κ_B ℓ + c₁`, the plan's factors
`b_v = e^{λ m_v}`, slopes `s_v = g₀ ε^{κ_B m_v}`. -/
structure KCNum (T : T2Par) (F : RuleFam) (γ : ℝ) (C : I1BRun.Consts) (dstar cg : ℝ) where
  B : ℝ
  ρ : ℝ
  c1 : ℝ
  u : ℝ
  v' : ℝ
  K : ℝ
  δ0 : ℝ
  eps_pos : 0 < (F.P γ).ε
  eps_le : (F.P γ).ε ≤ 1
  bt_pos : 0 < C.bt
  g0_nonneg : 0 ≤ (kOf T F γ).g0
  κB_nonneg : 0 ≤ (kOf T F γ).κB
  B_nonneg : 0 ≤ B
  ρ_pos : 0 < ρ
  ρ_lt : ρ < 1
  eta_le : 2 * B * ρ / (1 - ρ) ≤ (kOf T F γ).ηJ
  c1_nonneg : 0 ≤ c1
  u_nonneg : 0 ≤ u
  v_nonneg : 0 ≤ v'
  K_nonneg : 0 ≤ K
  δ0_pos : 0 < δ0
  /-- every core tag is at least `1` -/
  tag_one : ∀ k : ℕ, 1 ≤ (F.P γ).a (k + 1)
  /-- free own block: `g₀ + rate(free) ≤ 2`, `rate(free) = max (2b̃/(1−b̃)) (2/5)` (changed 2026-12-08) -/
  own_free : (kOf T F γ).g0 + max (2 * (C.bt / (1 - C.bt))) (2 / 5) ≤ 2
  /-- core own block, DR (10.3): `C_R m · rate(core m) ≤ (cg − g₀) ε^{κ_B m}` -/
  own_core : ∀ m : ℕ, 1 ≤ m →
    (kOf T F γ).CR * m * (PK.core m).rate C dstar ≤ (cg - (kOf T F γ).g0) * (F.P γ).ε ^ ((kOf T F γ).κB * m)
  /-- KC (3.8), free block: `3 ≤ B g₀` -/
  low_free : 3 ≤ B * (kOf T F γ).g0
  /-- KC (3.8), core block: `3 C_R m ≤ B g₀ e^{c₁ m}` -/
  low_core : ∀ m : ℕ, 1 ≤ m → 3 * (kOf T F γ).CR * m ≤ B * (kOf T F γ).g0 * Real.exp (c1 * m)
  /-- KC (3.10): the distance pays the factors -/
  up_u : (kOf T F γ).κB * Real.log (1 / (F.P γ).ε) + c1 + (kOf T F γ).κB * Real.log (1 / (F.P γ).ε) ≤
    Real.log (1 / C.bt) / C.Cbox * u
  up_v : (kOf T F γ).κB * Real.log (1 / (F.P γ).ε) + c1 + c1 ≤ Real.log (1 / C.bt) / C.Cbox * v'
  up_K : (kOf T F γ).κB * Real.log (1 / (F.P γ).ε) + c1 ≤ Real.log (1 / C.bt) / C.Cbox * K
  up_δ : 2 * Real.log (1 / ρ) ≤ Real.log (1 / C.bt) / C.Cbox * δ0

theorem card_blkS_free (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (s : ℤ) :
    (blkS F γ L e (.free s)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have ha' : a.1 = (s, 0) := (Finset.mem_filter.mp ha).2
  have hb' : b.1 = (s, 0) := (Finset.mem_filter.mp hb).2
  exact Subtype.ext (ha'.trans hb'.symm)

theorem offK_rate_le (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (c : T2Class) (h : KRow)
    {e : CD.Key} (x : crd (QuC e)) : (offK G c h x).rate C dstar ≤ 3 :=
  rate_geo_le C dstar _

theorem entW_le_three (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (c : T2Class) (h : KRow)
    {e : CD.Key} (S : Finset (crd (QuC e))) : entW G C dstar c h S ≤ 3 * S.card := by
  unfold entW
  calc ∑ x ∈ S, (offK G c h x).rate C dstar ≤ ∑ _x ∈ S, (3 : ℝ) :=
        Finset.sum_le_sum fun x _ => offK_rate_le G C dstar c h x
    _ = 3 * S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **An entry at positive distance `≥ D`** is at most `|S| · 3 b̃^{D/C_♯}`. -/
theorem entW_le_dist (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (c : T2Class) (h : KRow)
    {e : CD.Key} (S : Finset (crd (QuC e))) {D : ℝ} (hD : 0 < D) (hbt : 0 < C.bt)
    (hS : ∀ x ∈ S, D ≤ G.dist c h x.1) :
    entW G C dstar c h S ≤ S.card * (3 * C.bt ^ (D / C.Cbox)) := by
  unfold entW
  calc ∑ x ∈ S, (offK G c h x).rate C dstar ≤ ∑ _x ∈ S, 3 * C.bt ^ (D / C.Cbox) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hpos : 0 < G.dist c h x.1 := hD.trans_le (hS x hx)
        show (if 0 < G.dist c h x.1 then PK.up (G.dist c h x.1) else PK.low).rate C dstar ≤ _
        simp only [hpos, ↓reduceIte]
        show 3 * C.bt ^ (G.dist c h x.1 / C.Cbox) ≤ 3 * C.bt ^ (D / C.Cbox)
        have h1 : C.bt ^ (G.dist c h x.1 / C.Cbox) ≤ C.bt ^ (D / C.Cbox) :=
          Real.rpow_le_rpow_of_exponent_ge hbt (by linarith [C.hbt.2])
            (div_le_div_of_nonneg_right (hS x hx) C.hCbox.le)
        linarith
    _ = S.card * (3 * C.bt ^ (D / C.Cbox)) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- `x^y = e^{-log(1/x) y}` for `x > 0`. -/
theorem rpow_eq_exp {x : ℝ} (hx : 0 < x) (y : ℝ) : x ^ y = Real.exp (-(Real.log (1 / x)) * y) := by
  rw [Real.rpow_def_of_pos hx, one_div, Real.log_inv, neg_neg]

/-- **The core of KC (3.10)** (pure arithmetic): with `D ≥ u m_v + v' m_k + 2K Σ + δ₀ Δ` and the four
`up_*` conditions, `3N e^{−βD} e^{λ(m_v + m_k + 2Σ)} ≤ B g₀ e^{−κ_B ℓ m_v} ρ^{2Δ}` whenever
`3N ≤ B g₀ e^{c₁ m_k}`. -/
theorem kc310 {N B g0 ρ c1 κBl β u v' K δ0 mv mk sb D : ℝ} {Δ : ℕ}
    (hN0 : 0 ≤ N) (hN : 3 * N ≤ B * g0 * Real.exp (c1 * mk)) (hρ : 0 < ρ)
    (hmv : 0 ≤ mv) (hmk : 0 ≤ mk) (hsb : 0 ≤ sb)
    (hu : κBl + c1 + κBl ≤ β * u) (hv : κBl + c1 + c1 ≤ β * v') (hK : κBl + c1 ≤ β * K)
    (hδ : 2 * Real.log (1 / ρ) ≤ β * δ0) (hβ : 0 ≤ β)
    (hD : u * mv + v' * mk + 2 * K * sb + δ0 * Δ ≤ D) :
    3 * N * Real.exp (-β * D) * Real.exp ((κBl + c1) * (mv + mk + 2 * sb)) ≤
      B * (g0 * Real.exp (-κBl * mv)) * ρ ^ (2 * Δ) := by
  have hρe : ρ ^ (2 * Δ) = Real.exp (2 * Δ * Real.log ρ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ]; push_cast; ring_nf
  have hlr : Real.log (1 / ρ) = -Real.log ρ := by rw [one_div, Real.log_inv]
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hE : -β * D + (κBl + c1) * (mv + mk + 2 * sb) ≤ -c1 * mk + (-κBl * mv + 2 * Δ * Real.log ρ) := by
    have h1 : β * (u * mv + v' * mk + 2 * K * sb + δ0 * Δ) ≤ β * D := mul_le_mul_of_nonneg_left hD hβ
    have h2 : (κBl + c1 + κBl) * mv ≤ β * u * mv := mul_le_mul_of_nonneg_right hu hmv
    have h3 : (κBl + c1 + c1) * mk ≤ β * v' * mk := mul_le_mul_of_nonneg_right hv hmk
    have h4 : (κBl + c1) * sb ≤ β * K * sb := mul_le_mul_of_nonneg_right hK hsb
    have h5 : 2 * Real.log (1 / ρ) * Δ ≤ β * δ0 * Δ := mul_le_mul_of_nonneg_right hδ hΔ
    rw [hlr] at h5
    linarith only [h1, h2, h3, h4, h5]
  have hx := Real.exp_le_exp.mpr hE
  rw [hρe]
  have hN' : 3 * N * Real.exp (-c1 * mk) ≤ B * g0 := by
    have := mul_le_mul_of_nonneg_right hN (Real.exp_pos (-c1 * mk)).le
    rwa [mul_assoc (B * g0), ← Real.exp_add, show c1 * mk + -c1 * mk = 0 by ring, Real.exp_zero,
      mul_one] at this
  calc 3 * N * Real.exp (-β * D) * Real.exp ((κBl + c1) * (mv + mk + 2 * sb))
      = 3 * N * Real.exp (-β * D + (κBl + c1) * (mv + mk + 2 * sb)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ 3 * N * Real.exp (-c1 * mk + (-κBl * mv + 2 * Δ * Real.log ρ)) :=
        mul_le_mul_of_nonneg_left hx (by linarith)
    _ = 3 * N * Real.exp (-c1 * mk) * Real.exp (-κBl * mv + 2 * Δ * Real.log ρ) := by
        rw [Real.exp_add]; ring
    _ ≤ B * g0 * Real.exp (-κBl * mv + 2 * Δ * Real.log ρ) :=
        mul_le_mul_of_nonneg_right hN' (Real.exp_pos _).le
    _ = B * (g0 * Real.exp (-κBl * mv)) * Real.exp (2 * Δ * Real.log ρ) := by
        rw [Real.exp_add]; ring

/-- **KC (3.8)'s constant**: `c₁ ≥ 1 + log(3 C_R/(B g₀))` (with `3C_R ≥ Bg₀ > 0`) gives
`3 C_R m ≤ B g₀ e^{c₁ m}` for every `m ≥ 1`. -/
theorem kc38 {CR Bg0 c1 : ℝ} (hB : 0 < Bg0) (hX : Bg0 ≤ 3 * CR)
    (hc1 : 1 + Real.log (3 * CR / Bg0) ≤ c1) (m : ℕ) (hm : 1 ≤ m) :
    3 * CR * m ≤ Bg0 * Real.exp (c1 * m) := by
  have hX0 : 0 < 3 * CR / Bg0 := div_pos (by linarith) hB
  have hX1 : 1 ≤ 3 * CR / Bg0 := by rw [le_div_iff₀ hB]; linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog0 : 0 ≤ Real.log (3 * CR / Bg0) := Real.log_nonneg hX1
  -- e^{c₁ m} ≥ e^{(1 + log X) m} ≥ e^{log X} e^{m} ≥ X · m
  have h1 : Real.exp ((1 + Real.log (3 * CR / Bg0)) * m) ≤ Real.exp (c1 * m) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc1 (by linarith))
  have h2 : Real.log (3 * CR / Bg0) + m ≤ (1 + Real.log (3 * CR / Bg0)) * m := by
    linarith only [le_mul_of_one_le_right hlog0 hm1]
  have h3 : Real.exp (Real.log (3 * CR / Bg0) + m) = 3 * CR / Bg0 * Real.exp m := by
    rw [Real.exp_add, Real.exp_log hX0]
  have h4 : (m : ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp (m : ℝ)]
  have h5 : 3 * CR / Bg0 * m ≤ Real.exp (c1 * m) := by
    calc 3 * CR / Bg0 * m ≤ 3 * CR / Bg0 * Real.exp m := mul_le_mul_of_nonneg_left h4 hX0.le
      _ = Real.exp (Real.log (3 * CR / Bg0) + m) := h3.symm
      _ ≤ Real.exp ((1 + Real.log (3 * CR / Bg0)) * m) := Real.exp_le_exp.mpr h2
      _ ≤ Real.exp (c1 * m) := h1
  have := mul_le_mul_of_nonneg_left h5 hB.le
  rw [show Bg0 * (3 * CR / Bg0 * m) = 3 * CR * m by field_simp] at this
  exact this

namespace SlotsG

variable {C : I1BRun.Consts} {dstar cg : ℝ} (S : SlotsG T F γ L e n c G) (N : KCNum T F γ C dstar cg)

/-- `λ = κ_B log(1/ε) + c₁`. -/
def lam : ℝ := (kOf T F γ).κB * Real.log (1 / (F.P γ).ε) + N.c1

/-- KC (3.7): `b_v = e^{λ m_v}`. -/
def bK (v : Fin c.rows.length) : ℝ := Real.exp (lam N * (tagW F γ (S.own v) : ℝ))

/-- The slope `s_v = g₀ ε^{κ_B m_v}`. -/
def sK (v : Fin c.rows.length) : ℝ :=
  (kOf T F γ).g0 * (F.P γ).ε ^ ((kOf T F γ).κB * ((tagW F γ (S.own v) : ℕ) : ℝ))

include N in
theorem logε_nonneg : 0 ≤ Real.log (1 / (F.P γ).ε) :=
  Real.log_nonneg (by rw [le_div_iff₀ N.eps_pos]; linarith [N.eps_le])

include N in
theorem sK_eq (v : Fin c.rows.length) :
    S.sK v = (kOf T F γ).g0 *
      Real.exp (-((kOf T F γ).κB * Real.log (1 / (F.P γ).ε)) * (tagW F γ (S.own v) : ℝ)) := by
  unfold sK
  rw [rpow_eq_exp N.eps_pos]
  congr 2; ring

include N in
theorem tag_core {v : Fin c.rows.length} {b : PX.FH.BirthRec} (h : S.own v = .core b) :
    1 ≤ tagW F γ (S.own v) := by
  rw [h]; exact N.tag_one b.k

/-- **KC (3.8) per block**: `3 |block of v| ≤ B g₀ e^{c₁ m_v}`. -/
theorem three_card_le (v : Fin c.rows.length) :
    3 * ((blkS F γ L e (S.own v)).card : ℝ) ≤
      N.B * (kOf T F γ).g0 * Real.exp (N.c1 * (tagW F γ (S.own v) : ℝ)) := by
  rcases ho : S.own v with s | b
  · have h1 : ((blkS F γ L e (OwnW.free s)).card : ℝ) ≤ 1 := by exact_mod_cast card_blkS_free F γ L e s
    have h0 : (tagW F γ (OwnW.free s) : ℝ) = 0 := by simp [tagW]
    rw [h0, mul_zero, Real.exp_zero, mul_one]
    linarith [N.low_free]
  · have hm := S.tag_core N ho
    rw [ho] at hm
    have hd := S.dims v
    rw [ho] at hd
    have hm1 : (1 : ℝ) ≤ (tagW F γ (OwnW.core b) : ℝ) := by exact_mod_cast hm
    rw [max_eq_right hm1] at hd
    have := N.low_core _ hm
    linarith

theorem sK_bK (v : Fin c.rows.length) :
    S.sK v * S.bK N v = (kOf T F γ).g0 * Real.exp (N.c1 * (tagW F γ (S.own v) : ℝ)) := by
  rw [S.sK_eq N, bK, mul_assoc, ← Real.exp_add]
  congr 2; unfold lam; ring

theorem bK_ge (v : Fin c.rows.length) : Real.exp (N.c1 * (tagW F γ (S.own v) : ℝ)) ≤ S.bK N v := by
  unfold bK lam
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have := mul_nonneg N.κB_nonneg (logε_nonneg N)
  linarith

theorem midP_eq (v k : Fin c.rows.length) :
    midP S.grp S.pos (S.bK N) v k = Real.exp (2 * lam N * S.mid v k) := by
  unfold midP mid
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [bK, sq, ← Real.exp_add]; congr 1; ring

theorem mid_nonneg (v k : Fin c.rows.length) : 0 ≤ S.mid v k :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- **Slot data from structural slots, KC's constants and the distance bound** (all numerics proved
from `KCNum`; the geometric input is `DistLin`). -/
def ofKC (hcg : G.cg = cg) (hD : S.DistLin N.u N.v' N.K N.δ0) : Slots T F γ L e n c G C dstar where
  D := S.D
  D_pos := S.D_pos
  D_le := S.D_le
  grp := S.grp
  pos := S.pos
  pos_inj := S.pos_inj
  own := S.own
  own_ok := S.own_ok
  blk_ne := S.blk_ne
  disj := S.disj
  tags := S.tags
  dims := S.dims
  s := S.sK
  s_ge := fun _ => le_rfl
  s_le := fun v => by
    have hr := PK.rate_nonneg C dstar (kindW F γ (S.own v))
    rcases ho : S.own v with s | b
    · have h1 : ((blkS F γ L e (OwnW.free s)).card : ℝ) ≤ 1 := by
        exact_mod_cast card_blkS_free F γ L e s
      rw [ho] at hr
      have hs : S.sK v = (kOf T F γ).g0 := by
        unfold sK; rw [ho]; simp [tagW]
      rw [hs]
      show (kOf T F γ).g0 ≤ 2 - ((blkS F γ L e (OwnW.free s)).card : ℝ) *
        max (2 * (C.bt / (1 - C.bt))) (2 / 5)
      have h2 := N.own_free
      have h3 : ((blkS F γ L e (OwnW.free s)).card : ℝ) * max (2 * (C.bt / (1 - C.bt))) (2 / 5) ≤
          max (2 * (C.bt / (1 - C.bt))) (2 / 5) := by
        have := mul_le_mul_of_nonneg_right h1 hr
        simpa [kindW, PK.rate] using this
      linarith
    · have hm := S.tag_core N ho
      rw [ho] at hm hr
      have hd := S.dims v
      rw [ho] at hd
      have hm1 : (1 : ℝ) ≤ (tagW F γ (OwnW.core b) : ℝ) := by exact_mod_cast hm
      rw [max_eq_right hm1] at hd
      have hoc := N.own_core _ hm
      have h4 : ((blkS F γ L e (OwnW.core b)).card : ℝ) * (kindW F γ (OwnW.core b)).rate C dstar ≤
          (kOf T F γ).CR * (tagW F γ (OwnW.core b) : ℕ) * (PK.core (tagW F γ (OwnW.core b))).rate C dstar :=
        mul_le_mul_of_nonneg_right hd hr
      have hs : S.sK v = (kOf T F γ).g0 *
          (F.P γ).ε ^ ((kOf T F γ).κB * ((tagW F γ (OwnW.core b) : ℕ) : ℝ)) := by
        unfold sK; rw [ho]
      rw [hs]
      show _ ≤ G.cg * (F.P γ).ε ^ ((kOf T F γ).κB * (((F.P γ).a (b.k + 1) : ℕ) : ℝ)) - _
      rw [hcg]
      change _ ≤ cg * (F.P γ).ε ^ ((kOf T F γ).κB * ((tagW F γ (OwnW.core b) : ℕ) : ℝ)) - _
      linarith only [h4, hoc]
  s_nonneg := fun v => mul_nonneg N.g0_nonneg (Real.rpow_nonneg N.eps_pos.le _)
  b := S.bK N
  b_ge := fun v => Real.one_le_exp (mul_nonneg (by
    unfold lam; exact add_nonneg (mul_nonneg N.κB_nonneg (logε_nonneg N)) N.c1_nonneg)
    (Nat.cast_nonneg _))
  B := N.B
  ρ := N.ρ
  B_nonneg := N.B_nonneg
  ρ_pos := N.ρ_pos
  ρ_lt := N.ρ_lt
  eta_le := N.eta_le
  lower := fun v k _ _ => by
    have h1 := entW_le_three G C dstar c (c.rows.get v) (blkS F γ L e (S.own k))
    have h2 := S.three_card_le N k
    have h3 : N.B * (kOf T F γ).g0 * Real.exp (N.c1 * (tagW F γ (S.own k) : ℝ)) ≤
        N.B * S.sK v * (S.bK N v * S.bK N k) := by
      have e1 : N.B * S.sK v * (S.bK N v * S.bK N k) =
          N.B * (kOf T F γ).g0 * Real.exp (N.c1 * (tagW F γ (S.own v) : ℝ)) * S.bK N k := by
        linear_combination N.B * S.bK N k * S.sK_bK N v
      rw [e1]
      have hBg : 0 ≤ N.B * (kOf T F γ).g0 := mul_nonneg N.B_nonneg N.g0_nonneg
      have hv1 : 1 ≤ Real.exp (N.c1 * (tagW F γ (S.own v) : ℝ)) :=
        Real.one_le_exp (mul_nonneg N.c1_nonneg (Nat.cast_nonneg _))
      have hk := S.bK_ge N k
      have hk0 := (Real.exp_pos (N.c1 * (tagW F γ (S.own k) : ℝ))).le
      calc N.B * (kOf T F γ).g0 * Real.exp (N.c1 * (tagW F γ (S.own k) : ℝ))
          ≤ N.B * (kOf T F γ).g0 * Real.exp (N.c1 * (tagW F γ (S.own v) : ℝ)) *
              Real.exp (N.c1 * (tagW F γ (S.own k) : ℝ)) :=
                mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hBg hv1) hk0
        _ ≤ _ := mul_le_mul_of_nonneg_left hk (mul_nonneg hBg (Real.exp_pos _).le)
    exact h1.trans (h2.trans h3)
  upper := fun v k hg hp => by
    set Δ := S.pos k - S.pos v with hΔ
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (show 1 ≤ Δ by omega)
    set Dl := N.u * (tagW F γ (S.own v) : ℝ) + N.v' * (tagW F γ (S.own k) : ℝ) + 2 * N.K * S.mid v k +
      N.δ0 * (Δ : ℝ) with hDl
    have hDl0 : 0 < Dl := by
      have := S.mid_nonneg v k
      have := mul_nonneg N.u_nonneg (Nat.cast_nonneg (α := ℝ) (tagW F γ (S.own v)))
      have := mul_nonneg N.v_nonneg (Nat.cast_nonneg (α := ℝ) (tagW F γ (S.own k)))
      have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) N.K_nonneg) (S.mid_nonneg v k)
      have := mul_pos N.δ0_pos (by linarith : (0 : ℝ) < Δ)
      linarith
    have hE := entW_le_dist G C dstar c (c.rows.get v) (blkS F γ L e (S.own k)) hDl0 N.bt_pos
      (fun x hx => hD v k hg hp x hx)
    have hβ : 0 ≤ Real.log (1 / C.bt) / C.Cbox := by
      refine div_nonneg (Real.log_nonneg ?_) C.hCbox.le
      rw [le_div_iff₀ N.bt_pos]; linarith [C.hbt.2]
    have hbte : C.bt ^ (Dl / C.Cbox) = Real.exp (-(Real.log (1 / C.bt) / C.Cbox) * Dl) := by
      rw [rpow_eq_exp N.bt_pos]; congr 1; ring
    have hkc := kc310 (N := ((blkS F γ L e (S.own k)).card : ℝ)) (B := N.B) (g0 := (kOf T F γ).g0)
      (ρ := N.ρ) (c1 := N.c1) (κBl := (kOf T F γ).κB * Real.log (1 / (F.P γ).ε))
      (β := Real.log (1 / C.bt) / C.Cbox) (u := N.u) (v' := N.v') (K := N.K) (δ0 := N.δ0)
      (mv := (tagW F γ (S.own v) : ℝ)) (mk := (tagW F γ (S.own k) : ℝ)) (sb := S.mid v k) (D := Dl)
      (Δ := Δ) (Nat.cast_nonneg _) (S.three_card_le N k) N.ρ_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (S.mid_nonneg v k) N.up_u N.up_v N.up_K N.up_δ hβ le_rfl
    have hb : S.bK N v * S.bK N k * midP S.grp S.pos (S.bK N) v k =
        Real.exp (((kOf T F γ).κB * Real.log (1 / (F.P γ).ε) + N.c1) *
          ((tagW F γ (S.own v) : ℝ) + (tagW F γ (S.own k) : ℝ) + 2 * S.mid v k)) := by
      rw [S.midP_eq N, bK, bK, ← Real.exp_add, ← Real.exp_add]; congr 1; unfold lam; ring
    have hbpos : 0 ≤ S.bK N v * S.bK N k * midP S.grp S.pos (S.bK N) v k := by
      rw [hb]; exact (Real.exp_pos _).le
    have hs : S.sK v = (kOf T F γ).g0 *
        Real.exp (-((kOf T F γ).κB * Real.log (1 / (F.P γ).ε)) * (tagW F γ (S.own v) : ℝ)) :=
      S.sK_eq N v
    calc entW G C dstar c (c.rows.get v) (blkS F γ L e (S.own k)) *
          (S.bK N v * S.bK N k * midP S.grp S.pos (S.bK N) v k)
        ≤ ((blkS F γ L e (S.own k)).card * (3 * C.bt ^ (Dl / C.Cbox))) *
          (S.bK N v * S.bK N k * midP S.grp S.pos (S.bK N) v k) :=
          mul_le_mul_of_nonneg_right hE hbpos
      _ = 3 * ((blkS F γ L e (S.own k)).card : ℝ) *
            Real.exp (-(Real.log (1 / C.bt) / C.Cbox) * Dl) *
            Real.exp (((kOf T F γ).κB * Real.log (1 / (F.P γ).ε) + N.c1) *
              ((tagW F γ (S.own v) : ℝ) + (tagW F γ (S.own k) : ℝ) + 2 * S.mid v k)) := by
          rw [hb, hbte]; ring
      _ ≤ _ := hkc
      _ = N.B * S.sK v * N.ρ ^ (2 * (S.pos k - S.pos v)) := by rw [hs]

end SlotsG

/-- **Non-vacuity of the slot interface**: the one-row record (a free row at `x ∈ QuC e`) has
structural slot data, and the distance bound holds vacuously (one row per group). -/
theorem slotsG_oneRow (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) {x : ℤ}
    (hx : x ∈ QuC e) (G : DRGeoP) (hGH : 1 ≤ (kOf T F γ).GH) (hS : 0 ≤ (kOf T F γ).Csig)
    (hR : 1 ≤ (kOf T F γ).CR) :
    ∃ S : SlotsG T F γ L e n (oneRow x) G, ∀ u v' K δ0, S.DistLin u v' K δ0 := by
  have hone : ∀ v w : Fin (oneRow x).rows.length, v = w := fun v w => by
    have hv := v.2; have hw := w.2
    simp only [oneRow, List.length_singleton] at hv hw
    exact Fin.ext (by omega)
  have hmem : (x, (0 : Fin 3)) ∈ crd (QuC e) := by simp [crd, hx]
  refine ⟨⟨1, one_pos, hGH, fun _ => 0, fun _ => 0, fun v k _ _ => hone v k, fun _ => .free x,
    fun v => ?_, fun v => ⟨⟨(x, 0), hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
    fun v w _ hvw => absurd (hone v w) hvw, ?_, fun v => ?_⟩, fun _ _ _ _ v k _ hp => absurd hp (lt_irrefl 0)⟩
  · have hv : (oneRow x).rows.get v = ⟨0, ⟨x, x, le_rfl⟩, {x}, ∅⟩ := by
      have : v = ⟨0, by simp [oneRow]⟩ := hone _ _
      subst this; rfl
    refine ⟨?_, fun b hb => by simp [oneRow] at hb⟩
    rw [hv]; simp [act]
  · simp only [tagW, Finset.sum_const_zero, CharP.cast_eq_zero]
    exact mul_nonneg hS (Nat.cast_nonneg n)
  · have h1 : ((blkS F γ L e (OwnW.free x)).card : ℝ) ≤ 1 := by exact_mod_cast card_blkS_free F γ L e x
    simp only [tagW, CharP.cast_eq_zero, zero_le_one, max_eq_left, mul_one]
    linarith

end KC

/-! ## 4. Hall: groups and positions (combinatorial, proved) -/

section Hall
open ImbrieModel.EndpointPivot

/-- **Groups and positions from Hall's endpoint assignment** (CP2-B §8.2–8.3, BW 18–19): rows with
hull ends `a h < b h` of ply `P` per cost bin, `4P ≤ D`, and a kind bit `rad`: there are sides, `4D`
groups indexed by (side, kind, slot), and positions = the distance of the assigned end from the
boundary of the volume on the assigned side, distinct within each group (`pos_inj`). -/
theorem hall_groups {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℤ) (hab : ∀ h, a h < b h)
    (P D : ℕ) (ply : BinPly a b P) (hD : 4 * P ≤ D) (rad : ι → Bool) (m0 M0 : ℤ)
    (hm : ∀ h, m0 ≤ a h) (hM : ∀ h, b h ≤ M0) :
    ∃ (side : ι → Bool) (grp : ι → Fin (4 * D)) (pos : ι → ℕ),
      (∀ h, pos h = if side h then Int.toNat (M0 - b h) else Int.toNat (a h - m0)) ∧
      (∀ h k, grp h = grp k → side h = side k ∧ rad h = rad k) ∧
      ∀ h k, grp h = grp k → pos h = pos k → h = k := by
  obtain ⟨side, slot, hinj⟩ := exists_endpoint_assignment a b hab P D ply hD
  let code : Bool → Bool → Fin 4 := fun s r => ⟨2 * s.toNat + r.toNat, by
    cases s <;> cases r <;> simp⟩
  have hcode : ∀ s r s' r', code s r = code s' r' → s = s' ∧ r = r' := by
    intro s r s' r' h
    have := congrArg Fin.val h
    cases s <;> cases r <;> cases s' <;> cases r' <;> simp [code] at this ⊢
  let grp : ι → Fin (4 * D) := fun h => finProdFinEquiv (code (side h) (rad h), slot h)
  refine ⟨side, grp, fun h => if side h then Int.toNat (M0 - b h) else Int.toNat (a h - m0),
    fun _ => rfl, fun h k hg => ?_, fun h k hg hp => ?_⟩
  · have := (Prod.mk.inj (finProdFinEquiv.injective hg)).1
    exact hcode _ _ _ _ this
  · have hpair := Prod.mk.inj (finProdFinEquiv.injective hg)
    obtain ⟨hs, -⟩ := hcode _ _ _ _ hpair.1
    refine hinj h k hs hpair.2 ?_
    have hah := hm h; have hak := hm k; have hbh := hM h; have hbk := hM k
    have hah' := hab h; have hak' := hab k
    simp only [endOf]
    simp only at hp
    rw [hs] at hp ⊢
    cases hsk : side k <;> simp only [hsk, Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;> omega

end Hall

/-! ## 5. The frozen selection statements and the assembly of Y-TRI -/

section Frozen
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (k : QUY2Erase.YConsts) (G : DRGeoP)

/-- **A selection rule** (on paper CP2-B §§4–9: erase the outer copies, small, zero-span (55),
prebirth (57), thin (56), `P_*` and short-endpoint rows; keep the rest). -/
abbrev SelRule (F : RuleFam) (γ : ℝ) : Type :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), CLEx L → SInfo L → Bool

/-- **Y-CERT (frozen; CP2-B §§4–9, (9.1); the plan's B3)**: the selection's erased copies carry a Y
certificate at every surviving term of a capped shell. By `content_check`, `sel` must keep rows (kept
grade `> 124 n`) at some term of every capped shell, given the open no-cap pieces. -/
def YCertR (sel : SelRule F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        Nonempty (QUY2Erase.YCert (copiesOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (sel L ω j i t τ)
          (toL τ)) (grade F γ ω L j i) k)

/-- **Y-SLOTS (frozen; geometric + counting; the plan's B4–B7, KC (3.9), BW (77))**: at the paper's
pivot rule, the record of every selected surviving term of a capped shell has structural slot data
(groups `≤ G_H`, positions, own-block witnesses: free site or safe recorded pivot, disjoint blocks,
tags `≤ C_Σ n`, blocks `≤ C_R max(1,m)`) whose blocks satisfy the linear distance bound
`DistLin u v' K δ₀`. Hall's part (groups and positions) is `hall_groups` (proved). -/
def YSlotsR (sel : SelRule F γ) (u v' K δ0 : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ S : SlotsG T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
          (recC F γ L ω j i (fun _ => true) (sel L ω j i t τ) τ) G, S.DistLin u v' K δ0

variable {F γ cut T2 k G}

/-- **`YSelR (GoodS …)` from the selection's certificate, the slots and KC's constants.** -/
theorem ySelR_of_parts {C : I1BRun.Consts} {dstar cg : ℝ} (N : KCNum T2 F γ C dstar cg)
    (hcg : G.cg = cg) (sel : SelRule F γ) (hY : YCertR F γ cut k sel)
    (hS : YSlotsR F γ cut T2 G sel N.u N.v' N.K N.δ0) :
    YSelR F γ cut k (GoodS T2 F γ G C dstar) := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨S, hD⟩ := hS L ω j i t hf τ hτ hne
  exact ⟨sel L ω j i t τ, hY L ω j i t hf τ hτ hne, ⟨S.ofKC N hcg hD⟩⟩

/-- **Y-TRI from its frozen parts** (any family, cut, `T2`, `k`): the selection's Y certificate, the
slots with the distance bound, KC's numeric conditions, and the inertness of the non-`BoxOK`
births (`YInertR`). Slot data → admissible triangular plan and all of KC's numerics are proved. -/
theorem yTriStmtP_of_parts {C : I1BRun.Consts} {dstar cg : ℝ} (N : KCNum T2 F γ C dstar cg)
    (hcg : G.cg = cg) (sel : SelRule F γ) (hY : YCertR F γ cut k sel)
    (hS : YSlotsR F γ cut T2 G sel N.u N.v' N.K N.δ0) (hI : YInertR F γ cut G) :
    YTriStmtP F γ cut T2 k G C dstar :=
  yTriStmtP_of_ladder F γ cut T2 k G C dstar (GoodS T2 F γ G C dstar)
    (ySelR_of_parts N hcg sel hY hS) (yPlanR_goodS F γ T2 G C dstar) hI

end Frozen

/-! ## 6. KC's constants at `T3`, `F3` and the headline -/

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem log_CR_le : Real.log (3 * QPConstEx.CRT2 / (4 * (4 / 5))) ≤ 13 := by
  have hx : (0 : ℝ) < 3 * QPConstEx.CRT2 / (4 * (4 / 5)) := by norm_num [QPConstEx.CRT2]
  rw [Real.log_le_iff_le_exp hx]
  have h1 : (2.7 : ℝ) ^ 13 ≤ Real.exp 1 ^ 13 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 13
  have h2 : Real.exp 1 ^ 13 = Real.exp 13 := by rw [← Real.exp_nat_mul]; norm_num
  rw [← h2]
  refine le_trans ?_ h1
  norm_num [QPConstEx.CRT2]

/-- **KC's numeric conditions at `T3 P q`, `F3 P q`** with `B = 4`, `ρ = 1/12`, `c₁ = 14` (so
`2Bρ/(1−ρ) = 8/11 ≤ η_J = 3/4`, `3 ≤ B g₀ = 16/5`, `1 + log(3C_R/(Bg₀)) ≤ 14`), from: DR (10.3) at
`C_Q = C_R` (`DRConsts`), `cg ≥ 1`, tags `≥ 1`, and the four distance conditions, with
`ℓ = log(1/ε)`, `β = log(1/b̃)/C_♯`: `βu ≥ 2κ_Bℓ + 14`, `βv' ≥ κ_Bℓ + 28`, `βK ≥ κ_Bℓ + 14`,
`βδ₀ ≥ 2 log 12`. -/
def kcNum_T3 (hγ : (QXFinal3.F3 P q).InRange γ) {C : I1BRun.Consts} {dstar cg βB : ℝ} (u v' K δ0 : ℝ)
    (hbt : 0 < C.bt)
    (hDR : QPDRA.DRConsts C ((QXFinal3.F3 P q).P γ).ε βB dstar
      (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).CR (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB)
    (hcg : 1 ≤ cg) (htag : ∀ k : ℕ, 1 ≤ ((QXFinal3.F3 P q).P γ).a (k + 1))
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v') (hK0 : 0 ≤ K) (hδ0 : 0 < δ0)
    (hu : 2 * (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB * Real.log (1 / ((QXFinal3.F3 P q).P γ).ε) +
      14 ≤ Real.log (1 / C.bt) / C.Cbox * u)
    (hv : (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB * Real.log (1 / ((QXFinal3.F3 P q).P γ).ε) +
      28 ≤ Real.log (1 / C.bt) / C.Cbox * v')
    (hK : (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB * Real.log (1 / ((QXFinal3.F3 P q).P γ).ε) +
      14 ≤ Real.log (1 / C.bt) / C.Cbox * K)
    (hδ : 2 * Real.log 12 ≤ Real.log (1 / C.bt) / C.Cbox * δ0) :
    KCNum (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ C dstar cg where
  B := 4
  ρ := 1 / 12
  c1 := 14
  u := u
  v' := v'
  K := K
  δ0 := δ0
  eps_pos := (QXFinal.eps_X hγ).1
  eps_le := (QXFinal.eps_X hγ).2
  bt_pos := hbt
  g0_nonneg := by show (0 : ℝ) ≤ QPConstEx.g0T2; norm_num [QPConstEx.g0T2]
  κB_nonneg := by
    show (0 : ℝ) ≤ QPConstEx.κBT; norm_num [QPConstEx.κBT, QPConstEx.κT]
  B_nonneg := by norm_num
  ρ_pos := by norm_num
  ρ_lt := by norm_num
  eta_le := by show 2 * 4 * (1 / 12 : ℝ) / (1 - 1 / 12) ≤ QPConstEx.ηJT2; norm_num [QPConstEx.ηJT2]
  c1_nonneg := by norm_num
  u_nonneg := hu0
  v_nonneg := hv0
  K_nonneg := hK0
  δ0_pos := hδ0
  tag_one := htag
  own_free := by
    have hb := C.hbt
    have hq : C.bt / (1 - C.bt) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hmx : max (2 * (C.bt / (1 - C.bt))) (2 / 5) ≤ 1 := max_le (by linarith) (by norm_num)
    have hg : QPConstEx.g0T2 = 4 / 5 := by norm_num [QPConstEx.g0T2]
    show QPConstEx.g0T2 + max (2 * (C.bt / (1 - C.bt))) (2 / 5) ≤ 2
    rw [hg]; linarith
  own_core := fun m hm => by
    set τ := min 1 (dstar / C.Cbox) with hτdef
    have hτ : 0 ≤ τ := le_min zero_le_one (div_nonneg hDR.dstar_nonneg C.hCbox.le)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have ht := QPDR.tail_le (ε := ((QXFinal3.F3 P q).P γ).ε) (b := C.bt) (τ := τ) (βB := βB)
      (κB := (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB)
      (δ := βB * τ / 2 - (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB)
      (C := 3 * (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).CR) (η₀ := 1 / 5) (a₀ := 1) (m := (m : ℝ))
      hDR.eps_pos hDR.bt_pos.le hDR.bt_eps hτ rfl one_pos hm1 hDR.hlog
      (mul_nonneg (by norm_num) hDR.CQ_nonneg) hDR.hsmall
    have hg0 : (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).g0 = 4 / 5 := rfl
    have he : 0 ≤ ((QXFinal3.F3 P q).P γ).ε ^ ((kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB * m) :=
      Real.rpow_nonneg hDR.eps_pos.le _
    show (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).CR * m * (3 * C.bt ^ (τ * m)) ≤ _
    rw [hg0, ← mul_assoc, mul_comm _ (3 : ℝ), ← mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_right (by linarith only [hcg]) he)
  low_free := by show (3 : ℝ) ≤ 4 * QPConstEx.g0T2; norm_num [QPConstEx.g0T2]
  low_core := fun m hm => by
    have h := kc38 (CR := QPConstEx.CRT2) (Bg0 := 4 * QPConstEx.g0T2) (c1 := 14)
      (by norm_num [QPConstEx.g0T2]) (by norm_num [QPConstEx.g0T2, QPConstEx.CRT2])
      (by
        have := log_CR_le
        have e : (4 : ℝ) * QPConstEx.g0T2 = 4 * (4 / 5) := by norm_num [QPConstEx.g0T2]
        rw [e]; linarith) m hm
    show 3 * QPConstEx.CRT2 * m ≤ 4 * QPConstEx.g0T2 * Real.exp (14 * m)
    exact h
  up_u := by linarith
  up_v := by linarith
  up_K := by linarith
  up_δ := by
    have e : Real.log (1 / (1 / 12 : ℝ)) = Real.log 12 := by norm_num
    rw [e]; exact hδ

/-- **DR (10.3) at `C_Q = C_R` from the run constants** (the cut `ε ≤ eDR(δ', 254873)` of
`QCBud.eps_le_eDR`, `C_R = 180745 ≤ 254873`): `b̃ ∈ (0, 1/6]`, `b̃ ≤ ε^{β_B/2}`, `d* ≥ 0`,
`δ' = β_B min(1, d*/C_♯)/2 − κ_B ≥ 1/40000` (with `κ_B = κ_B^T = 2.5·10⁻⁶`). -/
theorem drConsts_T3 (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {C : I1BRun.Consts} {βB dstar : ℝ} (hbt0 : 0 < C.bt) (hbt6 : C.bt ≤ 1 / 6)
    (hbtε : C.bt ≤ ((QXFinal3.F3 P QUConst.qStar).P γ).ε ^ (βB / 2)) (hd : 0 ≤ dstar)
    (hδ : 1 / 40000 ≤ βB * min 1 (dstar / C.Cbox) / 2 -
      (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB) :
    QPDRA.DRConsts C ((QXFinal3.F3 P QUConst.qStar).P γ).ε βB dstar
      (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).CR
      (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB := by
  have hcut := QCBud.eps_le_eDR P QUConst.qStar (QUConst.condQ_qStar P).S_pos hγ hδ
  have hCR : (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).CR = 180745 := by
    show QPConstEx.CRT2 = _; norm_num [QPConstEx.CRT2]
  have hδ0 : 0 ≤ 1 / (βB * min 1 (dstar / C.Cbox) / 2 -
      (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB) :=
    div_nonneg zero_le_one (by linarith)
  have hmono : QPDRA.eDR (βB * min 1 (dstar / C.Cbox) / 2 -
        (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB) ((254873 : NNReal) : ℝ) ≤
      QPDRA.eDR (βB * min 1 (dstar / C.Cbox) / 2 -
        (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB)
        (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).CR := by
    unfold QPDRA.eDR
    refine min_le_min le_rfl (Real.rpow_le_rpow (by positivity) ?_ hδ0)
    rw [hCR]
    push_cast
    exact inv_anti₀ (by norm_num) (by norm_num)
  exact QPDRA.drConsts_of_cut hbt0 hbt6 hbtε (QXFinal.eps_X hγ).1 hd (by rw [hCR]; norm_num)
    (by linarith) (hcut.trans hmono)

/-- **Headline: Y-TRI at `F3 P qStar`, `γ` in range, `cutYO`, `T3`, `kT`**, for every geometry `G` with
`G.cg = cg ≥ 1`, from: the selection's Y certificate (`YCertR`), the slots with the linear distance
bound (`YSlotsR`), the inertness of the non-`BoxOK` births (`YInertR`), and the numeric thresholds of
`kcNum_T3` (DR (10.3) at `C_R`, tags `≥ 1`, four distance conditions). -/
theorem yTri_F3 (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar βB u v' K δ0 : ℝ}
    (hbt : 0 < C.bt)
    (hDR : QPDRA.DRConsts C ((QXFinal3.F3 P QUConst.qStar).P γ).ε βB dstar
      (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).CR
      (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB)
    (hcg : 1 ≤ G.cg) (htag : ∀ k : ℕ, 1 ≤ ((QXFinal3.F3 P QUConst.qStar).P γ).a (k + 1))
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v') (hK0 : 0 ≤ K) (hδ0 : 0 < δ0)
    (hu : 2 * (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB *
      Real.log (1 / ((QXFinal3.F3 P QUConst.qStar).P γ).ε) + 14 ≤ Real.log (1 / C.bt) / C.Cbox * u)
    (hv : (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB *
      Real.log (1 / ((QXFinal3.F3 P QUConst.qStar).P γ).ε) + 28 ≤ Real.log (1 / C.bt) / C.Cbox * v')
    (hK : (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB *
      Real.log (1 / ((QXFinal3.F3 P QUConst.qStar).P γ).ε) + 14 ≤ Real.log (1 / C.bt) / C.Cbox * K)
    (hδ : 2 * Real.log 12 ≤ Real.log (1 / C.bt) / C.Cbox * δ0)
    (sel : SelRule (QXFinal3.F3 P QUConst.qStar) γ)
    (hY : YCertR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT sel)
    (hS : YSlotsR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G sel
      u v' K δ0)
    (hI : YInertR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G) :
    YTriStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT G C dstar :=
  yTriStmtP_of_parts (kcNum_T3 hγ u v' K δ0 hbt hDR hcg htag hu0 hv0 hK0 hδ0 hu hv hK hδ) rfl sel hY hS hI

/-- **The numeric thresholds of Y-TRI at `F3 P qStar`, `γ`** (all on `G.cg`, `C`, `d*`, `β_B` and the
distance coefficients; `ℓ = log(1/ε)`, `β = log(1/b̃)/C_♯`). -/
structure YThrF3 (P : DisorderLaw) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar βB u v' K δ0 : ℝ) :
    Prop where
  bt_pos : 0 < C.bt
  bt_six : C.bt ≤ 1 / 6
  bt_eps : C.bt ≤ ((QXFinal3.F3 P QUConst.qStar).P γ).ε ^ (βB / 2)
  dstar_nonneg : 0 ≤ dstar
  delta : 1 / 40000 ≤ βB * min 1 (dstar / C.Cbox) / 2 -
    (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB
  cg_ge : 1 ≤ G.cg
  tag_one : ∀ k : ℕ, 1 ≤ ((QXFinal3.F3 P QUConst.qStar).P γ).a (k + 1)
  u_nonneg : 0 ≤ u
  v_nonneg : 0 ≤ v'
  K_nonneg : 0 ≤ K
  δ0_pos : 0 < δ0
  up_u : 2 * (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB *
    Real.log (1 / ((QXFinal3.F3 P QUConst.qStar).P γ).ε) + 14 ≤ Real.log (1 / C.bt) / C.Cbox * u
  up_v : (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB *
    Real.log (1 / ((QXFinal3.F3 P QUConst.qStar).P γ).ε) + 28 ≤ Real.log (1 / C.bt) / C.Cbox * v'
  up_K : (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB *
    Real.log (1 / ((QXFinal3.F3 P QUConst.qStar).P γ).ε) + 14 ≤ Real.log (1 / C.bt) / C.Cbox * K
  up_δ : 2 * Real.log 12 ≤ Real.log (1 / C.bt) / C.Cbox * δ0

/-- **The field `sel_cert` (exact type of `QPBXTCCertP.selCert_field_P`'s conclusion) from the Y-TRI
residuals and DR-LINES at the SAME `G`, `C`, `d*`.** -/
theorem selCert_field_Y (P : DisorderLaw)
    (h : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB u v' K δ0 : ℝ)
        (sel : SelRule (QXFinal3.F3 P QUConst.qStar) γ),
        YThrF3 P γ G C dstar βB u v' K δ0 ∧
        YCertR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT sel ∧
        YSlotsR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G sel
          u v' K δ0 ∧
        YInertR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G ∧
        LinesPairStmtP (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
          G C dstar) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
        (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
        QPBXY.kT := by
  refine selCert_field_P P fun γ hγ => ?_
  obtain ⟨G, C, dstar, βB, u, v', K, δ0, sel, hT, hY, hS, hI, hL⟩ := h γ hγ
  refine ⟨G, C, dstar, ?_, hL⟩
  exact yTri_F3 P hγ hT.bt_pos (drConsts_T3 P hγ hT.bt_pos hT.bt_six hT.bt_eps hT.dstar_nonneg hT.delta)
    hT.cg_ge hT.tag_one hT.u_nonneg hT.v_nonneg hT.K_nonneg hT.δ0_pos hT.up_u hT.up_v hT.up_K hT.up_δ
    sel hY hS hI

end F3

end QPBXTCCertY

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXTCCertY
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

def kcNum_T3g (hγ : (QXFinal3.F3g Crec P q).InRange γ) {C : I1BRun.Consts} {dstar cg βB : ℝ} (u v' K δ0 : ℝ)
    (hbt : 0 < C.bt)
    (hDR : QPDRA.DRConsts C ((QXFinal3.F3g Crec P q).P γ).ε βB dstar
      (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).CR (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB)
    (hcg : 1 ≤ cg) (htag : ∀ k : ℕ, 1 ≤ ((QXFinal3.F3g Crec P q).P γ).a (k + 1))
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v') (hK0 : 0 ≤ K) (hδ0 : 0 < δ0)
    (hu : 2 * (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB * Real.log (1 / ((QXFinal3.F3g Crec P q).P γ).ε) +
      14 ≤ Real.log (1 / C.bt) / C.Cbox * u)
    (hv : (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB * Real.log (1 / ((QXFinal3.F3g Crec P q).P γ).ε) +
      28 ≤ Real.log (1 / C.bt) / C.Cbox * v')
    (hK : (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB * Real.log (1 / ((QXFinal3.F3g Crec P q).P γ).ε) +
      14 ≤ Real.log (1 / C.bt) / C.Cbox * K)
    (hδ : 2 * Real.log 12 ≤ Real.log (1 / C.bt) / C.Cbox * δ0) :
    KCNum (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ C dstar cg where
  B := 4
  ρ := 1 / 12
  c1 := 14
  u := u
  v' := v'
  K := K
  δ0 := δ0
  eps_pos := (QXFinal.eps_X hγ).1
  eps_le := (QXFinal.eps_X hγ).2
  bt_pos := hbt
  g0_nonneg := by show (0 : ℝ) ≤ QPConstEx.g0T2; norm_num [QPConstEx.g0T2]
  κB_nonneg := by
    show (0 : ℝ) ≤ QPConstEx.κBT; norm_num [QPConstEx.κBT, QPConstEx.κT]
  B_nonneg := by norm_num
  ρ_pos := by norm_num
  ρ_lt := by norm_num
  eta_le := by show 2 * 4 * (1 / 12 : ℝ) / (1 - 1 / 12) ≤ QPConstEx.ηJT2; norm_num [QPConstEx.ηJT2]
  c1_nonneg := by norm_num
  u_nonneg := hu0
  v_nonneg := hv0
  K_nonneg := hK0
  δ0_pos := hδ0
  tag_one := htag
  own_free := by
    have hb := C.hbt
    have hq : C.bt / (1 - C.bt) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hmx : max (2 * (C.bt / (1 - C.bt))) (2 / 5) ≤ 1 := max_le (by linarith) (by norm_num)
    have hg : QPConstEx.g0T2 = 4 / 5 := by norm_num [QPConstEx.g0T2]
    show QPConstEx.g0T2 + max (2 * (C.bt / (1 - C.bt))) (2 / 5) ≤ 2
    rw [hg]; linarith
  own_core := fun m hm => by
    set τ := min 1 (dstar / C.Cbox) with hτdef
    have hτ : 0 ≤ τ := le_min zero_le_one (div_nonneg hDR.dstar_nonneg C.hCbox.le)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have ht := QPDR.tail_le (ε := ((QXFinal3.F3g Crec P q).P γ).ε) (b := C.bt) (τ := τ) (βB := βB)
      (κB := (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB)
      (δ := βB * τ / 2 - (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB)
      (C := 3 * (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).CR) (η₀ := 1 / 5) (a₀ := 1) (m := (m : ℝ))
      hDR.eps_pos hDR.bt_pos.le hDR.bt_eps hτ rfl one_pos hm1 hDR.hlog
      (mul_nonneg (by norm_num) hDR.CQ_nonneg) hDR.hsmall
    have hg0 : (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).g0 = 4 / 5 := rfl
    have he : 0 ≤ ((QXFinal3.F3g Crec P q).P γ).ε ^ ((kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB * m) :=
      Real.rpow_nonneg hDR.eps_pos.le _
    show (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).CR * m * (3 * C.bt ^ (τ * m)) ≤ _
    rw [hg0, ← mul_assoc, mul_comm _ (3 : ℝ), ← mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_right (by linarith only [hcg]) he)
  low_free := by show (3 : ℝ) ≤ 4 * QPConstEx.g0T2; norm_num [QPConstEx.g0T2]
  low_core := fun m hm => by
    have h := kc38 (CR := QPConstEx.CRT2) (Bg0 := 4 * QPConstEx.g0T2) (c1 := 14)
      (by norm_num [QPConstEx.g0T2]) (by norm_num [QPConstEx.g0T2, QPConstEx.CRT2])
      (by
        have := log_CR_le
        have e : (4 : ℝ) * QPConstEx.g0T2 = 4 * (4 / 5) := by norm_num [QPConstEx.g0T2]
        rw [e]; linarith) m hm
    show 3 * QPConstEx.CRT2 * m ≤ 4 * QPConstEx.g0T2 * Real.exp (14 * m)
    exact h
  up_u := by linarith
  up_v := by linarith
  up_K := by linarith
  up_δ := by
    have e : Real.log (1 / (1 / 12 : ℝ)) = Real.log 12 := by norm_num
    rw [e]; exact hδ

end QPBXTCCertY
namespace QPBXTCCertY
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem drConsts_T3g (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    {C : I1BRun.Consts} {βB dstar : ℝ} (hbt0 : 0 < C.bt) (hbt6 : C.bt ≤ 1 / 6)
    (hbtε : C.bt ≤ ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^ (βB / 2)) (hd : 0 ≤ dstar)
    (hδ : 1 / 40000 ≤ βB * min 1 (dstar / C.Cbox) / 2 -
      (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB) :
    QPDRA.DRConsts C ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε βB dstar
      (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).CR
      (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB := by
  have hcut := QCBud.eps_le_eDRg P QUConst.qStar (QUConst.condQ_qStarg (Crec := Crec) P).S_pos hγ hδ
  have hCR : (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).CR = 180745 := by
    show QPConstEx.CRT2 = _; norm_num [QPConstEx.CRT2]
  have hδ0 : 0 ≤ 1 / (βB * min 1 (dstar / C.Cbox) / 2 -
      (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB) :=
    div_nonneg zero_le_one (by linarith)
  have hmono : QPDRA.eDR (βB * min 1 (dstar / C.Cbox) / 2 -
        (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB) ((254873 : NNReal) : ℝ) ≤
      QPDRA.eDR (βB * min 1 (dstar / C.Cbox) / 2 -
        (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB)
        (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).CR := by
    unfold QPDRA.eDR
    refine min_le_min le_rfl (Real.rpow_le_rpow (by positivity) ?_ hδ0)
    rw [hCR]
    push_cast
    exact inv_anti₀ (by norm_num) (by norm_num)
  exact QPDRA.drConsts_of_cut hbt0 hbt6 hbtε (QXFinal.eps_X hγ).1 hd (by rw [hCR]; norm_num)
    (by linarith) (hcut.trans hmono)

end QPBXTCCertY
