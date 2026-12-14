import imbrie.QUFinO
import imbrie.QUBxRowsDR
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRec
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCStopRule
import imbrie.QUCovWeight
import imbrie.QPBXTCSel
import imbrie.QUY2Erase
import imbrie.QPDRCert
import imbrie.QPDRSplit
import imbrie.QPDRALine

/-! # QPBXTCCert · C8 DR-SEL's residual `SelCertStmt` at `cutYO`: the split into Y-PLAN, DR-LINES, MEAS

Design round of 2026-12-08 for the field `QUFinO.RemainingNowOG.sel_cert`, i.e.
`QPBXTCSel.SelCertStmt (F3 P qStar) γ (QPBXTCLink.cutYO (F3 P qStar) γ (2/3)) (T3 P qStar) QPBXY.kT`.
Work order: `BX_workorder8_selcert.md`.

**What `SelCertStmt` asks**, per capped shell a pivot rule `pv`, per surviving labeled term `τ` a node
selection `keep` with (Y) a certificate `QUY2Erase.YCert` of the erased copies and (DR)
`QPDR.KeptRowsDR` of the record class `c = toClass (recSt … (codeOfC … pv keep τ))`.

**The seam chosen here** (numeric vs analytic, not Y vs DR): `KeptRowsDR` is assembled
(`keptRowsDR_of_plan`, proved) from
* a **plan** (`Plan`): certificate data (groups `≤ G_H`, pivot blocks, tags `≤ C_Σ n`, pivot
  dimensions, slopes `≥ g₀ ε^{κ_B m}`), a presentation kind `PK` per pivot coordinate, leading gaps
  `g'` and weights `w`, with every numeric inequality of DR's split (slope after the own-block rate,
  CP2-P §6.3 weighted upper entries), the rates being `PK.rate C d*`;
* **lines** (`Lines`): the analytic facts for that plan (product domain, leading parts M4 with the
  plan's gaps, Lipschitz M2, presentations M1 by the plan's kinds);
* **meas** (Borel `D_c`, Borel rows; independent of the plan), the **rows** clause (`≤ V n`, proved
  from TREE-LINK: `recRows_lex`) and the **coordinate** clause (`|QuC e × 3| ≤ C_κ n`, proved at
  `F3`: `coords_F3`).

The geometric admissibility `GeoOK G` (each own block is a free field coordinate at an active,
never-quantum site with `|a| = 2`, gap `≤ 2`, or the birth box of a recorded pivot birth of the row's
past with tag `m = a_{k+1}` and gap `≤ cg ε^{κ_B m}`; every other pivot coordinate of the group has
kind `up (dist h x)` if `dist h x > 0`, else `low`) is the interface: Y-PLAN must produce a plan with
`GeoOK`, DR-LINES must prove `Lines` for EVERY plan with `GeoOK`. `G : DRGeo` (distance `dist`,
normalised core gap `cg`) is DR's to fix (so that `0 < dist h x` gives DR (8.6)'s `Pres67` at that
distance, and the gate test gives the gap `cg ε^{κ_B m}`); the assembly is proved for every `G`.

**Proved here** (no hypothesis carrying the hard part):
* `ycert_of_shortBudget`, `ycert_kT_of_shortBudget`: a YCert from a plain budget (`≤ 3` outer
  copies of grade `≤ n`, small copies free, the rest `Σ n_h ≤ B_sh n`);
* `coords_F3`: the coordinate clause at the capped shells of `F3 P q` (`0 < q.S`);
* `recRows_lex`: DR's row clause at any cut from TREE-LINK at that cut;
* `Lines.toRowsData`, **`keptRowsDR_of_plan`**;
* the frozen statements `YPlanStmt`, `LinesStmt`, `MeasStmt` and the assemblies
  **`selCert_of_parts`** (any family and cut) and **`selCert_F3O`** (the exact field at `γ`, from
  `SpineStmt`, `CoincStmt`, `YPlanStmt`, `LinesStmt`, `MeasStmt`, `0 < C.bt`);
* sanity: `plan_nil`/`geo_nil` (a record without rows has a plan with `GeoOK`: the DR side of
  Y-PLAN is empty at erase-all, so its content there is the YCert), `CsigT2_slack`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop

namespace QPBXTCCert

open CLEx QUCovWeight QPBXTCSel

/-! ## 1. The Y half from a plain budget -/

section Budget
open QUY2Erase

/-- **A plain erased-grade budget**: erased copies have positive grade; at most three of them
(the outer copies) have grade `≤ n`; the erased copies outside these of grade `> n₀` have total
grade `≤ B_sh n`. -/
def ShortBudget (cs : List Copy) (n : ℕ) (k : YConsts) : Prop :=
  (∀ i ∈ erIdx cs, 1 ≤ (cs.get i).nh) ∧
    ∃ O : Finset (Fin cs.length), O ⊆ erIdx cs ∧ O.card ≤ 3 ∧ (∀ i ∈ O, (cs.get i).nh ≤ n) ∧
      ∑ i ∈ (erIdx cs).filter (fun i => i ∉ O ∧ k.n0 < (cs.get i).nh), ((cs.get i).nh : ℝ) ≤
        k.Bsh * n

/-- The deletion-set map of a plain budget: outer, else small, else short. -/
def delOf (cs : List Copy) (k : YConsts) (O : Finset (Fin cs.length)) (i : Fin cs.length) : Del :=
  if i ∈ O then .outer else if (cs.get i).nh ≤ k.n0 then .small else .short

theorem mem_delSet {cs : List Copy} {del : Fin cs.length → Del} {d : Del} {i : Fin cs.length} :
    i ∈ delSet cs del d ↔ i ∈ erIdx cs ∧ del i = d := by
  unfold delSet
  exact Finset.mem_filter

theorem delOf_eq_outer {cs : List Copy} {k : YConsts} {O : Finset (Fin cs.length)}
    {i : Fin cs.length} : delOf cs k O i = .outer ↔ i ∈ O := by
  unfold delOf
  by_cases hi : i ∈ O
  · simp [hi]
  · by_cases hn : (cs.get i).nh ≤ k.n0
    · simp only [hi, hn, ↓reduceIte, iff_false]; exact fun h => by cases h
    · simp only [hi, hn, ↓reduceIte, iff_false]; exact fun h => by cases h

theorem delOf_eq_small {cs : List Copy} {k : YConsts} {O : Finset (Fin cs.length)}
    {i : Fin cs.length} (h : delOf cs k O i = .small) : (cs.get i).nh ≤ k.n0 := by
  unfold delOf at h
  by_cases hi : i ∈ O
  · simp only [hi, ↓reduceIte] at h; cases h
  · by_cases hn : (cs.get i).nh ≤ k.n0
    · exact hn
    · simp only [hi, hn, ↓reduceIte] at h; cases h

theorem delOf_cases {cs : List Copy} {k : YConsts} {O : Finset (Fin cs.length)}
    (i : Fin cs.length) :
    delOf cs k O i = .outer ∨ delOf cs k O i = .small ∨ delOf cs k O i = .short := by
  unfold delOf
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem delOf_eq_short {cs : List Copy} {k : YConsts} {O : Finset (Fin cs.length)}
    {i : Fin cs.length} : delOf cs k O i = .short ↔ i ∉ O ∧ k.n0 < (cs.get i).nh := by
  unfold delOf
  split
  · rename_i hi
    exact ⟨fun h => (by cases h), fun h => absurd hi h.1⟩
  · rename_i hi
    split
    · rename_i hn
      exact ⟨fun h => (by cases h), fun h => absurd hn (not_le.mpr h.2)⟩
    · rename_i hn
      exact ⟨fun _ => ⟨hi, not_le.mp hn⟩, fun _ => rfl⟩

theorem delSet_delOf_outer {cs : List Copy} {k : YConsts} {O : Finset (Fin cs.length)}
    (hO : O ⊆ erIdx cs) : delSet cs (delOf cs k O) .outer = O := by
  ext i
  rw [mem_delSet, delOf_eq_outer]
  exact ⟨fun h => h.2, fun h => ⟨hO h, h⟩⟩

theorem delSet_delOf_small {cs : List Copy} {k : YConsts} {O : Finset (Fin cs.length)} :
    ∀ i ∈ delSet cs (delOf cs k O) .small, (cs.get i).nh ≤ k.n0 := by
  intro i hi
  exact delOf_eq_small (mem_delSet.mp hi).2

theorem delSet_delOf_empty {cs : List Copy} {k : YConsts} {O : Finset (Fin cs.length)} (d : Del)
    (hd : d ≠ .outer ∧ d ≠ .small ∧ d ≠ .short) : delSet cs (delOf cs k O) d = ∅ := by
  ext i
  rw [mem_delSet]
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨-, h⟩
  rcases delOf_cases (k := k) (O := O) i with h' | h' | h' <;> rw [h'] at h
  · exact hd.1 h.symm
  · exact hd.2.1 h.symm
  · exact hd.2.2 h.symm

theorem delSet_delOf_short {cs : List Copy} {k : YConsts} {O : Finset (Fin cs.length)} :
    delSet cs (delOf cs k O) .short =
      (erIdx cs).filter (fun i => i ∉ O ∧ k.n0 < (cs.get i).nh) := by
  ext i
  rw [mem_delSet, Finset.mem_filter, delOf_eq_short]

/-- **A Y certificate from a plain budget** (the seven deletion sets: outer, small, short; the four
ply sets empty). -/
theorem ycert_of_shortBudget {cs : List Copy} {n : ℕ} {k : YConsts}
    (hz : 0 ≤ 4 * k.Cch * k.q0) (hp : 0 ≤ 2 * k.CA * k.CG) (ht : 0 ≤ 8 * k.Cθ)
    (h : ShortBudget cs n k) : Nonempty (YCert cs n k) := by
  obtain ⟨hpos, O, hO, hc, hn, hs⟩ := h
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 : Del.zspan ≠ .outer ∧ Del.zspan ≠ .small ∧ Del.zspan ≠ .short := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  have e2 : Del.preb ≠ .outer ∧ Del.preb ≠ .small ∧ Del.preb ≠ .short := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  have e3 : Del.thin ≠ .outer ∧ Del.thin ≠ .small ∧ Del.thin ≠ .short := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  have e4 : Del.pstar ≠ .outer ∧ Del.pstar ≠ .small ∧ Del.pstar ≠ .short := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  refine ⟨{
    del := delOf cs k O,
    nh_pos := hpos,
    outer_card := by rw [delSet_delOf_outer hO]; exact hc,
    outer_cost := by rw [delSet_delOf_outer hO]; exact hn,
    small_cost := delSet_delOf_small,
    zspan := plyEmpty _ _ _ _ _ (delSet_delOf_empty _ e1) (mul_nonneg hz hn0),
    preb := plyEmpty _ _ _ _ _ (delSet_delOf_empty _ e2) (mul_nonneg hp hn0),
    thin := plyEmpty _ _ _ _ _ (delSet_delOf_empty _ e3) (mul_nonneg ht hn0),
    pstar := plyEmpty _ _ _ _ _ (delSet_delOf_empty _ e4) (mul_nonneg zero_le_one hn0),
    short := by rw [delSet_delOf_short]; exact hs }⟩

/-- **The Y half at `k_T` from a plain budget** (`B_sh = 1246.2`). -/
theorem ycert_kT_of_shortBudget {cs : List Copy} {n : ℕ} (h : ShortBudget cs n QPBXY.kT) :
    Nonempty (YCert cs n QPBXY.kT) :=
  ycert_of_shortBudget (by norm_num [QPBXY.kT]) (by norm_num [QPBXY.kT]) (by norm_num [QPBXY.kT]) h

end Budget

/-! ## 2. The coordinate clause at `F3` -/

section Coords
variable (P : DisorderLaw) (q : QXFinal3.Par)

/-- **The coordinate clause of `KeptRowsDR` at the capped shells of `F3 P q`** (CBOX's box bound
`|Q_u| ≤ 144978 n`, `|QuC| ≤ |Q_u| + 1`, `C_κ = 3·144978 + 3`; the proof of `QUCovFin.coords_F2`). -/
theorem coords_F3 (hS : 0 < q.S) {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx) (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) :
    ((crd (QuC (key (QXFinal3.F3 P q) γ ω L j i))).card : ℝ) ≤
      (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).Cκ * grade (QXFinal3.F3 P q) γ ω L j i := by
  have hx := QXFinal3.εX3_pos P q hS
  have hb := QXFinal.box_len_of_ctx (QXFinal.consts_X P.densityBound hx P le_rfl) rfl rfl
    (QPCBoxEx.ctxAll_fin P.densityBound hγ) L ω hf.1 hf.2.1 j i hf.2.2.1
  have hs := QPT2Cover.scale_le_grade (QXFinal.legal_X P.densityBound hγ) hf.1 hf.2.2.1
  have he : CD.scale (key (QXFinal3.F3 P q) γ ω L j i) = ((QXFinal3.F3 P q).P γ).a (j + 1) := rfl
  rw [he] at hs
  have hq : ((Qu (key (QXFinal3.F3 P q) γ ω L j i)).card : ℝ) ≤
      144978 * grade (QXFinal3.F3 P q) γ ω L j i := by
    rw [QXFinal2.card_Qu_key]
    have h1 : ((PX.RP.boxG (QXFinal3.F3 P q).bp ((QXFinal3.F3 P q).Pr γ ω) 0
        ((QXFinal3.F3 P q).runAt γ ω L j).2 ((QXFinal3.F3 P q).runAt γ ω L j).1.st i).len : ℝ) ≤
        144978 * ((((QXFinal3.F3 P q).P γ).a (j + 1) : ℕ) : ℝ) := by exact_mod_cast hb
    have h2 : ((((QXFinal3.F3 P q).P γ).a (j + 1) : ℕ) : ℝ) ≤
        (grade (QXFinal3.F3 P q) γ ω L j i : ℝ) := by exact_mod_cast hs
    linarith
  have hc : (crd (QuC (key (QXFinal3.F3 P q) γ ω L j i))).card =
      (QuC (key (QXFinal3.F3 P q) γ ω L j i)).card * 3 := by
    simp [crd, Finset.card_product]
  have hcC : ((QuC (key (QXFinal3.F3 P q) γ ω L j i)).card : ℝ) ≤
      ((Qu (key (QXFinal3.F3 P q) γ ω L j i)).card : ℝ) + 1 := by
    exact_mod_cast card_QuC_le _
  have h1 : (1 : ℝ) ≤ ((Qu (key (QXFinal3.F3 P q) γ ω L j i)).card : ℝ) := by
    rw [QXFinal2.card_Qu_key]
    exact_mod_cast Nat.succ_pos _
  have hg : (1 : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := by
    rcases Nat.eq_zero_or_pos (grade (QXFinal3.F3 P q) γ ω L j i) with h0 | h0
    · rw [h0] at hq; push_cast at hq; linarith
    · exact_mod_cast h0
  have hK : (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).Cκ = 3 * 144978 + 3 := rfl
  rw [hc, hK]
  push_cast
  linarith

end Coords

/-! ## 3. The row clause at any cut -/

section Rows
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- **DR's row clause at any cut family** from TREE-LINK at that cut: the record of any selection
has at most `V n` rows (`QPBXTCSel.recRows_le`, stated there for `cutYG`; same proof). -/
theorem recRows_lex (hγ : (QXFinal3.F3 P q).InRange γ) {cut : CutFam (QXFinal3.F3 P q) γ}
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
    (hTL : TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) (cut L ω j i t)
      (QPBXY.StopAt (QXFinal3.F3 P q) γ (2 / 3) L ω j i) [] ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i))
    {τ : CLEx L} (hτ : τ ∈ ltYCx (QXFinal3.F3 P q) γ cut L ω j i t)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) :
    ((toClass (QPBX.recSt (QXFinal3.F3 P q) γ L ω j i
        (codeOfC (QXFinal3.F3 P q) γ L ω j i pv keep τ))).rows.length : ℝ) ≤
      (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).V * grade (QXFinal3.F3 P q) γ ω L j i := by
  have hp := hRecRowsCC (QXFinal3.F3 P q) γ L ω j i t (cut L ω j i t)
    (fun σ _ => keep σ) (QPBXY.pivOf (QXFinal3.F3 P q) γ L ω j i pv) τ hτ
  have h1 : (toClass (QPBX.recSt (QXFinal3.F3 P q) γ L ω j i
      (codeOfC (QXFinal3.F3 P q) γ L ω j i pv keep τ))).rows.length =
      (keptRowsOf (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω)
        (fun σ _ => keep σ) (toL τ)).length := hp.length_eq
  have h2 := length_keptRowsOf_le (plusRun (QXFinal3.F3 P q) γ ω L)
    (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep (toL τ)
  have hlen := QUFinO.copies_len_le_of_TLx hTL (plusRun (QXFinal3.F3 P q) γ ω L)
    (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep τ hτ
  have hV := QUY2Count.copies_le_F3_of_len P q hγ hf hlen
  have hn : (0 : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := Nat.cast_nonneg _
  have hKV : (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).V = QPConstEx.VT2 := rfl
  rw [h1, hKV]
  have h3 : ((keptRowsOf (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω)
      (fun σ _ => keep σ) (toL τ)).length : ℝ) ≤
      (copiesOf (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep
        (toL τ)).length := by exact_mod_cast h2
  exact h3.trans (hV.trans (mul_le_mul_of_nonneg_right QUY2Count.VcT_le_VT2 hn))

end Rows

/-! ## 4. Plan and lines: `KeptRowsDR` from a numeric plan and its analytic facts -/

section Plan
open QPDR QPDRA QPT2Moment QUBxRowsDR

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class)

/-- The certificate class of the record class `c` with certificate data `d` (what `KeptRowsDR`
reads). -/
abbrev cc (d : CertData (QuC e) c.rows.length) : CertClass :=
  toCert T F γ L (QuC e) (Qu e) c n d

/-- **PLAN (numeric)**: certificate data, a presentation kind per pivot coordinate, leading gaps and
weights, with every count and every numeric inequality of DR's split at the rates `PK.rate C d*`. -/
structure Plan (C : I1BRun.Consts) (dstar : ℝ) where
  d : CertData (QuC e) c.rows.length
  kind : Fin c.rows.length → (cc T F γ L e n c d).coords → PK
  g' : Fin c.rows.length → ℝ
  w : Fin c.rows.length → ℝ
  hblk : ∀ j k i, d.pivot j k = some i → d.group i = j
  groups_pos : 0 < d.groups
  groups_le : d.groups ≤ (kOf T F γ).GH
  pivot_ne : ∀ i, ∃ k, d.pivot (d.group i) k = some i
  tags_le : ((∑ i, d.tag i : ℕ) : ℝ) ≤ (kOf T F γ).Csig * n
  dim_le : ∀ i, ((cc T F γ L e n c d).dim i : ℝ) ≤ (kOf T F γ).CR * max 1 (d.tag i : ℝ)
  slope_ge : ∀ i, (kOf T F γ).g0 * (F.P γ).ε ^ ((kOf T F γ).κB * d.tag i) ≤ d.slope i
  /-- DR (10.2)–(10.4): the slope after the own-block rate -/
  slope_le : ∀ v, d.slope v ≤ g' v - blk (d.pivot (d.group v)) (fun v k => (kind v k).rate C dstar) v v
  w_pos : ∀ v, 0 < w v
  /-- CP2-P §6.3: the weighted upper entries -/
  weights : ∀ v, ∑ k ∈ (Finset.univ.filter (d.group · = d.group v)).erase v,
    blk (d.pivot (d.group v)) (fun v k => (kind v k).rate C dstar) v k * w k ≤
      (kOf T F γ).ηJ * (d.slope v * w v)

variable {T F γ L e n c}

/-- **LINES (analytic)** for a plan: product domain, leading parts (M4) with the plan's gaps, M2,
and M1 presentations by the plan's kinds (`QUBxRowsDR.RowsData` minus its numeric fields). -/
structure Lines {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar) where
  A : (cc T F γ L e n c P.d).coords → Set ℝ
  hD : (cc T F γ L e n c P.d).dom ⊆ QPDR.Prod A
  ray : ∀ k, RayConv (A k)
  lead : ∀ v, Lead (cc T F γ L e n c P.d) v
  lead_g' : ∀ v, (lead v).g' = P.g' v
  lip : ∀ v, ∀ z ∈ QPDR.Prod A, ∀ k ∈ piv (P.d.pivot (P.d.group v)), ∀ a b : ℝ, Set.uIcc a b ⊆ A k →
    ∃ K' : NNReal, LipschitzOnWith K'
      (fun s => (cc T F γ L e n c P.d).row v (Function.update z k s) -
        (lead v).Λ (Function.update z k s)) (Set.uIcc a b)
  pres : ∀ v, ∀ z ∈ QPDR.Prod A, ∀ k ∈ piv (P.d.pivot (P.d.group v)), ∀ᵐ s, s ∈ A k →
    (P.kind v k).Pres C dstar
      (fun s => (cc T F γ L e n c P.d).row v (Function.update z k s) -
        (lead v).Λ (Function.update z k s)) s

/-- The `RowsData` of a plan with its lines. -/
def Lines.toRowsData {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    (H : Lines P) : RowsData (cc T F γ L e n c P.d) (kOf T F γ) C dstar where
  A := H.A
  hD := H.hD
  ray := H.ray
  lead := H.lead
  hblk := P.hblk
  kind := P.kind
  lip := H.lip
  pres := H.pres
  slope_le := fun v => by rw [H.lead_g' v]; exact P.slope_le v
  w := P.w
  w_pos := P.w_pos
  weights := P.weights

/-- **`KeptRowsDR` from a plan, its lines, measurability, the row clause and the coordinate
clause** (`0 < b̃`). The domain and rows of `cc … d` do not read `d`, so measurability is stated at
`bareData`. -/
theorem keptRowsDR_of_plan {C : I1BRun.Consts} {dstar : ℝ} (hbt : 0 < C.bt)
    (P : Plan T F γ L e n c C dstar) (H : Lines P)
    (hmd : MeasurableSet (cc T F γ L e n c (bareData (QuC e) c.rows.length)).dom)
    (hmr : ∀ i, Measurable ((cc T F γ L e n c (bareData (QuC e) c.rows.length)).row i))
    (hrows : (c.rows.length : ℝ) ≤ (kOf T F γ).V * n)
    (hco : ((crd (QuC e)).card : ℝ) ≤ (kOf T F γ).Cκ * n) :
    QPDR.KeptRowsDR T F γ L e n c :=
  ⟨P.d, hmd, hmr, hrows, P.groups_pos, P.groups_le, by simpa [toCert] using hco, P.pivot_ne,
    P.tags_le, P.dim_le, P.slope_ge, ⟨H.toRowsData.toSplit hbt⟩⟩

end Plan

/-! ## 5. The geometric interface `GeoOK` -/

section Geo

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- **The active sites of a kept row**: the sites of its window where its two labels differ. -/
def act (h : KRow) : Finset ℤ :=
  ((h.z \ h.z') ∪ (h.z' \ h.z)).filter fun x => h.I.lo ≤ x ∧ x ≤ h.I.hi

/-- `x` lies in the quantum interval of a birth. -/
def InQ (b : PX.FH.BirthRec) (x : ℤ) : Prop := b.B.lo ≤ x ∧ x ≤ b.B.hi

/-- **DR's geometric parameters** (to be fixed by the DR round): the distance `dist h x` at which an
upper entry of row `h` at site `x` is presented (DR (8.6), `Pres67`; `≤ 0` means "lower entry",
`Pres66`), and the normalised core gap `cg` (the leading part of a core row of tag `m` has gap
`cg ε^{κ_B m}` per unit block norm; `g₀ = 4/5` and the own-block rate `ε^{κ_B m}/5` of
`QUBxRowsDR.blk_core_le` need `cg ≥ 1`). -/
structure DRGeo where
  dist : KRow → ℤ → ℝ
  cg : ℝ

/-- **A free own block** (DR (8.3), CP2-P (4.1)): the single field coordinate of an active site `s`
of the row that lies in no quantum interval of a birth of the row's past; bare coefficient `a`,
`|a| = 2`, tag `0`, gap `≤ |a|`. -/
def FreeOwn {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) : Prop :=
  ∃ (s : ℤ) (a : ℝ), |a| = 2 ∧ s ∈ act (c.rows.get v) ∧
    (∀ b ∈ c.hist, b.k < (c.rows.get v).t → ¬ InQ b s) ∧
    (∀ k, P.d.pivot (P.d.group v) k = some v ↔ k.1 = (s, 0)) ∧
    P.d.tag v = 0 ∧ (∀ k, P.d.pivot (P.d.group v) k = some v → P.kind v k = .free a) ∧ P.g' v ≤ |a|

/-- **A core own block** (DR §10, CP2-P (4.4)–(4.5), CP2-B §8.4): the sample coordinates of the birth
box of a recorded pivot birth `b` of the row's past whose quantum interval meets the row's active
sites; tag `m = a_{k+1}`, kind `core m`, gap `≤ cg ε^{κ_B m}`. -/
def CoreOwn (cg : ℝ) {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) : Prop :=
  ∃ b ∈ c.piv, b.k < (c.rows.get v).t ∧ (∃ x ∈ act (c.rows.get v), InQ b x) ∧
    (∀ k, P.d.pivot (P.d.group v) k = some v ↔ (k.1.1 ∈ QUBxRowsRef.bbox F γ L b.k b.S ∨
      (k.1 = ((-1 : ℤ), 2) ∧ (0 : ℤ) ∈ QUBxRowsRef.bbox F γ L b.k b.S))) ∧
    P.d.tag v = (F.P γ).a (b.k + 1) ∧
    (∀ k, P.d.pivot (P.d.group v) k = some v → P.kind v k = .core (P.d.tag v)) ∧
    P.g' v ≤ cg * (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v)

/-- **The geometric admissibility of a plan** at DR's parameters `G`: every own block is free or
core; every other pivot coordinate of the row's group is an upper entry at distance `G.dist h x` if
that is positive, else a lower entry. -/
def GeoOK (G : DRGeo) {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar) : Prop :=
  ∀ v : Fin c.rows.length, (FreeOwn P v ∨ CoreOwn G.cg P v) ∧
    ∀ k w, P.d.pivot (P.d.group v) k = some w → w ≠ v →
      P.kind v k =
        if 0 < G.dist (c.rows.get v) k.1.1 then .up (G.dist (c.rows.get v) k.1.1) else .low

end Geo

/-! ## 6. The frozen statements and the assembly -/

section Frozen
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (k : QUY2Erase.YConsts)
  (dR : DRGeo) (C : I1BRun.Consts) (dstar : ℝ)

/-- The record class of a term under `pv`, `keep`. -/
abbrev recC (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : CLEx L) : T2Class :=
  toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ))

/-- **Y-PLAN (Opus; CP2-B §§4–9)**: per capped shell a pivot rule; per surviving term a selection
whose erased copies carry a Y certificate and whose record has a numeric plan that is geometrically
admissible at DR's parameters `dR`. -/
def YPlanStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          Nonempty (QUY2Erase.YCert (copiesOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))
            (grade F γ ω L j i) k) ∧
          ∃ P : Plan T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ) C dstar,
            GeoOK dR P

/-- **DR-LINES (DR round; M1, M2, M4, DR (8.3), (8.6), (10.1))**: at every capped shell, for every
pivot rule, surviving term and selection, every geometrically admissible plan of the record has its
lines. -/
def LinesStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ (keep : SInfo L → Bool)
          (P : Plan T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ) C dstar),
          GeoOK dR P → Nonempty (Lines P)

/-- **MEAS (the `D_full` family; selection-independent apart from the record)**: Borel `D_c` and
Borel rows of the record of every surviving term, for every pivot rule and selection. -/
def MeasStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ keep : SInfo L → Bool,
          MeasurableSet (cc T2 F γ L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ)
            (bareData _ _)).dom ∧
          ∀ r, Measurable ((cc T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (recC F γ L ω j i pv keep τ) (bareData _ _)).row r)

variable {F γ cut T2 k dR C dstar}

/-- **SEL-CERT from its parts** (any family, cut, `T2`, `k`, distance `dR`): Y-PLAN, DR-LINES, MEAS,
the row clause and the coordinate clause. -/
theorem selCert_of_parts (hbt : 0 < C.bt)
    (hrows : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, ∀ keep : SInfo L → Bool,
          ((recC F γ L ω j i pv keep τ).rows.length : ℝ) ≤ (kOf T2 F γ).V * grade F γ ω L j i)
    (hco : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ((crd (QuC (key F γ ω L j i))).card : ℝ) ≤ (kOf T2 F γ).Cκ * grade F γ ω L j i)
    (hY : YPlanStmt F γ cut T2 k dR C dstar) (hL : LinesStmt F γ cut T2 dR C dstar)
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
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **SEL-CERT at `cutYO`, any `q` with `0 < q.S`**: from `SpineStmt`, `CoincStmt` (TREE-LINK, for
the row clause), Y-PLAN, DR-LINES and MEAS. -/
theorem selCert_F3O_q {γ : ℝ} (hS : 0 < q.S) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hSp : QPBXTCLink.SpineStmt (QXFinal3.F3 P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P q) γ (2 / 3))
    {dR : DRGeo} {C : I1BRun.Consts} {dstar : ℝ} (hbt : 0 < C.bt)
    (hY : YPlanStmt (QXFinal3.F3 P q) γ (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
      QPBXY.kT dR C dstar)
    (hL : LinesStmt (QXFinal3.F3 P q) γ (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2 / 3))
      (QXFinal3.T3 P q) dR C dstar)
    (hM : MeasStmt (QXFinal3.F3 P q) γ (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2 / 3))
      (QXFinal3.T3 P q)) :
    SelCertStmt (QXFinal3.F3 P q) γ (QPBXTCLink.cutYO (QXFinal3.F3 P q) γ (2 / 3)) (QXFinal3.T3 P q)
      QPBXY.kT := by
  have hTL := QPBXTCLink.treeLink_F3O_of γ hγ hSp hC
  refine selCert_of_parts hbt ?_ ?_ hY hL hM
  · intro L ω j i t hf pv τ hτ keep
    exact recRows_lex hγ hf (hTL L ω j i t hf) hτ pv keep
  · intro L ω j i t hf
    exact coords_F3 P q hS hγ L ω j i t hf

/-- **The field `sel_cert` of `QUFinO.RemainingNowOG` at `γ`** from `SpineStmt`, `CoincStmt`, Y-PLAN,
DR-LINES, MEAS (at `qStar`; `0 < qStar.S` from `QUConst.condQ_qStar`). -/
theorem selCert_F3O (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    (hSp : QPBXTCLink.SpineStmt (QXFinal3.F3 P QUConst.qStar) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
    {dR : DRGeo} {C : I1BRun.Consts} {dstar : ℝ} (hbt : 0 < C.bt)
    (hY : YPlanStmt (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT dR C dstar)
    (hL : LinesStmt (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) dR C dstar)
    (hM : MeasStmt (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)) :
    SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT :=
  selCert_F3O_q (QUConst.condQ_qStar P).S_pos hγ hSp hC hbt hY hL hM

end F3

/-! ## 7. The numeric weight step (CP2-P §6.3), frozen for a mechanical proof -/

/-- **BAND-WEIGHTS (CP2-P §6.3, the elementary weighted-matrix step; Sonnet)**: a nonnegative matrix
`J` (the off-diagonal Jacobian entries relative to the diagonal slopes) with lower entries
`≤ B b_i b_j` (`j < i`) and upper entries `≤ B ξ^{j−i} / (b_i b_j ∏_{i<ℓ<j} b_ℓ²)` (`i < j`),
`b ≥ 1`, `0 < ξ < 1`, has positive weights `w` (`w_i = b_i ∏_{ℓ<i} b_ℓ² / ξ^{i/2}`) with weighted
off-diagonal row sums `≤ 2B√ξ/(1 − √ξ) · w_i`. With KC (3.8)–(3.10)'s `b_i = exp((κ_B log(1/ε) + c₁) m_i)`,
`B = 3/2`, it gives `Plan.weights` at `η_J = 3/4` once `3√ξ/(1 − √ξ) ≤ 3/4`. -/
def BandWeightsStmt : Prop :=
  ∀ (r : ℕ) (B ξ : ℝ) (b : Fin r → ℝ) (J : Fin r → Fin r → ℝ), 0 ≤ B → 0 < ξ → ξ < 1 →
    (∀ i, 1 ≤ b i) → (∀ i j, 0 ≤ J i j) →
    (∀ i j, j < i → J i j ≤ B * b i * b j) →
    (∀ i j, i < j →
      J i j * (b i * b j * ∏ l ∈ Finset.univ.filter (fun l => i < l ∧ l < j), b l ^ 2) ≤
        B * ξ ^ (j.val - i.val)) →
    ∃ w : Fin r → ℝ, (∀ i, 0 < w i) ∧
      ∀ i, ∑ j ∈ Finset.univ.erase i, J i j * w j ≤
        2 * B * Real.sqrt ξ / (1 - Real.sqrt ξ) * w i

/-! ## 8. Sanity -/

section Sanity

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}

theorem rows_nil_elim {α : Prop} {c : T2Class} (hr : c.rows = []) (i : ℕ) (hi : i < c.rows.length) :
    α := absurd hi (by rw [hr]; simp)

/-- **A record without rows has a plan** (one group, no pivot): the DR side of Y-PLAN is empty at
erase-all, so there the content of Y-PLAN is the Y certificate. -/
def planNil (C : I1BRun.Consts) (dstar : ℝ) (c : T2Class) (hr : c.rows = []) (hG : 1 ≤ T.K.GH)
    (hS : 0 ≤ T.K.Csig) : Plan T F γ L e n c C dstar where
  d := bareData (QuC e) c.rows.length
  kind := fun _ _ => .low
  g' := fun _ => 0
  w := fun _ => 1
  hblk := by intro j k i h; simp [bareData] at h
  groups_pos := Nat.one_pos
  groups_le := hG
  pivot_ne := fun i => rows_nil_elim hr i.1 i.2
  tags_le := by
    have : ((∑ i, (bareData (QuC e) c.rows.length).tag i : ℕ) : ℝ) = 0 := by simp [bareData]
    rw [this]; exact mul_nonneg hS (Nat.cast_nonneg n)
  dim_le := fun i => rows_nil_elim hr i.1 i.2
  slope_ge := fun i => rows_nil_elim hr i.1 i.2
  slope_le := fun i => rows_nil_elim hr i.1 i.2
  w_pos := fun _ => one_pos
  weights := fun i => rows_nil_elim hr i.1 i.2

theorem geo_nil (dR : DRGeo) (C : I1BRun.Consts) (dstar : ℝ) (c : T2Class) (hr : c.rows = [])
    (hG : 1 ≤ T.K.GH) (hS : 0 ≤ T.K.Csig) :
    GeoOK dR (planNil (T := T) (F := F) (γ := γ) (L := L) (e := e) (n := n) C dstar c hr hG hS) :=
  fun v => rows_nil_elim hr v.1 v.2

/-- `C_Σ = 45742 ≥ G_H C_G = 77760 (10/17 + 10^{−12})` (CP2-B (8.6)): slack `≈ 0.82 n`. -/
theorem CsigT2_slack : (QPConstEx.GHT2 : ℝ) * QPBXY.kT.CG ≤ QPConstEx.CsigT2 := by
  norm_num [QPConstEx.GHT2, QPBXY.kT, QPConstEx.CsigT2]

end Sanity

end QPBXTCCert

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXTCCert
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : QXFinal3.Par)

set_option linter.unusedSectionVars false in
theorem coords_F3g (hS : 0 < q.S) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx) (hf : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t) :
    ((crd (QuC (key (QXFinal3.F3g Crec P q) γ ω L j i))).card : ℝ) ≤
      (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).Cκ * grade (QXFinal3.F3g Crec P q) γ ω L j i := by
  have hx := QXFinal3.εX3g_pos (C := Crec) P q hS
  have hb := QXFinal.box_len_of_ctx (QXFinal.consts_X P.densityBound hx P le_rfl) rfl rfl
    (QPCBoxEx.ctxAll_fin P.densityBound hγ) L ω hf.1 hf.2.1 j i hf.2.2.1
  have hs := QPT2Cover.scale_le_grade (QXFinal.legal_X P.densityBound hγ) hf.1 hf.2.2.1
  have he : CD.scale (key (QXFinal3.F3g Crec P q) γ ω L j i) = ((QXFinal3.F3g Crec P q).P γ).a (j + 1) := rfl
  rw [he] at hs
  have hq : ((Qu (key (QXFinal3.F3g Crec P q) γ ω L j i)).card : ℝ) ≤
      144978 * grade (QXFinal3.F3g Crec P q) γ ω L j i := by
    rw [QXFinal2.card_Qu_key]
    have h1 : ((PX.RP.boxG (QXFinal3.F3g Crec P q).bp ((QXFinal3.F3g Crec P q).Pr γ ω) 0
        ((QXFinal3.F3g Crec P q).runAt γ ω L j).2 ((QXFinal3.F3g Crec P q).runAt γ ω L j).1.st i).len : ℝ) ≤
        144978 * ((((QXFinal3.F3g Crec P q).P γ).a (j + 1) : ℕ) : ℝ) := by exact_mod_cast hb
    have h2 : ((((QXFinal3.F3g Crec P q).P γ).a (j + 1) : ℕ) : ℝ) ≤
        (grade (QXFinal3.F3g Crec P q) γ ω L j i : ℝ) := by exact_mod_cast hs
    linarith
  have hc : (crd (QuC (key (QXFinal3.F3g Crec P q) γ ω L j i))).card =
      (QuC (key (QXFinal3.F3g Crec P q) γ ω L j i)).card * 3 := by
    simp [crd, Finset.card_product]
  have hcC : ((QuC (key (QXFinal3.F3g Crec P q) γ ω L j i)).card : ℝ) ≤
      ((Qu (key (QXFinal3.F3g Crec P q) γ ω L j i)).card : ℝ) + 1 := by
    exact_mod_cast card_QuC_le _
  have h1 : (1 : ℝ) ≤ ((Qu (key (QXFinal3.F3g Crec P q) γ ω L j i)).card : ℝ) := by
    rw [QXFinal2.card_Qu_key]
    exact_mod_cast Nat.succ_pos _
  have hg : (1 : ℝ) ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := by
    rcases Nat.eq_zero_or_pos (grade (QXFinal3.F3g Crec P q) γ ω L j i) with h0 | h0
    · rw [h0] at hq; push_cast at hq; linarith
    · exact_mod_cast h0
  have hK : (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).Cκ = 3 * 144978 + 3 := rfl
  rw [hc, hK]
  push_cast
  linarith

end QPBXTCCert
namespace QPBXTCCert
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open CLEx QPBXTCSel
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem recRows_lexg (hγ : (QXFinal3.F3g Crec P q).InRange γ) {cut : CutFam (QXFinal3.F3g Crec P q) γ}
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t)
    (hTL : TL (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i) (cut L ω j i t)
      (QPBXY.StopAt (QXFinal3.F3g Crec P q) γ (2 / 3) L ω j i) [] ((texCAt (QXFinal3.F3g Crec P q) γ ω L j).ord i))
    {τ : CLEx L} (hτ : τ ∈ ltYCx (QXFinal3.F3g Crec P q) γ cut L ω j i t)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) :
    ((toClass (QPBX.recSt (QXFinal3.F3g Crec P q) γ L ω j i
        (codeOfC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ))).rows.length : ℝ) ≤
      (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).V * grade (QXFinal3.F3g Crec P q) γ ω L j i := by
  have hp := hRecRowsCC (QXFinal3.F3g Crec P q) γ L ω j i t (cut L ω j i t)
    (fun σ _ => keep σ) (QPBXY.pivOf (QXFinal3.F3g Crec P q) γ L ω j i pv) τ hτ
  have h1 : (toClass (QPBX.recSt (QXFinal3.F3g Crec P q) γ L ω j i
      (codeOfC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ))).rows.length =
      (keptRowsOf (plusRun (QXFinal3.F3g Crec P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3g Crec P q) γ L ω)
        (fun σ _ => keep σ) (toL τ)).length := hp.length_eq
  have h2 := length_keptRowsOf_le (plusRun (QXFinal3.F3g Crec P q) γ ω L)
    (QPT2RL.actRow (QXFinal3.F3g Crec P q) γ L ω) keep (toL τ)
  have hlen := QUFinO.copies_len_le_of_TLx hTL (plusRun (QXFinal3.F3g Crec P q) γ ω L)
    (QPT2RL.actRow (QXFinal3.F3g Crec P q) γ L ω) keep τ hτ
  have hV := QUY2Count.copies_le_F3_of_leng P q hγ hf hlen
  have hn : (0 : ℝ) ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := Nat.cast_nonneg _
  have hKV : (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).V = QPConstEx.VT2 := rfl
  rw [h1, hKV]
  have h3 : ((keptRowsOf (plusRun (QXFinal3.F3g Crec P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3g Crec P q) γ L ω)
      (fun σ _ => keep σ) (toL τ)).length : ℝ) ≤
      (copiesOf (plusRun (QXFinal3.F3g Crec P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3g Crec P q) γ L ω) keep
        (toL τ)).length := by exact_mod_cast h2
  exact h3.trans (hV.trans (mul_le_mul_of_nonneg_right QUY2Count.VcT_le_VT2 hn))

end QPBXTCCert
