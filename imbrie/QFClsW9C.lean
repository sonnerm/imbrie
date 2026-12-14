import imbrie.QFClsW9
import imbrie.QRM7W9R
import imbrie.QRTagSum
import imbrie.QPBXTCCls
import imbrie.QPBXTCStopRule
import imbrie.QPClsWin
import imbrie.QPClsWinAsm
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QRGeoKP
import imbrie.QRM7
import imbrie.QRM7W10F
import imbrie.QRM7W11C
import imbrie.QRM7W12
import imbrie.QRM7W6b
import imbrie.QRM7W7TC
import imbrie.QRM7W7TD
import imbrie.QRM7W9
import imbrie.QRM7W9S
import imbrie.QUBxTree
import imbrie.QXFinal3

/-! # QFClsW9C · the `cls` field from the re-frozen W9 leaf `QFClsW9.TailCover15` (consumer check)

QA workflow, lead `cls`, round 1 (2026-12-10). Log: `QF_CLS_log.md`. New file; nothing existing edited.

Chain (every step proved here or upstream; the only open input is `TailCover15` at F3g):
* `zgroups_le_dprimeT`: zero-span leaf groups have total mass `≤ D′` (`QUY1Budget.zspan_cells`, as `zspan_AT`);
  `g4grp_F3g`: `≤ n/10` at F3g (`dprimeT_le`, `defT_F3g`), i.e. `G4GrpStmt … (1/10)`.
* `thinAnchorInR_of_cover`: `TailCover15 → ThinAnchorInR … 31` (gap ends `2·15 n`, groups `(78/19)(n/10)`).
* `thinAnchorR43_F3g_of_cover`: `ThinAnchorR … zsQ₀ 43` (boundary anchor `thinAnchorR_of_in`, then weaken 32 ≤ 43).
* `clsBudgetsW_KP_cover`, `clsLeavesCg_KP_cover`, `clsSlotsg_KP_cover`: as `QRClsKP.clsBudgetsW_KP` /
  `clsLeavesCg_KP` / `clsSlotsg_KP` with the W9 component from the cover and `TagSumW` from
  `QRTagSum.tagSumW_of_budgets` (no `RootIvStmt`, no `TailBridgeStmt`, no `TagSumW` hypothesis).
* **`cls_field_of_cover`**: exactly the type of `QR3P.Gen.TopInputsGPg.cls` at `ConstRec.new`, from `TailCover15`.
* The former `topInputsGP_cls_of_cover`, `topInputsGPF_cls_of_cover` (the field slots into `TopInputsGP` and
  `TopInputsGPF`) were removed as unused (now in the attic).
* `cls_field_of_tailOrGroup15`: the same from the route target `TailOrGroup15` (via `rootIvStmt_F3g`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXTCStop QXFinal3

namespace QFClsW9C

open QPBXTCCls QPClsWin QRM7 QFClsW9 QRGeoKP

/-! ## 1. Zero-span groups have total mass `≤ D′ ≤ n/10` -/

section G4
open QUBxTree

/-- **Zero-span leaf groups of an actual tree** (pairwise disjoint leaf sets of projected length `0`) have total
mass `≤ D′` (`QUY1Budget.zspan_cells`; the group version of `QUY1Budget.zspan_AT`). -/
theorem zgroups_le_dprimeT (t : AT) (ρ : ℕ → ℕ) {s : ℕ} (hs : 0 < s)
    (hlen : ∀ l ∈ QUY1Tree.lpos t, (QUY1Tree.leafCells t ρ l).card ≤ s * QUY1Tree.leafMass t l)
    {S : Finset (Finset (List ℕ))} (hsub : ∀ A ∈ S, A ⊆ QUY1Tree.lpos t)
    (hdisj : (↑S : Set (Finset (List ℕ))).PairwiseDisjoint id)
    (hz : ∀ A ∈ S, QUY1Frontier.plen (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ) A = 0) :
    ((∑ A ∈ S, ∑ l ∈ A, QUY1Tree.leafMass t l : ℕ) : ℝ) ≤ QUY1Budget.dprimeT t ρ s := by
  have h := QUY1Budget.zspan_cells (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ)
    (fun l => s * QUY1Tree.leafMass t l) hlen S id hsub hdisj hz
  have h' : ((∑ A ∈ S, ∑ l ∈ A, s * QUY1Tree.leafMass t l : ℕ) : ℝ) ≤
      ((QUY1Budget.dprime (QUY1Tree.lpos t) (QUY1Tree.leafCells t ρ)
        (fun l => s * QUY1Tree.leafMass t l) : ℕ) : ℝ) := by exact_mod_cast h
  rw [QUY1Budget.dprimeT_mul t ρ hs hlen] at h'
  have e : ((∑ A ∈ S, ∑ l ∈ A, s * QUY1Tree.leafMass t l : ℕ) : ℝ) =
      s * ((∑ A ∈ S, ∑ l ∈ A, QUY1Tree.leafMass t l : ℕ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
  rw [e] at h'
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  exact le_of_mul_le_mul_left h' hs'

end G4

section G4Stmt
variable (F : RuleFam) (γ : ℝ)

/-- **G4 for zero-span groups**: every zero-span leaf-group family has total mass `≤ D · grade`. -/
def G4GrpStmt (D : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ S : Finset (Finset (List ℕ)), ZGroupFam F γ L ω j i S →
        (∑ A ∈ S, (gMass F γ L ω j i A : ℝ)) ≤ D * grade F γ ω L j i

end G4Stmt

/-- **G4 for zero-span groups at F3g, `D = 1/10`** (`D′ ≤ 2Δ`, `Δ ≤ n/20`; as `QRM7.g4_F3g`). -/
theorem g4grp_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) : G4GrpStmt (F3g Crec P QUConst.qStar) γ (1 / 10) := by
  intro L ω j i t hcap S hS
  have h := QXFinal.legal_X P.densityBound hγ
  have hs : 0 < ((F3g Crec P QUConst.qStar).P γ).s := by
    have := (QUY1F3.s_F3g (Crec := Crec)) P QUConst.qStar γ; omega
  have hleaf := QUTreeLeaf.leaf_run h hcap.1 L j i
  have hz := zgroups_le_dprimeT _ _ hs hleaf hS.1 hS.2.1 hS.2.2
  have hd := QUY1Budget.dprimeT_le _ _ hs hleaf
  have hΔ := QUTreeF3.defT_F3g (Crec := Crec) P QUConst.qStar hγ hcap
  have e : (∑ A ∈ S, (gMass (F3g Crec P QUConst.qStar) γ L ω j i A : ℝ)) =
      ((∑ A ∈ S, ∑ l ∈ A,
        QUY1Tree.leafMass (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) l : ℕ) : ℝ) := by
    unfold gMass
    rw [Nat.cast_sum]
  rw [e]
  have : ((∑ A ∈ S, ∑ l ∈ A,
      QUY1Tree.leafMass (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) l : ℕ) : ℝ) ≤
      2 * (1 / 20 * grade (F3g Crec P QUConst.qStar) γ ω L j i) := by
    refine hz.trans (hd.trans ?_)
    exact mul_le_mul_of_nonneg_left hΔ (by norm_num)
  linarith

/-! ## 2. `TailCover15 → ThinAnchorInR … 31 → ThinAnchorR … 43` -/

section Reduction
variable {F : RuleFam} {γ : ℝ}

/-- **The anchor count from the cover** (footprints below `L`): gap ends at cap `⌊15 |g|/s⌋` (total `≤ 30 n` by
G3), group points at cap `⌊(78/19) mass⌋` (total `≤ (78/19)(n/10)` by G4 for groups); `30 + 78/190 ≤ 31`. -/
theorem thinAnchorInR_of_cover {cut : CutFam F γ} {Z : ZsO F γ} (hs : 0 < (F.P γ).s)
    (h3 : G3Stmt F γ) (h4 : G4GrpStmt F γ (1 / 10)) (hc : TailCover15 F γ cut Z) :
    ThinAnchorInR F γ cut Z 31 := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨G, S, pt, hG, hS, hcov⟩ := hc L ω j i t hf τ hτ hne
  have hsR : (0 : ℝ) < (F.P γ).s := by exact_mod_cast hs
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  let cap : ℕ × ℕ → ℕ := fun g => ⌊15 * ((Finset.Ico g.1 g.2).card : ℝ) / (F.P γ).s⌋₊
  let capZ : Finset (List ℕ) → ℕ := fun A => ⌊78 / 19 * (gMass F γ L ω j i A : ℝ)⌋₊
  refine ⟨(G.image fun g => (g.1, cap g)) ∪ (G.image fun g => (g.2, cap g)) ∪
    (S.image fun A => (pt A, capZ A)), ?_, ?_⟩
  · have e1 := sum_image_le_nat G (fun g => (g.1, cap g))
    have e2 := sum_image_le_nat G (fun g => (g.2, cap g))
    have e3 := sum_image_le_nat S (fun A => (pt A, capZ A))
    have u1 := sum_union_le_nat (A := (G.image fun g => (g.1, cap g)) ∪ (G.image fun g => (g.2, cap g)))
      (B := S.image fun A => (pt A, capZ A))
    have u2 := sum_union_le_nat (A := G.image fun g => (g.1, cap g)) (B := G.image fun g => (g.2, cap g))
    have hcap : ∀ g ∈ G, ((cap g : ℕ) : ℝ) ≤ 15 * ((Finset.Ico g.1 g.2).card : ℝ) / (F.P γ).s :=
      fun g _ => Nat.floor_le (by positivity)
    have hcG : (∑ g ∈ G, ((cap g : ℕ) : ℝ)) ≤ 15 * grade F γ ω L j i := by
      calc (∑ g ∈ G, ((cap g : ℕ) : ℝ))
          ≤ ∑ g ∈ G, 15 * ((Finset.Ico g.1 g.2).card : ℝ) / (F.P γ).s := Finset.sum_le_sum hcap
        _ = 15 * (∑ g ∈ G, ((Finset.Ico g.1 g.2).card : ℝ)) / (F.P γ).s := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ 15 * ((F.P γ).s * grade F γ ω L j i) / (F.P γ).s := by
            gcongr
            exact h3 L ω j i t hf G hG
        _ = 15 * grade F γ ω L j i := by field_simp
    have hcZ : (∑ A ∈ S, ((capZ A : ℕ) : ℝ)) ≤ 78 / 19 * (1 / 10 * grade F γ ω L j i) := by
      calc (∑ A ∈ S, ((capZ A : ℕ) : ℝ))
          ≤ ∑ A ∈ S, 78 / 19 * (gMass F γ L ω j i A : ℝ) :=
            Finset.sum_le_sum fun A _ => Nat.floor_le (by positivity)
        _ = 78 / 19 * ∑ A ∈ S, (gMass F γ L ω j i A : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ 78 / 19 * (1 / 10 * grade F γ ω L j i) :=
            mul_le_mul_of_nonneg_left (h4 L ω j i t hf S hS) (by norm_num)
    simp only at e1 e2 e3
    linarith
  · intro x hxm r1 r2 r3 r4 r5 r6
    rcases hcov x hxm r1 r2 r3 r4 r5 r6 with ⟨g, hg, p, hp, hph, hm⟩ | ⟨A, hA, hph, hm⟩
    · refine ⟨(p, cap g), ?_, hph, ?_⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩))
        · rw [Finset.mem_singleton] at hp'
          subst hp'
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩))
      · show x.1.grade ≤ ⌊15 * ((Finset.Ico g.1 g.2).card : ℝ) / (F.P γ).s⌋₊
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hsR]
        exact hm
    · refine ⟨(pt A, capZ A), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨A, hA, rfl⟩), hph, ?_⟩
      exact Nat.le_floor hm

end Reduction

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`ThinAnchorR … zsQ₀ 43` from the cover** (G3 `g3_of_legal`, G4 for groups `g4grp_F3g`, boundary anchor
`thinAnchorR_of_in` with W2 `w6_grade_F3g`; `31 + 1 ≤ 43`). -/
theorem thinAnchorR43_F3g_of_cover (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hc : TailCover15 (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ Crec P γ)) :
    ThinAnchorR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) 43 := by
  have hs : 0 < ((F3g Crec P QUConst.qStar).P γ).s := by
    have := (QUY1F3.s_F3g (Crec := Crec)) P QUConst.qStar γ; omega
  have h32 := thinAnchorR_of_in (w6_grade_F3g _)
    (thinAnchorInR_of_cover hs (g3_of_legal (QXFinal.legal_X P.densityBound hγ)) (g4grp_F3g P hγ) hc)
  exact thinAnchorR_weaken (by norm_num) h32

/-- **`ClsBudgetsW` at `(320000, 23/20, zsQ₀, psProj)` from the cover** (as `QRClsKP.clsBudgetsW_KP`, W9 component
`QRM7.w9_budThinR_F3g` at `ThinAnchorR … 43`). -/
theorem clsBudgetsW_KP_cover (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hB : 21 ≤ Crec.Bsh)
    (hc : TailCover15 (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ Crec P γ)) :
    ClsBudgetsW (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec) (prPaper 320000 (23 / 20)) (QRL6V2.zsQ₀ Crec P γ)
      (QRM7.psProj (F3g Crec P QUConst.qStar) γ) :=
  ⟨QRM7.budZspanR_F3g_final P hγ 320000 (23 / 20) _, QRM7.w6_budPrebR_F3g_final P hγ 320000 (23 / 20),
    QRM7.w9_budThinR_F3g P hγ 320000 (23 / 20) (thinAnchorR43_F3g_of_cover P hγ hc),
    QRM7.w11_budPstarR_F3g P γ 320000 (23 / 20) _ hγ (QRFootW.pointPlyV2_final P γ),
    QRM7.w10_budShortR_F3g hγ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB⟩

/-- **`ClsLeavesCg` at `geoIP` from the cover** (as `QRClsKP.clsLeavesCg_KP`; `TagSumW` by
`QRTagSum.tagSumW_of_budgets`). -/
theorem clsLeavesCg_KP_cover (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hB : 21 ≤ Crec.Bsh) (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (hc : TailCover15 (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ Crec P γ)) :
    QRYC.ClsLeavesCg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ ι) 320000 (23 / 20)
      (QRL6V2.zsQ₀ Crec P γ) (QRM7.psProj (F3g Crec P QUConst.qStar) γ) :=
  have hBud := clsBudgetsW_KP_cover P hγ hB hc
  ⟨by have := QRClsKP.kA_ok (Crec := Crec) P; linarith, hBud, QRYCBlk.blkNeW_F3g hγ _ _ _ _ _ _,
    QRYCDim.blkDimW_F3g hγ _ _ _ _ _ _,
    QRTagSum.tagSumW_of_budgets (by norm_num [QUConst.qStar]) hγ (by norm_num [prPaper]) hBud,
    QRClsKP.hallDistCW_KP P hγ ι hBud⟩

/-- **The `cls` field at `geoIP` from the cover alone** (plus `21 ≤ Bsh`). -/
theorem clsSlotsg_KP_cover (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hB : 21 ≤ Crec.Bsh) (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (hc : TailCover15 (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ Crec P γ)) :
    QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ ι) :=
  QR3P.Gen.clsSlotsg_of_leavesCP hγ ι ⟨_, _, _, _, clsLeavesCg_KP_cover P hγ hB ι hc⟩

end F3g

/-! ## 3. The field of the top -/

/-- **The `cls` field of `TopInputsGP` (and `TopInputsGPF`) from `TailCover15`**: the type is that of the field
`cls` of `QR3P.Gen.TopInputsGPg QRPC.ConstRec.new P ι`. -/
theorem cls_field_of_cover (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hc : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      TailCover15 (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ QRPC.ConstRec.new P γ)) :
    ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QRYC.ClsSlotsg QRPC.ConstRec.new P γ (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) :=
  fun γ hγ => clsSlotsg_KP_cover P hγ QRM7.bsh_new (ι γ) (hc γ hγ)

/-- **The `cls` field from the route target** `TailOrGroup15` (`RootIvStmt` is `QRM7.rootIvStmt_F3g`). -/
theorem cls_field_of_tailOrGroup15 (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hb : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      TailOrGroup15 (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ QRPC.ConstRec.new P γ)) :
    ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QRYC.ClsSlotsg QRPC.ConstRec.new P γ (geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) :=
  cls_field_of_cover P ι fun γ hγ => tailCover15_of_tailOrGroup15 (QRM7.rootIvStmt_F3g hγ) (hb γ hγ)

end QFClsW9C
