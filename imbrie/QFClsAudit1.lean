import imbrie.QFClsB1
import imbrie.QFClsAct
import imbrie.QFClsW9
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPBXTCStopRule
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPClsWin
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QRL6
import imbrie.QRM7
import imbrie.QRM7W6P
import imbrie.QRM7W9G
import imbrie.QRM7W9S
import imbrie.QXFinal3

/-! # QFClsAudit1 · cls lead audit, round 1: the re-freeze is a weakening; B1, B1b and `side15` compose

QA workflow, lead `cls`, round 1 audit (2026-12-10). Log: `QF_CLS_log.md`. New file; nothing existing edited.

* `tailOrGroup15_of_tailBridge`: the old open leaf `QRM7.TailBridgeStmt` (coefficient `33/5`, `EGeo` split)
  implies the new route target `QFClsW9.TailOrGroup15` (coefficient `15`, zero-span leaf groups), for every
  family, cut and `Z`. The groups are the leaf sets of the maximal zero-span positions `maxZ` (`zGroupsMaxZ`,
  points `ptMaxZ`). `tailCover15_of_tailBridge`: the same for the `cls` leaf `TailCover15` (with `RootIvStmt`).
  So the re-freeze of round 1 loses nothing: any proof of the old leaf is a proof of the new one.
* `piS_mono`: the site projection through the root cell map is monotone below `L`.
* `side_F3g` (consumer check of the sub-leaves B1, B1b, B1′): at `F3g`, `cutYO (2/3)`, `zsQ₀`, at every
  occurrence `q` of a qualifying node and every thin row of it with an active site, two principal cells `a ≤ b`
  (projections in `π I_root` and in the node's projected hull), the projected active ends `x ≤ x'` (in the hull),
  and `grade·s ≤ 15·(x − π a)` or `grade·s ≤ 15·(π b − x')`: the lengths the tails of `TailOrGroup15` need.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop QXFinal3

namespace QFClsAudit1

open QPBXTCCert QPBXTCCertYC QPBXTCCls QPClsWin QRL6 QRM7 QFClsW9

/-! ## 1. `TailBridgeStmt → TailOrGroup15 → TailCover15` -/

section Weak
variable (F : RuleFam) (γ : ℝ)

/-- The leaf sets of the maximal zero-span positions of the root's tree. -/
def zGroupsMaxZ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) : Finset (Finset (List ℕ)) :=
  (maxZ F γ L ω j i).image (QUY1Tree.below (QPBXY.rootT F γ L ω j i))

/-- The point of a leaf set: `pt0` of the maximal zero-span position with that leaf set (`0` if none). -/
def ptMaxZ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (A : Finset (List ℕ)) : ℕ :=
  if h : ∃ q ∈ maxZ F γ L ω j i, QUY1Tree.below (QPBXY.rootT F γ L ω j i) q = A then
    pt0 F γ L ω j i h.choose else 0

variable {F γ}

/-- Two distinct maximal zero-span positions are incomparable. -/
theorem maxZ_incomp {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {p q : List ℕ}
    (hp : p ∈ maxZ F γ L ω j i) (hq : q ∈ maxZ F γ L ω j i) (hpq : p ≠ q) : ¬ p <+: q := by
  intro hpre
  have h1 := (mem_maxZ.mp hp).2.1
  have h2 := (mem_maxZ.mp hq).2.2.2 p hpre hpq
  omega

theorem below_maxZ_nonempty {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {q : List ℕ}
    (hq : q ∈ maxZ F γ L ω j i) : (QUY1Tree.below (QPBXY.rootT F γ L ω j i) q).Nonempty := by
  obtain ⟨c, hc⟩ := (mem_maxZ.mp hq).2.2.1
  unfold zcells at hc
  obtain ⟨l, hl, -⟩ := Finset.mem_biUnion.mp hc
  exact ⟨l, hl⟩

/-- Distinct maximal zero-span positions have distinct (indeed disjoint, nonempty) leaf sets. -/
theorem below_maxZ_inj {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {p q : List ℕ}
    (hp : p ∈ maxZ F γ L ω j i) (hq : q ∈ maxZ F γ L ω j i)
    (he : QUY1Tree.below (QPBXY.rootT F γ L ω j i) p = QUY1Tree.below (QPBXY.rootT F γ L ω j i) q) :
    p = q := by
  by_contra hpq
  have hd := QUY1Tree.below_disjoint (QPBXY.rootT F γ L ω j i) (maxZ_incomp hp hq hpq)
    (maxZ_incomp hq hp (Ne.symm hpq))
  rw [he] at hd
  obtain ⟨l, hl⟩ := below_maxZ_nonempty hq
  exact Finset.disjoint_left.mp hd hl hl

theorem ptMaxZ_below {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {q : List ℕ}
    (hq : q ∈ maxZ F γ L ω j i) :
    ptMaxZ F γ L ω j i (QUY1Tree.below (QPBXY.rootT F γ L ω j i) q) = pt0 F γ L ω j i q := by
  unfold ptMaxZ
  split_ifs with h
  · exact congrArg (pt0 F γ L ω j i) (below_maxZ_inj h.choose_spec.1 hq h.choose_spec.2)
  · exact absurd ⟨q, hq, rfl⟩ h

theorem gMass_below {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {q : List ℕ}
    (hq : q ∈ maxZ F γ L ω j i) :
    gMass F γ L ω j i (QUY1Tree.below (QPBXY.rootT F γ L ω j i) q) =
      QUY1Tree.msub (QPBXY.rootT F γ L ω j i) q := by
  obtain ⟨⟨l, hl, hpl⟩, -⟩ := mem_maxZ.mp hq
  obtain ⟨y, hy⟩ := valid_of_prefix_leaf hl hpl
  unfold gMass
  exact (QUY1Tree.msub_eq_sum hy).symm

/-- The leaf sets of `maxZ` form a zero-span leaf-group family. -/
theorem zGroupsMaxZ_fam (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    ZGroupFam F γ L ω j i (zGroupsMaxZ F γ L ω j i) := by
  unfold zGroupsMaxZ
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hA
    exact QUY1Tree.below_sub _ q
  · intro A hA B hB hAB
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    have hpq : p ≠ q := fun h => hAB (by rw [h])
    exact QUY1Tree.below_disjoint _ (maxZ_incomp hp hq hpq) (maxZ_incomp hq hp (Ne.symm hpq))
  · intro A hA
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hA
    exact (mem_maxZ.mp hq).2.1

/-- **The re-freeze is a weakening**: the old W9 leaf `TailBridgeStmt` implies the route target
`TailOrGroup15`, for every family, cut and `Z` (a node with `EGeo` keeps its tail, `33/5 ≤ 15`; a node without
`EGeo` is anchored at the leaf set of its maximal zero-span position). -/
theorem tailOrGroup15_of_tailBridge {cut : CutFam F γ} {Z : ZsO F γ} (hB : TailBridgeStmt F γ cut Z) :
    TailOrGroup15 F γ cut Z := by
  intro L ω j i t hf τ hτ hne
  refine ⟨zGroupsMaxZ F γ L ω j i, ptMaxZ F γ L ω j i, zGroupsMaxZ_fam L ω j i, ?_⟩
  intro x hx h1 h2 h3 h4 h5 h6
  by_cases hE : EGeo F γ L ω j i t τ x.1
  · rcases hB L ω j i t hf τ hτ hne x hx h1 h2 h3 h4 h5 h6 hE with
      ⟨p, e, hp, hpR, heR, hpe, hpA, hgap, hm⟩ | ⟨e, r, hr, heR, hrR, her, hrA, hgap, hm⟩
    · refine Or.inl ⟨p, e, hp, hpR, heR, hpe, hpA, hgap, ?_⟩
      have : (0 : ℝ) ≤ ((e - p : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · refine Or.inr (Or.inl ⟨e, r, hr, heR, hrR, her, hrA, hgap, ?_⟩)
      have : (0 : ℝ) ≤ ((r - e : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  · obtain ⟨q, hq, hh, hg⟩ := Classical.not_not.mp hE
    have hmem : QUY1Tree.below (QPBXY.rootT F γ L ω j i) q ∈ zGroupsMaxZ F γ L ω j i := by
      unfold zGroupsMaxZ
      exact Finset.mem_image_of_mem _ hq
    refine Or.inr (Or.inr ⟨QUY1Tree.below (QPBXY.rootT F γ L ω j i) q, hmem, ?_, ?_⟩)
    · rw [ptMaxZ_below hq]
      exact hh
    · rw [gMass_below hq]
      exact hg

/-- **The `cls` leaf from the old leaf**: `TailBridgeStmt → TailCover15` (with `RootIvStmt`). -/
theorem tailCover15_of_tailBridge {cut : CutFam F γ} {Z : ZsO F γ} (hI : RootIvStmt F γ)
    (hB : TailBridgeStmt F γ cut Z) : TailCover15 F γ cut Z :=
  tailCover15_of_tailOrGroup15 hI (tailOrGroup15_of_tailBridge hB)

end Weak

/-! ## 2. The sub-leaves B1, B1b, B1′ compose at the consumer's objects -/

/-- **The site projection is monotone below `L`.** -/
theorem piS_mono {L : ℕ} (X : PX.State L) (O : Finset ℕ) {y₁ y₂ : ℤ} (h : y₁ ≤ y₂) (h2 : y₂ < (L : ℤ)) :
    piS (QUY1Tree.rootCell X) O y₁ ≤ piS (QUY1Tree.rootCell X) O y₂ := by
  unfold piS
  apply projC_mono
  have hle : y₁.toNat ≤ y₂.toNat := by omega
  by_cases hb : y₂.toNat < L
  · have ha : y₁.toNat < L := lt_of_le_of_lt hle hb
    simp only [QUY1Tree.rootCell, hb, ha, ↓reduceDIte]
    exact I1RPCell.cellOf_mono X.part (show (⟨y₁.toNat, ha⟩ : Fin L) ≤ ⟨y₂.toNat, hb⟩ from hle)
  · have ha : ¬ y₁.toNat < L := by omega
    simp only [QUY1Tree.rootCell, hb, ha, ↓reduceDIte, le_refl]

section Side
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)

/-- **Consumer check of B1 (`QFClsB1.nodeSpan2_F3g`), B1b (`QFClsAct.actProj`) and B1′ (`QFClsW9.side15`).**
At `F3g`, `cutYO (2/3)`, `zsQ₀`: at an occurrence `q` of a qualifying node `x` with a thin row `h` that has an
active site, there are principal cells `a, b` (projections in `π I_root` and in the node's projected hull), the
projected active ends `piS (min act h) ≤ piS (max act h)` lie in the hull, and the left side
`[π a, piS (min act h)]` or the right side `[piS (max act h), π b]` has `grade·s ≤ 15·length`. -/
theorem side_F3g {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t)
    {x : SInfo L × KRow} (hx : x ∈ tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ)
    (hr : rootInfo τ ≠ some x.1) (hz : ¬ QRL6V2.zsQ₀ Crec P γ L ω j i t τ x.1) (hg : 144 < x.1.grade)
    {q : List ℕ} (hq : ShO (QPBXTCLink.rootE (F3g Crec P QUConst.qStar) γ L ω j i) [] q x.1)
    {h : KRow} (hh : h ∈ rowsAt (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ) x.1)
    (hthin : ThinRow (1 / 12) x.1.grade h) (hne : (act h).Nonempty)
    (hfoot : ∀ y, FootN x.1 y → y < (L : ℤ)) :
    ∃ a ∈ zcells (F3g Crec P QUConst.qStar) γ L ω j i (q ++ [0]),
    ∃ b ∈ zcells (F3g Crec P QUConst.qStar) γ L ω j i (q ++ [0]),
      projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a ∈ projRoot (F3g Crec P QUConst.qStar) γ L ω j i ∧
      projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b ∈ projRoot (F3g Crec P QUConst.qStar) γ L ω j i ∧
      ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1 (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a) ∧
      ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1 (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b) ∧
      ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1
        (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).min' hne)) ∧
      ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1
        (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).max' hne)) ∧
      piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).min' hne) ≤
        piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).max' hne) ∧
      ((x.1.grade : ℝ) * ((F3g Crec P QUConst.qStar).P γ).s ≤
          15 * ((piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
            (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).min' hne) -
              projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a : ℕ) : ℝ) ∨
        (x.1.grade : ℝ) * ((F3g Crec P QUConst.qStar).P γ).s ≤
          15 * ((projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b -
            piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
              (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).max' hne) : ℕ) : ℝ)) := by
  obtain ⟨a, ha, b, hb, -, -, -, hpa, hpb, hspan⟩ :=
    QFClsB1.nodeSpan2_F3g (Crec := Crec) P hγ L ω j i t hf τ hτ x hx hr hz hg q hq
  -- the row `h` is a tagged row of the node `x.1`, so its active sites lie in the node's footprint
  obtain ⟨y, hy, hyh⟩ := List.mem_map.mp hh
  obtain ⟨hyt, hyx⟩ := List.mem_filter.mp hy
  have hyx' : y.1 = x.1 := of_decide_eq_true hyx
  have hfa : ∀ z ∈ act h, FootN x.1 z := by
    intro z hz
    rw [← hyh] at hz
    rw [← hyx']
    exact foot_of_act hyt hz
  have hm1 : (act h).min' hne ∈ act h := Finset.min'_mem _ hne
  have hm2 : (act h).max' hne ∈ act h := Finset.max'_mem _ hne
  have hle : (act h).min' hne ≤ (act h).max' hne := Finset.min'_le _ _ hm2
  have hmono := piS_mono (St (F3g Crec P QUConst.qStar) γ ω L j) (repF (F3g Crec P QUConst.qStar) γ L ω j i)
    hle (hfoot _ (hfa _ hm2))
  have hact := QFClsAct.actProj (F3g Crec P QUConst.qStar) γ
    (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t hf τ hτ x hx h hh hthin _ hm1 _ hm2 hle
  have hside := QFClsW9.side15 hspan hmono hact
  have hs3 := QRM7.s_F3g (Crec := Crec) P γ
  have hzr : ∀ c ∈ zcells (F3g Crec P QUConst.qStar) γ L ω j i (q ++ [0]),
      projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) c ∈ projRoot (F3g Crec P QUConst.qStar) γ L ω j i := by
    intro c hc
    unfold zcells at hc
    obtain ⟨l, hl, hcl⟩ := Finset.mem_biUnion.mp hc
    unfold projRoot QUY1Tree.rootCells
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨l, QUY1Tree.below_sub _ _ hl, hcl⟩)
  have hhull : ∀ z ∈ act h, ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
      (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1
      (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) z) :=
    fun z hz => ⟨z, z, hfa z hz, hfa z hz, le_refl _, le_refl _⟩
  refine ⟨a, ha, b, hb, hzr a ha, hzr b hb, hpa, hpb, hhull _ hm1, hhull _ hm2, hmono, ?_⟩
  rw [hs3]
  push_cast
  rcases hside with k | k
  · left
    linarith
  · right
    linarith

end Side

end QFClsAudit1
