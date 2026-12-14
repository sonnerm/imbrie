import imbrie.QFClsAudit3
import imbrie.QFXrclsLate

/-! # QFXrclsAsmZ · the cls assembly at any stop oracle above `zsQ₀`, and the route leaf at the enlarged oracle `zsLate`

QA workflow, round four, cross-check agent `xref` / area `cls` (Fable, 2026-12-10). Delivery:
`.lake/qa-fable-inbox/astra-xref-cls.md`. New file; nothing existing edited.

`QFClsAsm.asm` (`SeesQuietStmt → TailOrGroup15`) is stated at the stop oracle `zsQ₀`. Its proof reads the oracle only
through `¬ zsQ₀` at one call (`QFClsB1.nodeSpan2_F3g`), so it holds at every oracle `Z` with `ZsLe zsQ₀ Z`:
* **`asmZ`**: `SeesQuietStmt … Z → TailOrGroup15 … Z` for `ZsLe zsQ₀ Z`. The proof is the proof of `QFClsAsm.asm`
  line by line, with `¬ zsQ₀` obtained from `¬ Z`.
* `seesQuiet_mono`: `SeesQuietStmt` is monotone in the stop oracle (pure).
* **`SeesQuietLateLeaf P`**: `QFClsR3S.SeesQuietStmt` at `F3g ConstRec.new P qStar`, `cutYO (2/3)`,
  `QFXrclsLate.zsLate`. It is implied by the route leaf of record (`seesQuietLate_of_seesQuietLeaf`).
* **`tailLateLeaf_of_seesQuietLate`**: `SeesQuietLateLeaf P → QFXrclsLate.TailLateLeaf P`, the cls hypothesis of
  `QFXrclsLate.qaStatement_of_leavesR3T_late`.
* `cls_field_of_seesQuietLate`: the field `cls` from `SeesQuietLateLeaf P`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QFXrclsAsmZ

open PP PX.FH CLEx QUCovWeight QPBXTCSel QPBXTCCert QPBXTCCertB QPBXTCCertP QPBXTCCertY QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6 QRM7 QFClsTrS

/-- **`SeesQuietStmt` is monotone in the stop oracle** (pure). -/
theorem seesQuiet_mono {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {Z Z' : ZsO F γ} (hz : ZsLe Z Z')
    (h : QFClsR3S.SeesQuietStmt F γ cut Z) : QFClsR3S.SeesQuietStmt F γ cut Z' := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨S, pt, hS, hx⟩ := h L ω j i t hf τ hτ hne
  exact ⟨S, pt, hS, fun x hxm h1 h2 => hx x hxm h1 (fun hz' => h2 (hz _ _ _ _ _ _ _ hz'))⟩

/-- **The assembly at any stop oracle above `zsQ₀`** (the proof of `QFClsAsm.asm`, with `¬ zsQ₀` from `¬ Z`). -/
theorem asmZ (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) {Z : ZsO (F3g Crec P QUConst.qStar) γ}
    (hZ : ZsLe (QRL6V2.zsQ₀ Crec P γ) Z)
    (hSQ : QFClsR3S.SeesQuietStmt (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) Z) :
    QFClsW9.TailOrGroup15 (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) Z := by
  intro L ω j i t hf τ hτ hne0
  obtain ⟨S, pt, hS, hx⟩ := hSQ L ω j i t hf τ hτ hne0
  refine ⟨S, pt, hS, ?_⟩
  intro x hxm hr hz hps hg ⟨h, hh, hthin⟩ hfoot
  -- the tagged entry `(x.1, h)`
  have hxh : (x.1, h) ∈ tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := by
    obtain ⟨y, hy, hyh⟩ := List.mem_map.mp hh
    obtain ⟨hyt, hyx⟩ := List.mem_filter.mp hy
    have hyx' : y.1 = x.1 := of_decide_eq_true hyx
    have : (x.1, h) = y := Prod.ext hyx'.symm hyh.symm
    rw [this]
    exact hyt
  have hne' : (act h).Nonempty :=
    QFClsB0.act_nonempty_of_rowsAt (Crec := Crec) P QUConst.qStar hγ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t hf τ hτ hne0 x hxm h hh
  rcases hx (x.1, h) hxh hr hz hps hg hthin hfoot hne' with hgrp | ⟨hsees, q, hq, hL, hR⟩
  · exact Or.inr (Or.inr hgrp)
  · obtain ⟨a, ha, b, hb, hanr, hbnr, hab, hpa, hpb, hspan⟩ :=
      QFClsB1.nodeSpan2_F3g (Crec := Crec) P hγ L ω j i t hf τ hτ x hxm hr
        (fun h0 => hz (hZ _ _ _ _ _ _ _ h0)) hg q hq
    -- activity of the row lies in the footprint
    have hfa : ∀ z ∈ act h, FootN x.1 z := by
      intro z hz'
      obtain ⟨y, hy, hyh⟩ := List.mem_map.mp hh
      obtain ⟨hyt, hyx⟩ := List.mem_filter.mp hy
      have hyx' : y.1 = x.1 := of_decide_eq_true hyx
      rw [← hyh] at hz'
      rw [← hyx']
      exact foot_of_act hyt hz'
    have hm1 : (act h).min' hne' ∈ act h := Finset.min'_mem _ hne'
    have hm2 : (act h).max' hne' ∈ act h := Finset.max'_mem _ hne'
    have hle : (act h).min' hne' ≤ (act h).max' hne' := Finset.min'_le _ _ hm2
    have hmono := QFClsAudit1.piS_mono (St (F3g Crec P QUConst.qStar) γ ω L j)
      (repF (F3g Crec P QUConst.qStar) γ L ω j i) hle (hfoot _ (hfa _ hm2))
    have hact := QFClsAct.actProj (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t hf τ hτ x hxm h hh hthin _ hm1 _ hm2 hle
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
      fun z hz' => ⟨z, z, hfa z hz', hfa z hz', le_refl _, le_refl _⟩
    -- the hull is convex
    have hHconv : ∀ u v w, ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1 u →
        ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1 w → u ≤ v → v ≤ w →
        ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1 v := by
      rintro u v w ⟨x₁, -, hx₁, -, hu, -⟩ ⟨-, x₂, -, hx₂, -, hw⟩ huv hvw
      exact ⟨x₁, x₂, hx₁, hx₂, le_trans hu huv, le_trans hvw hw⟩
    have hAR := QFClsRA.rootActIn_F3g (Crec := Crec) P QUConst.qStar hγ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t hf τ hτ hne0
    have hRiv := QRM7.rootIvStmt_F3g (Crec := Crec) hγ L ω j i t hf
    obtain ⟨u₀, hu₀H, hu₀R, hu₀⟩ := hsees
    have hpab : projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a ≤
        projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b := projC_mono _ hab
    have hn0 : 0 < x.1.grade := by omega
    -- natural-number form of the side alternative
    have hside' :
        3 * x.1.grade ≤ 15 * (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
            (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).min' hne') -
              projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a) ∨
        3 * x.1.grade ≤ 15 * (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b -
            piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
              (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).max' hne')) := by
      rcases hside with k | k
      · left
        have : ((3 * x.1.grade : ℕ) : ℝ) ≤ ((15 * (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
            (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).min' hne') -
              projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a) : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast this
      · right
        have : ((3 * x.1.grade : ℕ) : ℝ) ≤ ((15 * (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b -
            piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
              (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).max' hne')) : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast this
    have hP := QFClsAsmPure.tails_pure
      (rootActP (F3g Crec P QUConst.qStar) γ L ω j i τ)
      (projRoot (F3g Crec P QUConst.qStar) γ L ω j i)
      (ProjHull (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) x.1)
      hHconv hAR hRiv x.1.grade
      (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) a)
      (projC (repF (F3g Crec P QUConst.qStar) γ L ω j i) b)
      (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).min' hne'))
      (piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
        (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((act h).max' hne'))
      (hzr a ha) (hzr b hb) hpa hpb (hhull _ hm1) (hhull _ hm2) hmono hpab hspan hn0 hside'
      (hL a ha hanr) (hR b hb hbnr) u₀ hu₀H hu₀R hu₀
    rcases hP with ⟨p, e, hp, hpR, heR, hpe, hpA, hgap, hlen⟩ | ⟨e, r, hr', heR, hrR, her, hrA, hgap, hlen⟩
    · refine Or.inl ⟨p, e, hp, hpR, heR, hpe, hpA, hgap, ?_⟩
      rw [hs3]
      have : ((3 * x.1.grade : ℕ) : ℝ) ≤ ((15 * (e - p) : ℕ) : ℝ) := by exact_mod_cast hlen
      push_cast at this ⊢
      linarith
    · refine Or.inr (Or.inl ⟨e, r, hr', heR, hrR, her, hrA, hgap, ?_⟩)
      rw [hs3]
      have : ((3 * x.1.grade : ℕ) : ℝ) ≤ ((15 * (r - e) : ℕ) : ℝ) := by exact_mod_cast hlen
      push_cast at this ⊢
      linarith

/-! ## The route leaf at the enlarged oracle -/

section Leaf
variable (P : DisorderLaw)

/-- **The weaker route leaf**: `QFClsR3S.SeesQuietStmt` at the enlarged stop oracle `QFXrclsLate.zsLate` (terms of
root clock `≥ 24` that require at least 20 distinct labels at some clock; entries of clock `≥ 7`). -/
abbrev SeesQuietLateLeaf : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QFClsR3S.SeesQuietStmt (F3g QRPC.ConstRec.new P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
      (QFXrclsLate.zsLate QRPC.ConstRec.new P γ)

/-- **The route leaf of record implies the weaker route leaf.** -/
theorem seesQuietLate_of_seesQuietLeaf (h : QFClsAudit3.SeesQuietLeaf P) : SeesQuietLateLeaf P :=
  fun γ hγ => seesQuiet_mono (QFXrclsLate.zsLe_zsLate QRPC.ConstRec.new P γ) (h γ hγ)

/-- **The weaker cls leaf from the weaker route leaf** (`asmZ`, then `QFClsW9.tailCover15_of_tailOrGroup15`). -/
theorem tailLateLeaf_of_seesQuietLate (h : SeesQuietLateLeaf P) : QFXrclsLate.TailLateLeaf P :=
  fun γ hγ => QFClsW9.tailCover15_of_tailOrGroup15 (QRM7.rootIvStmt_F3g hγ)
    (asmZ QRPC.ConstRec.new P hγ (QFXrclsLate.zsLe_zsLate QRPC.ConstRec.new P γ) (h γ hγ))

/-- **The `cls` field from the weaker route leaf** (same type as `QFClsAudit3.cls_field_of_seesQuietLeaf`). -/
theorem cls_field_of_seesQuietLate (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (h : SeesQuietLateLeaf P) :
    ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QRYC.ClsSlotsg QRPC.ConstRec.new P γ
        (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) :=
  QFXrclsLate.cls_field_of_late P ι (tailLateLeaf_of_seesQuietLate P h)

end Leaf

end QFXrclsAsmZ
