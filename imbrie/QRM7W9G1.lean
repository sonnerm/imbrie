import imbrie.QRM7W9G
import imbrie.QRM7W9G0
import imbrie.QPRun
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin

/-! # QRM7W9G1 · M7 W9: `G1Stmt … EGeo` from the bridge, and `ThinAnchorR … zsQ₀ 43` from the bridge

Round of 2026-12-09 (night), Opus. Log: `QR_M7_W9G_log.md`. New file; no existing file edited.

* `g1_of_tailBridge : RootIvStmt → TailBridgeStmt cut Z → G1Stmt cut Z (EGeo)` (gaps = consecutive root-active
  points of `π I_root`, `gapPure`).
* `thinAnchorR_F3g_of_bridge`, `w9_budThinR_F3g_of_bridge`: at F3g from `RootIvStmt` and `TailBridgeStmt … zsQ₀`
  only (G2 is `g2_EGeo`; G3, G4, W2 from `QRM7W9S`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QPBXTCStop QXFinal3

namespace QRM7

open QPBXTCCertYC QPBXTCCls QPClsWin

section Red
variable {F : RuleFam} {γ : ℝ}

/-- **G1 at `E = EGeo` from the bridge** and the interval property of `π I_root`. -/
theorem g1_of_tailBridge {cut : CutFam F γ} {Z : ZsO F γ} (hI : RootIvStmt F γ)
    (hB : TailBridgeStmt F γ cut Z) : G1Stmt F γ cut Z (EGeo F γ) := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨G, hG, hL, hR⟩ := gapPure (projRoot F γ L ω j i) (rootActP F γ L ω j i τ) (hI L ω j i t hf)
  refine ⟨G, hG, ?_⟩
  intro x hx h1 h2 h3 h4 h5 h6 h7
  rcases hB L ω j i t hf τ hτ hne x hx h1 h2 h3 h4 h5 h6 h7 with
    ⟨p, e, hp, hpR, heR, hpe, hpA, hgap, hm⟩ | ⟨e, r, hr, heR, hrR, her, hrA, hgap, hm⟩
  · obtain ⟨g, hg, hg1, hlen⟩ := hL p e hpR heR hpe hpA hgap
    refine ⟨g, hg, p, by simp [hg1], hp, ?_⟩
    rw [Nat.card_Ico]
    have : ((e - p : ℕ) : ℝ) ≤ ((g.2 - g.1 : ℕ) : ℝ) := by exact_mod_cast hlen
    linarith
  · obtain ⟨g, hg, hg2, hlen⟩ := hR e r heR hrR her hrA hgap
    refine ⟨g, hg, r, by simp [hg2], hr, ?_⟩
    rw [Nat.card_Ico]
    have : ((r - e : ℕ) : ℝ) ≤ ((g.2 - g.1 : ℕ) : ℝ) := by exact_mod_cast hlen
    linarith

end Red

section Consumer
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`ThinAnchorR … zsQ₀ 43` from the bridge and the root interval only.** -/
theorem thinAnchorR_F3g_of_bridge (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hI : RootIvStmt (F3g Crec P QUConst.qStar) γ)
    (hB : TailBridgeStmt (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ Crec P γ)) :
    ThinAnchorR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) 43 :=
  thinAnchorR_F3g_of_G P hγ (EGeo _ γ) (g1_of_tailBridge hI hB) (g2_EGeo _ γ _ _)

/-- **M7 W9: `BudThinR` at F3g from the bridge and the root interval only.** -/
theorem w9_budThinR_F3g_of_bridge (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (KA p' : ℝ) (hI : RootIvStmt (F3g Crec P QUConst.qStar) γ)
    (hB : TailBridgeStmt (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ Crec P γ)) :
    BudThinR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
        (psProj (F3g Crec P QUConst.qStar) γ)) :=
  w9_budThinR_F3g P hγ KA p' (thinAnchorR_F3g_of_bridge P hγ hI hB)

end Consumer

end QRM7
