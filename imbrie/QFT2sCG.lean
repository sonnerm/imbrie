import imbrie.I1OpRun
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code

/-! # QFT2sCG · t2s consumer check: class births meet `Q`

Log: `QF_T2S_CG_log.md`. Worker `t2s-cg` (QA workflow round 1), lead's frozen statements in `QFT2sFreeze.lean`.

At the class data of a class `c` with `LocData`, at the principal key `e`, every birth of the class history meets
`QIv e` (`cls_birth_meetsQIv`) and, with `lo e + 1 ≤ hi e`, has the two inequalities of `histQ` (`cls_birth_Q`).

The rest of the file (the converse `mem_cls_of_hR`, the derivation of the hypotheses of the CD target at the class
data `clsTgtHyp`, `clsTgt_of_gate`, `clsConclWt_of_tgtWt`, and the wiring to `ClsStripPadG`, `clsStripPadGG_of_tgtWt`,
`clsStripPadG_of_tgtWt`) was removed as unused and is in `imbrie_attic/_removed_decls/QFT2sCG.lean`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFT2sCG

open ImbrieModel PX PX.RS QPT2Cat QPT2Code QPRun I1OpRun QPRLT2

/-! ## 1. Class births: they meet `Q` -/

/-- A birth of a class history meets `QIv e` (the class history is `restrict (QIv e) (rHY … j)`). -/
theorem cls_birth_meetsQIv {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) {k : ℕ} {b : PP.Iv × PP.Iv × PP.Iv} (hb : b ∈ birthsAt c.hist k) :
    b.2.2.Meets (QIv e) := by
  obtain ⟨β, hβ, -, rfl⟩ := I1TAdm.mem_birthsAt.1 hb
  rw [hc.1] at hβ
  unfold locHist PX.FH.Hist.restrict at hβ
  exact of_decide_eq_true (List.mem_filter.1 hβ).2

/-- With the key bound `lo + 1 ≤ hi`, a class birth's guard has the two inequalities of `histQ`. -/
theorem cls_birth_Q {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) (hlh : CD.lo e + 1 ≤ CD.hi e) {k : ℕ} {b : PP.Iv × PP.Iv × PP.Iv}
    (hb : b ∈ birthsAt c.hist k) : b.2.2.lo ≤ CD.hi e ∧ CD.lo e + 1 ≤ b.2.2.hi := by
  have h := cls_birth_meetsQIv hc hb
  simp only [PP.Iv.Meets, QIv] at h
  have : max (CD.lo e + 1) (CD.hi e) = CD.hi e := max_eq_right hlh
  omega

end QFT2sCG
