import imbrie.QFEtR5Frz
import imbrie.QUO2aRun
import imbrie.QPRLT1
import imbrie.Model
import imbrie.I1OpRun
import imbrie.QPT1Def

/-! # QFEtMode · the mode statements of `QFEtR5Frz` (worker `et5-mode`)

Proves `ModeEqStmt`, `OwnModeStmt`, `OwnModeF3gStmt`. New file; nothing existing is edited.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open ImbrieModel QPT1Def

namespace QFEtMode
open QPRLT1 QUO2aRun I1OpRun

/-- **(1) mode congruence of a row copy.** -/
theorem modeEq : QFEtR5Frz.ModeEqStmt := by
  intro F par' γ L e r R cn y N h
  unfold runR
  refine QRRA.wRunR_mode_congr par' (WT F par' γ (ofBox e y)) (R1 := R) (R2 := R) (cn1 := cn)
    (cn2 := fun _ _ => false) (ofBox e y) 0 _ _ _ N (fun j hj q hq => rfl) ?_
  intro j hj τ hne
  have hc : cn j ((birthsAt (decH r.1) j).get τ.1) = true := by
    cases hb : cn j ((birthsAt (decH r.1) j).get τ.1)
    · exact absurd (by rw [hb]) hne
    · rfl
  exact h j hj τ hc

/-- **(2) the own copy does not depend on the table modes.** -/
theorem ownMode : QFEtR5Frz.OwnModeStmt := by
  intro F par' γ L e r y cn hD h0 h N hN
  refine modeEq F par' γ L e r.1 (ownAt F γ L e y) cn y N ?_
  intro j hj
  exact QRRA.tabCanon_of_locRun F par' γ L e r y hD cn h0 h (lt_of_lt_of_le hj hN)

/-- **(3) the same on `Dr''` of every canonical row of `F3g`.** -/
theorem ownModeF3g (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) :
    QFEtR5Frz.OwnModeF3gStmt Crec P := by
  intro hs γ hγ L e n r hr y hy cn N hN
  refine ownMode _ _ γ L e r y cn rfl ?_ ?_ N hN
  · exact QUSup.herm_startStYm _ _ _ _ _ _ _
  · exact QFTyIDr.locRunOfOp P (QFTyIDr.opOnDr P hs) γ hγ L e n r hr y hy

end QFEtMode
