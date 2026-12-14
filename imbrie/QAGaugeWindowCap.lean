import imbrie.QUNvItem
import imbrie.I1Retract

/-! # Interior shell estimates before the cap

Use the common-radius retraction argument of AstraCap on a visible
shell. Nonnegative radii follow from the initial roster for any choice
of provider, sample and table mode.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW

namespace QAGauge

variable {L : ℕ} {Y : GState L} {P : Params}

def rawShell (π : I1WPass.Prim Y.st) (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) := π.A a.1.1 a.1.2

def radius (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) := Weak.tM P Y.st a.1.1 a.1.2

theorem shell_retr (π : I1WPass.Prim Y.st) (a : QULocNF.AccN P Y.st (QUNv.lF P Y))
    (ha : ¬ Weak.Crowded P Y.st a.1.1) (hr : 0 ≤ radius a) :
    QUNv.ah π a = I1Retract.retr (radius a) (rawShell π a) := by
  have hc : I1WPass.cap P Y.st π a.1.1 a.1.2 = I1Retract.cap (radius a) (rawShell π a) := by
    rw [I1WPass.cap,ite_eq_right ha]
    change (if ‖rawShell π a‖ = 0 then 1 else min 1 (radius a / ‖rawShell π a‖)) = _
    by_cases hz : rawShell π a = 0
    · rw [hz,norm_zero,ite_eq_left rfl,I1Retract.cap_zero hr]
    rw [ite_eq_right (norm_ne_zero_iff.mpr hz),I1Retract.cap_eq_min hr hz]
  rw [QUNv.ah,I1WPass.Ahat,hc,Complex.coe_smul]
  rfl

theorem shell_uncapped (π : I1WPass.Prim Y.st) (a : QULocNF.AccN P Y.st (QUNv.lF P Y))
    (ha : Weak.Crowded P Y.st a.1.1) : QUNv.ah π a = rawShell π a := by
  rw [QUNv.ah,I1WPass.Ahat,I1WPass.cap,ite_eq_left ha,Complex.ofReal_one,one_smul]
  rfl

end QAGauge
