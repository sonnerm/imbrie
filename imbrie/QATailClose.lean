import imbrie.QATailLift
import imbrie.QATailLate

/-! # The crossing criterion at the actual root and the late tail theorem -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QATail
open ImbrieModel

variable {F : QPRun.RuleFam} {γ : ℝ}

theorem crossing : Crossing F γ := by
  intro L ω j i t τ σ q tr a b ha hb hn wall band fs N cut hq hr hd hv hz
  let d : Boundary F γ ω L j i t τ σ q a b := ⟨tr,ha,hn,wall,band⟩
  have hq' : q = steps ([] : List (QFClsTrS.Frame L)) ++ steps fs := hq
  have hv' : QFClsTrS.plugAll [] (QFClsTrS.plugAll fs N) ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut)
      (QPBXTCLink.rootE F γ L ω j i) := hv
  have pass := d.lift hr hd hq' hv' hz
  obtain ⟨y,hy,_,hl⟩ := tr.aligned hq' hv'
  change some (QPBXY.rootT F γ L ω j i) = some y at hy
  obtain rfl := Option.some.inj hy
  have ht := Seed.root tr.legal tr.fail tr.nopre tr.inside (m := 0) (Nat.zero_le _)
  rw [← forget _ _ _ hv] at ht
  rw [simple_region ht hl] at pass
  have hpre : ([] : List ℕ) <+: q ++ [0] := List.nil_prefix
  exact pass.after (QRM7.QCurrentTail.zcells_prefix hpre ha)
    (by simpa [QUY1Tree.rootCells, steps, QUY1Tree.below] using hb)

theorem tailLate (P : DisorderLaw) : QFXrclsLate.TailLateLeaf P :=
  late (fun _ _ => crossing)

end QATail
