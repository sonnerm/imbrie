import imbrie.QAShellCharges
import imbrie.QUNvNF

/-! # The partner of a shell uses the partners of its connectors -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW QUNv

namespace QAShell

theorem eAccU_second {L : ℕ} {Y Z : GState L} {P P' : Params}
    (C : PCtx P P' Y Z) (a : QULocNF.AccN P Y.st (lF P Y)) :
    (eAccU C a).1.2 = reindex (QUNear.eaU C.e) a.1.2 := by
  obtain ⟨g,hg,t,_,h,_,ht⟩ := I1RPAcc.eAccK_val C.e C.hm C.hY.selFin C.hY'.selFin C.hL
    C.hY.book C.hY'.book C.hY.clos C.hY'.clos (Finset.Subset.refl _) ⟨a, Finset.subset_univ _⟩
  obtain ⟨u,hu,hv⟩ := I1RPShell.shellE_val C.e C.hY.book C.hY'.book C.hY.clos C.hY'.clos g hg t
  have ha : a.1.2 = t.1 := h
  refine (ht.trans hv).trans ?_
  rw [ha,hu]
  cases u <;> rfl

end QAShell
