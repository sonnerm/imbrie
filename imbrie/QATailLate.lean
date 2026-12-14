import imbrie.QATailSplit
import imbrie.QATailGroups
import imbrie.QFXrclsAsmZ

/-! # From the crossing at two consecutive unique cells to the exact late tail input -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QATail
variable {P : DisorderLaw}

def PairLeaf (P : DisorderLaw) : Prop :=
  ∀ γ, (QXFinal3.F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    Crossing (QXFinal3.F3g QRPC.ConstRec.new P QUConst.qStar) γ

theorem late (hp : PairLeaf P) : QFXrclsLate.TailLateLeaf P := by
  apply QFXrclsAsmZ.tailLateLeaf_of_seesQuietLate
  intro γ hγ L ω j i t hf τ hτ hz
  let F := QXFinal3.F3g QRPC.ConstRec.new P QUConst.qStar
  refine ⟨(QRM7.QCurrentTail.maxZeroCoef F γ L ω j i).image (QUY1Tree.below (QPBXY.rootT F γ L ω j i)),
    point F γ L ω j i,groups,?_⟩
  rintro ⟨σ,r⟩ hx hr hn hnp hg ht hlt ha
  have hnz : ¬ QRL6V2.zsQ₀ QRPC.ConstRec.new P γ L ω j i t τ σ :=
    fun h => hn (Or.inl h)
  by_cases he : QRM7.QCurrentTail.ECoef F γ L ω j i t τ σ
  · exact Or.inr ⟨first_pair (hp γ hγ) hγ hf hτ hz hx hr hnz hnp he hg ht hlt ha,
      balanced hγ hf hτ hz hx hr hnz hnp he hlt ha⟩
  · exact Or.inl (group he)

end QATail
