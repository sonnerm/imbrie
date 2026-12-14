import imbrie.QATailNode

/-! # Extract the actual shell at a non-root position -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {σ : QPBXT.SInfo L}
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
variable {r : QPT2Cat.KRow} {C' : QPBXTCStop.CutFam F γ}

theorem location (ok : QFClsR3S.NodeOKStmt F γ C')
    (hf : QPT2Cover.CapFail F γ L ω j i t) (hτ : τ ∈ QPBXTCStop.ltYCx F γ C' L ω j i t)
    (hz : QPBXTC.CLEx.lEvalC τ ≠ 0) (hx : (σ,r) ∈ QPBXTCCertYC.tagF (F := F) (γ := γ) ω τ) (hr : QPClsWin.rootInfo τ ≠ some σ) :
    ∃ (q : List ℕ) (o : Outer L) (l : List (QFClsTrS.Frame L)) (A : QPBXTC.CLEx L),
      QRL6.ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ ∧ q = steps l ∧
      τ = QFClsTrS.plugAll (o.top :: o.next :: l) A ∧ clock (QPBXTC.CLEx.lforgetC A) = σ.clock ∧ QPClsWin.rootInfo A = some σ ∧ Passive r A ∧
      QFClsTrS.plugAll l A ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (C' L ω j i t)) (QPBXTCLink.rootE F γ L ω j i) := by
  have ht : (σ,r) ∈ (QRL6.tagPF F γ ω τ).map Prod.snd := by
    rw [QRL6F.pfTagP_map_snd]
    exact hx
  obtain ⟨⟨p,σ',r'⟩,hm,he⟩ := List.mem_map.mp ht
  change (σ',r') = (σ,r) at he
  cases he
  obtain ⟨fs,q,hp,hq,hs,ha⟩ := QFClsOc.nodePosRun F γ C' L ω j i t hf τ hτ _ hm hr
  rcases ha with ⟨a,κ,S,z,w,s,n,nums,T,u,v,as,he,hw⟩ | ⟨a,κ,n,cs,S,z,w,s,he,_⟩
  · obtain ⟨o,l,hl,hpos,hmem⟩ := descend hτ (hp.symm.trans hq) he
    exact ⟨q,o,l,_,hs,hpos,hl ▸ he,rfl,rfl,passive_of_row ok hf hτ hz he hw,hmem⟩
  · exact False.elim ((ok L ω j i t hf τ hτ).2 fs _ _ _ _ _ he _ _ _ _ _ rfl)

end QATail
