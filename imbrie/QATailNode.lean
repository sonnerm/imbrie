import imbrie.QATailRoot
import imbrie.QFClsBk
import imbrie.QFClsOc

/-! # A positioned shell is passive at sites outside the active set of its own surviving row -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {σ : QPBXT.SInfo L}
  {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L}
  {fs : List (QFClsTrS.Frame L)} {r : QPT2Cat.KRow} {C' : QPBXTCStop.CutFam F γ}

def Passive (r : QPT2Cat.KRow) (N : QPBXTC.CLEx L) : Prop :=
  ∀ y : Fin L, (y.val : ℤ) ∉ QPBXTCCert.act r → QFClsPin.BlkD {y} (QPBXTC.CLEx.lEvalC N)

theorem passive_of_row (ok : QFClsR3S.NodeOKStmt F γ C')
    (hf : QPT2Cover.CapFail F γ L ω j i t) (hτ : τ ∈ QPBXTCStop.ltYCx F γ C' L ω j i t)
    (hz : QPBXTC.CLEx.lEvalC τ ≠ 0)
    {a : ℝ} {κ : Config L → Config L → ℝ} {S : Finset (Fin L)} {z w : Config L}
    {s : QPBXTC.CLEx L} {n : ℕ} {nums : Fin n → QPBXTC.NumD L} {T : Fin n → Finset (Fin L)}
    {u v : Fin n → Config L} {as : Fin n → QPBXTC.CLEx L}
    (he : τ = QFClsTrS.plugAll fs (.shell σ a κ S z w s n nums T u v as))
    (hr : r ∈ QPBXT.mtrans (QPT2RL.actRow F γ L ω) (QPBXT.krows σ (QPBXT.plusRun F γ ω L) z w)) :
    Passive r (.shell σ a κ S z w s n nums T u v as) := by
  obtain ⟨rfl,_,_,B,hB,hI,hS,_⟩ := (ok L ω j i t hf τ hτ).1 fs _ _ _ _ _ _ _ _ _ _ _ _ _ he
  have hn : QPBXTC.CLEx.lEvalC (.shell σ a κ σ.S z w s n nums T u v as) ≠ 0 := by
    intro h0
    exact hz (he.symm ▸ QFClsAudit2.zeroTransport fs h0)
  obtain ⟨I,hW,rfl⟩ := List.mem_map.mp (QPBXTCRows.mem_mtrans _ _ _ hr)
  intro y hy
  apply QFClsBk.nodeBDOff L σ a κ z w s n nums T u v as B hB hS y
  rintro ⟨hyS,hd⟩
  exact hy (QFClsBk.nodeActAll L (QPBXT.plusRun F γ ω L) σ a κ z w s n nums T u v as B
    hB hI hS hn y hyS hd I hW)

theorem positioned (ok : QFClsR3S.NodeOKStmt F γ C')
    (hf : QPT2Cover.CapFail F γ L ω j i t) (hτ : τ ∈ QPBXTCStop.ltYCx F γ C' L ω j i t)
    (hz : QPBXTC.CLEx.lEvalC τ ≠ 0)
    (hx : (σ,r) ∈ QPBXTCCertYC.tagF (F := F) (γ := γ) ω τ) (hr : QPClsWin.rootInfo τ ≠ some σ) :
    ∃ (q : List ℕ) (o : Outer L) (l : List (QFClsTrS.Frame L)) (A : QPBXTC.CLEx L),
      QRL6.ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ ∧ q = steps l ∧
      τ = QFClsTrS.plugAll (o.top :: o.next :: l) A ∧ clock (QPBXTC.CLEx.lforgetC A) = σ.clock ∧ Passive r A ∧
      QFClsTrS.plugAll l A ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (C' L ω j i t)) (QPBXTCLink.rootE F γ L ω j i) := by
  have ht : (σ,r) ∈ (QRL6.tagPF F γ ω τ).map Prod.snd := by
    rw [QRL6F.pfTagP_map_snd]
    exact hx
  obtain ⟨⟨p,σ',r'⟩,hm,he⟩ := List.mem_map.mp ht
  change (σ',r') = (σ,r) at he
  cases he
  obtain ⟨fs,q,hp,hq,hs,ha⟩ := QFClsOc.nodePosRun F γ C' L ω j i t hf τ hτ _ hm hr
  rcases ha with ⟨a,κ,S,z,w,s,n,nums,T,u,v,as,he,hr⟩ | ⟨a,κ,n,cs,S,z,w,s,he,_⟩
  · obtain ⟨o,l,hl,hpos,hmem⟩ := descend hτ (hp.symm.trans hq) he
    exact ⟨q,o,l,_,hs,hpos,hl ▸ he,rfl,passive_of_row ok hf hτ hz he hr,hmem⟩
  · exact False.elim ((ok L ω j i t hf τ hτ).2 fs _ _ _ _ _ he _ _ _ _ _ rfl)

end QATail
