import imbrie.QATailQuiet

/-! # The quiet portion of the shell dichotomy at the canonical parameters -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QATail
variable {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ}
  {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "cut₀" => QPBXTCLink.cutYO F₀ γ (2/3)
variable {i : (QPT2Cover.St (QXFinal3.F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
  {t : ShellIx (QPT2Cover.St (QXFinal3.F3g Crec P QUConst.qStar) γ ω L j).aIdx}
  {τ : QPBXTC.CLEx L} {q : List ℕ} {σ : QPBXT.SInfo L} {r : QPT2Cat.KRow}
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F₀ γ ω L j)
local notation "O₀" => QRM7.repF F₀ γ L ω j i

omit [QRPC.Adm Crec] in
theorem exposed (hs : QRL6.ShO (QPBXTCLink.rootE F₀ γ L ω j i) [] q σ)
    (hnz : ¬ QRL6V2.zsQ₀ Crec P γ L ω j i t τ σ) :
    (QUY1Tree.below (QPBXY.rootT F₀ γ L ω j i) (q ++ [0])).Nonempty := by
  have hns : ¬ QPBXY.StopAt F₀ γ (2/3) L ω j i (q ++ [0]) := fun h => hnz ⟨q,hs,h⟩
  have hnd := fun hd => hns (Or.inr (Or.inr hd))
  obtain ⟨_,hm,_⟩ := QRL6V2C.nrep_of_not_dense (by norm_num : (2:ℝ)/3 ≤ 1) hnd
  obtain ⟨l,hl,_⟩ := Finset.mem_biUnion.mp hm
  exact ⟨l,hl⟩

theorem balanced (hγ : (F₀).InRange γ)
    (hf : QPT2Cover.CapFail F₀ γ L ω j i t) (hτ : τ ∈ QPBXTCStop.ltYCx F₀ γ cut₀ L ω j i t)
    (hz : τ.lEvalC ≠ 0)
    (hx : (σ,r) ∈ QPBXTCCertYC.tagF (F := F₀) (γ := γ) ω τ) (hr : QPClsWin.rootInfo τ ≠ some σ)
    (hnz : ¬ QRL6V2.zsQ₀ Crec P γ L ω j i t τ σ)
    (hnp : ¬ QRM7.psProj F₀ γ L ω j i t τ σ) (he : QRM7.QCurrentTail.ECoef F₀ γ L ω j i t τ σ)
    (hlt : ∀ y, QPBXTCCls.FootN σ y → y < (L : ℤ)) (ha : (QPBXTCCert.act r).Nonempty) :
    ∃ q, QRL6.ShO (QPBXTCLink.rootE F₀ γ L ω j i) [] q σ ∧
    (∀ a ∈ QRM7.zcells F₀ γ L ω j i (q ++ [0]), a ∉ O₀ →
      QFClsR3S.RootQuiet F₀ γ L ω j i τ (QRM7.projC O₀ a) (QRM7.piS ρ₀ O₀ ((QPBXTCCert.act r).min' ha))) ∧
    (∀ b ∈ QRM7.zcells F₀ γ L ω j i (q ++ [0]), b ∉ O₀ →
      QFClsR3S.RootQuiet F₀ γ L ω j i τ (QRM7.piS ρ₀ O₀ ((QPBXTCCert.act r).max' ha)) (QRM7.projC O₀ b)) := by
  obtain ⟨q,o,l,A,hs,hq,hpl,hc,hp,hv⟩ := positioned
    (QFClsBk.nodeOK_F3g P QUConst.qStar hγ cut₀) hf hτ hz hx hr
  refine ⟨q,hs,quiet (QXFinal.legal_X P.densityBound hγ) hf.1 hs hx hlt ha ?_⟩
  refine active (t := t) hz hpl hq hv hc hp ?_
  intro y hy
  apply trail hγ hf hs (exposed hs hnz) hnp he
  intro z hz'
  rw [Finset.mem_singleton.mp hz']
  exact hy

end QATail
