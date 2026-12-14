import imbrie.QATailActive

/-! # Both intervals between a principal cell and the extremal activity are quiet -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
  {τ : QPBXTC.CLEx L} {r : QPT2Cat.KRow}
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
local notation "O₀" => QRM7.repF F γ L ω j i

theorem quiet (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) (hs : QRL6.ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ)
    (hx : (σ,r) ∈ QPBXTCCertYC.tagF (F := F) (γ := γ) ω τ)
    (hlt : ∀ y, QPBXTCCls.FootN σ y → y < (L : ℤ)) (ha : (QPBXTCCert.act r).Nonempty)
    (hr : InRow F γ ω L j i τ σ r) :
    (∀ a ∈ QRM7.zcells F γ L ω j i (q ++ [0]), a ∉ O₀ →
      QFClsR3S.RootQuiet F γ L ω j i τ (QRM7.projC O₀ a) (QRM7.piS ρ₀ O₀ ((QPBXTCCert.act r).min' ha))) ∧
    (∀ b ∈ QRM7.zcells F γ L ω j i (q ++ [0]), b ∉ O₀ →
      QFClsR3S.RootQuiet F γ L ω j i τ (QRM7.piS ρ₀ O₀ ((QPBXTCCert.act r).max' ha)) (QRM7.projC O₀ b)) := by
  constructor
  · rintro a hm _ u hu ⟨hl,hu'⟩
    obtain ⟨x,_,hx',_,hle,_⟩ := QAAlignment.principal_hull h hω hs hm
    obtain ⟨y,hy,rfl⟩ := hr u hu ⟨x,_,hx',QPBXTCCls.foot_of_act hx (Finset.min'_mem _ ha),hle.trans_lt hl,hu'⟩
    exact (not_le_of_gt hu') (QFClsAudit1.piS_mono _ _ (Finset.min'_le _ _ hy) (hlt y (QPBXTCCls.foot_of_act hx hy)))
  · rintro b hm _ u hu ⟨hl,hu'⟩
    obtain ⟨_,z,_,hz,_,hle⟩ := QAAlignment.principal_hull h hω hs hm
    obtain ⟨y,hy,rfl⟩ := hr u hu ⟨_,z,QPBXTCCls.foot_of_act hx (Finset.max'_mem _ ha),hz,hl,hu'.trans_le hle⟩
    exact (not_le_of_gt hl) (QFClsAudit1.piS_mono _ _ (Finset.le_max' _ _ hy)
      (hlt _ (QPBXTCCls.foot_of_act hx (Finset.max'_mem _ ha))))

end QATail
