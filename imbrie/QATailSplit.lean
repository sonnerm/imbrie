import imbrie.QATailLocation
import imbrie.QATailSee
import imbrie.QATailFar
import imbrie.QATailSide
import imbrie.QATailBalance

/-! # Visibility follows from propagation across a pair on the passive side -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ}
  {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "cut₀" => QPBXTCLink.cutYO F₀ γ (2/3)
variable {i : (QPT2Cover.St (QXFinal3.F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
  {t : ShellIx (QPT2Cover.St (QXFinal3.F3g Crec P QUConst.qStar) γ ω L j).aIdx}
  {τ : QPBXTC.CLEx L} {q : List ℕ} {σ : QPBXT.SInfo L} {r : QPT2Cat.KRow}
local notation "T₀" => QPBXY.rootT F₀ γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F₀ γ ω L j)
local notation "O₀" => QRM7.repF F₀ γ L ω j i

def Crossing (F : QPRun.RuleFam) (γ : ℝ) : Prop :=
  ∀ {L : ℕ} {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ σ q}, Trail F γ ω L j i t τ σ q ∅ →
    ∀ {a b : ℕ}, a ∈ QRM7.zcells F γ L ω j i (q ++ [0]) →
    b ∈ QUY1Tree.rootCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)) →
    b ∉ QRM7.zcells F γ L ω j i (q ++ [0]) → Barrier (QRM7.repF F γ L ω j i) a b →
    (∀ y ∈ strip (QPT2Cover.St F γ ω L j) a b, Inside (QPBXY.rootT F γ L ω j i)
      (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)) (QRM7.repF F γ L ω j i) σ y) →
    ∀ {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L} {cut : QPBXM.Note L → Bool},
    q = steps fs → QPClsWin.rootInfo N = some σ → QFClsPin.BlkD (strip (QPT2Cover.St F γ ω L j) a b) (QPBXTC.CLEx.lEvalC N) →
    QFClsTrS.plugAll fs N ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTCLink.rootE F γ L ω j i) →
    QPBXTC.CLEx.lEvalC (QFClsTrS.plugAll fs N) ≠ 0 →
    QFClsPin.dph (strip (QPT2Cover.St F γ ω L j) a b) (QPBXTC.CLEx.lEvalC (QFClsTrS.plugAll fs N)) = 0

theorem first_pair (hc : Crossing F₀ γ) (hγ : (F₀).InRange γ)
    (hf : QPT2Cover.CapFail F₀ γ L ω j i t) (hτ : τ ∈ QPBXTCStop.ltYCx F₀ γ cut₀ L ω j i t) (hz : QPBXTC.CLEx.lEvalC τ ≠ 0)
    (hx : (σ,r) ∈ QPBXTCCertYC.tagF (F := F₀) (γ := γ) ω τ) (hr : QPClsWin.rootInfo τ ≠ some σ)
    (hnz : ¬ QRL6V2.zsQ₀ Crec P γ L ω j i t τ σ)
    (hnp : ¬ QRM7.psProj F₀ γ L ω j i t τ σ) (he : QRM7.QCurrentTail.ECoef F₀ γ L ω j i t τ σ)
    (hg : 144 < σ.grade) (ht : QPBXTCCls.ThinRow (1/12) σ.grade r)
    (hlt : ∀ y, QPBXTCCls.FootN σ y → y < (L : ℤ)) (ha : (QPBXTCCert.act r).Nonempty) :
    QFClsR3S.RootSees F₀ γ L ω j i τ σ := by
  obtain ⟨q,o,fs,N,hs,hq,heq,_,hrN,hp,hv⟩ := location
    (QFClsBk.nodeOK_F3g P QUConst.qStar hγ cut₀) hf hτ hz hx hr
  have hd := trail (K := ∅) hγ hf hs (exposed hs hnz) hnp he (by simp)
  let S := QRM7.zcells F₀ γ L ω j i (q ++ [0])
  have sub : S ⊆ QUY1Tree.rootCells T₀ ρ₀ := by
    intro a h
    obtain ⟨l,hl,ha'⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨l,QUY1Tree.below_sub _ _ hl,ha'⟩
  have hull := fun {c} (h : c ∈ S) => QAAlignment.principal_hull hd.legal hf.1 hs h
  by_contra hno
  have hl : ∀ c ∈ S, ∃ u ∈ QUY1Tree.rootCells T₀ ρ₀, QRM7.projC O₀ u < QRM7.projC O₀ c := by
    intro c h
    by_contra! hn
    refine hno ⟨_,hull h,Finset.mem_image_of_mem _ (sub h),Or.inr (Or.inl ?_)⟩
    intro v hv'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv'
    exact hn u hu
  have hu : ∀ c ∈ S, ∃ u ∈ QUY1Tree.rootCells T₀ ρ₀, QRM7.projC O₀ c < QRM7.projC O₀ u := by
    intro c h
    by_contra! hn
    refine hno ⟨_,hull h,Finset.mem_image_of_mem _ (sub h),Or.inr (Or.inr ?_)⟩
    intro v hv'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv'
    exact hn u hu
  obtain ⟨a,hm,b,hb,hnb,d,hmid⟩ := choose_side (root_interval hd.legal hf.1) sub hl hu
    (far hγ hf hτ hx hr hnz hg ht hlt ha hs)
  let K := strip (QPT2Cover.St F₀ γ ω L j) a b
  have hin : ∀ y ∈ K, Inside T₀ ρ₀ O₀ σ y := by
    intro y hy
    have hmy := (Finset.mem_filter.mp hy).2
    obtain ⟨u,hux,hp',_⟩ := hmid _ hmy
    exact Inside.repeated (d.repeated hmy) (hp'.symm ▸ hull hux)
  have hbd : QFClsPin.BlkD K (QPBXTC.CLEx.lEvalC N) := by
    apply passive_on hp
    intro y hy hact
    obtain ⟨_,_,_,hside⟩ := hmid _ (Finset.mem_filter.mp hy).2
    rcases hside with h|h
    · have hm := QFClsAudit1.piS_mono (QPT2Cover.St F₀ γ ω L j) O₀ (Finset.min'_le _ _ hact)
        (hlt _ (QPBXTCCls.foot_of_act hx hact))
      exact not_le_of_gt h hm
    · have hm := QFClsAudit1.piS_mono (QPT2Cover.St F₀ γ ω L j) O₀ (Finset.le_max' _ _ hact)
        (hlt _ (QPBXTCCls.foot_of_act hx (Finset.max'_mem _ ha)))
      exact not_le_of_gt h hm
  apply hno
  apply see hd.legal hf hτ hz heq hin
  apply hc hd hm hb hnb d hin hq hrN hbd hv
  intro h0
  apply hz
  rw [heq]
  exact QFClsAudit2.zeroTransport [o.top,o.next] h0

end QATail
