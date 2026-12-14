import imbrie.QATailNode

/-! # The thin row forces a unique-cell cut where its labeled node is passive -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QATail
variable {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ}
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "cut₀" => QPBXTCLink.cutYO F₀ γ (2/3)
variable {i : (QPT2Cover.St (QXFinal3.F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
  {t : ShellIx (QPT2Cover.St (QXFinal3.F3g Crec P QUConst.qStar) γ ω L j).aIdx}
  {τ : QPBXTC.CLEx L} {q : List ℕ} {σ : QPBXT.SInfo L} {r : QPT2Cat.KRow}
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F₀ γ ω L j)
local notation "O₀" => QRM7.repF F₀ γ L ω j i

theorem far (hγ : (F₀).InRange γ)
    (hf : QPT2Cover.CapFail F₀ γ L ω j i t) (hτ : τ ∈ QPBXTCStop.ltYCx F₀ γ cut₀ L ω j i t)
    (hx : (σ,r) ∈ QPBXTCCertYC.tagF (F := F₀) (γ := γ) ω τ) (hr : QPClsWin.rootInfo τ ≠ some σ)
    (hnz : ¬ QRL6V2.zsQ₀ Crec P γ L ω j i t τ σ)
    (hg : 144 < σ.grade) (ht : QPBXTCCls.ThinRow (1/12) σ.grade r)
    (hlt : ∀ y, QPBXTCCls.FootN σ y → y < (L : ℤ)) (ha : (QPBXTCCert.act r).Nonempty)
    (hs : QRL6.ShO (QPBXTCLink.rootE F₀ γ L ω j i) [] q σ) :
    (∃ a ∈ QRM7.zcells F₀ γ L ω j i (q ++ [0]), a ∉ O₀ ∧
      QRM7.projC O₀ a < QRM7.piS ρ₀ O₀ ((QPBXTCCert.act r).min' ha)) ∨
    (∃ a ∈ QRM7.zcells F₀ γ L ω j i (q ++ [0]), a ∉ O₀ ∧
      QRM7.piS ρ₀ O₀ ((QPBXTCCert.act r).max' ha) < QRM7.projC O₀ a) := by
  obtain ⟨a,hl,b,hu,hna,hnb,_,_,_,hspan⟩ :=
    QFClsB1.nodeSpan2_F3g (Crec := Crec) P hγ L ω j i t hf τ hτ (σ,r) hx hr hnz hg q hs
  have hm : r ∈ QPBXTCCls.rowsAt (QPBXTCCertYC.tagF (F := F₀) (γ := γ) ω τ) σ :=
    List.mem_map.mpr ⟨(σ,r),List.mem_filter.mpr ⟨hx,decide_eq_true rfl⟩,rfl⟩
  have hx1 := Finset.min'_mem _ ha
  have hx2 := Finset.max'_mem _ ha
  have le := Finset.min'_le _ _ hx2
  have m := QFClsAudit1.piS_mono (QPT2Cover.St F₀ γ ω L j) O₀ le (hlt _ (QPBXTCCls.foot_of_act hx hx2))
  have span := QFClsAct.actProj F₀ γ cut₀ L ω j i t hf τ hτ (σ,r) hx r hm ht _ hx1 _ hx2 le
  have hp : (0:ℝ) < σ.grade := by exact_mod_cast (show 0 < σ.grade by omega)
  rcases QFClsW9.side15 hspan m span with h|h
  · left
    refine ⟨a,hl,hna,?_⟩
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero,mul_zero] at h
    change (σ.grade : ℝ) * 3 ≤ 0 at h
    linarith
  · right
    refine ⟨b,hu,hnb,?_⟩
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero,mul_zero] at h
    change (σ.grade : ℝ) * 3 ≤ 0 at h
    linarith

theorem passive_on {A : QPBXTC.CLEx L} (hp : Passive r A)
    {K : Finset (Fin L)} (hn : ∀ y ∈ K, (y.val : ℤ) ∉ QPBXTCCert.act r) :
    QFClsPin.BlkD K (QPBXTC.CLEx.lEvalC A) := by
  rw [QFClsPin.blkD_iff_entries]
  intro u v h
  by_contra he
  apply h
  intro y hy
  by_contra hd
  apply he
  exact (QFClsPin.blkD_iff_entries _ _).mp (hp y (hn _ hy)) u v fun hag =>
    hd (hag y (Finset.mem_singleton_self y))

end QATail
