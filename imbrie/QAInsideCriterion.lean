import imbrie.QAEncoderProtectedCosts
import imbrie.QAAlignedPass
import imbrie.QAEncoderDirectCoverIso
import imbrie.QAEncoderDirectJoint
import imbrie.QAGaugeSafeDirect
import imbrie.QATailClose
import imbrie.QATestsCombine
import imbrie.QATestsLiveGuarded

/-! # Exact localization criterion for an interior auxiliary mask -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QAInside

open ImbrieModel ImbrieModel.QCurrentExact

variable {F : QPRun.RuleFam}
variable {L : ℕ} {e : CD.Key} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j : ℕ}
    {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)


/-- This is a condition on the auxiliary mask. The original hard exterior
violates it. We discharge the specialized condition only in QAInsideExact. -/
def Inside : Prop := ∀ e r y, QPRLT1.maskL e r y = true → y ∈ r.2.1

theorem original_mask_fails : ¬ Inside := by
  intro hi
  have hm := hi (0, 0, 1) (∅, ∅, ∅, ∅) 0 (by
    norm_num [QPRLT1.maskL, QPT1Def.resBox, CD.lo, CD.hi])
  simp at hm

theorem agreement (hi : Inside) (hw : QPRLT1.RowWit F par' γ L e r ω H μ j)
    (ν : Disorder) (S : Finset (Fin L)) : QATests.CoupledAgreement ν (QPRLT1.maskL e r) μ S := by
  intro z _ _ hm _
  have hz := hi e r z.val hm
  rw [← hw.2.2.2.2.2.2] at hz
  exact (Finset.mem_filter.mp hz).2

theorem point (hi : Inside) (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    QFT2sAuditR2.CollarStripPtSQ Crec P q par' γ := by
  apply QATests.point_of_gap P q hγ
  intro L e r ω H μ j hw hK y t ht ht1 hy hop τ a hbox ha hn hg z hz hu
  have hL := QUDRFin.legal_F3g P q hγ
  obtain ⟨p,x,α,I0,hk,-⟩ := hg
  have ht' := ht.trans_eq (QUSur.jOf_wit hL hw)
  have hA := QATests.schedule_F3g (Crec := Crec) P q γ
  have hb := QATests.guarded_post hL hw (QATests.completed_route _ _ _ _ _ _ _ y) ht'
    rfl (hA _) (hA _) τ rfl ha ⟨p,x,α,I0,hk⟩ hn (agreement hi hw _ _)
  exact False.elim (hu (Finset.mem_union_left _ (Finset.mem_union_left _ (hb hz))))

theorem formal (hi : Inside) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hw : QPRLT1.RowWit (QXFinal3.F3g Crec P q) q.par1 γ L e r ω H μ j)
    (y : QPT1Price.coords e → ℝ) : QATests.FormalGap Crec P q γ L e r j y μ := by
  intro t ht ht1 hy hop τ hτ a ha hn hg z hz hu
  have hL := QUDRFin.legal_F3g P q hγ
  obtain ⟨p,x,α,I0,hk,-⟩ := hg
  have hA := QATests.schedule_F3g (Crec := Crec) P q γ
  have hb := QATests.guarded_post hL hw (QATests.formal_route hL _ _ _ _ _ y) ht.le
    rfl (hA _) (hA _) τ (QATests.formal_route_eq hL _) ha ⟨p,x,α,I0,hk⟩ hn (agreement hi hw _ _)
  exact False.elim (hu (Finset.mem_union_left _ (Finset.mem_union_left _ (hb hz))))

theorem interior (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hi : Inside) : QATests.FormalInterior Crec P q γ := by
  intro L ω j i t hj hf c hc _ h0 he
  let F := QXFinal3.F3g Crec P q
  let e := QPT2Cover.key F γ ω L j i
  let r := QRM12ZL.rKey F γ ω L j e
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < F.bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hw : QPRLT1.RowWit F q.par1 γ L e r ω (QPD4.hR F γ ω L j) (PX.SB.mask (F.n γ) ω) j :=
    QPD4.rowWit_canon (par' := q.par1) hleg hτ q.par1.ϑ_one (L := L) hf.1 j (e := e) (j := j) rfl ∅ ∅
  exact QATests.formal_of_gap P q hγ hw rfl _ (formal P q hi hγ hw _)

local notation "C₀" => QRPC.ConstRec.new
local notation "q₀" => QUConst.qStar
local notation "F₀" => (fun P => QXFinal3.F3g C₀ P q₀)

theorem exact_small (P : DisorderLaw)
    (hi : Inside)
    (hu : QAShell.UniformSmall P) : ExactQStatement P := by
  have full : ∀ γ, (F₀ P).InRange γ →
      QFT2sAuditR2.CollarStripPtSQ C₀ P q₀ QUConst.qStar.par1 γ :=
    fun _ hγ => point P q₀ hi hγ
  have sample : QATests.FormalSample C₀ P := QATests.sample_of_gap P (fun _ hγ _ _ _ _ _ _ _ hw _ _ =>
    formal P q₀ hi hγ hw _)
  have interior : ∀ γ, (F₀ P).InRange γ → QATests.FormalInterior C₀ P q₀ γ :=
    fun _ hγ => QAInside.interior P q₀ hγ hi
  have hc := QAProtected.Prices.local_costs (QFTyIR3.stripNeedC_of_SQ full) hu
  refine QAGauge.BoxSafe.direct P (fun _ hγ hl => QAAligned.cover_guarded hγ hl)
    (QATail.tailLate P) ?_ ?_ ?_
    ((QATests.formalSample_iff P).mp sample) interior
    (QALastRadial.radD (QFTyIR3.stripNeedC_of_SQ full)
      (QAProtected.Local.other (QFTyIR3.stripNeedC_of_SQ full) hc))
  · intro γ hγ
    have hs := QFT2sAuditR2.collarStripPtS_of_SQ C₀ (full γ hγ)
    have hl := QATests.t2s_of_pointwise P full sample interior γ hγ
    exact QAAligned.direct_joint hγ _ hs hl (QAAligned.pass_all hγ _ hs hl hu)
  · intro γ hγ L e r ω H μ j hW hK y t ht ht1 hy hop τ a _ _
    exact full γ hγ L e r ω H μ j hW hK y t ht ht1 hy hop τ a
  · intro s γ hγ
    refine QATests.padOp_of_padSK P q₀ hγ ?_ 4000
    exact fun L e r ω H μ j hW hK y t ht ht1 hy hop τ a _ =>
      full γ hγ L e r ω H μ j hW hK y t ht ht1 hy hop τ a

theorem criterion (hi : Inside) (P : DisorderLaw) : ExactQStatement P :=
  QAShell.uniform_small (fun Q hu => exact_small Q hi hu) P

end QAInside
