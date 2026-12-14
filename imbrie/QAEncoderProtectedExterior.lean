import imbrie.QAExteriorRun
import imbrie.QAExteriorCols
import imbrie.QAEncoderProtectedLight

/-! # Before the selected birth, comparisons outside the buffer are exact -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}

/-- These windows grow by more than the width of a birth at the current scale. -/
def expanded (L : ℕ) (B : PP.Iv) (k j : ℕ) :=
  let d := 300000 * (QPConstEx.aT (k+1):ℤ) + 1000 * QPConstEx.aT j
  Finset.univ.filter fun z : Fin L => B.lo - d ≤ z.val ∧ (z.val : ℤ) ≤ B.hi + d

theorem expanded_next (B : PP.Iv) : expanded L B k j ⊆ expanded L B k (j+1) := by
  intro z hz
  have hh := (QPConstEx.aT_ratio_nat j).1
  simp only [expanded,Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
  omega

theorem expanded_last (B : PP.Iv) : expanded L B k (k+1) ⊆ insideBuffer (L := L) B k := by
  intro z hz
  simp only [expanded,insideBuffer,leftSide,rightSide,Finset.mem_compl,Finset.mem_union,
    Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
  omega

theorem outside {B I : PP.Iv} (hlen : I.len ≤ 216 * QPConstEx.aT (j+1))
    (h : ¬ clip L I ⊆ expanded L B k (j+1)) :
    Disjoint (clip L I) (expanded L B k j) ∧
    (I.hi < B.lo - 300000 * (QPConstEx.aT (k+1):ℤ) ∨ B.hi + 300000 * (QPConstEx.aT (k+1):ℤ) < I.lo) := by
  obtain ⟨z,hz,hout⟩ := Finset.not_subset.mp h
  have hh := QUGSep.len_le hlen
  have hs := (QPConstEx.aT_ratio_nat j).1
  have hi := mem_clip.mp hz
  simp only [expanded,Finset.mem_filter,Finset.mem_univ,true_and] at hout
  constructor
  · refine Finset.disjoint_left.mpr fun w hw hw' => ?_
    have := mem_clip.mp hw
    simp only [expanded,Finset.mem_filter,Finset.mem_univ,true_and] at hw'
    omega
  · omega

omit [QRPC.Adm Crec] in
theorem agree_outside
    (h : QAChoose.Selected (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e) r k τ)
    {Q : PP.Iv} (hreg : Register (QPRLT1.decH (Prod.fst (Prod.fst r))) Q)
    {I : PP.Iv} (hi : 0 ≤ I.hi)
    (hf : I.hi < (I1OpStep.tB τ).lo - 300000 * (QPConstEx.aT (k+1):ℤ) ∨
      (I1OpStep.tB τ).hi + 300000 * (QPConstEx.aT (k+1):ℤ) < I.lo)
    (ho : ∀ c, c ∉ QARadial.columns e (I1WRun.boxS (QPRun.RuleFam.bp (QXFinal3.F3g Crec P QUConst.qStar))
      (QPRun.RuleFam.P (QXFinal3.F3g Crec P QUConst.qStar) γ) 0 L (k+1) (I1VCompose.tS τ)) → x c = y c) :
    QRM11L.AgreeRd (QXFinal3.F3g Crec P QUConst.qStar) γ L (exteriorRec (k+1) I) (QPRLT1.ofBox e x) (QPRLT1.ofBox e y) := by
  refine off_box ho ?_
  intro z hz c hc
  obtain ⟨h1,h2⟩ := column_bound h hreg hc
  have hp := pad_bound (Crec := Crec) (P := P) (γ := γ) (k := k+1)
  let m := QPGeoFz.padK (QXFinal3.F3g Crec P QUConst.qStar) γ (k+1)
  have hz' : z ∈ (PX.RP.boxOf 0 L I m).sites := hz
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hz'
  rw [QPKeys.boxOf_lo] at hl
  have hu' := hu.trans (box_upper I m hi)
  have hr := (QPConstEx.aT_ratio_nat (k+1)).2
  have ha := QPConstEx.aT_ge k
  dsimp [m] at hl hu'
  omega

theorem exact_guard (hs : QFTyIR3.StripNeedC Crec P) (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hx : x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hy : y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (h : QAChoose.Selected (QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e) r k τ)
    (ho : ∀ c, c ∉ QARadial.columns e (I1WRun.boxS (QPRun.RuleFam.bp (QXFinal3.F3g Crec P QUConst.qStar))
      (QPRun.RuleFam.P (QXFinal3.F3g Crec P QUConst.qStar) γ) 0 L (k+1) (I1VCompose.tS τ)) → x c = y c)
    (hj : j < k+1)
    (ν : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH (Prod.fst (Prod.fst r))) j))
    (hout : ¬ clip L (I1VCompose.tS ν) ⊆ expanded L (I1OpStep.tB τ) k (j+1)) :
    Disjoint (clip L (I1VCompose.tS ν)) (expanded L (I1OpStep.tB τ) k j) ∧
    QUO2b.Kb (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 j
      ((I1OpRun.birthsAt (QPRLT1.decH (Prod.fst (Prod.fst r))) j).get ν.1) x =
      QUO2b.Kb (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 j
        ((I1OpRun.birthsAt (QPRLT1.decH (Prod.fst (Prod.fst r))) j).get ν.1) y := by
  let b := exteriorRec (k+1) (I1VCompose.tS ν)
  have hl := QFEtAuditR6.locRun_dStar hs hγ hr
  have hd := (hl x hx).clock j (hj.trans_le h.lt)
  have ht : (clip L (I1VCompose.tS ν)).Nonempty := ν.2.mono
    (clip_mono (hd.reg.BS _ (List.get_mem _ ν.1)))
  obtain ⟨z,hz⟩ := ht
  have hi : 0 ≤ b.S.hi := (Int.natCast_nonneg z.val).trans (mem_clip.mp hz).2
  have hw : QAExterior.Window Crec P γ L e n r b := ⟨hγ,hr,h.lt,hi⟩
  have hlen : (I1VCompose.tS ν).len ≤ 216 * QPConstEx.aT (j+1) :=
    (QAExterior.lengths hw j hj.le _ (List.get_mem _ ν.1)).trans_eq (QULd.gk_parT j)
  obtain ⟨hdj,hfar⟩ := outside hlen hout
  refine ⟨hdj,?_⟩
  have ha := agree_outside h (register hγ hr) hi hfar ho
  have hc := QAExterior.clock hw (hl x hx) (hl y hy) ha hj
  have hh := QAExterior.runs hw (hl x hx) (hl y hy) ha j hj.le
  have hp := QAExterior.pass (QRLE.locOps QUConst.qStar.par1) (QRLE.wRel_mSide _ _ _ _ _ _ _ _) QRLE.fltLoc_id
    (QRLE.kmR_sub_kR b j) hc hh
  have hnear : I1RLStepAux.NearK (QUGSep.nbhd (QRLE.KR (QXFinal3.F3g Crec P QUConst.qStar) γ L b (j+1))
      (QUGSep.gk (QXFinal3.F3g Crec P QUConst.qStar).par j))
      ((I1OpRun.birthsAt (QPRLT1.decH (Prod.fst (Prod.fst r))) j).get ν.1) := by
    refine ⟨z,Finset.mem_inter.mpr ⟨hz,QUGSep.mem_nbhd.mpr ⟨z,?_,by omega,by omega⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,fun m _ => QRLE.clip_sub_ballS _ _ hz,
      fun m _ => QRLE.clip_sub_ballS _ _ hz⟩
  obtain ⟨E,hE⟩ := hp.1
  have he := QPGLoc.birthOp_eq (P := (QXFinal3.F3g Crec P QUConst.qStar).Pr γ (QPRLT1.ofBox e x))
    (P' := (QXFinal3.F3g Crec P QUConst.qStar).Pr γ (QPRLT1.ofBox e y)) E hE (QPGLoc.b_eq_of rfl E.k_eq)
    (hc.a.read _ (List.get_mem _ ν.1) ν.2 hnear) (hc.a'.read _ (List.get_mem _ ν.1) ν.2 hnear)
  symm at he
  change birthOp ((QXFinal3.F3g Crec P QUConst.qStar).Pr γ (QPRLT1.ofBox e x))
      (QRLE.zS (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ L e
        (QALocalBirth.cls (Prod.fst r)) (QPRLT1.ofBox e x) j) (I1OpStep.tC ν) (I1OpStep.tB ν) =
      birthOp ((QXFinal3.F3g Crec P QUConst.qStar).Pr γ (QPRLT1.ofBox e y))
        (QRLE.zS (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ L e
          (QALocalBirth.cls (Prod.fst r)) (QPRLT1.ofBox e y) j) (I1OpStep.tC ν) (I1OpStep.tB ν) at he
  rw [QRLE.zS,QRLE.zS,QRLE.zst_mSide,QRLE.zst_mSide] at he
  exact he

end Prices
end QAProtected
