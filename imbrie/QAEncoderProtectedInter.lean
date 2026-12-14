import imbrie.QARoster
import imbrie.QATestsFormal

/-! # Initial and late supports of pending records -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW

namespace QAProtected

theorem pend_in_base {L : ℕ} {Z : GState L}
    (P : Params) (π : I1WPass.Prim Z.st) (hI : I1RLRun.InterOK (FC.cpassC P Z π (QUNv.lF P Z)))
    (q : Z.st.pend.idx) :
    (Z.ori q).I.Nonempty ∧ I1RLDefs.pSupp Z q ⊆ Z.st.part.phys (Z.st.pend.entry q).base := by
  let Y := FC.cpassC P Z π (QUNv.lF P Z)
  let q' : Y.st.pend.idx := Sum.inl (Sum.inl q)
  have hI' : (Z.ori q).I ⊆ Z.st.part.phys (Z.st.pend.entry q).base := hI.1.sub q'
  refine ⟨(hI.1.ival q').2,?_⟩
  unfold I1RLDefs.pSupp
  exact Finset.insert_subset (hI' (hI.1.anchor q')) (Finset.union_subset (Finset.union_subset
    (Z.st.part.phys_mono (show (Z.st.pend.entry q).book ⊆ (Z.st.pend.entry q).base from
      hI.2 q')) (Finset.Subset.refl _)) hI')


variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

theorem inter_here (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (x : QPT1Price.coords e → ℝ) (j : ℕ) :
    I1RLRun.InterOK (QARoster.active F₀ p₀ γ L e r.1 x j) := by
  obtain ⟨ω, l, hW, _, _⟩ := QFTyIDr.wit_of_rowBaseC hr
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hW.1 L l
  let t := QXFinal3.T3g Crec P QUConst.qStar
  have h := QULt.interC2 (T := t) hL hA (QPT1Price.Qiv e) (L := L) (QPRLT1.ofBox e x) (QPRLT1.maskL e r.1) j
  rw [← QRLE.WT_eq_wpar t F₀ γ (QPRLT1.ofBox e x) rfl] at h
  unfold QARoster.active QCRem.zR
  rw [QUO2aRun.runR_own]
  unfold QPRLT1.runL QPT1Def.runT FC.wRunPC
  rw [QATests.decH_canonical hW rfl]
  exact h

end QAProtected
