import imbrie.QRGLScl
import imbrie.I1QRel
import imbrie.I1OpStep
import imbrie.QPMRStep
import imbrie.QPMRBirthOp

/-! # QRGLSclStep · the strong step keeps the scale relation (`SclStepStmt`) -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS I1QRel I1OpStep

namespace QRGLScl.StepAux

variable {L : ℕ}

theorem sameMeta_of {P P' : PX.Params} (h : { P' with rq := P.rq } = P) : I1QNat.SameMeta P P' :=
  ⟨(by have := congrArg (fun p : PX.Params => p.s) h; exact this), (by have := congrArg (fun p : PX.Params => p.a) h; exact this), (by have := congrArg (fun p : PX.Params => p.Cph) h; exact this),
    (by have := congrArg (fun p : PX.Params => p.Ksh) h; exact this), (by have := congrArg (fun p : PX.Params => p.Cres) h; exact this), (by have := congrArg (fun p : PX.Params => p.β) h; exact this),
    (by have := congrArg (fun p : PX.Params => p.kc) h; exact this), (by have := congrArg (fun p : PX.Params => p.δaux) h; exact this)⟩

theorem b_eq {P P' : PX.Params} (h : { P' with rq := P.rq } = P) : P'.b = P.b := by
  have := (by have := congrArg (fun p : PX.Params => p.a) h; exact this)
  funext k
  simp only [PX.Params.b]
  exact congrFun this (k + 1)

theorem birthOp_scl' {P P' : PX.Params} (hb : P'.b = P.b) {Z Z' : GState L} (e : RIso Z Z') {t : ℝ}
    (hv : SclVals t e) (C B : PP.Iv) :
    birthOp P' Z' C B = (t : ℂ) • birthOp P Z C B := by
  unfold birthOp
  rw [smul_add]
  congr 1
  · rw [Finset.sum_filter, Finset.sum_filter, Finset.smul_sum]
    refine (Fintype.sum_equiv e.ea _ _ fun j => ?_).symm
    simp only [QPMRBirthOp.asgAtom_iff e, hv.atom]
    split_ifs <;> simp
  · rw [← tsum_const_smul'', ← e.ep.tsum_eq]
    refine tsum_congr fun q => ?_
    simp only [QPMRBirthOp.asgPend_iff e hb, hv.pend]
    split_ifs <;> simp

theorem sRot_eq {P P' : PX.Params} (hb : P'.b = P.b) (D : Diag L) (hD : QRM11L.DScale D)
    {Z Z' : GState L} (e : RIso Z Z') {t : ℝ} (ht : 0 < t) (hv : SclVals t e) (C B : PP.Iv) :
    sRot P' D Z' C B = sRot P D Z C B := by
  unfold sRot
  rw [birthOp_scl' hb e hv]
  congr 1
  funext x
  apply Subtype.ext
  rw [QRM11W.slice_smul]
  exact hD _ _ t ht

section Main
variable {P P' : PX.Params} (D : Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (R' : PP.Reg)
  {Z Z' : GState L}

theorem T_eq (hb : P'.b = P.b) (hD : QRM11L.DScale D) (e : RIso Z Z') {t : ℝ} (ht : 0 < t)
    (hv : SclVals t e) (c' : Fin (sPart L R').n) :
    (stepStrong P' D Z' R' bs).T c' = (stepStrong P D Z R' bs).T c' := by
  by_cases h : ∃ τ : TIx L bs, sCell R' bs τ = c'
  · simp only [stepStrong, dite_eq_left h]
    exact sRot_eq hb D hD e ht hv _ _
  · simp only [stepStrong, dite_eq_right h]

theorem Tall_eq (hb : P'.b = P.b) (hD : QRM11L.DScale D) (e : RIso Z Z') {t : ℝ} (ht : 0 < t)
    (hv : SclVals t e) :
    (stepStrong P' D Z' R' bs).Tall = (stepStrong P D Z R' bs).Tall := by
  have : (stepStrong P' D Z' R' bs).T = (stepStrong P D Z R' bs).T :=
    funext (T_eq D bs R' hb hD e ht hv)
  unfold StrongData.Tall
  exact congrArg (fun T => BHComponents.gates ((sPart L R').parts T)) this

theorem step_scl (hP : { P' with rq := P.rq } = P) (hD : QRM11L.DScale D) {t : ℝ} (ht : 0 < t)
    (h : SclRel t Z Z') :
    SclRel t (stepData P D Z R' bs).out (stepData P' D Z' R' bs).out := by
  obtain ⟨e, hv⟩ := h
  have hm := sameMeta_of hP
  have hb := b_eq hP
  obtain ⟨f, hf⟩ := QPMRStep.step_iso P P' D bs R' e hm
  have hTall := Tall_eq D bs R' hb hD e ht hv
  have hEL := hf.2.2.2.2.1
  have hER := hf.2.2.2.2.2.1
  have hOL := hf.2.2.2.2.2.2.1
  have hOR := hf.2.2.2.2.2.2.2.1
  have hPd := hf.2.2.2.2.2.2.2.2
  have hT' : (stepData P' D Z' R' bs).Tall = (stepData P D Z R' bs).Tall := hTall
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨j, hj⟩ | τ)
    · obtain ⟨h', hh⟩ := hEL j hj
      refine (congrArg (fun a : (stepData P' D Z' R' bs).out.st.aIdx =>
        ((stepData P' D Z' R' bs).out.st.atom a).op) hh).trans ?_
      exact (QPMRStep.out_atom_inl_op _ _).trans ((hv.atom j).trans rfl)
    · refine (congrArg (fun a : (stepData P' D Z' R' bs).out.st.aIdx =>
        ((stepData P' D Z' R' bs).out.st.atom a).op) (hER τ)).trans ?_
      refine (QPMRStep.out_atom_inr_op (stepData P' D Z' R' bs) τ).trans ?_
      show (stepData P' D Z' R' bs).toStrongData.Ftab τ =
        (t : ℂ) • (stepData P D Z R' bs).toStrongData.Ftab τ
      unfold StrongData.Ftab
      have hA : (stepData P' D Z' R' bs).toStrongData.Atab τ =
          (t : ℂ) • (stepData P D Z R' bs).toStrongData.Atab τ := by
        rw [QPMRStep.atab_re P P' D bs R' hf τ]
        unfold StrongData.Atab
        rw [smul_add, Finset.smul_sum, ← tsum_const_smul'']
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact if_congr Iff.rfl (hv.atom j) (by simp)
        · exact tsum_congr fun q => by
            rw [smul_ite, smul_zero]
            exact if_congr Iff.rfl (hv.pend q) rfl
      rw [hA, hT']
      simp
  · rintro (i | ⟨q, hq⟩)
    · refine (congrArg (fun a : (stepData P' D Z' R' bs).out.st.ord.idx =>
        ((stepData P' D Z' R' bs).out.st.ord.entry a).op) (hOL i)).trans ?_
      refine (QPMRStep.out_ord_inl_op _ _).trans ?_
      rw [QPMRStep.out_ord_inl_op (stepData P D Z R' bs) i, hT', hv.ord]
      simp
    · obtain ⟨h', hh⟩ := hOR q hq
      refine (congrArg (fun a : (stepData P' D Z' R' bs).out.st.ord.idx =>
        ((stepData P' D Z' R' bs).out.st.ord.entry a).op) hh).trans ?_
      refine (QPMRStep.out_ord_inr_op _ _).trans ?_
      rw [QPMRStep.out_ord_inr_op (stepData P D Z R' bs) ⟨q, hq⟩, hT', hv.pend]
      simp
  · rintro ⟨q, hq⟩
    obtain ⟨h', hh⟩ := hPd q hq
    refine (congrArg (fun a : (stepData P' D Z' R' bs).out.st.pend.idx =>
      ((stepData P' D Z' R' bs).out.st.pend.entry a).op) hh).trans ?_
    refine (QPMRStep.out_pend_op _ _).trans ?_
    rw [QPMRStep.out_pend_op (stepData P D Z R' bs) ⟨q, hq⟩, hT', hv.pend]
    simp
  · intro c
    have hc : QPMR.cellE f c = c := Fin.ext rfl
    have hg : (stepData P' D Z' R' bs).toStrongData.oldGates c =
        (stepData P D Z R' bs).toStrongData.oldGates c := by
      rw [QPMRStep.oldGates_re P' D bs R' e c]
      unfold StrongData.oldGates
      congr 1
      exact List.map_congr_left fun c₀ _ => hv.gate c₀
    show (stepStrong P' D Z' R' bs).T (QPMR.cellE f c) * (stepStrong P' D Z' R' bs).oldGates (QPMR.cellE f c) =
      (stepStrong P D Z R' bs).T c * (stepStrong P D Z R' bs).oldGates c
    rw [hc, T_eq D bs R' hb hD e ht hv c]
    exact congrArg _ hg
  · exact hv.U

end Main

end QRGLScl.StepAux

namespace QRGLScl

/-- **STEP** (frozen statement `QRGLScl.SclStepStmt`). -/
theorem sclStep : SclStepStmt := by
  intro L P P' D t ht hP hD Z Z' hZ c F bs
  exact StepAux.step_scl D bs _ hP hD ht hZ

end QRGLScl
