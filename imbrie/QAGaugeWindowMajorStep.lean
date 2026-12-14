import imbrie.QAGaugeWindowLetters
import imbrie.QAGaugeWindowMajor

/-! # Local one-sample size induction through both operations of a clock -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix PX PX.PW

namespace QAGauge

variable {L : ℕ} {Y : GState L} {P : Params} {V K : Finset (Fin L)} {Γ : ℝ}
  {π : I1WPass.Prim Y.st}

theorem Major.pass (hΓ : 0 ≤ Γ) (h : Major V Y Γ)
    (hg : ∀ i, ‖π.gd i‖ ≤ ‖(Y.st.ord.entry i).op‖)
    (hb : QULe.PendBB Y.st) (ha : I1RPShell.Book Y) (hc : MajorNew V P Y π Γ) :
    Major V (FC.cpassC P Y π (QUNv.lF P Y)) Γ := by
  constructor
  · intro x hx
    rw [QULocNF.oSupp_ordE] at hx
    rw [QULocNF.op_ordE,QULocNF.weight_ordE,QULocNF.grade_ordE]
    generalize QULocNF.ordE P Y (QUNv.lF P Y) π x = n at hx ⊢
    rcases n with i | v
    · exact h.ord i.1 hx
    · have hh := QPS2.ocoefN_le v.2.1.1 v.1
      exact hc.word hΓ v (QULocNF.oswN P Y.st (QUNv.lF P Y)) (fun i => (Y.st.ord.entry i.1.1).grade)
        ((le_of_eq (abs_of_nonneg hh.1)).trans hh.2)
        (h.os hg v.2.1.1 ((seed_ord_sub v).trans hx)) ((Finset.subset_insert _ _).trans hx)
  · intro x hx
    rw [QULocNF.pSupp_pendE] at hx
    rw [QULocNF.op_pendE,QULocNF.weight_pendE,QULocNF.grade_pendE]
    generalize QULocNF.pendE P Y (QUNv.lF P Y) π x = n at hx ⊢
    rcases n with ((q|i|w)|v)
    · exact h.pend q hx
    · exact h.res hc i hx
    · have hwx := pword_inside hx
      exact hc.word hΓ w (fun q => (Y.st.pend.entry q).weight) (fun q => (Y.st.pend.entry q).grade)
        (QFEcJw.coef_le _) (h.pend _ ((seed_wait_sub hb w).trans hx)) hwx
    · have hh := QFEcMod.zcoef_le (QUNv.lF P Y v.2.1.1.1) v.1
      have hvx := pword_inside hx
      exact hc.word hΓ v (fun i => QULocNF.RwN P Y.st (QUNv.lF P Y) i.1) (fun i => (Y.st.ord.entry i.1).grade)
        ((le_of_eq (abs_of_nonneg hh.1)).trans hh.2)
        (h.res hc _ ((seed_res_sub v).trans hx)) hvx
  · rintro (a|i) hp hv
    · exact h.positive a hp hv
    · exact (hg i.1).trans (h.ord i.1 (Finset.insert_subset (hv (ha.anchor _)) hv))

theorem Major.step (h : Major V Y Γ) (hk : K ⊆ V) (hp : PW.P2 Y) (hb : QULe.PendBB Y.st)
    (R : PP.Reg) (bs : List QUO2aRun.Trip) (tr : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : I1OpStep.TIx L bs → Bool) : Major K (QUO2aRun.outR (QUO2aRun.stepDataT P Y R bs tr) cn) Γ := by
  let X := QUO2aRun.stepDataT P Y R bs tr
  constructor
  · rintro (i|q) hi
    · exact (PX.norm_unitary_conj X.Tall _).trans
        (h.ord i ((I1RLStepIso.oSupp_sub_newO (FH.Reg.cc R) Y i).trans (hi.trans hk)))
    · have hq := I1RLStepIso.pSub_of_newR (x := FH.Reg.cc R) hp hb q.1 hi
      exact (PX.norm_unitary_conj X.Tall _).trans (h.pend q.1 (hq.1.trans hk))
  · intro q hq
    exact (PX.norm_unitary_conj X.Tall _).trans
      (h.pend q.1 ((I1RLStepIso.pSupp_sub_newP (FH.Reg.cc R) Y q.1).trans (hq.trans hk)))
  · rintro (i|τ) hi hv
    · exact h.positive i.1 hi ((Y.st.part.phys_subset_rebook X.part _).trans (hv.trans hk))
    · obtain ⟨_,_,_,_,hh⟩ := hi
      exact absurd ((QFEgLd.outAtom_inr_kind X cn τ).symm.trans hh) (by intro h'; cases h')

end QAGauge
