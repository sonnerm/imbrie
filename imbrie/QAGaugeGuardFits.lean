import imbrie.QAGaugeGuardPlan
import imbrie.QAGaugeBirthND

/-! # Every selected table absorbs the selected shifts

The assigned nonpositive terms are already selected. Their summed
shift is supported away from all simultaneous quantum intervals.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW PX.RS
namespace QAGauge.Track

variable {L : ℕ} {Z : GState L} {F R : PP.Reg} {G U V : Finset (Fin L)} {o : QPBXTCCertP.OwnW} {j : ℕ}
  {P : Params} {bs : List QUO2aRun.Trip} {a : Track Z}
  {t : Fin bs.length → unitaryGroup (Config L) ℂ}

def FreeClear (L : ℕ) (o : QPBXTCCertP.OwnW) (bs : List QUO2aRun.Trip) : Prop :=
  ∀ τ : I1OpStep.TIx L bs, ∀ s ∈ clip L (I1OpStep.tB τ), o ≠ .free (s.val : ℤ)

theorem PlanInv.read_guard (h : PlanInv G V o j a F) (ha : QULh.AsgMR P Z bs V)
    {τ : I1OpStep.TIx L bs} (hb : chooseAt G V o j τ) :
    Reads (clip L (I1VCompose.tS τ)) (∑ i ∈ assignedTo (QUO2aRun.stepDataT P Z R bs t) τ, a.piece i) := by
  apply Reads.sum
  intro i hi
  have hi' := assigned_A ((assignedTo_iff _ _ _).1 hi)
  exact (h.reads i).1.mono (Finset.subset_union_left.trans ((ha.asg _ (List.get_mem _ _) τ.2 hb.1).atom i hi'))

theorem PlanInv.assigned (h : PlanInv G V o j a F) (hr : I1TStep.ClockH F bs)
    (ha : QULh.AsgMR P Z bs V) {τ : I1OpStep.TIx L bs} (hb : chooseAt G V o j τ)
    {i : Z.st.aIdx} (hi : AsgAtom Z (I1OpStep.tB τ) i) :
    a.pick i ∨ (Z.st.atom i).IsPos := by
  by_cases hbare : (Z.st.atom i).IsBare
  · obtain ⟨src,hs⟩ := hbare
    obtain ⟨hsub,hpick,hbefore⟩ := h.bare i src hs
    left
    by_cases hj : Before o j
    · exact hpick.2 ((hb.2.2.2 hj).mono_left
        (hsub.trans (Finset.subset_union_left.trans ((ha.asg _ (List.get_mem _ _) τ.2 hb.1).atom i hi))))
    · exact hbefore hj
  by_cases htab : (Z.st.atom i).IsTable
  · obtain ⟨K,r,hk⟩ := htab
    obtain ⟨hne,_,Pc,hPc,hcl,hpick⟩ := h.table i K r hk
    have hs := I1TAdmOp.guard_sub_S hr τ hk hi hPc hcl
    rw [I1TStep.asgAtom_table hk,← hcl] at hi
    have hm := I1UBirth.meets_of_clip (Finset.not_disjoint_iff_nonempty_inter.2 hi)
    have hsub : K ⊆ clip L (I1OpStep.tB τ) := by
      rw [← hcl]
      exact clip_mono (hr.absorb _ (List.get_mem _ _) Pc hPc
        (PP.A2.meets_symm (I1UBirth.meets_mono (PP.A2.meets_symm hm) (hr.K3 Pc hPc))))
    refine Or.inl (hpick ⟨?_,hsub.trans hb.2.1,hb.2.2.1.mono_left hsub,
      fun hj => (hb.2.2.2 hj).mono_left hs⟩)
    obtain ⟨i,hi⟩ := hne
    have hg := clip_mono (hr.K3 Pc hPc) (show i ∈ clip L Pc.iv by rw [hcl]; exact hi)
    exact Finset.not_disjoint_iff.2 ⟨i,hg,hb.1 (hs hg)⟩
  exact Or.inr (QFEgLd.isPos_of_not hbare htab)

theorem PlanInv.fits (h : PlanInv G V o j a F) (hr : I1TStep.ClockH F bs)
    (ha : QULh.AsgMR P Z bs V) (hf : FreeClear L o bs) :
    Fits a (QUO2aRun.stepDataT P Z R bs t) (chooseAt G V o j) := by
  refine ⟨fun _ hb _ hi => h.assigned hr ha hb (assigned_A ((assignedTo_iff _ _ _).1 hi)),?_⟩
  intro τ hb σ
  by_cases he : τ = σ
  · subst σ
    refine Reads.supported (Reads.sum (fun i _ => (h.reads i).2.mono ?_))
    intro s hs
    apply Finset.mem_compl.2
    intro hτ
    rcases Finset.mem_union.1 hs with hn | ho
    · exact Finset.mem_compl.1 hn (hb.2.1 hτ)
    · exact hf τ s hτ (Finset.mem_filter.1 ho).2
  · refine Reads.supported ((h.read_guard ha hb).mono ?_)
    intro s hs
    apply Finset.mem_compl.2
    intro hσ
    have hs' := clip_mono (hr.BS _ (List.get_mem bs σ.1)) hσ
    exact hr.apart τ.1 σ.1 (fun hh => he (Subtype.ext hh))
      (I1UBirth.meets_of_clip (Finset.not_disjoint_iff.2 ⟨s,hs,hs'⟩))

end QAGauge.Track
