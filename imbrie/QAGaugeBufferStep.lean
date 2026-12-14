import imbrie.QAGaugeBuffer
import imbrie.QAGaugeBirthND
import imbrie.QUO2aRun
import imbrie.I1OpStep
import imbrie.QAGaugeStepND
import imbrie.QRS5Zinv

/-! # Propagating the buffer through a non-diagonal provider step

An assigned pending base lies inside its birth block. A surviving
bare atom misses that block and hence commutes with the pending
operator by the buffer, even when the latter is supported only
relative to a smaller zone.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW PX.RS QUO2aRun I1OpStep

namespace QAGauge
variable {L : ℕ} {Z : GState L} {g : GData Z}

structure BGates (g : GData Z) : Prop where
  rot : ∀ (j : {j // g.asgA j = none}) src, (Z.st.atom j.1).kind = .bare src →
    Commute (Z.st.atom j.1).op (g.Tall : Op L)
  pend : ∀ (j : {j // g.asgA j = none}) src, (Z.st.atom j.1).kind = .bare src →
    ∀ τ q, g.asgQ q = some τ → Commute (Z.st.atom j.1).op (Z.st.pend.entry q).op

theorem BGates.table_comm (h : BGates g) (cn : g.tIdx → Bool) (τ : g.tIdx) (hz : Buffer Z.st)
    (j : {j // g.asgA j = none}) (src : Fin L ⊕ Fin (L + 1)) (hk : (Z.st.atom j.1).kind = .bare src) :
    Commute (Z.st.atom j.1).op ((outR g cn).st.atom (.inr τ)).op := by
  rw [QRS5.outR_atom_inr]
  cases cn τ with
  | false =>
    refine I1MStep.commute_conj _ (h.rot j src hk) ?_
    unfold StrongData.Atab
    refine Commute.add_right (Commute.sum_right _ _ _ (fun i _ => hz.commute j.1 src hk i))
      (Commute.tsum_right _ (fun q => ?_))
    split
    next hq => exact h.pend j src hk τ q hq
    next => exact Commute.zero_right _
  | true => exact WeakB.commute_diag (hz.diag j.1 src hk) (QUP3.canonTab_isDiag _ _)

theorem Buffer.step (h : Buffer Z.st) (hg : BGates g) (cn : g.tIdx → Bool) :
    Buffer (outR g cn).st := by
  have hsub : ∀ K : Finset (Fin Z.st.part.n), Z.st.part.phys K ⊆ g.part.phys (Z.st.part.rebook g.part K) :=
    fun K => Z.st.part.phys_subset_rebook _ K
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro (j | τ) src hk
    · exact ⟨(h.bare j.1 src hk).1, (h.bare j.1 src hk).2.trans (hsub _)⟩
    · have he := (table_kind g cn τ).symm.trans hk
      cases he
  · rintro (j | τ) src i hk hout
    · rcases i with i | q
      · exact I1MStep.commute_conj _ (hg.rot j src hk)
          (h.j5o j.1 src i hk fun hs => hout (hs.trans (hsub _)))
      · exact I1MStep.commute_conj _ (hg.rot j src hk)
          (h.j5p j.1 src q.1 hk fun hs => hout (hs.trans (hsub _)))
    · have he := (table_kind g cn τ).symm.trans hk
      cases he
  · rintro (j | τ) src q hk hout
    · exact I1MStep.commute_conj _ (hg.rot j src hk)
        (h.j5p j.1 src q.1 hk fun hs => hout (hs.trans (hsub _)))
    · have he := (table_kind g cn τ).symm.trans hk
      cases he
  · rintro (j | τ) src hk
    · exact h.diag j.1 src hk
    · have he := (table_kind g cn τ).symm.trans hk
      cases he
  · rintro (j | τ) src hk
    · rintro (a | τ)
      · exact h.commute j.1 src hk a.1
      · exact hg.table_comm cn τ h j src hk
    · have he := (table_kind g cn τ).symm.trans hk
      cases he


section Step
variable {P : Params} {F : PP.Reg} {c : PP.StepCfg} {bs : List Trip}
  {t : Fin bs.length → unitaryGroup (Config L) ℂ}

theorem bare_disjoint_buf (D : Diag L) {R : PP.Reg} (h : Buffer Z.st)
    (j : {j // (stepDataT P Z R bs t).asgA j = none}) {src : Fin L ⊕ Fin (L + 1)}
    (hk : (Z.st.atom j.1).kind = .bare src) (τ : TIx L bs) :
    Disjoint (bareSites src) (clip L (tB τ)) := by
  have hna := I1MStep.not_asg_of_none P D Z R bs j.2
  have hnt : ¬ (Z.st.atom j.1).IsTable := by
    rintro ⟨K,r,hr⟩
    cases hk.symm.trans hr
  exact Finset.disjoint_of_subset_left (h.bare j.1 src hk).2
    (I1UBirth.disjoint_phys fun hc => hna ⟨τ,(I1UBirth.asgAtom_iff hnt).2 hc⟩)


theorem buffer_gates (D : Diag L) (hL : 0 < L) (h : Buffer Z.st)
    (hq : PendingInside P Z bs) (hc : ControlledAt bs t) (R : PP.Reg) :
    BGates (stepDataT P Z R bs t) := by
  refine ⟨?_,?_⟩
  · intro j src hk
    exact tall_commute hc P Z R (h.diag _ src hk) (h.bare _ src hk).1
      (bare_disjoint_buf D h j hk)
  · intro j src hk τ q hQ
    refine h.j5p _ _ q hk fun hsub => ?_
    obtain ⟨i,hi⟩ := PX.NormDrel.bareSites_nonempty hL src
    exact Finset.disjoint_left.1 (bare_disjoint_buf D h j hk τ) hi (hq τ q (assigned_Q hQ) (hsub hi))

theorem BFrame.step (D : Diag L) (h : BFrame Z F) (hf : I1VFrame.FA Z.st)
    (hR : I1TStep.ClockH F bs) (hg : BGates (stepDataT P Z (cc (commitBs c F bs)) bs t))
    (gate : ∀ d, MFI.SupportedOn ((sPart L (cc (commitBs c F bs))).cell d)
      ((stepDataT P Z (cc (commitBs c F bs)) bs t).T d : Op L))
    (refines : I1VCompose.Coarsen Z (cc (commitBs c F bs)))
    (cn : TIx L bs → Bool) :
    BFrame (outR (stepDataT P Z (cc (commitBs c F bs)) bs t) cn) (cc (commitBs c F bs)) := by
  let g := stepDataT P Z (cc (commitBs c F bs)) bs t
  refine ⟨h.buf.step hg cn,?_,?_⟩
  · rintro (j|τ) src hk
    · rw [QUP3.S_outT P Z _ bs t cn hf gate refines]
      exact (hg.rot j src hk).mul_right (h.frame j.1 src hk)
    · have he := (table_kind g cn τ).symm.trans hk
      cases he
  · rintro (j|τ) src hk Pc hPc
    · have hc : Pc ∈ (commitBs c F bs).cores := hPc
      rw [I1TStepAux.commitBs_cores c bs F (I1TStep.bs_notSub hR)] at hc
      rcases List.mem_append.1 hc with hc|hc
      · exact h.off j.1 src hk Pc (List.mem_filter.1 hc).1
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hc
        obtain ⟨i,rfl⟩ := List.mem_iff_get.1 hq
        by_cases hn : (clip L (bs.get i).2.1).Nonempty
        · exact bare_disjoint_buf (P := P) (R := cc (commitBs c F bs)) (t := t) D h.buf j hk ⟨i,hn⟩
        · exact Finset.disjoint_left.2 fun z _ hz => hn ⟨z,hz⟩
    · have he := (table_kind g cn τ).symm.trans hk
      cases he

end Step
end QAGauge
