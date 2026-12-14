import imbrie.QAGaugeGuardFits
import imbrie.QAGaugeStepND
import imbrie.QFEgBare

/-! # The mark invariant across simultaneous births -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW PX.RS
namespace QAGauge.Track

variable {L : ℕ} {Z : GState L} {F R : PP.Reg} {G U V : Finset (Fin L)} {o : QPBXTCCertP.OwnW} {j : ℕ}
  {P : Params} {bs : List QUO2aRun.Trip} {a : Track Z} {c : PP.StepCfg}
  {t : Fin bs.length → unitaryGroup (Config L) ℂ}

theorem unassigned {i : Z.st.aIdx} (hn : (QUO2aRun.stepDataT P Z R bs t).asgA i = none) (τ : I1OpStep.TIx L bs) :
    ¬ AsgAtom Z (I1OpStep.tB τ) i := by
  intro h
  have hex : ∃ τ : I1OpStep.TIx L bs, AsgAtom Z (I1OpStep.tB τ) i := ⟨τ,h⟩
  change (if h : ∃ τ : I1OpStep.TIx L bs, AsgAtom Z (I1OpStep.tB τ) i then some (Classical.choose h) else none) = none at hn
  rw [dite_eq_left hex] at hn
  cases hn

theorem kept_table {Pc : PP.Core} {i : Z.st.aIdx} {K : Finset (Fin L)} {r : ℝ}
    (hn : (QUO2aRun.stepDataT P Z R bs t).asgA i = none) (hk : (Z.st.atom i).kind = .table K r)
    (he : clip L Pc.iv = K) (hne : K.Nonempty) : ∀ q ∈ bs, ¬ Pc.iv.Sub q.2.1 := by
  intro q hq hsub
  obtain ⟨idx,rfl⟩ := List.mem_iff_get.1 hq
  have h : K ⊆ clip L (bs.get idx).2.1 := by rw [← he]; exact clip_mono hsub
  obtain ⟨s,hs⟩ := hne
  let τ : I1OpStep.TIx L bs := ⟨idx,s,h hs⟩
  apply unassigned hn τ
  rw [I1TStep.asgAtom_table hk]
  exact ⟨s,Finset.mem_inter.2 ⟨hs,h hs⟩⟩

theorem kept_eligible {Pc : PP.Core} {K : Finset (Fin L)}
    (hr : I1TStep.ClockH F bs) (hc : Crossing L o j bs) (hu : U ⊆ V)
    (hpc : Pc ∈ F.cores) (hk : ∀ q ∈ bs, ¬ Pc.iv.Sub q.2.1)
    (he : Eligible G U o (j+1) K (clip L Pc.guard)) : Eligible G V o j K (clip L Pc.guard) := by
  refine ⟨fun hd => he.1 (hd.mono_right hu),he.2.1,he.2.2.1,?_⟩
  intro hj
  by_cases hj' : Before o (j+1)
  · exact he.2.2.2 hj'
  by_contra hn
  obtain ⟨s,_,hs⟩ := Finset.not_disjoint_iff.1 hn
  obtain ⟨τ,hτ⟩ := hc hj hj' ⟨s,hs⟩
  rw [← hτ] at hn
  exact hk _ (List.get_mem bs τ.1)
    (hr.absorb _ (List.get_mem bs τ.1) Pc hpc (I1UBirth.meets_of_clip hn))

theorem PlanInv.kept_bare (h : PlanInv G V o j a F) (hc : Crossing L o j bs)
    {i : Z.st.aIdx} {src : Fin L ⊕ Fin (L+1)} (hn : (QUO2aRun.stepDataT P Z R bs t).asgA i = none)
    (hk : (Z.st.atom i).kind = .bare src) (hj : ¬ Before o (j+1)) : a.pick i := by
  obtain ⟨hs,hp,hx⟩ := h.bare i src hk
  by_cases hj' : Before o j
  · apply hp.2
    by_contra hd
    obtain ⟨s,h1,h2⟩ := Finset.not_disjoint_iff.1 hd
    obtain ⟨τ,hτ⟩ := hc hj' hj ⟨s,h2⟩
    rw [← hτ] at h2
    apply unassigned hn τ
    simp only [AsgAtom,hk]
    exact (QFEgBare.phys_book_eq _ _ _ rfl).2 ⟨s,Finset.mem_inter.2 ⟨hs h1,h2⟩⟩
  · exact hx hj'

theorem PlanInv.step (h : PlanInv G V o j a F) (hr : I1TStep.ClockH F bs)
    (hc : Crossing L o j bs) (ha : QULh.AsgMR P Z bs V)
    (hcell : ∀ τ : I1OpStep.TIx L bs,
      (I1OpStep.sPart L (I1OpStep.cc (I1OpStep.commitBs c F bs))).cell
        (I1OpStep.sCell (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ))
    (hu : U ⊆ QUSv.zoneStep V bs) (cn : I1OpStep.TIx L bs → Bool) (t : Fin bs.length → unitaryGroup (Config L) ℂ) :
    PlanInv G U o (j+1)
      (a.next (QUO2aRun.stepDataT P Z (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs t) cn (chooseAt G V o j))
      (I1OpStep.cc (I1OpStep.commitBs c F bs)) := by
  let g := QUO2aRun.stepDataT P Z (I1OpStep.cc (I1OpStep.commitBs c F bs)) bs t
  have hsub : ∀ K : Finset (Fin Z.st.part.n), Z.st.part.phys K ⊆ g.part.phys (Z.st.part.rebook g.part K) :=
    fun K => Z.st.part.phys_subset_rebook _ K
  have hcores := I1TStepAux.commitBs_cores c bs F (I1TStep.bs_notSub hr)
  refine ⟨?_,?_,?_⟩
  · rintro (i|τ)
    · exact ⟨(h.reads i.1).1.mono (hsub _),(h.reads i.1).2⟩
    · have he : (QUO2aRun.outR g cn).st.part.phys ((QUO2aRun.outR g cn).st.atom (.inr τ)).book = clip L (I1VCompose.tS τ) :=
        (congrArg (QUO2aRun.outR g cn).st.part.phys (QRS5.outR_atom_inr_book g cn τ)).trans
          (((QUO2aRun.outR g cn).st.part.phys_singleton _).trans (hcell τ))
      change Reads ((QUO2aRun.outR g cn).st.part.phys ((QUO2aRun.outR g cn).st.atom (.inr τ)).book)
        (if chooseAt G V o j τ then ∑ i ∈ assignedTo g τ, a.piece i else 0) ∧
        Reads (outside G o) (if chooseAt G V o j τ then ∑ i ∈ assignedTo g τ, a.piece i else 0)
      rw [he]
      split
      next hb => exact ⟨h.read_guard ha hb,Reads.sum (fun i _ => (h.reads i).2)⟩
      · exact ⟨Reads.zero _,Reads.zero _⟩
  · rintro (i|τ) src hk
    · obtain ⟨hs,hp,_⟩ := h.bare i.1 src hk
      exact ⟨hs.trans (hsub _),hp,h.kept_bare hc i.2 hk⟩
    · cases (table_kind g cn τ).symm.trans hk
  · rintro (i|τ) K r hk
    · obtain ⟨hne,hp,Pc,hpc,he,ht⟩ := h.table i.1 K r hk
      have hm := kept_table i.2 (show (Z.st.atom i.1).kind = .table K r from hk) he hne
      refine ⟨hne,hp,Pc,?_,he,fun ha => ht (kept_eligible hr hc (hu.trans (QUSv.zoneStep_sub _ _)) hpc hm ha)⟩
      change Pc ∈ (I1OpStep.commitBs c F bs).cores
      rw [hcores]
      refine List.mem_append_left _ (List.mem_filter.2 ⟨hpc,List.all_eq_true.2 (fun q hq => ?_)⟩)
      simp [hm q hq]
    · have he := (AtomKind.table.inj ((table_kind g cn τ).symm.trans hk)).1
      subst K
      refine ⟨τ.2,fun hp => (show chooseAt G V o j τ from hp).2.2.1,I1TStepAux.newCore c (bs.get τ.1),?_,rfl,?_⟩
      · change _ ∈ (I1OpStep.commitBs c F bs).cores
        rw [hcores]
        exact List.mem_append_right _ (List.mem_map_of_mem (List.get_mem bs τ.1))
      · intro hq
        obtain ⟨s,hs,hs'⟩ := Finset.not_disjoint_iff.1 hq.1
        refine ⟨(QUSv.mem_zoneStep.1 (hu hs')).2 τ hs,hq.2.1,hq.2.2.1,?_⟩
        intro hj
        by_cases hj' : Before o (j+1)
        · exact hq.2.2.2 hj'
        by_contra hd
        obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.1 hd
        obtain ⟨σ,hσ⟩ := hc hj hj' ⟨z,hz'⟩
        rw [← hσ] at hz'
        by_cases heq : τ = σ
        · subst σ
          exact Finset.disjoint_left.1 hq.2.2.1 hz' (hσ ▸ hz')
        · exact hr.apart τ.1 σ.1 (fun hh => heq (Subtype.ext hh))
            (I1UBirth.meets_of_clip (Finset.not_disjoint_iff.2
              ⟨z,hz,clip_mono (hr.BS _ (List.get_mem bs σ.1)) hz'⟩))

end QAGauge.Track
