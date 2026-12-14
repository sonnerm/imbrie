import imbrie.QAGaugeStepND
import imbrie.QUZpSplit
import imbrie.QUO2aRun
import imbrie.I1OpStep
import imbrie.QRS5Zinv

/-! # Table supports relative to a zone

Every table is kept on its original guard, allowing the exterior
of the zone. A table whose guard is wholly inside still has exact
support. Both facts follow for a new table from the two tiers of
the zone invariant on the new cell.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS QUO2aRun I1OpStep
namespace QAGauge
variable {L : ℕ} {Z : GState L} {X : State L} {F : PP.Reg} {V V' : Finset (Fin L)}

def OnZone (V U : Finset (Fin L)) (A : Op L) : Prop :=
  MFI.SupportedOn (U ∪ Vᶜ) A ∧ (U ⊆ V → MFI.SupportedOn U A)

structure TabZone (V : Finset (Fin L)) (X : State L) (F : PP.Reg) : Prop where
  one : ∀ j, (X.atom j).IsTable → ∃ c, (X.atom j).book = {c}
  ne : ∀ j K r, (X.atom j).kind = .table K r → K.Nonempty
  guard : ∀ j K r, (X.atom j).kind = .table K r → ∀ Pc ∈ F.cores, clip L Pc.iv = K →
    OnZone V (clip L Pc.guard) (X.atom j).op

theorem TabZone.anti (h : TabZone V X F) (hv : V' ⊆ V) : TabZone V' X F := by
  refine ⟨h.one,h.ne,?_⟩
  intro j K r hk Pc hp he
  have hg := h.guard j K r hk Pc hp he
  exact ⟨hg.1.mono (Finset.union_subset_union (Finset.Subset.refl _) (Finset.compl_subset_compl.2 hv)),
    fun hs => hg.2 (hs.trans hv)⟩

theorem TabZone.pass (h : TabZone V Z.st F) (P : Params) (π : I1WPass.Prim Z.st)
    (lng : Z.st.ord.idx → Prop) : TabZone V (FC.cpassC P Z π lng).st F := by
  refine ⟨?_,?_,?_⟩
  · rintro (j|i) ht
    · exact h.one _ ht
    · obtain ⟨K,r,hk⟩ := ht
      change AtomKind.pos _ _ _ _ = _ at hk
      cases hk
  · rintro (j|i) K r hk
    · exact h.ne _ _ _ hk
    · change AtomKind.pos _ _ _ _ = _ at hk
      cases hk
  · rintro (j|i) K r hk
    · exact h.guard _ _ _ hk
    · change AtomKind.pos _ _ _ _ = _ at hk
      cases hk

theorem TabZone.frs (h : TabZone V X F) (hf : I1VFrame.FA X) (hh : I1WHerm.HermSt X)
    (hg : ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ X.part.cell c)
    (hk : ∀ Pc ∈ F.cores, Pc.iv.Sub Pc.guard) : QUZp.FrS V X F := by
  refine ⟨QUZf.FAZ.of_FA hf V,hh,?_,?_,hg,hk⟩
  · rintro Pc hPc ⟨c,hc,hv⟩
    obtain ⟨hp,hn⟩ := I1TCover.mem_regIn.1 hPc
    obtain ⟨d,hd⟩ := hg Pc hp hn
    obtain ⟨z,hz⟩ := hn
    have he := (X.part.cellOf_eq (hc hz)).symm.trans (X.part.cellOf_eq (hd (clip_mono (hk Pc hp) hz)))
    subst d
    unfold PX.DT.wtab
    refine IntervalAverage.SupportedOn.sum' _ fun j hj => ?_
    obtain ⟨r,hr⟩ := (Finset.mem_filter.1 hj).2
    exact (h.guard _ _ _ hr Pc hp rfl).2 (hd.trans hv)
  · intro Pc hPc c hc
    unfold PX.DT.wtab
    refine IntervalAverage.SupportedOn.sum' _ fun j hj => ?_
    obtain ⟨r,hr⟩ := (Finset.mem_filter.1 hj).2
    exact (h.guard _ _ _ hr Pc (I1TCover.mem_regIn.1 hPc).1 rfl).1.mono
      (Finset.union_subset_union hc (Finset.Subset.refl _))

section Step
variable {P : Params} {c : PP.StepCfg} {bs : List Trip}
  {t : Fin bs.length → unitaryGroup (Config L) ℂ}

theorem TabZone.step (D : Diag L) (h : TabZone V Z.st F)
    (hR : I1TStep.ClockH F bs)
    (hco : I1VCompose.Coarsen Z (cc (commitBs c F bs)))
    (hcell : ∀ τ : TIx L bs, (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ)) (cn : TIx L bs → Bool)
    (hz : QUSv.ZInv V (outR (stepDataT P Z (cc (commitBs c F bs)) bs t) cn).st) :
    TabZone V (outR (stepDataT P Z (cc (commitBs c F bs)) bs t) cn).st (cc (commitBs c F bs)) := by
  let g := stepDataT P Z (cc (commitBs c F bs)) bs t
  refine ⟨?_,?_,?_⟩
  · rintro (j | τ) ht
    · obtain ⟨cl,hcl⟩ := h.one j.1 ht
      obtain ⟨c',hc'⟩ := hco cl
      refine ⟨c', ?_⟩
      change Z.st.part.rebook (sPart L (cc (commitBs c F bs))) (Z.st.atom j.1).book = {c'}
      rw [hcl]
      exact Z.st.part.rebook_eq_singleton (Finset.singleton_nonempty cl)
        (by rw [Partition.phys_singleton]; exact hc')
    · exact ⟨g.tCell τ,QRS5.outR_atom_inr_book _ _ _⟩
  · rintro (j|τ) K r hk
    · exact h.ne j.1 K r hk
    · have he := (AtomKind.table.inj ((table_kind g cn τ).symm.trans hk)).1
      exact he ▸ τ.2
  have hcores := I1TStepAux.commitBs_cores c bs F (I1TStep.bs_notSub hR)
  rintro (⟨j, hj⟩ | τ) K ρ hk Pc' hPc' hcl
  · have hK : (Z.st.atom j).kind = .table K ρ := hk
    have hPc'' : Pc' ∈ (commitBs c F bs).cores := hPc'
    rw [hcores] at hPc''
    rcases List.mem_append.mp hPc'' with h1 | h1
    · exact h.guard j K ρ hK Pc' (List.mem_filter.mp h1).1 hcl
    · exfalso
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
      have hne := h.ne j K ρ hK
      have hcl' : clip L (bs.get i).2.1 = K := hcl
      have hne' : (clip L (bs.get i).2.1).Nonempty := hcl' ▸ hne
      refine I1MStep.not_asg_of_none P D Z (cc (commitBs c F bs)) bs hj ⟨⟨i, hne'⟩, ?_⟩
      rw [I1TStep.asgAtom_table hK]
      show (K ∩ clip L (bs.get i).2.1).Nonempty
      rw [hcl', Finset.inter_self]
      exact hne
  · have hK : AtomKind.table (clip L (tB τ)) ((stepData P D Z (cc (commitBs c F bs)) bs).rho τ) =
        AtomKind.table K ρ := (table_kind _ cn τ).symm.trans hk
    obtain ⟨e1, -⟩ := AtomKind.table.inj hK
    subst e1
    have hPc'' : Pc' ∈ (commitBs c F bs).cores := hPc'
    rw [hcores] at hPc''
    rcases List.mem_append.mp hPc'' with h1 | h1
    · exfalso
      obtain ⟨hPcF, hsurv⟩ := List.mem_filter.mp h1
      have hm : Pc'.iv.Meets (tB τ) := I1UBirth.meets_of_clip (by
        rw [Finset.not_disjoint_iff_nonempty_inter, hcl, Finset.inter_self]
        exact τ.2)
      have hsub : Pc'.iv.Sub (tB τ) := hR.absorb _ (List.get_mem _ _) Pc' hPcF
        (PP.A2.meets_symm (I1UBirth.meets_mono (PP.A2.meets_symm hm) (hR.K3 Pc' hPcF)))
      have := (List.all_eq_true.mp hsurv) _ (List.get_mem bs τ.1)
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this hsub
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
      have hcl' : clip L (bs.get i).2.1 = clip L (tB τ) := hcl
      have hne' : (clip L (bs.get i).2.1).Nonempty := hcl' ▸ τ.2
      have hτ : (⟨i, hne'⟩ : TIx L bs) = τ := I1TStep.tB_eq_of_clip hR hcl'
      subst hτ
      let σ : TIx L bs := ⟨i,hne'⟩
      have hZ : OnZone V ((outR g cn).st.part.phys ((outR g cn).st.atom (.inr σ)).book)
          ((outR g cn).st.atom (.inr σ)).op :=
        ⟨hz.atom _,hz.atomIn _⟩
      have hb : (outR g cn).st.part.phys ((outR g cn).st.atom (.inr σ)).book =
          clip L (I1VCompose.tS σ) := by
        exact (congrArg (outR g cn).st.part.phys (QRS5.outR_atom_inr_book g cn σ)).trans
          (((outR g cn).st.part.phys_singleton _).trans (hcell σ))
      rw [hb] at hZ
      exact hZ

end Step
end QAGauge
