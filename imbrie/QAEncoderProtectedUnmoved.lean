import imbrie.QAEncoderProtectedWatch

/-! # Isolating the support of old stock from all intervening phases -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS

namespace QAProtected

variable {L i j : ℕ} {T : QUNv.TwoRun L} {K : Finset (Fin L)}

def guards (T : QUNv.TwoRun L) (j : ℕ) : Finset (Fin L) :=
  Finset.univ.biUnion fun τ : I1OpStep.TIx L (T.bs j) => clip L (I1VCompose.tS τ)

def prior (T : QUNv.TwoRun L) (i j : ℕ) : Finset (Fin L) :=
  (Finset.Ico i j).biUnion (guards T)

theorem prior_next (T : QUNv.TwoRun L) (h : i ≤ j) :
    prior T i (j+1) = guards T j ∪ prior T i j := by
  unfold prior
  have he : Finset.Ico i (j+1) = insert j (Finset.Ico i j) := by
    ext s
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  rw [he,Finset.biUnion_insert]

def Unmoved (T : QUNv.TwoRun L) (i j : ℕ) (K : Finset (Fin L)) : Prop :=
  ∀ q, ((T.zA j).st.pend.entry q).grade < QPConstEx.aT i →
    (T.zA j).st.part.phys ((T.zA j).st.pend.entry q).base ⊆ K →
    ∃ U : Finset (Fin L), U ⊆ (T.zA j).st.part.phys ((T.zA j).st.pend.entry q).base ∧
      Disjoint (prior T i j) U ∧ MFI.SupportedOn U ((T.zA j).st.pend.entry q).op

theorem Unmoved.next (h : Unmoved T i j K) (hij : i ≤ j) (hw : Watch T i j K)
    (hg : LaterGrades T i) : Unmoved T i (j+1) K := by
  intro q hl hk
  let gA := QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)
  obtain ⟨p,rfl⟩ := old_index hg.valid (hg.shell _ (hij.trans j.le_succ))
    (hg.ordinary _ (hij.trans j.le_succ)) (T.πA (j+1)) q hl
  let A := ((T.zA j).st.pend.entry p.1).op
  have he := (T.zA j).st.part.phys_subset_rebook gA.part ((T.zA j).st.pend.entry p.1).base
  have hb := he.trans hk
  have hf : QPGauge.cj gA.Tall A = A := (hw.frozen p.1 p.2.1 hl hb).1
  by_cases hn : A = 0
  · refine ⟨∅,Finset.empty_subset _,disjoint_bot_right,?_⟩
    change MFI.SupportedOn ∅ (QPGauge.cj gA.Tall A)
    rw [hf,hn]
    exact IntervalAverage.supportedOn_zero _
  obtain ⟨U,hu,hd,hs⟩ := h p.1 hl hb
  refine ⟨U,hu.trans he,?_,?_⟩
  · rw [prior_next T hij,Finset.disjoint_union_left]
    obtain ⟨_,iso,hw'⟩ := hw.iso
    have hx := isolated iso hw' p.1 p.2.1 (lt_of_lt_of_le hl hw.grade) hb hn
    refine ⟨Finset.disjoint_left.mpr fun z hz hz' => ?_,hd⟩
    obtain ⟨τ,_,hz⟩ := Finset.mem_biUnion.mp hz
    exact Finset.disjoint_left.mp (hx τ) hz (hu hz')
  · change MFI.SupportedOn U (QPGauge.cj gA.Tall A)
    rw [hf]
    exact hs

theorem unmoved (h : LaterGrades T i) (hj : i ≤ j)
    (hs : ∀ q, MFI.SupportedOn ((T.zA i).st.part.phys ((T.zA i).st.pend.entry q).base)
      ((T.zA i).st.pend.entry q).op)
    (hw : ∀ s, i ≤ s → s < j → Watch T i s K) :
    Unmoved T i j K := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro q _ _
    exact ⟨_,Finset.Subset.refl _,by simp [prior],hs q⟩
  | succ j hj ih =>
    exact (ih (fun s hs hs' => hw s hs (Nat.lt_succ_of_lt hs'))).next hj
      (hw j hj j.lt_succ_self) h

end QAProtected
