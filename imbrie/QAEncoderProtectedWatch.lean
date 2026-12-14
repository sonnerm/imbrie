import imbrie.QAEncoderProtectedTransport

/-! # Low records stay fixed inside the region tested for isolation -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX PX.PW PX.RS

namespace QAProtected


section
variable {L : ℕ} {P : Params} {Y : GState L} {bs : List QUO2aRun.Trip} {R : PP.Reg}
    {t : Fin bs.length → Rotation L}

theorem asg_none (q : Y.st.pend.idx)
    (h : (QUO2aRun.stepDataT P Y R bs t).asgQ q = none)
    (τ : I1OpStep.TIx L bs) : ¬ AsgPend P Y (I1OpStep.tC τ) q := by
  intro ha
  change (if h : ∃ ν : I1OpStep.TIx L bs, AsgPend P Y (I1OpStep.tC ν) q
    then some (Classical.choose h) else none) = none at h
  rw [dite_eq_left (show ∃ ν : I1OpStep.TIx L bs, AsgPend P Y (I1OpStep.tC ν) q from ⟨τ,ha⟩)] at h
  contradiction

theorem isolated {K : Finset (Fin L)} {sel : List QUO2aRun.Trip}
    (h : QCIso.IsoAt P Y sel)
    (watch : ∀ τ : I1OpStep.TIx L bs, (clip L (I1VCompose.tS τ) ∩ K).Nonempty → bs.get τ.1 ∈ sel)
    (q : Y.st.pend.idx) (hq : (QUO2aRun.stepDataT P Y R bs t).asgQ q = none)
    (hl : (Y.st.pend.entry q).grade < P.b Y.st.k)
    (hk : Y.st.part.phys (Y.st.pend.entry q).base ⊆ K)
    (hn : (Y.st.pend.entry q).op ≠ 0) (τ : I1OpStep.TIx L bs) :
    Disjoint (clip L (I1VCompose.tS τ)) (Y.st.part.phys (Y.st.pend.entry q).base) := by
  refine Finset.disjoint_left.mpr fun z hz hb => ?_
  have hs := watch τ ⟨z,Finset.mem_inter.mpr ⟨hz,hk hb⟩⟩
  exact asg_none q hq τ ⟨hl,h _ hs q hl hn ⟨z, Finset.mem_inter.mpr ⟨hb,hz⟩⟩⟩

end

variable {L i j : ℕ} {T : QUNv.TwoRun L} {K : Finset (Fin L)}

structure Watch (T : QUNv.TwoRun L) (i j : ℕ) (K : Finset (Fin L)) : Prop where
  iso : ∃ sel, QCIso.IsoAt T.W.P (T.zA j) sel ∧
    ∀ τ : I1OpStep.TIx L (T.bs j), (clip L (I1VCompose.tS τ) ∩ K).Nonempty → (T.bs j).get τ.1 ∈ sel
  grade : QPConstEx.aT i ≤ T.W.P.b (T.zA j).st.k
  supp : ∀ q, MFI.SupportedOn ((T.zA j).st.part.phys ((T.zA j).st.pend.entry q).base)
    ((T.zA j).st.pend.entry q).op
  rotA : ∀ τ : I1OpStep.TIx L (T.bs j), MFI.SupportedOn (clip L (I1VCompose.tS τ)) (T.tA j τ.1 : Op L)
  rotB : ∀ τ : I1OpStep.TIx L (T.bs j), MFI.SupportedOn (clip L (I1VCompose.tS τ)) (T.tB j τ.1 : Op L)

local notation "gA" => QUO2aRun.stepDataT (I1WRun.WPar.P (QUNv.TwoRun.W T)) (QUNv.TwoRun.zA T j)
  (QUNv.TwoRun.reg T j) (QUNv.TwoRun.bs T j) (QUNv.TwoRun.tA T j)
local notation "gB" => QUO2aRun.stepDataT (I1WRun.WPar.P (QUNv.TwoRun.W' T)) (QUNv.TwoRun.zB T j)
  (QUNv.TwoRun.reg T j) (QUNv.TwoRun.bs T j) (QUNv.TwoRun.tB T j)

theorem Watch.frozen (h : Watch T i j K)
    (q : (T.zA j).st.pend.idx) (hq : (gA).asgQ q = none)
    (hl : ((T.zA j).st.pend.entry q).grade < QPConstEx.aT i)
    (hk : (T.zA j).st.part.phys ((T.zA j).st.pend.entry q).base ⊆ K) :
    let A := ((T.zA j).st.pend.entry q).op
    QPGauge.cj (gA).Tall A = A ∧ QPGauge.cj (gB).Tall A = A := by
  intro A
  by_cases hn : A = 0
  · rw [hn]
    simp [QPGauge.cj]
  obtain ⟨_,iso,hw⟩ := h.iso
  have hd := isolated iso hw q hq (hl.trans_le h.grade) hk hn
  exact ⟨QCIso.conj_fix _ (QCIso.commute_TallT _ _ _ _ _ _ h.rotA (h.supp q) hd),
    QCIso.conj_fix _ (QCIso.commute_TallT _ _ _ _ _ _ h.rotB (h.supp q) hd)⟩

def FrameFix (T : QUNv.TwoRun L) (i j : ℕ) (K : Finset (Fin L)) : Prop :=
  ∀ q, ((T.zA j).st.pend.entry q).grade < QPConstEx.aT i →
    (T.zA j).st.part.phys ((T.zA j).st.pend.entry q).base ⊆ K →
    QPGauge.cj (changeFrame T i j) ((T.zA j).st.pend.entry q).op =
      ((T.zA j).st.pend.entry q).op

theorem FrameFix.next (h : FrameFix T i j K) (hij : i ≤ j) (hw : Watch T i j K)
    (hg : LaterGrades T i) : FrameFix T i (j+1) K := by
  intro q hl hk
  obtain ⟨p,rfl⟩ := old_index hg.valid (hg.shell _ (hij.trans j.le_succ))
    (hg.ordinary _ (hij.trans j.le_succ)) (T.πA (j+1)) q hl
  let A := ((T.zA j).st.pend.entry p.1).op
  have hb := ((T.zA j).st.part.phys_subset_rebook (gA).part
    ((T.zA j).st.pend.entry p.1).base).trans hk
  have hf : QPGauge.cj (gA).Tall A = A ∧ QPGauge.cj (gB).Tall A = A :=
    hw.frozen p.1 p.2.1 hl hb
  change QPGauge.cj (changeFrame T i (j+1)) (QPGauge.cj (gA).Tall A) = QPGauge.cj (gA).Tall A
  rw [changeFrame.eq_2,ite_eq_left hij,← frame_update]
  exact (congrArg (QPGauge.cj (gB).Tall) (h p.1 hl hb)).trans (hf.2.trans hf.1.symm)

theorem frame_fix (h : LaterGrades T i) (hj : i ≤ j)
    (hw : ∀ s, i ≤ s → s < j → Watch T i s K) :
    FrameFix T i j K := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro q _ _
    rw [changeFrame_start,QPGauge.cj_one_left]
  | succ j hj ih =>
    exact (ih (fun s hs hs' => hw s hs (Nat.lt_succ_of_lt hs'))).next hj
      (hw j hj j.lt_succ_self) h

end QAProtected
