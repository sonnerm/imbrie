import imbrie.QULjSel
import imbrie.QUNvRun

/-! # A uniform positive radius on the formal provider trajectories

The free mask need only imply a lower bound for a hard site in the
chain. The sample may have arbitrary exterior data. A pending record
can become ordinary only at grade at least two.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.SB PX.FC PX.SH QUNv

namespace QAGauge

variable {L : ℕ} {τ : ℝ} {μ : ℤ → Bool} {ω : Disorder} {o : ℤ}
  {P : Params} {Y : GState L}

theorem hard_mask_buf {b : Bool} {x : Prefix.Term L b}
    (hm : ∀ i : Fin L, μ (o + i.val) = true → τ ≤ |transverse ω (o + i.val)|)
    (h : HardT μ o x) : HardIn τ ω o ((Partition.single L).phys (buf x.visit)) := by
  obtain ⟨i,hi,hh⟩ := h
  rw [phys_single]
  exact ⟨i,mem_buf_of_mem hi,hm i hh⟩

theorem hard_mask_start (P : Params) (n : Birth.Stage.Numerics)
    (hm : ∀ i : Fin L, μ (o + i.val) = true → τ ≤ |transverse ω (o + i.val)|)
    (plus : Config L) : HardInv τ ω o (fstartY P n μ ω o L plus) := by
  constructor
  · intro i
    let k : I1YDefs.OrdIdxY (sOutYm P μ o L) := i
    have hr := runHard_run (mask := μ) (o := o) (L := L) (N := SB.K P) P.χ n ω P.γ (SB.K P)
    have hh : ∀ z, HardT μ o ((ordFamYm P n μ ω o L).term z) := by
      rintro (z|z)
      · exact hr.regular _ (List.get_mem _ _)
      · exact SH.tailFam_hard _ hr.tail z
    have hv := (I1ZSkel.sk_eq_iff.mp (QULj.ordTermYm_sk P n μ ω o L k.1)).2.1
    have h := hard_mask_buf hm (hh ((ordIsoYm P n μ ω o L).e.symm k.1.1))
    change HardIn τ ω o ((Partition.single L).phys (buf (ordTermYm P n μ ω o L k.1).visit)) at h
    rw [hv] at h
    exact h
  · intro q hq
    let k : I1YDefs.PendIdxY (sOrigsYm P μ o L) := q
    have hf := SH.prun_famHard (mask := μ) (o := o) (L := L) (N := SB.K P) P.χ n ω P.γ
      (SB.K P) _ (List.get_mem _ (origIdxYm P n μ ω o L k.1.1))
    have hs := I1ZSkel.sk_eq_iff.mp (QULj.pendTermYm_sk P n μ ω o L k.1)
    have hq' : 2 ≤ (pendTermYm P n μ ω o L k.1).degree := hs.1.symm ▸
      (show 2 ≤ (I1ZDefs.pendRT _ k.1).deg from hq)
    have h := hard_mask_buf hm
      (hf (((origOLYm P n μ ω o L).get (origIdxYm P n μ ω o L k.1.1)).e.symm k.1.2.1) hq')
    change HardIn τ ω o ((Partition.single L).phys (buf (pendTermYm P n μ ω o L k.1).visit)) at h
    rw [hs.2.1] at h
    exact h

theorem hard_pass (P : Params) (h : HardInv τ ω o Y) (π : I1WPass.Prim Y.st) :
    HardInv τ ω o (cpassC P Y π (lF P Y)) := by
  constructor
  · intro i
    rw [QULocNF.book_ordE]
    generalize QULocNF.ordE P Y (lF P Y) π i = v
    rcases v with i|w
    · exact h.ord i.1
    · exact HardIn.phys_mono (h.ord w.2.1.1.1.1) (show (Y.st.ord.entry w.2.1.1.1.1).book ⊆
        I1QWord.WordT.book w from Finset.subset_union_left)
  · intro q hq
    rw [QULocNF.grade_pendE] at hq
    rw [QULocNF.base_pendE]
    generalize QULocNF.pendE P Y (lF P Y) π q = v at hq ⊢
    rcases v with ((q|i|w)|v)
    · exact h.pend q hq
    · exact HardIn.phys_mono (h.ord i.1) (book_subset_base Y.st i.1)
    · let k : Fin w.1 := ⟨0,w.2.2.1⟩
      let z := w.2.1.2 k
      have hz : QULocNF.tbN P Y.st (lF P Y) z ⊆ I1QWord.WordT.book w := by
        intro _ ha
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k,Finset.mem_univ _,ha⟩)
      exact HardIn.phys_mono (h.ord z.1.1) ((book_subset_tBook Y.st z.1.1 z.1.2).trans hz)
    · have hv : Weak.base Y.st v.2.1.1.1 ⊆ I1QWord.WordT.book v := Finset.subset_union_left
      exact HardIn.phys_mono (h.ord _) ((book_subset_base Y.st _).trans hv)

theorem hard_step (hP : P.Valid) (h : HardInv τ ω o Y)
    (R : PP.Reg) (bs : List QUO2aRun.Trip) (tr : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ)
    (cn : I1OpStep.TIx L bs → Bool) : HardInv τ ω o (QUO2aRun.outR (QUO2aRun.stepDataT P Y R bs tr) cn) := by
  constructor
  · rintro (i|q)
    · exact HardIn.rebook (h.ord i : HardIn τ ω o _)
    · have hg : P.b Y.st.k ≤ (Y.st.pend.entry q.1).grade :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp q.2.2).1
      exact (h.pend q.1 ((two_le_b hP _).trans hg)).rebook
  · intro q hq
    exact (h.pend q.1 hq).rebook

theorem hard_run {T : TwoRun L} (hP : T.W.P.Valid)
    (h0 : HardInv τ ω o T.Y0) (j : ℕ) : HardInv τ ω o (T.rA j).Y := by
  induction j with
  | zero => exact ⟨h0.ord,h0.pend⟩
  | succ j ih =>
    exact hard_step hP (hard_pass T.W.P ih (T.πA j)) (T.reg j) (T.bs j) (T.tA j) (T.cnj j)

end QAGauge
