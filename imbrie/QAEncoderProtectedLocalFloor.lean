import imbrie.QAGaugeWindowCrowded
import imbrie.QAGaugeWindowHard

/-! # Radius floors restricted to the inner window

The mask can be true on an exterior site with vanishing transverse field.
Here the hard-site invariant is carried for the indicator disorder and
transferred to the physical sample only where the mask is accurate.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW

namespace QAProtected.Prices
variable {L : ℕ}

section
open PX.SB PX.FC PX.SH

variable {τ : ℝ} {μ : ℤ → Bool} {ω : Disorder} {o : ℤ}

/-- Version of QAGauge.hard_mask_start with independent marker disorder. -/
theorem start_marked {ω' : Disorder} (P : Params) (n : Birth.Stage.Numerics)
    (hm : ∀ i : Fin L, μ (o + i.val) = true → τ ≤ |transverse ω' (o + i.val)|)
    (plus : Config L) : HardInv τ ω' o (fstartY P n μ ω o L plus) := by
  constructor
  · intro i
    let k : I1YDefs.OrdIdxY (sOutYm P μ o L) := i
    have hr := runHard_run (mask := μ) (o := o) (L := L) (N := SB.K P) P.χ n ω P.γ (SB.K P)
    have hh : ∀ z, HardT μ o ((ordFamYm P n μ ω o L).term z) := by
      rintro (z|z)
      · exact hr.regular _ (List.get_mem _ _)
      · exact SH.tailFam_hard _ hr.tail z
    have hv := (I1ZSkel.sk_eq_iff.mp (QULj.ordTermYm_sk P n μ ω o L k.1)).2.1
    have h := QAGauge.hard_mask_buf hm (hh ((ordIsoYm P n μ ω o L).e.symm k.1.1))
    change HardIn τ ω' o ((Partition.single L).phys (buf (ordTermYm P n μ ω o L k.1).visit)) at h
    rw [hv] at h
    exact h
  · intro q hq
    let k : I1YDefs.PendIdxY (sOrigsYm P μ o L) := q
    have hf := SH.prun_famHard (mask := μ) (o := o) (L := L) (N := SB.K P) P.χ n ω P.γ
      (SB.K P) _ (List.get_mem _ (origIdxYm P n μ ω o L k.1.1))
    have hs := I1ZSkel.sk_eq_iff.mp (QULj.pendTermYm_sk P n μ ω o L k.1)
    have hq' : 2 ≤ (pendTermYm P n μ ω o L k.1).degree := hs.1.symm ▸
      (show 2 ≤ (I1ZDefs.pendRT _ k.1).deg from hq)
    have h := QAGauge.hard_mask_buf hm
      (hf (((origOLYm P n μ ω o L).get (origIdxYm P n μ ω o L k.1.1)).e.symm k.1.2.1) hq')
    change HardIn τ ω' o ((Partition.single L).phys (buf (pendTermYm P n μ ω o L k.1).visit)) at h
    rw [hs.2.1] at h
    exact h

end

/- QAGauge.completed_PT with a local radius hypothesis. -/
theorem completed_here {P : Params} {Y : GState L} (par : I1FRun.Params)
    {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    (hmeta : P = { QPConstEx.PT P.ε with rq := P.rq })
    (hP : P.Valid) (hquarter : P.ε ≤ 1 / 4) (haux : P.ε ≤ P.δaux)
    (h4 : J4 P Y.st) {V : Finset (Fin L)} (ho : QAGauge.Major V Y P.Γ)
    (hw : QAGauge.NonnegWeights Y) (ha : I1RPShell.Book Y)
    (hd : (I1WPrim.coreUnits (L := L) F gt).Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hg : ∀ c ∈ I1WPrim.coreUnits (L := L) F gt, 0 ≤ c.2 ∧ c.2 ≤ 1)
    (hr : ∀ i, Y.st.part.phys (Y.st.ord.entry i).book ⊆ V → QAGauge.radiusFloor P.ε ≤ P.rq L Y.st.part (Y.st.ord.entry i).book Y.st.k)
    (t : QULocNF.AccN P Y.st (QUNv.lF P Y)) (hc : Weak.Crowded P Y.st t.1.1)
    (hv : Y.st.part.phys (QULocNF.tbN P Y.st (QUNv.lF P Y) t) ⊆ V) :
    ‖QAGauge.rawShell (I1WTRun.compPrimT par P F gt Y.st) t‖ ≤ QAGauge.radius t := by
  have ht : t.1.2 ∈ Weak.shells Y.st t.1.1 :=
    (Finset.mem_filter.mp ((I1JNat.mem_accSet P Y.st (QUNv.lF P Y) t.1).mp t.2).2).1
  have hconn : ∀ j ∈ t.1.2.conns,
      ‖(Y.st.atom j).op‖ ≤ |(Y.st.atom j).weight| * P.Γ ^ (Y.st.atom j).grade :=
    fun j hj => ho.positive j (PZ.isPos_of_mem_conn Y.st t.1.1 (PZ.mem_conn_of_mem_shells Y.st t.1.1 ht hj))
      ((Y.st.part.phys_mono (QUTreeWord.conn_sub_tBook _ _ _ hj)).trans hv)
  have hsub := (Y.st.part.phys_mono (QUTreeWord.book_sub_tBook Y.st t.1.1 t.1.2)).trans hv
  have hord := ho.ord t.1.1 (Finset.insert_subset (hsub (ha.anchor _)) hsub)
  have hρ : 0 < QAGauge.radiusFloor P.ε := Real.rpow_pos_of_pos hP.ε_pos _
  have hρ1 : QAGauge.radiusFloor P.ε ≤ 1 := Real.rpow_le_one hP.ε_pos.le hP.ε_lt_one.le (by norm_num [QAGauge.radiusFloor])
  have hsmall := QAGauge.radiusFloor_small hmeta hP.ε_pos hquarter (QAGauge.crowded_grade_ge hmeta h4 hc)
  have hm := (QAGauge.shellS_le hP h4 _ hd hg hc ht hord hconn hρ hρ1 (hr _ hsub) haux hsmall).trans
    (QAGauge.majorant_le hP Y.st t.1.1 t.1.2)
  rw [abs_of_nonneg (show 0 ≤ Weak.tWeight P Y.st t.1.1 t.1.2 from hw.shell hP t)] at hm
  exact hm


end QAProtected.Prices
