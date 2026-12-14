import imbrie.QCReg
import imbrie.QRS5PReg
import imbrie.QULhMeta

/-! # Pending origin span on provider runs -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.FC

namespace QAShell
variable {L : ℕ}

theorem start_bound {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (hL : LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (ω' : Disorder) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L) :
    RegBound (F.Pr γ ω') (fstartY (F.Pr γ ω') (F.n γ) μ ω o L plus) := by
  let ω₀ := LR.omegaOfMask μ
  have hm : SB.mask (F.n γ) ω₀ = μ := LR.mask_omegaOfMask (F.n γ) hL.tau_pos hL.tau_le μ
  have hY := QULh.hypY_withRq' F.bp ω' 0 (hL.hypY (LR.omegaOfMask_unit μ))
  have h := (QCReg.start_fstartY hY o L plus).2
  rw [hm] at h
  have h' : ∀ a : I1YDefs.OrigIdxY (sOrigsYm (F.Pr γ ω') μ o L),
      ((Partition.single L).meeting (SB.buf ((sOrigsYm (F.Pr γ ω') μ o L).get a.1).seed.visit)).card ≤
        10 * (F.Pr γ ω').s * ((sOrigsYm (F.Pr γ ω') μ o L).get a.1).seed.deg := h
  exact h'

theorem run_bound (par : I1FRun.Params) (W : I1WRun.WPar) (R : QUO2aRun.Prov L) (cn : QUO2aRun.TabMode)
    (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)
    (hP : W.P.Valid) (h0 : RegBound W.P Y0) (N : ℕ)
    (hM : ∀ j ≤ N, QRS5P.RunMR par W R cn ω o Y0 F0 H j)
    (hd : ∀ j ≤ N, (I1Geom.fReg W.par H j).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (h4 : ∀ j < N, J4 W.P (QUO2aRun.wRunR par W R cn ω o Y0 F0 H j).Y.st) :
    ∀ j ≤ N, RegBound W.P (QUO2aRun.wRunR par W R cn ω o Y0 F0 H j).Y := by
  intro j
  induction j with
  | zero => exact fun _ a => h0 a
  | succ j ih =>
    intro hj
    let x := QUO2aRun.wRunR par W R cn ω o Y0 F0 H j
    have hg := hM j (Nat.le_of_succ_le hj)
    have hz : RegBound W.P (wPassC par W x) :=
      QCHull.regBound_cpassC W.P x.Y _ _ (ih (Nat.le_of_succ_le hj))
        (QCReg.base_card_r hP hg.roster.st (h4 j hj).pos)
    have hd' : (I1OpStep.commitBs (cfg W.par x.Y.st.k) x.F (I1OpRun.birthsAt H j)).cells.Pairwise
        (fun c c' => ¬ c.Meets c') := by
      have e : (QUO2aRun.wRunR par W R cn ω o Y0 F0 H (j+1)).F.cells =
          (I1OpStep.commitBs (cfg W.par x.Y.st.k) x.F (I1OpRun.birthsAt H j)).cells := rfl
      rw [← e,(hM (j+1) hj).F]
      exact hd (j+1) hj
    have hPO : I1TAdm.PartOK (wPassC par W x).st x.F := fun c => by
      rcases hb : x.Y.st.isPart c with _ | _
      · obtain ⟨i, hi, -⟩ := hg.pcoh.free c hb
        exact Or.inr ⟨i, hi⟩
      · obtain ⟨d, hd, he⟩ := hg.pcoh.stored c hb
        exact Or.inl ⟨d, hd, he⟩
    have hco := I1TAdm.coarsen_of (Z := wPassC par W x) (c := cfg W.par x.Y.st.k)
      (bs := I1OpRun.birthsAt H j) hPO hd'
    intro a
    let F' := I1OpStep.commitBs (cfg W.par x.Y.st.k) x.F (I1OpRun.birthsAt H j)
    have hf : (wPassC par W x).st.part.Refines (I1OpStep.sPart L F') := hco
    change ((I1OpStep.sPart L F').meeting ((wPassC par W x).geo.origin a).I).card ≤
      10 * W.P.s * ((wPassC par W x).geo.origin a).n
    rw [← PX.rebook_meeting hf]
    exact ((wPassC par W x).st.part.card_rebook_le hf _).trans (hz a)
end QAShell
