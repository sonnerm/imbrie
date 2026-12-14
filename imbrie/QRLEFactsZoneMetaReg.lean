import imbrie.QRLEFactsZone
import imbrie.QPD3Res
import imbrie.QULtDiam
import imbrie.QUZjRecD
import imbrie.QUZiLoc
import imbrie.QUGSepWit
import imbrie.QPRun
import imbrie.QPT2CatDef

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS QPRun

namespace QRLE
open QPT2Cat

section Reg
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist}
  (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (Q : PP.Iv)

/-- the roster of the class run (`ordBk`, `posBk`) -/
theorem zm_roster (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H) (t : ℕ) :
    PX.GF.RosterSt (wpar T F γ ω').P (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st :=
  (QPD3.runM_res T F γ L ω' μ' Q hL hA t).roster.st

theorem zm_pos (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H) (t : ℕ) :
    I1MSupp.PosIval (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st :=
  fun j ⟨p, y, α, I0, hk⟩ => ((zm_roster (T := T) L ω' μ' Q hL hA t).posBk j p y α I0 hk).2

end Reg

/-! ## Tables sit on one cell (`book = {cl}`), along the completed run -/

section Tab
variable {L : ℕ}

/-- every table is booked on exactly one cell -/
def Tab1 (X : State L) : Prop := ∀ a, (X.atom a).IsTable → ∃ cl, (X.atom a).book = {cl}

theorem tab1_step (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (h : Tab1 Z.st) (hco : I1VCompose.Coarsen Z R') :
    Tab1 (I1OpStep.stepData P D Z R' bs).out.st := by
  rintro (j | τ) hk
  · obtain ⟨cl, hcl⟩ := h j.1 hk
    obtain ⟨c', hc'⟩ := hco cl
    refine ⟨c', ?_⟩
    show Z.st.part.rebook (I1OpStep.sPart L R') (Z.st.atom j.1).book = {c'}
    rw [hcl]
    exact Z.st.part.rebook_eq_singleton (Finset.singleton_nonempty cl)
      (by rw [Partition.phys_singleton]; exact hc')
  · exact ⟨_, rfl⟩

theorem tab1_wPassC {par : I1FRun.Params} {W : I1WRun.WPar} (x : I1WRun.WSt L) (h : Tab1 x.Y.st) :
    Tab1 (FC.wPassC par W x).st := by
  rintro (j | i) hk
  · exact h j hk
  · obtain ⟨K, ρ, hk'⟩ := hk
    change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hk'
    cases hk'

end Tab

section TabRun
variable {T : T2Par} {F : RuleFam} {γ : ℝ}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist}
  (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (Q : PP.Iv)

/-- **Tables sit on one cell (`book = {cl}`) at every clock of the class run.** -/
theorem zm_tab (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H) :
    ∀ t, Tab1 (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st
  | 0 => fun a ha => absurd ha
      ((QUSup.startS_fstartY_any (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)).notab a)
  | t + 1 => tab1_step (wpar T F γ ω').P (F.D L) _ _ _ (tab1_wPassC _ (zm_tab hA t))
      (QPD3.coarsen_res T F γ L ω' μ' Q hA t)

end TabRun

section RegN
variable {T : T2Par} {F : RuleFam} {γ : ℝ}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist}
  (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (Q : PP.Iv)

/-- `(G1)` for a partition with stored cells (`I1TAdm.gcell_of` for a bare partition). -/
theorem gcellP_of {P : PX.Partition L} {R : PP.Reg} (hS : I1TAdm.StoredOKp P R)
    (hg : ∀ Pc ∈ R.cores, ∃ d ∈ R.cells, Pc.guard.Sub d) (hK3 : ∀ Pc ∈ R.cores, Pc.iv.Sub Pc.guard) :
    ∀ Pc ∈ R.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ P.cell c := by
  intro Pc hPc hne
  obtain ⟨d, hd, hsub⟩ := hg Pc hPc
  obtain ⟨i, hi⟩ := hne
  refine ⟨P.cellOf i, ?_⟩
  rw [hS d hd i (clip_mono (I1VFrame.iv_sub_trans (hK3 Pc hPc) hsub) hi)]
  exact clip_mono hsub

/-- every core of the class register has its guard inside a stored cell -/
theorem zm_guard_in_cell (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H) (t : ℕ) :
    ∀ Pc ∈ (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).F.cores,
      ∃ d ∈ (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).F.cells, Pc.guard.Sub d := by
  have hAd := QPD3.adm_res hA
  have hF := (QPD3.kF_res T F γ L ω' μ' Q hA t).2
  intro Pc hPc
  rw [hF] at hPc ⊢
  have hPc' := hPc
  rw [(QPD3.fReg_res hA Q t).1] at hPc'
  obtain ⟨hPcH, hPQ⟩ := List.mem_filter.1 hPc'
  rw [decide_eq_true_iff] at hPQ
  obtain ⟨d, hd, hsub⟩ := I1Geom.guard_in_cell hAd t Pc hPcH
  refine ⟨d, ?_, hsub⟩
  rw [(QPD3.fReg_res hA Q t).2]
  exact List.mem_filter.2 ⟨hd, decide_eq_true (I1Geom.meets_of_sub_of_meets hsub hPQ)⟩

/-- **The guards of the committed cores lie in cells of the partition after the step.** -/
theorem zm_gcellN (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H) (t : ℕ) :
    ∀ Pc ∈ (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) (t + 1)).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆
        (I1OpStep.sPart L (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) (t + 1)).F).cell c' :=
  by
  have hc : ((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) (t + 1)).F).cells.Pairwise
      (fun c c' => ¬ c.Meets c') := by
    rw [(QPD3.kF_res T F γ L ω' μ' Q hA (t + 1)).2]
    exact QPD3.cells_res hA Q (t + 1)
  exact gcellP_of L (P := I1OpStep.sPart L _) (I1TAdm.partOK_partOf (L := L) _ hc).2
    (zm_guard_in_cell L ω' μ' Q hA (t + 1))
    (fun Pc hPc => (QPD3.reg_res T F γ L ω' μ' Q hA (t + 1)).K3 Pc hPc)

end RegN
end QRLE
