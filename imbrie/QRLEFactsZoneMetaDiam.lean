import imbrie.QRLEFactsZoneMetaReg
import imbrie.QPRun
import imbrie.QPT2CatDef

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun

namespace QRLE
open QPT2Cat

section Diam
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist}
  (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (Q : PP.Iv)

/-- **The cells of the class run at clock `t` span at most `cellB F t` sites beyond one** (stored cells are
guards of earlier births; free cells are single sites). -/
theorem zm_cellD (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a) (t : ℕ) :
    ∀ c, ∀ a ∈ (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.part.cell c,
      ∀ b ∈ (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.part.cell c,
        b.val ≤ a.val + QUZi.cellB F t := by
  by_cases h0 : t = 0
  · subst h0
    refine QUZi.cellD_of_pcoh (QPD3.pcoh_res T F γ L ω' μ' Q hA 0) fun d hd => ?_
    exact absurd hd (by simp [QPD3.RC, FC.wRunC, I1WRun.wStart, I1OpStep.cc, I1Geom.reg0])
  · have e1 : QUZi.cellB F t = (PX.FH.FPar.ofReg F.par).gl ((PX.FH.FPar.ofReg F.par).a t) := by
      unfold QUZi.cellB
      simp only [h0, ↓reduceIte]
      rfl
    rw [e1]
    refine QUZi.cellD_of_pcoh (QPD3.pcoh_res T F γ L ω' μ' Q hA t) fun d hd => ?_
    have hd' : d ∈ (PX.FH.fRegFrom (PX.FH.FPar.ofReg F.par).a PX.FH.CC.empty
        (PX.FH.Hist.restrict Q H) t).cells := by
      have e2 : (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).F.cells =
          (I1Geom.fReg F.par (PX.FH.Hist.restrict Q H) t).cells := by
        rw [(QPD3.kF_res T F γ L ω' μ' Q hA t).2]
      have e3 : (I1Geom.fReg F.par (PX.FH.Hist.restrict Q H) t).cells =
          (PX.FH.fRegFrom (PX.FH.FPar.ofReg F.par).a PX.FH.CC.empty (PX.FH.Hist.restrict Q H) t).cells := by
        rw [I1Geom.fReg_eq_toReg]
        rfl
      rw [← e3, ← e2]
      exact hd
    exact (QULt.cellLen_cls hA hamono Q t d hd').trans (Nat.le_succ _)

/-- **The selected-record diameter of the class run** (Lemma N, `QUZi.sel_diam`): `diam ≤ C_ph · grade − 1`,
and the grade is `< a_{t+2}`. -/
theorem zm_selD (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H) (t : ℕ)
    (Cph : ℝ) (hCph : 4 / 3 * ((PP.sCells : ℝ) + F.par.G / F.par.qm) ≤ Cph)
    {i : (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.ord.idx}
    (hi : i ∈ Weak.sel (wpar T F γ ω').P (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st) :
    ((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.ord.entry i).grade < F.par.a (t + 2) ∧
    ∀ a ∈ (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.part.phys
        ((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.ord.entry i).book,
      ∀ b ∈ (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.part.phys
        ((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.ord.entry i).book,
      (b.val : ℝ) + 1 ≤ a.val + Cph *
        ((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.ord.entry i).grade := by
  have hM := QPD3.runM_res T F γ L ω' μ' Q hL hA t
  have hWF : PP.WFReg F.par t (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).F := by
    rw [hM.F]
    exact QUSw.wfReg_restrict (QPD3.adm_res hA) Q t
  have hk : (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.k = t + 1 := hM.k
  have ha : (wpar T F γ ω').P.a (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.k =
      F.par.a (t + 1) := by
    rw [hk]; exact hL.sched.a (t + 1)
  refine ⟨?_, QUZi.sel_diam hWF hM.pcoh hM.roster.st ha hL.sched.s Cph hCph hi⟩
  have hb := (WeakA.mem_selSet_of_mem_sel _ hi).2
  have e1 : (wpar T F γ ω').P.b (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.k =
      F.par.a (t + 2) := by
    show (wpar T F γ ω').P.a ((QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) t).Y.st.k + 1) = _
    rw [hk]; exact hL.sched.a (t + 2)
  rw [e1] at hb
  exact hb

end Diam
end QRLE
