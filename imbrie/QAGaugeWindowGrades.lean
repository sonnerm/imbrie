import imbrie.QRS5PReg
import imbrie.QUP3Step
import imbrie.QCInv
import imbrie.QUGCeJ4
import imbrie.QULhMeta
import imbrie.QFInrRegDef
import imbrie.QUO2aRun

/-! Grade floors for provider runs, adapted from AstraGrade. In the geometric
row the restricted history supplies disjointness at each interior clock. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.FC QUO2aRun

namespace QAGauge

variable {L : ℕ}

/-- The ordinary ledger after a provider step has the next clock's floor. -/
theorem ordGe_step (P : Params) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List Trip) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (m : Fin bs.length → Bool) (h : QCInv.OrdGe Z.st (P.b Z.st.k)) :
    QCInv.OrdGe (opStepT P c Z F bs t m).1.st (P.b Z.st.k) := by
  rintro (i | q)
  · exact h i
  · have hq : (decide (P.b Z.st.k ≤ (Z.st.pend.entry q.1).grade) &&
        I1OpStep.sRet Z bs (Z.orig q.1)) = true := q.2.2
    rw [Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.1

/-- Positive atoms retained at a provider step keep their grades in either table mode. -/
theorem posLt_out {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool)
    {m : ℕ} (h : QUGCeJ4.PosLt Z m) : QUGCeJ4.PosLt (outR g cn) m := by
  rintro (j | τ) p x α I0 hk
  · exact h j.1 p x α I0 hk
  · change (outAtom g cn (.inr τ)).kind = .pos p x α I0 at hk
    rcases hm : cn τ with _ | _
    · rw [QUP3.outAtom_inr_false g cn τ hm] at hk
      cases hk
    · rw [QUP3.outAtom_inr_true g cn τ hm] at hk
      cases hk

/-- The grade invariant carries through a provider run at every clock with a finite selection window. -/
theorem wRunR_grades (par : I1FRun.Params) (W : I1WRun.WPar) (R : Prov L) (cn : TabMode)
    (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)
    (hP : W.P.Valid) (h0 : J4 W.P Y0.st) (N : ℕ)
    (hfin : ∀ j < N, I1RPAcc.SelFin W.P (wRunR par W R cn ω o Y0 F0 H j).Y) :
    ∀ j ≤ N, J4 W.P (wRunR par W R cn ω o Y0 F0 H j).Y.st := by
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    let x := wRunR par W R cn ω o Y0 F0 H j
    have h := ih (Nat.le_of_succ_le hj)
    have ho : QCInv.OrdGe (wPassC par W x).st (W.P.b x.Y.st.k) :=
      QCInv.ordGe_cpassC W.P hP x.Y _ _ h.ord (hfin j hj)
    have hp : QUGCeJ4.PosLt (wPassC par W x) (W.P.b x.Y.st.k) :=
      QUGCeJ4.posJ4_cpassC W.P x.Y _ _ h.pos (hP.a_mono (Nat.lt_succ_self _)).le
    let bs := I1OpRun.birthsAt H j
    exact ⟨ordGe_step W.P (cfg W.par x.Y.st.k) (wPassC par W x) x.F bs
      (fun i => R j (bs.get i) (wPassC par W x)) (fun i => cn j (bs.get i)) ho, posLt_out _ _ hp⟩

section Row
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- The grade invariant of the masked prefix only reads its roster. -/
theorem start_grades (hL : LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (ω' : Disorder) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L) :
    J4 (F.Pr γ ω') (fstartY (F.Pr γ ω') (F.n γ) μ ω o L plus).st := by
  let ω₀ := LR.omegaOfMask μ
  have hm : SB.mask (F.n γ) ω₀ = μ := LR.mask_omegaOfMask (F.n γ) hL.tau_pos hL.tau_le μ
  have hY := QULh.hypY_withRq' F.bp ω' 0 (hL.hypY (LR.omegaOfMask_unit μ))
  have h4 := I1YInvA.y_j4 (o := o) (L := L) (plus := plus) hY.hyp
  rw [← FC.startStYm_mask, hm] at h4
  refine ⟨fun i => ?_, fun j p x α I0 hk => ?_⟩
  · have ho : (F.Pr γ ω').a 1 ≤ (I1ZDefs.ordRT _ i.1).deg := h4.ord i
    exact ho
  · have hk' : I1YDefs.kindY _ j = .pos p x α I0 := hk
    have hp : p < (F.Pr γ ω').a 1 := h4.pos j p x α I0 hk'
    exact hp

theorem reg_disjoint {ρ : QPFRow.FormalRow} {x : ρ.κ → ℝ} {j N : ℕ}
    (r : QFInrRegDef.RowRegII ρ x N) (R : Prov ρ.L) (cn : TabMode) (hj : j < N) :
    I1TCover.RegDisj (QPFRow.runG ρ R cn x j).F := by
  have hM := QRS5P.runMR_of_reg (par := ρ.par') (W := QPFRow.W ρ x) (R := R) (cn := cn)
    (ω := ρ.emb x) (o := 0) (ρ.F.D ρ.L) r.valid r.start r.hs r.hA N r.hfd r.hck j hj.le
  have hF : (QPFRow.runG ρ R cn x j).F = I1Geom.fReg ρ.F.par ρ.hist j := hM.F
  rw [hF]
  exact (r.hck j hj).regDisj

end Row

end QAGauge
