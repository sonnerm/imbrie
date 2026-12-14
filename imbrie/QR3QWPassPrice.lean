import imbrie.QR3QWPendingFoot
import imbrie.QPBXEncF
import imbrie.QPBXEncFChkFix
import imbrie.QPBXEncFRun
import imbrie.QPCodexCellRule
import imbrie.QPRaise

/-! Physical record-level floor at the current pass clock.  The charge uses
only the tracked sites of the full operator. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix MBL ImbrieModel PX.RS PX.RP QPBXEncF QPBXEncFChk QPRaise
open QPCodex.CellRule
namespace QR3P.PassPrice

variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {L : ℕ}
local notation "F" => QXFinal3.F3g Crec P q

/-- A carried pending record with a nonempty charge at this clock has the floor. -/
theorem stay_floor (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (s : ℕ)
    (R : PP.Reg) (t : Fin (births ((F).logAt γ ω L (s + 1))).length → unitaryGroup (Config L) ℂ)
    (a : (QUO2aRun.stepDataT ((F).Pr γ ω) (passZ F γ ω L s) R
      (births ((F).logAt γ ω L (s + 1))) t).Stay)
    (U : Finset ℤ)
    (hne : (runsMeet (newCells F γ ω L s)
      (sites L (U ∩ ndS ((passZ F γ ω L s).st.pend.entry a.1).op))).Nonempty) :
    ((F).Pr γ ω).b (passZ F γ ω L s).st.k ≤
      ((passZ F γ ω L s).st.pend.entry a.1).grade := by
  by_contra hn
  have hc : ¬ QCInv.Covered (passZ F γ ω L s) (births ((F).logAt γ ω L (s + 1))) a.1 := by
    apply (QCInv.stays_iff ((F).Pr γ ω) (Diag.spectral L) _ R _ a.1).1
    exact a.2
  have hl : QCInv.LowStay ((F).Pr γ ω) (passZ F γ ω L s)
      (births ((F).logAt γ ω L (s + 1))) a.1 := ⟨Nat.lt_of_not_ge hn, hc⟩
  exact Finset.not_nonempty_empty (QR3P.PendingFoot.pending_footprint_runs_empty hγ hω s a.1 hl U ▸ hne)

/-- The release rule itself gives the same floor. -/
theorem released_floor (s : ℕ) (R : PP.Reg)
    (t : Fin (births ((F).logAt γ ω L (s + 1))).length → unitaryGroup (Config L) ℂ)
    (a : (QUO2aRun.stepDataT ((F).Pr γ ω) (passZ F γ ω L s) R
      (births ((F).logAt γ ω L (s + 1))) t).Rel) :
    ((F).Pr γ ω).b (passZ F γ ω L s).st.k ≤
      ((passZ F γ ω L s).st.pend.entry a.1).grade := by
  have ha : (decide (((F).Pr γ ω).b (passZ F γ ω L s).st.k ≤
      ((passZ F γ ω L s).st.pend.entry a.1).grade) &&
      I1OpStep.sRet (passZ F γ ω L s) (births ((F).logAt γ ω L (s + 1)))
        ((passZ F γ ω L s).orig a.1)) = true := a.2.2
  rw [Bool.and_eq_true, decide_eq_true_eq] at ha
  exact ha.1

/-- Every ordinary record in the actual post-pass state has the floor. -/
theorem ordinary_floor (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (s : ℕ)
    (i : (passZ F γ ω L s).st.ord.idx) :
    ((F).Pr γ ω).b (passZ F γ ω L s).st.k ≤
      ((passZ F γ ω L s).st.ord.entry i).grade := by
  have h := QPCI.ord_floor (QXFinal.legal_X P.densityBound hγ) hω L s i
  rw [QPCI.passZ_k]
  exact h

/-- The actual safe strong-step data at pass clock `s`. -/
abbrev stepAt (s : ℕ) :=
  safeDataZ ((F).Pr γ ω) (F).par ((F).D L) ((F).gate γ ω L)
    ((F).runAt γ ω L s).1 ((F).runAt γ ω L s).2

/-- An unassigned, below-floor index in the actual strong step is a low stay. -/
theorem lowStay_of_actual_unassigned (hγ : (F).InRange γ) (hω : AJGood.UnitBox ω) (s : ℕ)
    (a : (passZ F γ ω L s).st.pend.idx)
    (ha : (stepAt (Crec := Crec) (P := P) (q := q) (γ := γ) (ω := ω) (L := L) s).asgQ a = none)
    (hg : ((passZ F γ ω L s).st.pend.entry a).grade <
      ((F).Pr γ ω).b (passZ F γ ω L s).st.k) :
    QCInv.LowStay ((F).Pr γ ω) (passZ F γ ω L s)
      (births ((F).logAt γ ω L (s + 1))) a := by
  have h := QXFinal.legal_X P.densityBound hγ
  have hS : Sched ((F).Pr γ ω) (F).par := PX.SJ.withRq_sched (F).bp ((F).P γ) ω 0 h.sched
  have hI := QPCI.passZ_interWF h hω L s
  have hp := QPCI.passZ_pendInter h hω L s
  have hR := (QPFacts.run_inv h hω L s).2.1
  have hgate := rule_isGated_Z ((F).D L) ((F).gate γ ω L) hS hI hp hR
  rw [stepAt, safeDataZ_eq _ _ _ _ _ _ hgate] at ha
  have ha' : (I1OpStep.stepData ((F).Pr γ ω) ((F).D L) (passZ F γ ω L s)
      (regG ((F).Pr γ ω) (F).par ((F).gate γ ω L) (gpassZ ((F).Pr γ ω))
        ((F).runAt γ ω L s).1 ((F).runAt γ ω L s).2)
      (births ((F).logAt γ ω L (s + 1)))).asgQ a = none := ha
  exact ⟨hg, fun hc => (QCInv.asgQ_none_iff _ _ _ _ _ a).1 ha' ⟨hg, hc⟩⟩

end QR3P.PassPrice
