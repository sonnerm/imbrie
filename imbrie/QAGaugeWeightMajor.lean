import imbrie.QAGaugeWeightCost
import imbrie.QAGaugeWindowMajor

/-! # Norms of new tables and the cumulative mass bound -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW

namespace QAGauge.Budget

variable {L : ℕ} {V U : Finset (Fin L)} {ε : ℝ} {Y : GState L} {ω : Disorder}

def opNorm (Y : GState L) (i : Y.st.aIdx) := ‖(Y.st.atom i).op‖

theorem canon_norm {U : Finset (Fin L)} {X : Op L}
    (hH : ∀ e, (BHFibers.slice U X e).IsHermitian) :
    ‖QUO2aRun.canonTab U X‖ ≤ ‖X‖ := by
  have hh : ∀ e, (BHFibers.slice U (0 : Op L) e).IsHermitian :=
    fun e => (Matrix.isHermitian_zero (n := Config L) (α := ℂ)).submatrix _
  have hf : BHFibers.flips (0 : Op L) ⊆ U := by simp [BHFibers.flips]
  have h := QUNv.canonTab_sub_le hh hH
  rw [← QUO2aRun.conj_canonTab U 0 hf hh,mul_zero,zero_mul,sub_zero,sub_zero] at h
  exact h

theorem op_le (hm : Major V Y ε) (hb : I1RLRun.BareOK ω 0 Y) (hu : AJGood.UnitBox ω)
    (he : 0 ≤ ε) (i : Y.st.aIdx) (hi : I1RLDefs.aSupp Y i ⊆ V) :
    ‖(Y.st.atom i).op‖ ≤ aCost 1 ε Y (opNorm Y) i := by
  unfold aCost
  split
  · exact le_abs_self _
  next ht =>
    rw [mul_one]
    cases hk : (Y.st.atom i).kind with
    | bare s =>
      rw [hb i _ hk,Atom.weight,Atom.grade,hk]
      simpa using PX.norm_bareTerm_le ω 0 hu s
    | table B r => exact (ht ⟨_,_,hk⟩).elim
    | pos p x α I =>
      refine (hm.positive i ⟨_,_,_,_,hk⟩ (Finset.subset_union_left.trans hi)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (by linarith) _) (abs_nonneg _)

section Step

variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : I1OpStep.TIx L bs → Bool)
local notation "Δ" => QUO2aRun.stepDataT P Z R' bs tr
local notation "X" => QUO2aRun.outR Δ cn

theorem op_step (hm : Major V Z ε) (hb : I1RLRun.BareOK ω 0 Z) (hu : AJGood.UnitBox ω)
    (he : 0 ≤ ε) (ha : QFEcFrz.AsgFin P Z R' bs tr)
    (hH : ∀ τ : I1OpStep.TIx L bs, cn τ = true → ∀ c, (BHFibers.slice ((Δ).tCore τ) ((Δ).Atab τ) c).IsHermitian)
    (hf : ∀ τ : I1OpStep.TIx L bs, I1RLDefs.aSupp X (.inr τ) ⊆ V → FloorAt P Z R' bs tr cn τ) :
    Step P Z R' bs tr cn V 1 ε (opNorm Z) (opNorm X) := by
  refine ⟨fun _ => le_rfl,?_⟩
  intro τ hτ
  unfold opNorm
  rw [abs_of_nonneg (norm_nonneg _)]
  refine le_trans (b := ‖(Δ).Atab τ‖) ?_ ?_
  · change ‖(QUO2aRun.outAtom Δ cn (.inr τ)).op‖ ≤ _
    cases hx : cn τ with
    | true =>
      rw [QUNv.op_outAtom_canon Δ cn τ hx]
      exact canon_norm (hH τ hx)
    | false =>
      rw [QUNv.op_outAtom_run Δ cn τ hx]
      exact PX.norm_unitary_conj (Δ).Tall _
  unfold StrongData.Atab
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ?_)
  · refine le_trans (b := ∑ i ∈ Finset.univ.filter (fun i => (Δ).asgA i = some τ), ‖(Z.st.atom i).op‖) ?_ ?_
    · refine le_of_eq (Finset.sum_congr ?_ (fun _ _ => rfl))
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    exact Finset.sum_le_sum fun i hi =>
      op_le hm hb hu he i (((hf τ hτ).1 i (Finset.mem_filter.1 hi).2).2.trans hτ)
  have hq : QUP4Step.pendSum Δ τ = ∑ q ∈ QFEcFrz.stockC P Z R' bs tr τ,
      if (Δ).asgQ q = some τ then (Z.st.pend.entry q).op else 0 := by
    have h0 : QUP4Step.pendSum Δ τ = ∑' q : Z.st.pend.idx,
        if (Δ).asgQ q = some τ then (Z.st.pend.entry q).op else 0 := by
      unfold QUP4Step.pendSum
      refine tsum_congr fun q => ?_
      by_cases hq : (Δ).asgQ q = some τ
      · exact (QUNear.ite_pos' hq).trans (QUNear.ite_pos' hq).symm
      · exact (QUNear.ite_neg' hq).trans (QUNear.ite_neg' hq).symm
    rw [h0]
    exact tsum_eq_sum fun q hq => QUNear.ite_neg' fun h => hq (QFEcFrz.cover_stockC P Z R' bs tr ha τ q h)
  change ‖QUP4Step.pendSum Δ τ‖ ≤ _
  rw [hq]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hp := hm.pend q (((hf τ hτ).2 q hq).1.trans hτ)
    rw [pCost,mul_one]
    split
    · exact hp
    · rw [norm_zero]; exact (norm_nonneg _).trans hp

end Step

end QAGauge.Budget
