import imbrie.QAGaugeWindowStep
import imbrie.QFEcR5

/-! # Clock-dependent rates and rate ledger

A pass can spend part of the available rate or raise the prefactor.
The strong step charges the pass's output rate to each new table.
-/

set_option autoImplicit false
noncomputable section
open PX.PW QFEcR5
namespace QAGauge

variable {L : ℕ} {κ : Type} {Wc ε us : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}

theorem Monitor.transfer {Z Z' : GState L} {K : Finset (Fin L)}
    {tb tb' : κ → Z.st.aIdx → ℝ} {E : I1RLDefs.LocIso (QUNear.UL L) Z Z'}
    {W r : ℝ} (hW : 0 ≤ W) (hWt : W ≤ Wc) (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : us ≤ r)
    (hd : ∀ c, 0 ≤ dv c) (ht : ∀ c i, tb c i ≤ tb' c i)
    (h : Monitor K W ε r S φ dv tb E) : Monitor K Wc ε us S φ dv tb' E := by
  refine ⟨⟨fun i hi => (h.atom i hi).trans ?_,fun q hq => (h.pend q hq).trans ?_⟩,
    fun i hi => (h.ord i hi).trans ?_⟩
  · exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
      (aBd_rate_mono hW hWt hε hε1 hr φ Z (fun _ => ht c i)) (hd c)
  · exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
      (env_rate_mono hW hWt hε hε1 hr _ _ _ _) (hd c)
  · exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
      (env_rate_mono hW hWt hε hε1 hr _ _ _ _) (hd c)

def rateLedger (T : QUNv.TwoRun L) (A r : ℕ → ℝ) (ε : ℝ) (φ : κ → Fin L → ℝ) : QFEcFrz.TLedg T κ :=
  ledCR T (fun j => A (j+1)) (fun j => r (j+1)) ε φ

end QAGauge
