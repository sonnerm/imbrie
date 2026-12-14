import imbrie.QAGaugeFloor
import imbrie.QUO2aRun
import imbrie.I1RLDefs
import imbrie.I1OpStep
import imbrie.QFEcFrz
import imbrie.QRS4CStep

/-! # Entry bound with the floor and gap discharged on the tested births

The bound below requires a mass estimate for each entry, including
pointwise upper envelopes for its assigned old tables. The distances
are measured to the clipped guard, with no reach allowance for the
individual pending records. Untested births need no global floor
inequality.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix PX.PW QUO2aRun I1RLDefs I1OpStep

namespace QAGauge

section Entry
private theorem sum_le_on_equal {ι : Type} {s s' : Finset ι} {f g : ι → ℝ}
    (h : s = s') (hle : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s', g i := by
  rw [← h]
  exact Finset.sum_le_sum hle

open QFEcFrz QRS4C
variable {L : ℕ} (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)

/-- The mass counts only records actually assigned to this table. -/
def mass (τ : TIx L bs) (m : Z.st.aIdx → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => (stepDataT P Z R' bs tr).asgA i = some τ),
    (if (Z.st.atom i).IsTable then |m i| else |(Z.st.atom i).weight|) +
  ∑ q ∈ stockC P Z R' bs tr τ, |(Z.st.pend.entry q).weight|

/-- A local version of the additive estimate. The mass envelope on old
tables is needed only for the ones assigned here. -/
theorem ledgNext_local {κ : Type} {W ε us : ℝ} {φ : κ → Fin L → ℝ} {k : κ}
    {tb : κ → Z.st.aIdx → ℝ} {τ : TIx L bs} {m : Z.st.aIdx → ℝ}
    (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    (hf : FloorAt P Z R' bs tr cn τ)
    (hm : ∀ i, (stepDataT P Z R' bs tr).asgA i = some τ → (Z.st.atom i).IsTable →
      tb k i ≤ QPS2.env W ε us (m i) 0 0 (sFloor (φ k) (aSupp Z i))) :
    ledgNext P Z R' bs tr cn W ε us φ (stockC P Z R' bs tr) tb k (.inr τ) ≤
      QPS2.env W ε us (mass P Z R' bs tr τ m) 0 0
        (sFloor (φ k) (aSupp (outR (stepDataT P Z R' bs tr) cn) (.inr τ))) := by
  have hn : 0 ≤ mass P Z R' bs tr τ m := add_nonneg
    (Finset.sum_nonneg fun _ _ => by split <;> exact abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [env_lin,abs_of_nonneg hn,mass,add_mul,Finset.sum_mul,Finset.sum_mul]
  refine add_le_add ?_ ?_
  · refine sum_le_on_equal ?_ ?_
    · ext j
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨_,hh⟩ <;> exact ⟨Finset.mem_univ _,hh⟩
    intro i hi
    have he := (Finset.mem_filter.1 hi).2
    obtain ⟨hne,hsub⟩ := hf.1 i he
    have hfloor := sFloor_anti (φ k) hsub (fun h => (hne.ne_empty h).elim)
    by_cases ht : (Z.st.atom i).IsTable
    · rw [aBd_tab ht,ite_eq_left ht,← env_lin]
      exact (hm i he ht).trans (env_anti hW hε.le hε1 hus 0 0 hfloor)
    · rw [aBd_ntab ht,ite_eq_right ht,← env_lin]
      exact env_le_flat hW hε.le hε1 hus _ hfloor
  · apply Finset.sum_le_sum
    intro q hq
    rw [← env_lin]
    exact env_le_flat hW hε.le hε1 hus _ (sFloor_le _ ((hf.2 q hq).1 (anchor_mem_pSupp Z q)))

end Entry

end QAGauge
