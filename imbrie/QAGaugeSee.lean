import imbrie.QAGaugeCore
import imbrie.QPFRow
import imbrie.QPRLV2Row

/-! # Which atoms can contribute to the frozen readout?

At the reference sample the frozen frame agrees with the rule at
each clock. Every atom is supported on its booking. In the other copy
only a relative support statement on the changed sites is needed.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX

namespace QAGauge
open QPFRow QPRLV2Row

section Base

variable {ρ : FormalRow} {x : ρ.κ → ℝ}

theorem base_eq_own (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (h : QRD7.LocRunHypG ρ x) {k : ℕ} (hk : k ≤ ρ.clock) :
    runG ρ (QUO2aRun.frzProv (QFEgNeed.baseFr (QRRA.routeAC ρ) x)) (QUO2aRun.modeOf ρ.tst) x k =
      FC.wRunC ρ.par' (W ρ x) (ρ.F.D ρ.L) (ρ.emb x) 0 (start ρ x) I1Geom.reg0 ρ.hist k := by
  have hCan : QPGauge.Canon (ρ.F.D ρ.L) := by rw [hD]; exact QPDFull.Dfull_canon _
  have htc : ∀ j < k, QRD7.TabCanonG ρ (QUO2aRun.modeOf ρ.tst) x j :=
    fun _ hj => QRRA.tabCanonG_of_loc ρ hD _ _ h (hj.trans_le hk)
  rw [← runG_own ρ x k]
  refine QRRA.wRunR_mode_congr ρ.par' (W ρ x) _ _ _ _ _ k (fun j hj q _ => ?_) (fun j hj τ hτ => ?_)
  · exact base_frame ρ hCan (x := x) (j := j) (fun m hm => htc m (hm.trans hj)) q
  · have hT : ρ.tst (j, (I1OpRun.birthsAt ρ.hist j).get τ.1) := by
      by_contra hn
      exact hτ (decide_eq_false hn)
    exact htc j hj τ (decide_eq_true hT)

end Base

section See
variable {L : ℕ} {h : QPT2Cat.KRow}

def affectedSites (L : ℕ) (h : QPT2Cat.KRow) : Finset (Fin L) :=
  Finset.univ.filter fun i => (i.val : ℤ) ∈ QPBXTCCert.act h

theorem affected_win : affectedSites L h ⊆ winSites L h.I := by
  intro i hi
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,(Finset.mem_filter.1 (Finset.mem_filter.1 hi).2).2⟩

end See
end QAGauge
