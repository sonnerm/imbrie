import imbrie.QAGaugeWindowStep

/-! # A local strong step with two different diagonalizing rotations -/


set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX PX.PW Matrix

namespace QAProtected

namespace Prices

open QAGauge

variable {L : ℕ} {κ : Type} {Z Z' : GState L} {W ε us : ℝ}
  {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {tb : κ → Z.st.aIdx → ℝ}
  {K U : Finset (Fin L)} {e : I1RLDefs.LocIso (QUNear.UL L) Z Z'}
  {P P' : Params} (R : PP.Reg) (bs : List QUO2aRun.Trip) (tr tr' : Fin bs.length → unitaryGroup (Config L) ℂ)

local notation "X" => QUO2aRun.stepDataT P Z R bs tr
local notation "Y" => QUO2aRun.stepDataT P' Z' R bs tr'
local notation "Sq" => QFEcFrz.stockC P Z R bs tr
local notation "cn₀" => (fun _ : I1OpStep.TIx L bs => false)
local notation "nextBook" => QFEcFrz.ledgNext P Z R bs tr cn₀ W ε us φ Sq tb

variable (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty)


def swung (T T' : unitaryGroup (Config L) ℂ) (M M' : Op L) : ℝ :=
  ‖T'.val * M' * star T'.val - T.val * M * star T.val‖

structure Rotated (P P' : Params) (R : PP.Reg) (bs : List QUO2aRun.Trip)
    (tr tr' : Fin bs.length → unitaryGroup (Config L) ℂ)
    (K : Finset (Fin L)) (W ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    {Z Z' : GState L} (e : I1RLDefs.LocIso (QUNear.UL L) Z Z') (hne : ∀ q, (Z.ori q).I.Nonempty)
    (hne' : ∀ q, (Z'.ori q).I.Nonempty) : Prop where
  ordinary : ∀ i, I1RLDefs.oSupp Z i ⊆ K →
    swung (QUO2aRun.stepDataT P Z R bs tr).Tall (QUO2aRun.stepDataT P' Z' R bs tr').Tall
      (Z.st.ord.entry i).op (Z'.st.ord.entry (QUNear.eoU e i)).op ≤
      ∑ c ∈ S, QPS2.env W ε us (Z.st.ord.entry i).weight (Z.st.ord.entry i).grade 0
        (φ c (Z.st.ord.entry i).anchor) * dv c
  pending : ∀ q, (QUO2aRun.stepDataT P Z R bs tr).asgQ q = none → I1RLDefs.pSupp Z q ⊆ K →
    swung (QUO2aRun.stepDataT P Z R bs tr).Tall (QUO2aRun.stepDataT P' Z' R bs tr').Tall
      (Z.st.pend.entry q).op (Z'.st.pend.entry (QUNear.epU e hne hne' q)).op ≤
      Track.waiting Z W ε us S φ dv q

theorem monitor_strong (hm : I1QNat.SameMeta P P')
    (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) (hd : ∀ c, 0 ≤ dv c)
    (hH : I1WHerm.HermSt Z.st) (hH' : I1WHerm.HermSt Z'.st)
    (hc : ∀ τ, QRRA.TabIsCanon P Z R bs tr τ)
    (hc' : ∀ τ, QRRA.TabIsCanon P' Z' R bs tr' τ)
    (hAsc : QFEcFrz.AsgFin P Z R bs tr) (hK : K ⊆ U) (ha : AssignedIn P Z R bs tr cn₀ K U)
    (hP2 : PW.P2 Z) (hbb : ∀ q, (Z.st.pend.entry q).book ⊆ (Z.st.pend.entry q).base)
    (h : Monitor U W ε us S φ dv tb e)
    (hv : Rotated P P' R bs tr tr' K W ε us S φ dv e hne hne') :
    Monitor K W ε us S φ dv nextBook (QUNear.stepIsoU hm e hne hne' R bs tr tr' cn₀) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro (i|τ) hi
    · have hu := (QRS4C.aSupp_out_inl (cn := cn₀) i).1.trans (hi.trans hK)
      refine (h.atom i.1 hu).trans (Finset.sum_le_sum fun c hc => ?_)
      exact mul_le_mul_of_nonneg_right (QFEcFrz.aBd_carry P Z R bs tr cn₀ hW hε hε1 hus φ
        (QFEcFrz.carry_ledgNext P Z R bs tr cn₀ W ε us S φ Sq tb) hc i) (hd c)
    · change ‖(Y).Ftab τ - (X).Ftab τ‖ ≤ _
      rw [hc' τ,hc τ]
      have hat := QUNv.atab_sub_le hm e hne hne' R bs tr tr'
        (ηa := (fun j => ‖(Z'.st.atom (QUNear.eaU e j)).op - (Z.st.atom j).op‖)) (fun _ => le_rfl)
        (ηp := (fun q => ‖(Z'.st.pend.entry (QUNear.epU e hne hne' q)).op - (Z.st.pend.entry q).op‖))
        (fun _ => le_rfl) Sq (QFEcFrz.cover_stockC P Z R bs tr hAsc) τ
      refine (QUNv.canonTab_sub_le (QRRA.atab_slice_herm P Z R bs tr hH τ)
        (QRRA.atab_slice_herm P' Z' R bs tr' hH' τ)).trans (hat.trans ?_)
      have hh := h.toObserve.table R bs tr cn₀ hne hne' τ (ha τ hi)
      simp only [QUNv.tabB,mul_zero,ite_self,add_zero] at hh
      exact hh
  · intro q hq
    exact hv.pending q.1.1 q.1.2.1 ((I1RLStepIso.pSupp_sub_newP (FH.Reg.cc R) Z q.1.1).trans hq)
  · rintro (i|q) ho
    · exact hv.ordinary i ((I1RLStepIso.oSupp_sub_newO (FH.Reg.cc R) Z i).trans ho)
    · exact hv.pending q.1 q.2.1 (I1RLStepIso.pSub_of_newR (x := FH.Reg.cc R) hP2 hbb q.1 ho).1

end Prices
end QAProtected
