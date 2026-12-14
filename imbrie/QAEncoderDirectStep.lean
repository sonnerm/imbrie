import imbrie.QAGaugePinchStep
import imbrie.QAGaugePinchZone
import imbrie.QAGaugeBirthND

/-! # The block comparison on histories having different rotation providers -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix PX PX.PW PX.RS
namespace QAAligned
open QAGauge.Track
variable {L : ℕ} {Z Z' : GState L} {P P' : Params} {V G : Finset (Fin L)} {D : ℝ}

section Step
variable (E : I1RLDefs.LocIso (QUNear.UL L) Z Z') (R : PP.Reg) (bs : List QUO2aRun.Trip)
  (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)
local notation "X" => QUO2aRun.stepDataT P Z R bs t
local notation "Y" => QUO2aRun.stepDataT P' Z' R bs t'

theorem assigned_shift (τ : I1OpStep.TIx L bs) (f : Z.st.aIdx → Config L → ℝ) (p : Z.st.aIdx → ℝ)
    (h : ∀ i ∈ QAGauge.assignedTo X τ, BlockCost G (Z.st.atom i).op
      (Z'.st.atom (QUNear.eaU E i)).op (f i) (p i)) :
    BlockCost G ((X).Atab τ) ((Y).Atab τ) (∑ i ∈ QAGauge.assignedTo X τ, f i)
      ((∑ i ∈ QAGauge.assignedTo X τ, p i) + ‖QUP4Step.pendSum Y τ - QUP4Step.pendSum X τ‖) := by
  have hy : (Y).Atab τ =
      QUP4Mat.asum (X).asgA (fun i => (Z'.st.atom (QUNear.eaU E i)).op) (QUP4Step.pendSum Y) τ :=
    (QUP4Step.atab_eq Y τ).trans
      (QUP4Step.asum_equiv (QUNear.eaU E) (Equiv.refl (X).tIdx) (X).asgA (Y).asgA
        (fun j => by
          refine (QUNear.asgA_eq (P := P) (P' := P') E R bs t t' j).trans ?_
          cases (X).asgA j <;> rfl)
        (fun j' => (Z'.st.atom j').op) (QUP4Step.pendSum Y) τ)
  have hx : (X).Atab τ = QUP4Mat.asum (X).asgA (fun i => (Z.st.atom i).op) (QUP4Step.pendSum X) τ := rfl
  rw [hy,hx]
  exact asum_block (X).asgA τ (fun i => (Z.st.atom i).op) (fun i => (Z'.st.atom (QUNear.eaU E i)).op)
    (QUP4Step.pendSum X) (QUP4Step.pendSum Y) (QAGauge.assignedTo X τ) (QAGauge.assignedTo_iff X τ) f p h

theorem partial_step (hm : I1QNat.SameMeta P P') (hne : ∀ q, (Z.ori q).I.Nonempty)
    (hne' : ∀ q, (Z'.ori q).I.Nonempty)
    (cn : I1OpStep.TIx L bs → Bool) (a : QAGauge.Track Z) (b : I1OpStep.TIx L bs → Prop)
    (hx : Narrow P Z bs V) (hy : Narrow P' Z' bs V)
    (hz : cn = fun _ => false)
    (hA : ∀ τ, QRRA.TabIsCanon P Z R bs t τ)
    (hA' : ∀ τ, QRRA.TabIsCanon P' Z' R bs t' τ)
    (hvis : ∀ τ, b τ → clip L (I1OpStep.tB τ) ⊆ G ∧ clip L (I1VCompose.tS τ) ⊆ V)
    (ha : a.NonPos) (hf : Fits a X b)
    (η : Z.st.aIdx → ℝ)
    (h : ∀ i, (Z.st.atom i).IsPos → ‖(Z'.st.atom (QUNear.eaU E i)).op - (Z.st.atom i).op‖ ≤ η i)
    (hc : PartialCost G a E D) :
    PartialCost G (a.next X cn b) (QUNear.stepIsoU hm E hne hne' R bs t t' cn)
      (D + ∑ τ, if b τ then (∑ i ∈ QAGauge.assignedTo X τ, contact G Z η i) +
        ‖QUP4Step.pendSum Y τ - QUP4Step.pendSum X τ‖ else 0) := by
  obtain ⟨p,hp,hc,hd⟩ := hc
  refine PartialCost.next X cn b _ p _ hp hd (fun i hi => hc i.1 hi) ?_
  intro τ hb
  obtain ⟨hq,hs⟩ := hvis τ hb
  subst cn
  change BlockCost G ((X).Ftab τ) ((Y).Ftab τ) _ _
  rw [hA τ,hA' τ]
  refine BlockCost.canon ?_ hq (hf.off τ hb τ) (QRRA.atab_slice_herm P Z R bs t hx.herm τ)
    (QRRA.atab_slice_herm P' Z' R bs t' hy.herm τ)
  rw [← add_assoc,← Finset.sum_add_distrib]
  refine assigned_shift E R bs t t' τ a.piece _ (fun i hi => ?_)
  by_cases hm : a.pick i
  · have hn : ¬ ((Z.st.atom i).IsPos ∧ ¬ Disjoint (I1RLDefs.kindSupp (Z.st.atom i).kind) G) :=
      fun h => ha i hm h.1
    rw [piece,ite_eq_left hm,contact,ite_eq_right hn,add_zero]
    exact hc i hm
  · have hpos := (hf.assigned τ hb i hi).resolve_left hm
    rw [piece,ite_eq_right hm]
    refine BlockCost.mono ?_ (le_add_of_nonneg_left (hp i))
    unfold contact
    split
    · exact BlockCost.zero (h i hpos)
    next hn =>
      exact silent E hx hy hs (QAGauge.assigned_A ((QAGauge.assignedTo_iff _ _ _).1 hi)) hpos
        (Classical.byContradiction fun hh => hn ⟨hpos,hh⟩)

end Step
end QAAligned
