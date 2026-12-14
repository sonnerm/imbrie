import imbrie.QAEncoderProtectedStrong
import imbrie.QPS2JLoc

/-! # Local rotation loss, using support of only the first summand -/


set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX PX.PW Matrix QPS2

namespace QAProtected

namespace Prices

variable {L : ℕ} {Z Z' : GState L}
  {P P' : Params} (R : PP.Reg) (bs : List QUO2aRun.Trip) (tr tr' : Fin bs.length → unitaryGroup (Config L) ℂ)

local notation "X" => QUO2aRun.stepDataT P Z R bs tr
local notation "Y" => QUO2aRun.stepDataT P' Z' R bs tr'


theorem swing_split (T T' : unitaryGroup (Config L) ℂ) (M M' : Op L) :
    swung T T' M M' ≤ ‖M' - M‖ + swung T T' M M := by
  unfold swung
  exact (norm_sub_le_norm_sub_add_norm_sub _ (T'.val * M * star T'.val) _).trans
    (add_le_add (QUP4Mat.conj_sub_le T'.2 _ _) le_rfl)

theorem swing_local {D : Finset (Fin L)} {M M' : Op L}
    (hM : MFI.SupportedOn D M)
    (ht : ∀ τ : I1OpStep.TIx L bs, MFI.SupportedOn ((I1OpStep.sPart L R).cell (I1OpStep.sCell R bs τ)) (tr τ.1 : Op L))
    (ht' : ∀ τ : I1OpStep.TIx L bs, MFI.SupportedOn ((I1OpStep.sPart L R).cell (I1OpStep.sCell R bs τ)) (tr' τ.1 : Op L)) :
    swung (X).Tall (Y).Tall M M' ≤ ‖M'-M‖ +
      2 * ‖M‖ * ∑ i ∈ bOf R bs (nearCells R D), ‖(tr' i).val - (tr i).val‖ := by
  refine (swing_split _ _ _ _).trans (add_le_add le_rfl ?_)
  have hh := locConjB_of_supp (P := P) (P' := P') (Z := Z) (Z' := Z') R bs tr tr' D
    (le_refl _) ht ht' hM hM
  unfold LocConjB at hh
  rw [sub_self,norm_zero,zero_add] at hh
  exact hh

theorem near_card (D : Finset (Fin L)) :
    (nearCells R D).card ≤ D.card := by
  refine (Finset.card_le_card (t := D.image (I1OpStep.sPart L R).cellOf) ?_).trans Finset.card_image_le
  intro i hi
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
  exact Finset.mem_image.mpr ⟨x,hx',(I1OpStep.sPart L R).cellOf_eq hx⟩

theorem near_events (D : Finset (Fin L)) (hi : Function.Injective (I1OpStep.sCell (L := L) R bs)) :
    (bOf R bs (nearCells R D)).card ≤ D.card := by
  refine Finset.card_image_le.trans (le_trans ?_ (near_card R D))
  exact Finset.card_le_card_of_injOn (I1OpStep.sCell R bs)
    (fun _ h => (Finset.mem_filter.mp h).2) hi.injOn

theorem swing_paid {D : Finset (Fin L)} {M M' : Op L} {δ : ℝ} {n : ℕ}
    (hM : MFI.SupportedOn D M)
    (ht : ∀ τ : I1OpStep.TIx L bs, MFI.SupportedOn ((I1OpStep.sPart L R).cell (I1OpStep.sCell R bs τ)) (tr τ.1 : Op L))
    (ht' : ∀ τ : I1OpStep.TIx L bs, MFI.SupportedOn ((I1OpStep.sPart L R).cell (I1OpStep.sCell R bs τ)) (tr' τ.1 : Op L))
    (hi : Function.Injective (I1OpStep.sCell (L := L) R bs))
    (hcard : D.card ≤ 512 * n) (hn : 0 < n) (hδ : 0 ≤ δ)
    (hp : ∀ τ : I1OpStep.TIx L bs, ¬ Disjoint ((I1OpStep.sPart L R).cell (I1OpStep.sCell R bs τ)) D →
      512 * (n:ℝ) * (2 * ‖M‖ * ‖(tr' τ.1).val - (tr τ.1).val‖) ≤ δ) :
    swung (X).Tall (Y).Tall M M' ≤ ‖M'-M‖ + δ := by
  refine (swing_local R bs tr tr' hM ht ht').trans (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  apply le_of_mul_le_mul_left _ (show 0 < 512 * (n:ℝ) by positivity)
  rw [Finset.mul_sum]
  have h1 : ((bOf R bs (nearCells R D)).card : ℝ) ≤ 512 * (n:ℝ) :=
    by exact_mod_cast (near_events R bs D hi).trans hcard
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hδ)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i hei => ?_
  obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hei
  exact hp τ (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).2).2

end Prices
end QAProtected
