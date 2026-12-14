import imbrie.ext.common.SiteOps

/-! Product of unitaries and preservation of operator support. -/
noncomputable section
open MBL Matrix
namespace ImbrieModel.ARFarTail
variable {L : ℕ}

def product (vs : List (unitaryGroup (Config L) ℂ)) : unitaryGroup (Config L) ℂ :=
  vs.foldr (· * ·) 1

theorem product_supported (S : Finset (Fin L)) (vs : List (unitaryGroup (Config L) ℂ))
    (hv : ∀ V ∈ vs, MFI.SupportedOn S V.val) : MFI.SupportedOn S (product vs).val := by
  induction vs with
  | nil => exact fun _ _ _ => Commute.one_right _
  | cons V vs ih =>
    intro j hj P
    exact (hv V (List.mem_cons_self ..) j hj P).mul_right
      (ih (fun U h => hv U (List.mem_cons_of_mem _ h)) j hj P)

end ImbrieModel.ARFarTail
