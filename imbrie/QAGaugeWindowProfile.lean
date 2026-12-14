import imbrie.QAGaugeWindowExtent

/-! # The weakest letter profile

Use AstraExtent's pointwise infimum, which automatically obeys the
three word constraints. Any cell profile gives a usable lower bound
on the resulting profile.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW

namespace QAGauge

variable {L : ℕ} {Y : GState L} {P : Params} {ψ : Fin L → ℝ}

def profileSet (P : Params) (Y : GState L) (ψ : Fin L → ℝ)
    (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) : Set ℝ :=
  {v | ∃ m, QFEcMod.WExt P Y ψ m ∧ v = max (QULocNF.tgN P Y.st (QUNv.lF P Y) a : ℝ) (m a)}

def leastProfile (P : Params) (Y : GState L) (ψ : Fin L → ℝ)
    (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) :=
  sInf (profileSet P Y ψ a)

theorem profile_lower (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) {z : ℝ}
    (h : ∀ m, QFEcMod.WExt P Y ψ m → z ≤ max (QULocNF.tgN P Y.st (QUNv.lF P Y) a : ℝ) (m a)) :
    z ≤ leastProfile P Y ψ a := by
  obtain ⟨M,hM⟩ := (Set.finite_range ψ).bddAbove
  have hu (i : Fin L) : ψ i ≤ M := hM (Set.mem_range_self i)
  have hm : QFEcMod.WExt P Y ψ (fun _ => M) := by
    obtain ⟨a,b,c⟩ := QFEcMod.wExt_zero P Y
    refine ⟨fun v k => ?_,fun v k => ?_,fun v k => ?_⟩
    · exact add_le_add (hu _) (by simpa only [zero_add] using a v k)
    · exact add_le_add (hu _) (by simpa only [zero_add] using b v k)
    · exact add_le_add (hu _) (by simpa only [zero_add] using c v k)
  apply le_csInf (show (profileSet P Y ψ a).Nonempty from ⟨_,_,hm,rfl⟩)
  rintro _ ⟨m,h',rfl⟩
  exact h m h'

theorem profile_extent (P : Params) (Y : GState L) (ψ : Fin L → ℝ) :
    QFEcMod.WExt P Y ψ (leastProfile P Y ψ) := by
  refine ⟨fun v k => ?_, fun v k => ?_, fun v k => ?_⟩
  · exact sub_le_iff_le_add.mp (profile_lower _ fun m h =>
      (sub_le_iff_le_add.mpr (h.1 v k)).trans (le_max_right _ _))
  · exact sub_le_iff_le_add.mp (profile_lower _ fun m h =>
      (sub_le_iff_le_add.mpr (h.2.1 v k)).trans (le_max_right _ _))
  · exact sub_le_iff_le_add.mp (profile_lower _ fun m h =>
      (sub_le_iff_le_add.mpr (h.2.2 v k)).trans (le_max_right _ _))

theorem CellProfile.minimal {μ : QULocNF.AccN P Y.st (QUNv.lF P Y) → ℝ}
    {d : Fin Y.st.part.n → ℝ}
    (h : CellProfile P Y ψ μ d) (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) :
    leastProfile P Y ψ a ≤ max (QULocNF.tgN P Y.st (QUNv.lF P Y) a : ℝ) (μ a) := by
  refine csInf_le (s := profileSet P Y ψ a) ⟨(QULocNF.tgN P Y.st (QUNv.lF P Y) a : ℝ),?_⟩
    ⟨μ,h.extent,rfl⟩
  rintro _ ⟨m,_,rfl⟩
  exact le_max_left _ _

end QAGauge
