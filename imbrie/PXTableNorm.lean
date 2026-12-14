import imbrie.PXStrong

/-! # PX · norm of a new table (spec 6.43) -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX

open MBL Matrix ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

theorem norm_unitary_conj {L : ℕ} (T : unitaryGroup (Config L) ℂ) (A : Op L) :
    ‖(T : Op L) * A * star (T : Op L)‖ ≤ ‖A‖ := by
  have h1 : ‖(T : Op L)‖ = 1 := CStarRing.norm_coe_unitary T
  have h2 : ‖star (T : Op L)‖ = 1 := by rw [norm_star, h1]
  calc ‖(T : Op L) * A * star (T : Op L)‖
      ≤ ‖(T : Op L) * A‖ * ‖star (T : Op L)‖ := norm_mul_le _ _
    _ ≤ ‖(T : Op L)‖ * ‖A‖ * ‖star (T : Op L)‖ := by gcongr; exact norm_mul_le _ _
    _ = ‖A‖ := by rw [h1, h2]; ring

set_option linter.unusedVariables false in
/-- **6.43.** (`hs` is not needed: only (J6), (J9) of `I` and unitarity of `T`.) -/
theorem table_norm_le {I : Inter L} (s : StrongData I) (hs : IsStrong s)
    (hI : InterWF P ω o I) (τ : s.tIdx) : ‖s.Ftab τ‖ ≤ s.rho τ := by
  unfold StrongData.Ftab
  refine (norm_unitary_conj s.Tall _).trans ?_
  unfold StrongData.Atab StrongData.rho
  have hsum : Summable fun q => ‖(I.st.pend.entry q).op‖ := hI.j9.sum_pend
  have hsum' : Summable fun q => if s.asgQ q = some τ then ‖(I.st.pend.entry q).op‖ else 0 :=
    hsum.of_nonneg_of_le (fun q => by split_ifs <;> simp)
      (fun q => by split_ifs <;> simp)
  have hn : ∀ q, ‖(if s.asgQ q = some τ then (I.st.pend.entry q).op else 0)‖ ≤
      (if s.asgQ q = some τ then ‖(I.st.pend.entry q).op‖ else 0) := fun q => by
    split_ifs <;> simp
  have hsumop : Summable fun q => ‖(if s.asgQ q = some τ then (I.st.pend.entry q).op else 0)‖ :=
    hsum'.of_nonneg_of_le (fun q => norm_nonneg _) hn
  have h1 : ‖∑' q, if s.asgQ q = some τ then (I.st.pend.entry q).op else 0‖ ≤
      ∑' q, if s.asgQ q = some τ then ‖(I.st.pend.entry q).op‖ else 0 :=
    (norm_tsum_le_tsum_norm hsumop).trans (hsumop.tsum_le_tsum hn hsum')
  have h2 : ‖∑ j ∈ univ.filter (fun j => s.asgA j = some τ), (I.st.atom j).op‖ ≤
      ∑ j ∈ univ.filter (fun j => s.asgA j = some τ), (I.st.atom j).raw := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    unfold Atom.raw
    cases hk : (I.st.atom j).kind with
    | table K ρ => exact hI.j6.table j K ρ hk
    | bare _ => simp
    | pos _ _ _ _ => simp
  exact (norm_add_le _ _).trans (add_le_add h2 h1)

end PX
