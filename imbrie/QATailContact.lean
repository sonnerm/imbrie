import imbrie.QCurrentTailConnector

/-! # Each connector of a surviving shell meets a change of its principal -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX
namespace QATail
variable {L : ℕ}

theorem contact (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx)
    {S B : Finset (Fin L)} {z w : Config L} {A : Op L} {φ : Fin t.conns.length → Op L}
    {κ : Config L → Config L → ℝ} {c : ℝ}
    (hz : QPBXMono.shellHom c (κ * ∏ k, QPBXTC.numF (QPBXTC.numD X i t k) (φ k)) (QPBXW.cmp S z w A) ≠ 0)
    (hb : MFI.SupportedOn B A) (hB : B ⊆ S) (k : Fin t.conns.length)
    {D : Finset (Fin L)} (hd : MFI.SupportedOn D (φ k)) :
    ∃ y ∈ B, y ∈ D ∧ z y ≠ w y := by
  by_contra! hn
  apply hz
  let f := κ * ∏ j, QPBXTC.numF (QPBXTC.numD X i t j) (φ j)
  have zero : (Matrix.of fun u v => (f u v : ℂ) * QPBXW.cmp S z w A u v) = (0 : Op L) := by
    ext u v
    by_cases ha : QPBXW.cmp S z w A u v = 0
    · simp [ha]
    obtain ⟨hu,hv,hA⟩ := QRM7.w8_cmp_entry ha
    have hk : QPBXTC.numF (QPBXTC.numD X i t k) (φ k) u v = 0 := by
      apply QRM7.QCurrentTail.actual_numF_zero_of_agree_support X i t k hd
      intro y hy
      by_cases hy' : y ∈ B
      · exact (hu y (hB hy')).trans ((hn y hy' hy).trans (hv y (hB hy')).symm)
      · by_contra hne
        exact hA (QPBXCarry.entry_eq_zero hb y hy' u v hne)
    have hf : f u v = 0 := by
      simp only [f,Pi.mul_apply,Finset.prod_apply]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) hk)
    simp [hf]
  simp only [QPBXMono.shellHom, AddMonoidHom.mk'_apply]
  rw [zero]
  simp [PX.antisym]

end QATail
