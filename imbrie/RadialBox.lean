import imbrie.Model

/-! # Physical-box radial variation, Imbrie §5

Along a ray through all the parameters of a frozen-boundary box, its full
interacting Hamiltonian is homogeneous. One fixed eigenbasis therefore gives
linear energy branches even when the transverse coupling is nonzero.
-/

noncomputable section
open MBL Matrix
namespace ImbrieModel

/-- Dilate just the parameters entering the box. The two boundary bonds are
included, and all disorder outside this finite set is held fixed. -/
def radialBox (o : ℤ) (L : ℕ) (t : ℝ) (ω : Disorder) : Disorder :=
  let site (v : Stream) (x : ℤ) := if o ≤ x ∧ x < o + L then t * v x else v x
  let edge (x : ℤ) := if o-1 ≤ x ∧ x < o + L then t * bond ω x else bond ω x
  (site ω.1, site ω.2.1, edge)

theorem bareEnergy_radialBox (ω : Disorder) (o : ℤ) {L : ℕ} (t : ℝ) (s : Config L) :
    bareEnergy (radialBox o L t ω) o s = t * bareEnergy ω o s := by
  unfold bareEnergy
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    simp [field, radialBox, show o ≤ o + (i.val : ℤ) ∧ o + (i.val : ℤ) < o + L by omega,
      mul_assoc]
  · apply Finset.sum_congr rfl
    intro k _
    have hk := k.isLt
    have hb : o-1 ≤ o + (k.val : ℤ) - 1 ∧ o + (k.val : ℤ) - 1 < o + L := by omega
    simp [radialBox, bond, hb, mul_assoc]

theorem boxHam_radialBox (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) (t : ℝ) :
    boxHam γ (radialBox o L t ω) o L = (t : ℂ) • boxHam γ ω o L := by
  unfold boxHam
  rw [smul_add, Finset.smul_sum]
  congr 1
  · unfold bareDiagonal
    rw [← diagonal_smul]
    congr 1
    funext s
    simp [bareEnergy_radialBox]
  · apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    have hs : o ≤ o + (i.val : ℤ) ∧ o + (i.val : ℤ) < o + L := by omega
    simp [flipTerm, transverse, radialBox, hs, mul_left_comm, smul_smul]

/-- The frame is chosen at scale factor 1 and works on the entire ray. -/
theorem radialBox_eigenframe (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) :
    ∃ U : unitaryGroup (Config L) ℂ, ∀ t : ℝ,
      Imbrie.inEigenbasis U (boxHam γ (radialBox o L t ω) o L) =
        diagonal fun i => ((t * (boxHam_isHermitian γ ω o L).eigenvalues i : ℝ) : ℂ) := by
  let h := boxHam_isHermitian γ ω o L
  refine ⟨star h.eigenvectorUnitary, fun t => ?_⟩
  have hd : Imbrie.inEigenbasis (star h.eigenvectorUnitary) (boxHam γ ω o L) =
      diagonal fun i => (h.eigenvalues i : ℂ) := by
    simpa only [Imbrie.inEigenbasis, Unitary.coe_star, star_star,
      Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using h.conjStarAlgAut_star_eigenvectorUnitary
  rw [boxHam_radialBox, Imbrie.inEigenbasis, Matrix.mul_smul, Matrix.smul_mul,
    ← Imbrie.inEigenbasis, hd, ← diagonal_smul]
  simp [Pi.smul_def]

/-- On a physically spaced box every distinct pair of branches in the
common frame has dilation derivative of magnitude at least the spacing. -/
theorem physical_gap_radial_derivative (γ : ℝ) (ω : Disorder) (o : ℤ) (L : ℕ) {δ : ℝ}
    (hgap : HeavyTail.HasGap (boxHam γ ω o L) δ) :
    ∃ (U : unitaryGroup (Config L) ℂ) (e : ℝ → Config L → ℝ),
      (∀ t, Imbrie.inEigenbasis U (boxHam γ (radialBox o L t ω) o L) =
        diagonal fun i => (e t i : ℂ)) ∧
      ∀ i j, i ≠ j → ∀ t, δ ≤ |deriv (fun u => e u i - e u j) t| := by
  obtain ⟨U,hU⟩ := radialBox_eigenframe γ ω o L
  let v := (boxHam_isHermitian γ ω o L).eigenvalues
  refine ⟨U, fun t i => t * v i, hU, ?_⟩
  intro i j hij t
  change δ ≤ |deriv (fun u : ℝ => u * v i - u * v j) t|
  simp_rw [← mul_sub]
  rw [deriv_mul_const_field (u := fun x : ℝ => x), (hasDerivAt_id' t).deriv, one_mul]
  obtain ⟨_, hsep⟩ := hgap
  exact hsep i j hij

end ImbrieModel
