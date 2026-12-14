import imbrie.ext.bounded_mbl.CutResidual
import imbrie.ext.weak_link.ProbE1

/-! # Local bounds for opening one bond of the random-field XXZ box -/

open MBL Matrix MeasureTheory MBL.Imbrie
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace BoundedMBL

variable {L : ℕ}

/-- The full interaction on the bond starting at `i` (zero at the right endpoint). -/
def cutBond (J Δ : ℝ) (i : Fin L) : Op L :=
  if h : i.val + 1 < L then
    (J : ℂ) • hop i ⟨i.val+1, h⟩ + (Δ : ℂ) • zz i ⟨i.val+1, h⟩
  else 0

theorem norm_cutBond_le (J Δ : ℝ) (i : Fin L) : ‖cutBond J Δ i‖ ≤ 2 * |J| + |Δ| := by
  unfold cutBond
  split_ifs with h
  · let j : Fin L := ⟨i.val+1,h⟩
    have hpair (a : Fin 3) : ‖siteOp i (pauli a) * siteOp j (pauli a)‖ ≤ 1 :=
      (norm_mul_le _ _).trans ((mul_le_mul (Anderson.norm_siteOp_pauli_le i a)
        (Anderson.norm_siteOp_pauli_le j a) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    have hhop : ‖hop i j‖ ≤ 2 :=
      (norm_add_le _ _).trans ((add_le_add (hpair 0) (hpair 1)).trans_eq (by norm_num))
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |J| * 2 + |Δ| * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hhop (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hpair 2) (abs_nonneg _))
      _ = _ := by ring
  · rw [norm_zero]; positivity

theorem localize_cutBond (J Δ : ℝ) (i : Fin L) :
    localize (ball i 1) (cutBond J Δ i) = cutBond J Δ i := by
  apply WeakLink.localize_eq_of_commute
  intro y hy Q
  unfold cutBond
  split_ifs with h
  · let j : Fin L := ⟨i.val+1,h⟩
    have hi : i ≠ y := by rintro rfl; exact hy (by simp [ball])
    have hj : j ≠ y := by rintro rfl; exact hy (by simp [ball, j]; omega)
    have hp (a : Fin 3) : Commute (siteOp i (pauli a) * siteOp j (pauli a)) (siteOp y Q) :=
      Commute.mul_left (Anderson.siteOp_commute hi (pauli a) Q) (Anderson.siteOp_commute hj (pauli a) Q)
    exact (((hp 0).add_left (hp 1)).smul_left _).add_left ((hp 2).smul_left _)
  · exact Commute.zero_left _

theorem cutBond_isHermitian (J Δ : ℝ) (i : Fin L) : (cutBond J Δ i).IsHermitian := by
  unfold cutBond
  split_ifs with h
  · have hn : i ≠ (⟨i.val+1,h⟩ : Fin L) := by
      intro he
      have := congrArg Fin.val he
      simp at this
    exact (isHermitian_real_smul J (hop_isHermitian hn)).add
      (isHermitian_real_smul Δ (zz_isHermitian hn))
  · exact isHermitian_zero

theorem ae_fields_bounded : ∀ᵐ ω ∂law, ∀ j : ℕ, |ω j| ≤ 1 := by
  rw [ae_all_iff]
  intro j
  have hj : law.map (fun ω : Disorder => ω j) {v : ℝ | |v| ≤ 1}ᶜ = 0 := by
    rw [law, Measure.infinitePi_map_eval]
    exact WeakLink.unif_abs_gt_one
  rw [Measure.map_apply (measurable_pi_apply j) WeakLink.measurableSet_abs_le_one.compl] at hj
  exact hj

/-- Removing one bond leaves a range-one Hamiltonian with a volume-independent
bound on each term, including the two fields at the cut. -/
theorem isLocalHam_openCut (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L)
    (hω : ∀ j, |ω j| ≤ 1) :
    IsLocalHam (boxHam J Δ ω o L - cutBond J Δ i) (1 + (2*|J| + |Δ|)) 1 := by
  let field (k : Fin L) := ((ω (o+k.val) : ℝ) : ℂ) • siteOp k (pauli 2)
  let bond (k : Fin L) := cutBond J Δ k
  refine ⟨(boxHam_isHermitian ..).sub (cutBond_isHermitian J Δ i),
    fun k => field k + if k = i then 0 else bond k, ?_, ?_⟩
  · change (∑ k, (field k + bond k)) - bond i = _
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum : (∑ k, bond k) = bond i + ∑ k, if k = i then 0 else bond k := by
      calc
        _ = ∑ k, ((if k = i then bond k else 0) + (if k = i then 0 else bond k)) := by
          apply Finset.sum_congr rfl
          intro k _
          split_ifs <;> simp
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    rw [hsum]; abel
  · intro k
    have hf : localize (ball k 1) (field k) = field k := by
      simp only [field, localize_smul, localize_ball_siteOp]
    have hn : ‖field k‖ ≤ 1 := by
      simp only [field, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hω _) (Anderson.norm_siteOp_pauli_le k 2) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    constructor
    · rw [localize_add, hf]
      by_cases hk : k = i <;> simp [hk, localize_zero, bond, localize_cutBond]
    · rw [MFI.opNorm_eq]
      refine (norm_add_le _ _).trans (add_le_add hn ?_)
      split_ifs
      · rw [norm_zero]; positivity
      · exact norm_cutBond_le _ _ _

/-- Deterministic residual of a window in a physical box, expressed using the
locality profile of the frame for the open cut. -/
theorem box_cut_residual_le (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L)
    (hω : ∀ j, |ω j| ≤ 1) {U : unitaryGroup (Config L) ℂ} {w : ℕ → ℝ} {K M u : ℝ}
    (hs : Weighted.Setup U i w K M) (hu0 : 0 < u) (hu : u ≤ w 2) (s : ℕ) :
    let H := boxHam J Δ ω o L
    let V := cutBond J Δ i
    let b := 2 * |J| + |Δ|
    ‖inEigenbasis U H - cutApprox (ball i s) (ball i (6*s))
      (inEigenbasis U (H-V)) (inEigenbasis U V)‖ ≤
      (2 * (s : ℝ) + 1) * (48 * (1+b) * M * K^2 * w s ^ 27 / u^32) +
      4 * b * M * K * w s ^ 30 / u^31 := by
  simpa only [sub_add_cancel] using cut_residual_le hs hu0 hu
    (isLocalHam_openCut J Δ ω o i hω) (localize_cutBond J Δ i) (norm_cutBond_le J Δ i) s

end BoundedMBL
