import imbrie.ext.bounded_mbl.PhysicalCut
import imbrie.ext.bounded_mbl.WindowBasis
import imbrie.ext.bounded_mbl.GapRepair

/-!
# Restoring the cut in a physical box

The reference basis consists of the chosen child basis followed by a rotation
supported on the window. A gap in the physical box permits an exact final
correction when the truncation error is small enough.
-/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

private theorem frame_mul (U V : unitaryGroup (Config L) ℂ) (A : Op L) :
    inEigenbasis (V*U) A = inEigenbasis V (inEigenbasis U A) := by
  simp only [inEigenbasis, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

/-- The cut approximant has an exact diagonalizer supported in the window. It
can read the spectators there and flips only the active spins. -/
theorem cutApprox_basis {F W : Finset (Fin L)} (hFW : F ⊆ W) {D B : Op L}
    (hd : D.IsDiag) (hD : D.IsHermitian) (hB : B.IsHermitian) :
    ∃ S : unitaryGroup (Config L) ℂ, ControlledOn F W (S : Op L) ∧
      (inEigenbasis S (cutApprox F W D B)).IsDiag := by
  let A := localize W D + localize F B
  have hfix := localize_idem F B
  have hf : FlipsIn F (localize F B) := fun s t ⟨j, hj, hst⟩ => fixed_apply_eq_zero hfix hj hst
  have hwd := isDiag_localize hd W
  have ha : ControlledOn F W A := by
    refine ⟨?_, fun j hj Q => ((MFI.supportedOn_localize W D) j hj Q).add_right
      (((MFI.supportedOn_localize F B).mono hFW) j hj Q)⟩
    exact (hwd.diagonal_diag ▸ flipsIn_diagonal F _).add hf
  obtain ⟨S, hS, hs⟩ := exists_controlled_diagonalizer ha ((MBL.IsHermitian.localize hD W).add
    (MBL.IsHermitian.localize hB F))
  refine ⟨S, hS, ?_⟩
  let E := localize Fᶜ (D - localize W D)
  have he : Commute (S : Op L) E := commute_spectator_energy hd hS.flips
  have hu : (S : Op L) * star (S : Op L) = 1 := Unitary.coe_mul_star_self S
  change ((S : Op L) * (A + E) * star (S : Op L)).IsDiag
  rw [mul_add, add_mul, he.eq, Matrix.mul_assoc E, hu, mul_one]
  exact hs.add (isDiag_localize (hd.sub hwd) _)

/-- Repair an approximate basis using the gap of the physical box. -/
theorem BoxSep.correct_basis {J Δ δ η : ℝ} {ω : Disorder} {o : ℕ}
    (hbox : BoxSep J Δ ω o L δ) (hδ : 0 < δ) (hsmall : 10 * η ≤ δ)
    (P : unitaryGroup (Config L) ℂ) (e : Config L → ℝ)
    (herr : ‖inEigenbasis P (boxHam J Δ ω o L) - diagonal (fun k => (e k : ℂ))‖ ≤ η) :
    ∃ V : unitaryGroup (Config L) ℂ, (inEigenbasis V (boxHam J Δ ω o L)).IsDiag ∧
      ‖(V : Op L) - (P : Op L)‖ ≤ 4 * (2 : ℝ)^L * η / (δ-2*η) := by
  let H := boxHam J Δ ω o L
  let D := diagonal (fun k => (e k : ℂ))
  let B := inEigenbasis P H - D
  have hη : 0 ≤ η := (norm_nonneg B).trans herr
  have hP : star (P : Op L) * (P : Op L) = 1 := Unitary.coe_star_mul_self P
  have hT : H * star (P : Op L) - star (P : Op L) * D = star (P : Op L) * B := by
    dsimp only [B, inEigenbasis]
    rw [mul_sub]
    simp only [← Matrix.mul_assoc, hP, Matrix.one_mul]
  have hgap := hbox.gap_of_residual hδ (η := η) (by linarith) (star (P : Op L))
    (by simpa only [← star_eq_conjTranspose, star_star] using
      (show (P : Op L) * star (P : Op L) = 1 from Unitary.coe_mul_star_self P)) e (by
      change ‖H * star (P : Op L) - star (P : Op L) * D‖ ≤ η
      rw [hT, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
      exact herr)
  have hDH : D.IsHermitian := by
    apply isHermitian_diagonal_of_self_adjoint
    funext k
    simp
  have hBH := (isHermitian_inEigenbasis (U := P) (boxHam_isHermitian J Δ ω o L)).sub hDH
  obtain ⟨Q, ⟨d, hd⟩, hn⟩ := WeakLink.exists_unitary_near D B hDH hBH 1 e (by simp [D])
    (δ-2*η) η (by linarith) hgap herr (by linarith)
  have heq : D + B = inEigenbasis P H := by dsimp [B]; abel
  rw [heq] at hd
  refine ⟨Q*P, ?_, ?_⟩
  · rw [frame_mul]
    change ((Q : Op L) * inEigenbasis P H * star (Q : Op L)).IsDiag
    rw [hd]
    exact isDiag_diagonal d
  · change ‖(Q : Op L) * (P : Op L) - (P : Op L)‖ ≤ _
    rw [show (Q : Op L) * (P : Op L) - (P : Op L) = ((Q : Op L)-1) * (P : Op L) by
      rw [sub_mul, one_mul], CStarRing.norm_mul_coe_unitary]
    simpa [Config, Fintype.card_fun] using hn

/-- Every site outside the window inherits all three child l-bits up to the
global repair error, simultaneously for every truncation radius. -/
theorem tail_le_of_window_repair (S U V : unitaryGroup (Config L) ℂ)
    {F W : Finset (Fin L)} (hS : ControlledOn F W (S : Op L)) {j : Fin L} (hj : j ∉ W)
    (a : Fin 3) (r : ℕ) :
    tail V j a r ≤ tail U j a r + 4 * ‖(V : Op L) - ((S*U : unitaryGroup (Config L) ℂ) : Op L)‖ := by
  have hstar : star (S : Op L) * (S : Op L) = 1 := Unitary.coe_star_mul_self S
  have hbit : lbit (S*U) j a = lbit U j a := by
    have h := (hS.support j hj (pauli a)).eq
    unfold lbit
    simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (siteOp j (pauli a)), h]
    simp only [← Matrix.mul_assoc, hstar, Matrix.mul_one]
  simpa only [tail, hbit] using WeakLink.tail_le_tail_add V (S*U) j a r

/-- The residual tolerance used for the XXZ bond. `b = 2 |J| + |Δ|` bounds the bond. -/
def cutError (b K M u : ℝ) (w : ℕ → ℝ) (s : ℕ) : ℝ :=
  (2 * (s : ℝ) + 1) * (48 * (1+b) * M * K^2 * w s ^ 27 / u^32) +
    4 * b * M * K * w s ^ 30 / u^31

theorem cut_trial_basis {J Δ : ℝ} {ω : Disorder} {o : ℕ} {i : Fin L}
    (hω : ∀ j, |ω j| ≤ 1)
    {U : unitaryGroup (Config L) ℂ} {w : ℕ → ℝ} {K M u : ℝ}
    (hs : Weighted.Setup U i w K M) (hu0 : 0 < u) (hu : u ≤ w 2)
    (hd : (inEigenbasis U (boxHam J Δ ω o L - cutBond J Δ i)).IsDiag) (s : ℕ)
    : ∃ (S : unitaryGroup (Config L) ℂ) (e : Config L → ℝ),
      ControlledOn (ball i s) (ball i (6*s)) (S : Op L) ∧
      ‖inEigenbasis (S*U) (boxHam J Δ ω o L) - diagonal (fun k => (e k : ℂ))‖ ≤
        cutError (2*|J|+|Δ|) K M u w s := by
  let H := boxHam J Δ ω o L
  let B := cutBond J Δ i
  let D := inEigenbasis U (H-B)
  let F := ball i s
  let W := ball i (6*s)
  let A := cutApprox F W D (inEigenbasis U B)
  have hFW : F ⊆ W := ball_subset_ball (by rw [Nat.dist_self]; omega)
  have hB := isHermitian_inEigenbasis (U := U) (cutBond_isHermitian J Δ i)
  have hD := isHermitian_inEigenbasis (U := U) ((boxHam_isHermitian J Δ ω o L).sub (cutBond_isHermitian J Δ i))
  obtain ⟨S, hS, hdA⟩ := cutApprox_basis hFW hd hD hB
  have hA : A.IsHermitian := ((MBL.IsHermitian.localize hD W).add (MBL.IsHermitian.localize hB F)).add
    (MBL.IsHermitian.localize (hD.sub (MBL.IsHermitian.localize hD W)) Fᶜ)
  let e := fun k => ((inEigenbasis S A) k k).re
  have he : diagonal (fun k => (e k : ℂ)) = inEigenbasis S A := by
    rw [← hdA.diagonal_diag]
    apply congrArg diagonal
    funext k
    exact (isHermitian_inEigenbasis (U := S) hA).coe_re_apply_self k
  have hr := box_cut_residual_le J Δ ω o i hω hs hu0 hu s
  refine ⟨S,e,hS,?_⟩
  rw [frame_mul, he, ← inEigenbasis_sub, norm_inEigenbasis]
  exact hr

/-- Merge across one XXZ cut. An exact basis of the cut-open Hamiltonian satisfying
the weighted locality estimate yields a physical eigenbasis close to a window
rotation of that same basis. The gap test is on the physical parent. -/
theorem BoxSep.merge_cut_uniform {J Δ δ : ℝ} {ω : Disorder} {o : ℕ} {i : Fin L}
    (hbox : BoxSep J Δ ω o L δ) (hδ : 0 < δ) (hω : ∀ j, |ω j| ≤ 1)
    {U : unitaryGroup (Config L) ℂ} {w : ℕ → ℝ} {K M u : ℝ}
    (hs : Weighted.Setup U i w K M) (hu0 : 0 < u) (hu : u ≤ w 2)
    (hd : (inEigenbasis U (boxHam J Δ ω o L - cutBond J Δ i)).IsDiag) (s : ℕ)
    (hsmall : 4 * cutError (2*|J|+|Δ|) K M u w s ≤ δ) :
    ∃ S V : unitaryGroup (Config L) ℂ, ControlledOn (ball i s) (ball i (6*s)) (S : Op L) ∧
      (inEigenbasis V (boxHam J Δ ω o L)).IsDiag ∧
      ‖(V : Op L) - ((S*U : unitaryGroup (Config L) ℂ) : Op L)‖ ≤
        8 * cutError (2*|J|+|Δ|) K M u w s / δ := by
  obtain ⟨S,e,hS,hr⟩ := cut_trial_basis hω hs hu0 hu hd s
  obtain ⟨V,hV,hn⟩ := hbox.correct_basis_uniform hδ hsmall (S*U) e hr
  exact ⟨S,V,hS,hV,hn⟩

/-- Merge across one XXZ cut. An exact basis of the cut-open Hamiltonian satisfying
the weighted locality estimate yields a physical eigenbasis close to a window
rotation of that same basis. The gap test is on the physical parent. -/
theorem BoxSep.merge_cut {J Δ δ : ℝ} {ω : Disorder} {o : ℕ} {i : Fin L}
    (hbox : BoxSep J Δ ω o L δ) (hδ : 0 < δ) (hω : ∀ j, |ω j| ≤ 1)
    {U : unitaryGroup (Config L) ℂ} {w : ℕ → ℝ} {K M u : ℝ}
    (hs : Weighted.Setup U i w K M) (hu0 : 0 < u) (hu : u ≤ w 2)
    (hd : (inEigenbasis U (boxHam J Δ ω o L - cutBond J Δ i)).IsDiag) (s : ℕ)
    (hsmall : 10 * cutError (2*|J|+|Δ|) K M u w s ≤ δ) :
    ∃ S V : unitaryGroup (Config L) ℂ, ControlledOn (ball i s) (ball i (6*s)) (S : Op L) ∧
      (inEigenbasis V (boxHam J Δ ω o L)).IsDiag ∧
      ‖(V : Op L) - ((S*U : unitaryGroup (Config L) ℂ) : Op L)‖ ≤
        4 * (2 : ℝ)^L * cutError (2*|J|+|Δ|) K M u w s / (δ - 2*cutError (2*|J|+|Δ|) K M u w s) := by
  obtain ⟨S,e,hS,hr⟩ := cut_trial_basis hω hs hu0 hu hd s
  obtain ⟨V,hV,hn⟩ := hbox.correct_basis hδ hsmall (S*U) e hr
  exact ⟨S,V,hS,hV,hn⟩

/-- Simultaneous over all admissible child bases at a fixed cut and scale. The
child basis and its locality estimate may depend on the disorder. -/
theorem LLA.law_merge_failure_uniform_le {J Δ ν C δ : ℝ} (lla : LLA J Δ ν C) (o : ℕ) (i : Fin L)
    {w : ℕ → ℝ} {K M u : ℝ} (hδ : 0 < δ) (hu0 : 0 < u) (hu : u ≤ w 2) (s : ℕ)
    (hsmall : 4 * cutError (2*|J|+|Δ|) K M u w s ≤ δ) :
    law {ω | ∃ U : unitaryGroup (Config L) ℂ, Weighted.Setup U i w K M ∧
      (inEigenbasis U (boxHam J Δ ω o L - cutBond J Δ i)).IsDiag ∧
      ¬ ∃ S V : unitaryGroup (Config L) ℂ, ControlledOn (ball i s) (ball i (6*s)) (S : Op L) ∧
        (inEigenbasis V (boxHam J Δ ω o L)).IsDiag ∧
        ‖(V : Op L) - ((S*U : unitaryGroup (Config L) ℂ) : Op L)‖ ≤
          8 * cutError (2*|J|+|Δ|) K M u w s / δ} ≤ ENNReal.ofReal (δ^ν * C^L) := by
  apply le_trans (MeasureTheory.measure_mono_ae (t := {ω | ¬ BoxSep J Δ ω o L δ}) ?_) (lla o L δ hδ)
  filter_upwards [ae_fields_bounded] with ω hω
  rintro ⟨U, hs, hd, hbad⟩ hbox
  exact hbad (BoxSep.merge_cut_uniform hbox hδ hω hs hu0 hu hd s hsmall)

/-- Simultaneous over all admissible child bases at a fixed cut and scale. The
child basis and its locality estimate may depend on the disorder. -/
theorem LLA.law_merge_failure_le {J Δ ν C δ : ℝ} (lla : LLA J Δ ν C) (o : ℕ) (i : Fin L)
    {w : ℕ → ℝ} {K M u : ℝ} (hδ : 0 < δ) (hu0 : 0 < u) (hu : u ≤ w 2) (s : ℕ)
    (hsmall : 10 * cutError (2*|J|+|Δ|) K M u w s ≤ δ) :
    law {ω | ∃ U : unitaryGroup (Config L) ℂ, Weighted.Setup U i w K M ∧
      (inEigenbasis U (boxHam J Δ ω o L - cutBond J Δ i)).IsDiag ∧
      ¬ ∃ S V : unitaryGroup (Config L) ℂ, ControlledOn (ball i s) (ball i (6*s)) (S : Op L) ∧
        (inEigenbasis V (boxHam J Δ ω o L)).IsDiag ∧
        ‖(V : Op L) - ((S*U : unitaryGroup (Config L) ℂ) : Op L)‖ ≤
          4 * (2 : ℝ)^L * cutError (2*|J|+|Δ|) K M u w s /
            (δ - 2*cutError (2*|J|+|Δ|) K M u w s)} ≤ ENNReal.ofReal (δ^ν * C^L) := by
  apply le_trans (MeasureTheory.measure_mono_ae (t := {ω | ¬ BoxSep J Δ ω o L δ}) ?_) (lla o L δ hδ)
  filter_upwards [ae_fields_bounded] with ω hω
  rintro ⟨U, hs, hd, hbad⟩ hbox
  exact hbad (BoxSep.merge_cut hbox hδ hω hs hu0 hu hd s hsmall)

end BoundedMBL
