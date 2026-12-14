import imbrie.ext.bounded_mbl.SpectralComparison
import imbrie.ext.properties.light_cone.Weighted

/-!
# A window around a restored bond

In the eigenbasis of the two decoupled children, keep the cut perturbation inside
the inner ball and the diagonal energy inside a larger ball. The exterior diagonal
can be extensive. Subtract its partial trace over the active spins: the part so
removed is a scalar in each spectator sector. Only the remaining mixed dependence
on active spins and distant sites enters the operator-norm residual.
-/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace BoundedMBL

variable {L : ℕ}

/-- The part of the dressed background outside the window that varies with an active spin. -/
def mixedTail (F W : Finset (Fin L)) (D : Op L) : Op L :=
  (D - localize W D) - localize Fᶜ (D - localize W D)

/-- The window Hamiltonian with the exterior spectator energy restored. -/
def cutApprox (F W : Finset (Fin L)) (D B : Op L) : Op L :=
  localize W D + localize F B + localize Fᶜ (D - localize W D)

theorem norm_sub_cutApprox_le (F W : Finset (Fin L)) (D B : Op L) :
    ‖D + B - cutApprox F W D B‖ ≤ ‖mixedTail F W D‖ + ‖B - localize F B‖ := by
  have h : D + B - cutApprox F W D B = mixedTail F W D + (B - localize F B) := by
    unfold cutApprox mixedTail
    abel
  rw [h]
  exact norm_add_le _ _

/-- A local Hamiltonian in a frame with controlled l-bit tails has small mixed
dependence. The constants are independent of chain length. -/
theorem norm_mixedTail_le {U : unitaryGroup (Config L) ℂ} {i : Fin L}
    {w : ℕ → ℝ} {K M A u : ℝ} {R : ℕ} (hs : Weighted.Setup U i w K M)
    (hu0 : 0 < u) (hu : u ≤ w (R + 1)) {H : Op L} (hH : IsLocalHam H A R) (s : ℕ) :
    ‖mixedTail (ball i s) (ball i (6*s)) (inEigenbasis U H)‖ ≤
      (2 * (s : ℝ) + 1) * (48 * A * M * K ^ 2 * w s ^ 27 / u ^ 32) := by
  obtain ⟨_, h, rfl, hh⟩ := hH
  let F := ball i s
  let W := ball i (6*s)
  let g := fun k => inEigenbasis U (h k)
  let X := (∑ k, g k) - localize W (∑ k, g k)
  let b := 48 * A * M * K ^ 2 * w s ^ 27 / u ^ 32
  have hA : 0 ≤ A := (norm_nonneg (h i)).trans (hh i).2
  have hb : 0 ≤ b := by
    dsimp [b]
    have := hs.one_le_m
    have := (hs.weight.pos s).le
    positivity
  have hX : X = ∑ k, (g k - localize W (g k)) := by
    rw [Finset.sum_sub_distrib, ← localize_sum]
  have hcomm (j : Fin L) (hj : j ∈ F) (a : Fin 3) :
      opNorm (X * siteOp j (pauli a) - siteOp j (pauli a) * X) ≤ b := by
    let P := siteOp j (pauli a)
    have hfix : localize F P = P := by
      apply WeakLink.localize_eq_of_commute
      intro y hy Q
      have hne : j ≠ y := by rintro rfl; exact hy hj
      exact Anderson.siteOp_commute hne _ _
    rw [MFI.opNorm_eq, hX, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (hs.sum_terms hu0 hu h (fun k => (hh k).1)
      (fun k => (hh k).2) s P (Anderson.norm_siteOp_pauli_le j a) hfix)
  have hbound := Anderson.opNorm_sub_localize_le Fᶜ X (fun _ => b)
    (fun j hj => ⟨hcomm j (by simpa using hj) 0, hcomm j (by simpa using hj) 2⟩)
  rw [compl_compl, Finset.sum_const, nsmul_eq_mul] at hbound
  rw [inEigenbasis_sum]
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ hb)
  exact_mod_cast MFI.card_ball_le i s

/-- Residual in the full space when a range-`R` perturbation is restored at `i`.
A bound on the child frame is the only locality input. -/
theorem cut_residual_le {U : unitaryGroup (Config L) ℂ} {i : Fin L}
    {w : ℕ → ℝ} {K M A b u : ℝ} {R : ℕ} (hs : Weighted.Setup U i w K M)
    (hu0 : 0 < u) (hu : u ≤ w (R + 1)) {H V : Op L} (hH : IsLocalHam H A R)
    (hV : localize (ball i R) V = V) (hb : ‖V‖ ≤ b) (s : ℕ) :
    ‖inEigenbasis U (H + V) -
      cutApprox (ball i s) (ball i (6*s)) (inEigenbasis U H) (inEigenbasis U V)‖ ≤
      (2 * (s : ℝ) + 1) * (48 * A * M * K ^ 2 * w s ^ 27 / u ^ 32) +
      4 * b * M * K * w s ^ 30 / u ^ 31 := by
  have hsum : inEigenbasis U (H + V) = inEigenbasis U H + inEigenbasis U V := by
    simp only [inEigenbasis, mul_add, add_mul]
  rw [hsum]
  refine (norm_sub_cutApprox_le ..).trans (add_le_add (norm_mixedTail_le hs hu0 hu hH s) ?_)
  have ht := hs.term_tail hu0 hu i hV hb s
  simpa only [observableTail, MFI.opNorm_eq, Nat.dist_self, hs.weight.zero_eq, mul_one] using ht

/-- In a diagonal child frame the exterior term in the approximant commutes
with every rotation that flips only the active spins. -/
theorem commute_spectator_energy {F W : Finset (Fin L)} {D S : Op L}
    (hD : D.IsDiag) (hS : FlipsIn F S) :
    Commute S (localize Fᶜ (D - localize W D)) := by
  let E := localize Fᶜ (D - localize W D)
  have hE : E.IsDiag := isDiag_localize (hD.sub (isDiag_localize hD W)) _
  have houter : ControlledOn ∅ Fᶜ E :=
    ⟨hE.diagonal_diag ▸ flipsIn_diagonal ∅ E.diag, MFI.supportedOn_localize _ _⟩
  have hinner : ControlledOn F Finset.univ S := ⟨hS, by simp [MFI.SupportedOn]⟩
  exact hinner.commute houter (Finset.disjoint_left.mpr fun _ hj h => (Finset.mem_compl.mp h) hj)
    (Finset.disjoint_left.mpr fun _ hj => (Finset.notMem_empty _ hj).elim)

end BoundedMBL
