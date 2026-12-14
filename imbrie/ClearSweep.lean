import imbrie.ClearDiagonalField

/-! # Installing a clear nonlinear Lie correction

The generator commutes with the pending core operator. The installed increment
uses the real diagonal of the entire nonlinear correction. Its off-diagonal
remainder and the retained linear bank have explicit interval norms.
-/

noncomputable section
open MBL MBL.Imbrie BoundedMBL BoundedMBL.Multiscale Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.ClearSweep

variable {L : ℕ} {ι χ κ η : Type} [Fintype ι] [Fintype χ] [Fintype κ] [Fintype η]

def frame (A : Interaction L ι) (sk : star A.total = -A.total) : Frame L :=
  letI : NormedAlgebra ℚ (Op L) := NormedAlgebra.restrictScalars ℚ ℂ (Op L)
  ⟨exp A.total,exp_mem_unitary_of_mem_skewAdjoint sk⟩

/-- Every finite-box interval is shorter than the cutoff L+1. The canonical
short part at that cutoff agrees with the diagonal function itself. -/
theorem matrixShort_full (Q : Op L) (s : Config L) :
    ClearDiagonalField.matrixShort Q (L+1) s = (Q s s).re := by
  have small (a b : Fin L) : ¬ L+1 ≤ (Finset.Icc a b).card := by
    have bound : (Finset.Icc a b).card ≤ L := by simpa using Finset.card_le_univ (Finset.Icc a b)
    omega
  simp only [ClearDiagonalField.matrixShort,SweptRepairCanonicalDiagonal.short,
    SweptRepairCanonicalDiagonal.long,small,ite_false,Finset.sum_const_zero,sub_zero]

theorem increment_full (A : Interaction L ι) (R : Interaction L χ) (V : Interaction L κ)
    (s : Config L) : ClearDiagonalField.increment A R V (L+1) s =
      ((SweptPulledLie.correction A R V).total s s).re :=
  matrixShort_full _ _

def remainder (A : Interaction L ι) (R : Interaction L χ) (V : Interaction L κ)
    (K : Interaction L η) : Interaction L (η ⊕ (Finset (Fin L) ⊕ Finset (Fin L))) :=
  K.append (SweptPulledLie.correction A R V).offPart

theorem sweep (A : Interaction L ι) (R : Interaction L χ) (V : Interaction L κ) (K : Interaction L η)
    (E : Config L → ℝ) (P : Op L) (sk : star A.total = -A.total) (comm : Commute A.total P)
    (split : R.total = V.total + K.total)
    (cancel : A.total * diagonal (fun s => (E s : ℂ)) - diagonal (fun s => (E s : ℂ)) * A.total = -V.total)
    (ia : A.Intervals) (ir : R.Intervals) (iv : V.Intervals) (ik : K.Intervals)
    {ν μ a b v c : ℝ} (hn : 0 ≤ ν) (hm : ν < μ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (ga : A.Bounded μ a) (rb : R.Bounded μ b) (vb : V.Bounded μ v) (kb : K.Bounded ν c)
    (small : 4*Real.exp 1*a/(μ-ν) < 1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    inEigenbasis (frame A sk) (diagonal (fun s => (E s : ℂ)) + P + R.total) =
        diagonal (fun s => ((E s + ClearDiagonalField.increment A R V (L+1) s : ℝ) : ℂ)) +
          P + (remainder A R V K).total ∧
      (remainder A R V K).Intervals ∧
      (remainder A R V K).Bounded ν (c + 2*((b+2*v)*q/(1-q))) := by
  intro q
  let T := SweptPulledLie.correction A R V
  let D := diagonal (fun s => (E s : ℂ))
  let U := frame A sk
  obtain ⟨form,ti,tb⟩ := SweptPulledLie.eliminate A R V D cancel ia ir iv hn hm ha hb hv ga rb vb small
  refine ⟨?_,Interaction.intervals_append ik (T.part_intervals ti).2,
    Interaction.bounded_append kb (T.offPart_bound tb)⟩
  have installed : diagonal (fun s => ((E s + ClearDiagonalField.increment A R V (L+1) s : ℝ) : ℂ)) =
      D + realDiag T.total := by
    simp only [increment_full,Complex.ofReal_add,D,realDiag,T,← diagonal_add]
  have fixed : inEigenbasis U P = P := by
    have commU : U.val*P = P*U.val := comm.exp_left.eq
    simp [inEigenbasis,commU,mul_assoc]
  have add (X Y : Op L) : inEigenbasis U (X+Y) = inEigenbasis U X + inEigenbasis U Y := by
    simp only [inEigenbasis,mul_add,add_mul]
  have rotated : inEigenbasis U (D+R.total) = D+(R.total-V.total)+T.total := by
    simpa only [U,frame,inEigenbasis,star_exp,sk,T] using form
  change inEigenbasis U (D+P+R.total) = _
  rw [add_right_comm D P R.total,add,rotated,fixed,installed,remainder,Interaction.append_total,
    Interaction.offPart_total,split]
  dsimp only [T]
  abel

end ImbrieModel.Multiscale.ClearSweep
