import imbrie.QAPairData
import imbrie.QAPairScalar

/-! # The inverse bound for a changed or unchanged hard visit -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel ImbrieModel.CrowdedRun
open ImbrieModel.Birth.Geometry (Ival)

namespace QAPair
variable {D : Setup} {L : ℕ} {J : Move D}

theorem inv_size (J : Move D) {w t x g : ℝ} (hw : 0 ≤ w)
    (ht : 0 ≤ t) (hx : |x| ≤ min 1 t * (w/2)) :
    |D.χ.fδ (t * D.n.ε ^ D.n.κpre) g * x| ≤ 1 * (K D * w / 2) := by
  have hk := J.kp
  rw [one_mul]
  rcases ht.eq_or_lt with h | h
  · rw [← h, min_eq_right zero_le_one, zero_mul] at hx
    rw [abs_nonpos_iff.mp hx, mul_zero, abs_zero]
    positivity
  rw [abs_mul]
  have he := J.e0
  have hm := J.mp
  have hi : 1 / (D.n.ε ^ D.n.κpre) ≤ K D := by
    apply div_le_div₀ (by norm_num) (by norm_num) hm
    exact mul_le_of_le_one_left he.le J.τ1
  calc
    _ ≤ (1 / (t * D.n.ε ^ D.n.κpre)) * (t * (w/2)) :=
      mul_le_mul (QUJetCalc.abs_fδ_le D.χ J.χ0 (mul_pos h he) g)
        (hx.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
        (abs_nonneg _) (by positivity)
    _ = (1 / (D.n.ε ^ D.n.κpre)) * (w/2) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ w/2)).trans_eq (by ring)

theorem Move.gaps (J : Move D) {f : Disorder → Prefix.Regular L}
    (hf : (f J.x).flip = (f J.y).flip) (s : Config L) :
    |Prefix.gap J.y D.o (f J.y) s - Prefix.gap J.x D.o (f J.x) s| ≤ 2 * J.δ := by
  unfold Prefix.gap
  rw [hf, sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add (J.de _) (J.de _))

theorem Move.cutoffs (J : Move D) (I : Ival) :
    |Prefix.cutoff D.n J.y D.o I - Prefix.cutoff D.n J.x D.o I| ≤ J.δ := by
  unfold Prefix.cutoff
  rw [← sub_mul, abs_mul, abs_of_pos J.e0]
  exact (mul_le_of_le_one_right (abs_nonneg _) J.e1).trans (J.cut I)

theorem inv_move {a b x y : ℝ} (J : Move D) (ha : m D ≤ a) (hb : m D ≤ b)
    (hab : |b-a| ≤ J.δ) (hxy : |y-x| ≤ 2 * J.δ) :
    Bound (J.δ / m D) 1 1 (K D) (D.χ.fδ a x) (D.χ.fδ b y) := by
  have hm := J.mp
  have hv := J.δ0
  have h1 : 1 / m D ≤ 1 * (K D / 2) := by unfold K; field_simp; norm_num
  refine ⟨J.kp.le, (QUJetCalc.abs_fδ_le D.χ J.χ0 (hm.trans_le ha) x).trans
    ((one_div_le_one_div_of_le hm ha).trans h1),
    (QUJetCalc.abs_fδ_le D.χ J.χ0 (hm.trans_le hb) y).trans
    ((one_div_le_one_div_of_le hm hb).trans h1), ?_⟩
  refine (inv_diff J.χ0 J.χ1 hm ha hb hab hxy).trans ?_
  unfold K
  field_simp
  linarith

end QAPair
