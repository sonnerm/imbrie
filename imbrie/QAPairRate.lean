import imbrie.QAPairData
import imbrie.QPS2Inv

/-! # Operator-norm estimate for a localized move of any of the three coordinate types -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel ImbrieModel.CrowdedRun

namespace QAPair
variable {D : Setup} {L : ℕ} {J : Move D}

def Hit (z : ℤ) (y : I1ZRoster.RT L) := y.visit.Mem z ∨ y.visit.Mem (z+1)
def rate (J : Move D) (c : ℝ) (y : I1ZRoster.RT L) := if Hit J.z y then (m D)⁻¹ * wt D c y else 0

variable {c : ℝ} {f : Disorder → Prefix.Regular L} {y : I1ZRoster.RT L}

theorem Reg.op (h : Reg J c f y) : 0 ≤ rate J c y ∧
    ‖(f J.y).value - (f J.x).value‖ ≤ rate J c y * J.δ := by
  unfold rate
  split
  next =>
    have hp : 0 ≤ wt D c y := (h.2.2 0).nonneg
    refine ⟨mul_nonneg (inv_nonneg.mpr J.mp.le) hp, ?_⟩
    have he : (f J.y).value - (f J.x).value =
        GraphRotation.op (f J.y).flip (fun w => (f J.y).row w - (f J.x).row w) := by
      ext a b : 1
      simp only [Prefix.Term.value, GraphRotation.op, Matrix.sub_apply, h.2.1.1.flip]
      split_ifs <;> simp
    rw [he]
    apply GraphRotation.ConnectorGraded.TailBound.op_norm_le
    intro s
    have hd : |(f J.y).row s - (f J.x).row s| ≤ wt D c y * (J.δ / m D) :=
      (h.2.2 s).delta
    exact hd.trans_eq (by ring)
  next hn =>
    have he := h.2.1.1.eq_of_agree (by
      rw [(I1ZSkel.sk_eq_iff.mp (h.1 J.x)).2.1]
      exact J.away _ hn)
    rw [he, sub_self, norm_zero, zero_mul]
    exact ⟨le_rfl, le_rfl⟩

theorem rate_env (J : Move D) {W ε u φ : ℝ} (hW : 0 ≤ W) (hε : 0 < ε)
    (hc : 0 ≤ c) (hk : (m D)⁻¹ * (K D)⁻¹ * c ≤ W)
    (hγ : base D ≤ ε ^ u) (hv : Hit J.z y → φ ≤ y.deg) :
    rate J c y ≤ QPS2.env W ε u (y.wt : ℝ) y.deg 0 φ := by
  have hl := J.mp
  have hp := J.kp
  have hb : 0 ≤ base D := by unfold base; positivity
  unfold rate
  split
  next hy =>
    rw [QPS2.env, Nat.cast_zero, max_eq_left (Nat.cast_nonneg _), max_eq_left (hv hy),
      Real.rpow_mul hε.le, Real.rpow_natCast]
    calc
      _ = ((m D)⁻¹ * (K D)⁻¹ * c) * (y.wt : ℝ) * base D ^ y.deg := by unfold wt; ring
      _ ≤ ((m D)⁻¹ * (K D)⁻¹ * c) * |(y.wt : ℝ)| * base D ^ y.deg := by
        gcongr
        exact le_abs_self _
      _ ≤ _ := by gcongr
  next =>
    exact QPS2.env_nonneg hW hε.le _ _ _ _

end QAPair

