import imbrie.QUNvNF

/-! # Explicit trajectory reserve for paired word estimates

At a fixed clock each accepted shell has grade between one and nine
shell floors. A factor of one half per floor absorbs the multiplicity
of differentiated letters. It costs at most a factor of 512 on an
individual shell, uniformly in the clock and the chain length.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW QUNv

namespace QAGauge

variable {L : ℕ} {Y : GState L} {P : Params} {m p : ℕ} {ε r : ℝ}

theorem shell_floor_double (hP : P.Valid) (hβ : P.β = 39 / 40) (k : ℕ) :
    P.a k ≤ 2 * P.ashell k := by
  by_cases hc : P.kc ≤ (k : ℕ∞)
  · have hh : P.β * P.a k < (P.ashell k : ℝ) + 1 := by
      rw [P.ashell_of_le hc]
      exact Nat.lt_floor_add_one _
    have h1 : (1 : ℝ) ≤ P.ashell k := by exact_mod_cast hP.one_le_ashell k
    rw [hβ] at hh
    have h2 : (P.a k : ℝ) < 2 * (P.ashell k : ℝ) + 1 := by linarith
    have h3 : P.a k < 2 * P.ashell k + 1 := by exact_mod_cast h2
    omega
  · unfold Params.ashell
    rw [ite_eq_right hc]
    omega

theorem shell_grade_bounds (hP : P.Valid) (h4 : J4 P Y.st) (hβ : P.β = 39 / 40)
    (a : QULocNF.AccN P Y.st (lF P Y)) :
    P.ashell Y.st.k ≤ QULocNF.tgN P Y.st (lF P Y) a ∧
    QULocNF.tgN P Y.st (lF P Y) a ≤ P.ashell Y.st.k * 9 := by
  have hs := WeakA.mem_selSet_of_mem_sel P
    (I1JNat.mem_short_sel P Y.st (lF P Y) (I1JNat.acc_short P Y.st (lF P Y) a))
  refine ⟨(Weak.ashell_le_reset' P Y.st hP hs.1).trans (Weak.reset_le_tGrade P Y.st _ _),?_⟩
  have ht : a.1.2 ∈ Weak.shells Y.st a.1.1 :=
    (Finset.mem_filter.mp ((I1JNat.mem_accSet P Y.st (lF P Y) a.1).mp a.2).2).1
  have he := PZ.grade_add_conn_sum_le hP h4 a.1.1 ht
  have hcon : (Y.st.ord.entry a.1.1).grade +
      (a.1.2.conns.map fun j => (Y.st.atom j).grade).sum ≤ 3 * (Y.st.ord.entry a.1.1).grade := by
    exact_mod_cast he.trans (sub_le_self _ zero_le_two)
  have hr := Weak.reset_le_grade P Y.st hP hs.1
  have hn : (Y.st.ord.entry a.1.1).grade < P.a (Y.st.k + 1) := hs.2
  have hstep := hP.a_step Y.st.k
  have hmul := shell_floor_double hP hβ Y.st.k
  change Weak.reset P Y.st a.1.1 + (a.1.2.conns.map fun j => (Y.st.atom j).grade).sum ≤ _
  omega

def halfFloor (m : ℕ) := (1/2 : ℝ) ^ (m : ℝ)⁻¹

theorem halfFloor_bounds (hm : 1 ≤ m) :
    0 ≤ halfFloor m ∧ halfFloor m ≤ 1 ∧ 1/2 ≤ halfFloor m ∧ halfFloor m ^ m = 1/2 := by
  have h0 : 0 ≤ halfFloor m := Real.rpow_nonneg (by norm_num) _
  have h1 : halfFloor m ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have h2 : halfFloor m ^ m = 1/2 := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    unfold halfFloor
    rw [← Real.rpow_mul_natCast (by norm_num), inv_mul_cancel₀ hm'.ne', Real.rpow_one]
  have h3 := pow_le_pow_of_le_one h0 h1 hm
  rw [pow_one,h2] at h3
  exact ⟨h0,h1,h3,h2⟩

theorem halfFloor_band (hm : 1 ≤ m) (hp : m ≤ p) (hp' : p ≤ m * 9) :
    1 / 512 ≤ halfFloor m ^ p ∧ halfFloor m ^ p ≤ 1/2 := by
  obtain ⟨h0,h1,_,he⟩ := halfFloor_bounds hm
  refine ⟨?_,(pow_le_pow_of_le_one h0 h1 hp).trans_eq he⟩
  refine le_trans ?_ (pow_le_pow_of_le_one h0 h1 hp')
  rw [pow_mul,he]
  norm_num

theorem scalar_reserve (h : 0 < ε) (hu : ε ≤ 1/32) {r₀ : ℝ} (hr : r+2 ≤ r₀) :
    ε ^ r₀ ≤ 1/1024 * ε ^ r := by
  have h1 := hu.trans (by norm_num : (1 : ℝ)/32 ≤ 1)
  refine (Real.rpow_le_rpow_of_exponent_ge h h1 hr).trans ?_
  rw [Real.rpow_add h,Real.rpow_two,mul_comm]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ h.le hu 2).trans (by norm_num))
    (Real.rpow_nonneg h.le _)

theorem shell_reserve (hP : P.Valid) (hB : P.B = 162) (hu : P.ε ≤ 1/32) (hr : r ≤ 159)
    (hm : 1 ≤ m) :
    P.Γ ≤ halfFloor m * P.ε ^ r := by
  have hh := (halfFloor_bounds hm).2.2.1
  exact (scalar_reserve hP.ε_pos hu (show r+2 ≤ P.B-1 by linarith)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hP.ε_pos.le _))

theorem movement_reserve (hP : P.Valid) (hB : P.B = 162) (hu : P.ε ≤ 1/32) (hr : r ≤ 159)
    (hm : 1 ≤ m) (hp : m ≤ p) (hp' : p ≤ m*9) :
    1/1024 * (P.ε ^ r)^p + P.Γ^p ≤ (halfFloor m * P.ε ^ r)^p := by
  have hg : 0 ≤ P.Γ := Real.rpow_nonneg hP.ε_pos.le _
  have hh : P.Γ ≤ 1/1024 * P.ε ^ r :=
    scalar_reserve hP.ε_pos hu (show r+2 ≤ P.B-1 by linarith)
  have h1 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/1024) (by norm_num) (hm.trans hp)
  rw [pow_one] at h1
  refine (add_le_add le_rfl (pow_le_pow_left₀ hg hh p)).trans ?_
  rw [mul_pow,mul_pow,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [(halfFloor_band hm hp hp').1])
    (pow_nonneg (Real.rpow_nonneg hP.ε_pos.le _) _)

end QAGauge
