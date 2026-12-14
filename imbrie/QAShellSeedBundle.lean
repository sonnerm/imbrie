import imbrie.QAShellBundle

/-! # Starting the product estimate with the undifferentiated seed -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW

namespace QAShell
variable {L : ℕ} {P : Params} {Y Z : GState L}
    {E : ℝ}

theorem seed_bundle (h : Tiny P.ε) (hB : P.B = 162) (e : I1RLDefs.LocIso (QUNear.UL L) Y Z)
    (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx)
    (hq : Weak.reset P Y.st i ≤ (Y.st.ord.entry i).grade)
    (hp : (t.conns.map fun k => (Y.st.atom k).grade).sum ≤ 2 * (Y.st.ord.entry i).grade)
    (he : 0 ≤ E)
    (ha : let g := Y.st.ord.entry i
      ‖g.op‖ ≤ |g.weight| * P.Γ^g.grade)
    (hd : let g := Y.st.ord.entry i
      ‖(Z.st.ord.entry (QUNear.eoU e i)).op - g.op‖ ≤ rate P.ε g.weight (Weak.reset P Y.st i) * E) :
    let g := Y.st.ord.entry i
    Bundle (seed e i) 2 (rate P.ε g.weight (Weak.reset P Y.st i))
      (bonus P Y.st i t * P.ε^(2*g.grade)) 1 E := by
  intro g
  have hi := h.pos
  have hu := rate_pos hi g.weight (Weak.reset P Y.st i)
  have ht : rate P.ε g.weight g.grade ≤ rate P.ε g.weight (Weak.reset P Y.st i) := by
    unfold rate
    exact mul_le_mul_of_nonneg_left (h.power (by gcongr)) (abs_nonneg _)
  have hb := (bonus_range h i t).1
  have hg := bonus_floor (t := t) (i := i) h hp
  refine ⟨⟨mul_nonneg (by norm_num) (norm_nonneg _),mul_nonneg (by norm_num) (norm_nonneg _)⟩,
    hu,by norm_num,?_,?_⟩
  · change 2 * ‖g.op‖ ≤ _
    change ‖g.op‖ ≤ |g.weight| * P.Γ^g.grade at ha
    rw [full_rate h hB,show 4*g.grade = 2*g.grade + 2*g.grade by omega,pow_add] at ha
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha.trans
      (mul_le_mul ht (mul_le_mul_of_nonneg_right hg (by positivity)) (by positivity) hu)) (by norm_num)
  · change 2 * ‖(Z.st.ord.entry (QUNear.eoU e i)).op - g.op‖ ≤ _
    refine (mul_le_mul_of_nonneg_left
      hd (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

end QAShell
