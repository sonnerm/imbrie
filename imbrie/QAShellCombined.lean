import imbrie.QAGaugeWindowMotion
import imbrie.QAShellLocalCost

/-! # Small variation versus saturation of the physical cap -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW

namespace QAShell
variable {L : ℕ} {P : Params} {Y Z : GState L} {e : I1RLDefs.LocIso (QUNear.UL L) Y Z}
    {E R D x g : ℝ}

theorem large_radius (h : Tiny P.ε) (hB : P.B = 162) (X : State L)
    (i : X.ord.idx) (t : ShellIx X.aIdx) (hc : ¬ Weak.Crowded P X i)
    (hE : bonus P X i t ≤ E) :
    Weak.tM P X i t ≤ P.ε ^ (-((X.ord.entry i).grade:ℝ)/20) *
      (rate P.ε (Weak.tWeight P X i t) (Weak.tGrade P X i t) * E) * bonus P X i t := by
  have hi := h.pos
  let n := (X.ord.entry i).grade
  let p := Weak.tGrade P X i t
  let w := Weak.tWeight P X i t
  let m := (t.conns.map fun k => (X.atom k).grade).sum
  have hb : bonus P X i t = P.ε ^ m := by rw [bonus,ite_eq_right hc]
  have hp : m+m ≤ 4 * p := by unfold p Weak.tGrade m; omega
  rw [hb] at hE ⊢
  have hF : 1 ≤ P.ε ^ (-(n:ℝ)/20) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hi h.one (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hw := rate_pos hi w p
  have he := (pow_nonneg hi.le m).trans hE
  calc
    _ ≤ |w| * P.Γ ^ p := mul_le_mul_of_nonneg_right (le_abs_self w)
      (pow_nonneg (Real.rpow_nonneg hi.le _) _)
    _ = rate P.ε w p * P.ε ^ (4*p) := full_rate h hB
    _ ≤ rate P.ε w p * P.ε ^ (m+m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi.le h.one hp) hw
    _ ≤ P.ε ^ (-(n:ℝ)/20) * (rate P.ε w p * E) * P.ε ^ m := by
      rw [pow_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hE hw).trans (le_mul_of_one_le_left (by positivity) hF))
        (by positivity)

theorem Local.combined (h : Tiny P.ε) (hP : P.Valid) (h4 : J4 P Y.st)
    (hB : P.B = 162) (hχ : P.χ = Birth.Stage.Cutoff.witness) (haux : P.δaux = QPConstEx.δT)
    (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) (hn : 1 ≤ (Y.st.ord.entry a.1.1).grade)
    (u : Local P e a.1.1 a.1.2 E R D) (hx : x ≤ g + cost e P R D a.1.1 a.1.2)
    (hx0 : 0 ≤ x) (hg : 0 ≤ g)
    (hc : Weak.Crowded P Y.st a.1.1 →
      x ≤ rate P.ε (QULocNF.twN P Y.st (QUNv.lF P Y) a) (QULocNF.tgN P Y.st (QUNv.lF P Y) a) / 1024) :
    QAGauge.testDiff P Y a x ≤ 2 * (g + P.ε ^ (-((Y.st.ord.entry a.1.1).grade:ℝ)/20) *
      (rate P.ε (QULocNF.twN P Y.st (QUNv.lF P Y) a) (QULocNF.tgN P Y.st (QUNv.lF P Y) a) * E) *
      bonus P Y.st a.1.1 a.1.2) := by
  have hi := h.pos
  by_cases hs : E ≤ bonus P Y.st a.1.1 a.1.2
  · have ht : a.1.2 ∈ Weak.shells Y.st a.1.1 :=
      (Finset.mem_filter.mp ((I1JNat.mem_accSet P Y.st (QUNv.lF P Y) a.1).mp a.2).2).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (u.small h hP h4 hB hχ haux ht hn hs)) (by norm_num : (0:ℝ) ≤ 2))
    unfold QAGauge.testDiff
    split
    · linarith
    exact mul_le_mul_of_nonneg_left ((min_le_right ..).trans hx) (by norm_num)
  have hE := le_of_not_ge hs
  unfold QAGauge.testDiff
  split
  · next hcrowd =>
      have h1 : bonus P Y.st a.1.1 a.1.2 = 1 := by rw [bonus,ite_eq_left hcrowd]
      rw [h1,mul_one]
      rw [h1] at hE
      have h2 : 1 ≤ P.ε ^ (-((Y.st.ord.entry a.1.1).grade:ℝ)/20) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hi h.one (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
      have hr := rate_pos hi (QULocNF.twN P Y.st (QUNv.lF P Y) a) (QULocNF.tgN P Y.st (QUNv.lF P Y) a)
      have hh := le_mul_of_one_le_left (mul_nonneg hr u.pos) h2
      linarith only [hh,hg,hc hcrowd,le_mul_of_one_le_right hr hE,hr]
  · next hfree =>
      exact mul_le_mul_of_nonneg_left ((min_le_left ..).trans
        ((large_radius h hB Y.st a.1.1 a.1.2 hfree hE).trans (le_add_of_nonneg_left hg))) (by norm_num)

end QAShell
