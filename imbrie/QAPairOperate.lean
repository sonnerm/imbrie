import imbrie.QAPairInverse
import imbrie.QAPairRay

/-! # Hard regular words yield bounded generators and pending residuals -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.CrowdedRun

namespace QAPair
variable {D : Setup} {L : ℕ} {J : Move D}

variable {f : Disorder → Prefix.Regular L} {y : I1ZRoster.RT L}

theorem min_cut (J : Move D) (h : QULa.HardRT J.mask D.o y)
    (h0 : 0 ≤ y.visit.lo) (hna : ¬ ∃ t, Ray D.o J.x J.y y.visit t) :
    m D ≤ Prefix.cutoff D.n J.x D.o y.visit ∧ m D ≤ Prefix.cutoff D.n J.y D.o y.visit :=
  ⟨mul_le_mul_of_nonneg_right (J.lower y h h0 (no_agree hna) hna).1 J.e0.le,
    mul_le_mul_of_nonneg_right (J.lower y h h0 (no_agree hna) hna).2 J.e0.le⟩

theorem invert (hf : Reg J 1 f y) (h : QULa.HardRT J.mask D.o y) :
    Reg J 1 (fun x => Prefix.invert D.χ D.n x D.o (f x)) y := by
  have hloc := Prefix.Inventory.local_invert hf.2.1.1 D.χ D.n
  refine ⟨hf.1, ⟨hloc, hf.2.1.2.1, scale_inv hf⟩, fun s => ?_⟩
  have hx := (I1ZSkel.sk_eq_iff.mp (hf.1 J.x)).2.1
  have hy := (I1ZSkel.sk_eq_iff.mp (hf.1 J.y)).2.1
  have hu := hf.2.2 s
  simp only [Bool.false_eq_true, ↓reduceIte] at hu
  have hn := mul_nonneg J.kp.le hu.nonneg
  by_cases ha : ∃ t, Ray D.o J.x J.y y.visit t
  · obtain ⟨t,ht⟩ := ha
    have he : (Prefix.invert D.χ D.n J.y D.o (f J.y)).row s =
        (Prefix.invert D.χ D.n J.x D.o (f J.x)).row s :=
      (scale_inv hf t ht s).trans (one_mul _)
    simp only [↓reduceIte, he]
    have hb := inv_size J (g := Prefix.gap J.x D.o (f J.x) s) hu.nonneg
      (QUJetOcc.radius_nonneg (Prefix.Inventory.box D.o y.visit) J.x) hu.left
    simp only [Prefix.invert, hx]
    exact ⟨hn, hb, hb, by rw [sub_self, abs_zero]; exact mul_nonneg hn (div_nonneg J.δ0 J.mp.le)⟩
  · obtain ⟨ha, hb⟩ := min_cut J h hf.2.1.2.1 ha
    have H := inv_move J ha hb (J.cutoffs _) (J.gaps (f := f) hf.2.1.1.flip s)
    simp only [↓reduceIte, Prefix.invert, hx, hy]
    exact (H.prod hu (cap_le _ _ _)).grow (cap_le _ _ _) (cap_le _ _ _)

theorem residual (hf : Reg J 1 f y) (h : QULa.HardRT J.mask D.o y) :
    Reg J 98 (fun x => Prefix.residual D.χ D.n x D.o (f x)) y := by
  have hloc := Prefix.Inventory.local_residual hf.2.1.1 D.χ D.n
  refine ⟨hf.1, ⟨hloc, hf.2.1.2.1, scale_res hf⟩, fun s => ?_⟩
  have hx := (I1ZSkel.sk_eq_iff.mp (hf.1 J.x)).2.1
  have hy := (I1ZSkel.sk_eq_iff.mp (hf.1 J.y)).2.1
  have hu := hf.2.2 s
  simp only [Bool.false_eq_true, ↓reduceIte] at hu
  have hw : wt D 98 y = 98 * wt D 1 y := by unfold wt; ring
  have hχ (z : ℝ) : |1 - D.χ.χ z| ≤ 1 * (98 / 2) :=
    (abs_sub _ _).trans ((add_le_add abs_one.le (J.χ0 z)).trans (by norm_num))
  simp only [Bool.false_eq_true, ↓reduceIte, Prefix.residual_filter, hx, hy, hw]
  apply Bound.prod _ hu (cap_le _ _ _)
  refine ⟨by norm_num, hχ _, hχ _, ?_⟩
  by_cases ha : ∃ t, Ray D.o J.x J.y y.visit t
  · obtain ⟨t, ht⟩ := ha
    rw [ht.ratio hf s, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (div_nonneg J.δ0 J.mp.le)
  · obtain ⟨ha, hb⟩ := min_cut J h hf.2.1.2.1 ha
    refine (filter_diff J.χ1 J.mp ha hb (J.cutoffs _) (J.gaps (f := f) hf.2.1.1.flip s)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg J.δ0 J.mp.le)

end QAPair
