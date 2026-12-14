import imbrie.QAPairData

/-! # A single block can dilate even when its radius is arbitrarily small -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel ImbrieModel.CrowdedRun
open ImbrieModel.Birth.Geometry (Ival)

namespace QAPair
variable {D : Setup} {L : ℕ} {J : Move D}

theorem Ray.sub {o : ℤ} {x y : Disorder} {I J : Ival} {t : ℝ}
    (h : Ray o x y J t) (hI : I ≤ J) : Ray o x y I t :=
  ⟨h.1, Prefix.Inventory.restrict_agreement hI h.2⟩

theorem no_agree {o : ℤ} {x y : Disorder} {I : Ival}
    (hn : ¬ ∃ t, Ray o x y I t) :
    ¬ Birth.Records.AgreeOn (Prefix.Inventory.box o I) x y := by
  intro ha
  apply hn
  refine ⟨1, one_pos, ?_⟩
  have he : QFEtStartCollar.dilω 1 x = x := by
    obtain ⟨f,g,h⟩ := x
    simp [QFEtStartCollar.dilω, field, transverse, bond]
  rwa [he]

variable {t : ℝ} {f : Disorder → Prefix.Regular L} {a : I1ZRoster.RT L} {c : ℝ}

theorem Ray.cut (h : Ray D.o J.x J.y a.visit t) :
    Prefix.cutoff D.n J.y D.o a.visit = t * Prefix.cutoff D.n J.x D.o a.visit := by
  change rad D.o J.y a.visit * _ = t * (rad D.o J.x a.visit * _)
  unfold rad
  rw [← Prefix.Inventory.radius_agrees _ h.2, QFEtStartCollar.radius_dilω h.1.le, mul_assoc]

theorem Ray.gap (h : Ray D.o J.x J.y a.visit t) (hf : Reg J c f a) (s : Config L) :
    Prefix.gap J.y D.o (f J.y) s = t * Prefix.gap J.x D.o (f J.x) s := by
  have ha : Birth.Records.AgreeOn (Prefix.Inventory.box D.o (f J.y).visit)
      (QFEtStartCollar.dilω t J.x) J.y := by rw [(I1ZSkel.sk_eq_iff.mp (hf.1 J.y)).2.1]; exact h.2
  rw [← Prefix.Inventory.gap_agrees _ _ _ _ ha s, Prefix.gap, Prefix.gap,
    QFEtStartCollar.bareEnergy_dilω, QFEtStartCollar.bareEnergy_dilω, hf.2.1.1.flip, mul_sub]

theorem Ray.ratio (h : Ray D.o J.x J.y a.visit t) (hf : Reg J c f a) (s : Config L) :
    Prefix.gap J.y D.o (f J.y) s / Prefix.cutoff D.n J.y D.o a.visit =
    Prefix.gap J.x D.o (f J.x) s / Prefix.cutoff D.n J.x D.o a.visit := by
  rw [h.gap hf s, Ray.cut (J := J) (a := a) h, mul_div_mul_left _ _ h.1.ne']

theorem scale_inv (hf : Reg J c f a) :
    Scales J (fun w => Prefix.invert D.χ D.n w D.o (f w)) a := by
  intro u h s
  have hs : (f J.y).row s = u * (f J.x).row s := hf.2.1.2.2 u h s
  simp only [Prefix.invert, (I1ZSkel.sk_eq_iff.mp (hf.1 J.x)).2.1, (I1ZSkel.sk_eq_iff.mp (hf.1 J.y)).2.1,
    h.gap hf s, Ray.cut (J := J) (a := a) h, QFEtStartCollar.fδ_smul _ h.1.ne', hs, ↓reduceIte, one_mul]
  have := h.1
  field_simp

theorem scale_res (hf : Reg J c f a) :
    Scales J (fun w => Prefix.residual D.χ D.n w D.o (f w)) a := by
  intro u h s
  have hs : (f J.y).row s = u * (f J.x).row s := hf.2.1.2.2 u h s
  simp only [Prefix.residual_filter, (I1ZSkel.sk_eq_iff.mp (hf.1 J.x)).2.1, (I1ZSkel.sk_eq_iff.mp (hf.1 J.y)).2.1,
    h.ratio hf s, hs, Bool.false_eq_true, ↓reduceIte]
  ring

end QAPair
