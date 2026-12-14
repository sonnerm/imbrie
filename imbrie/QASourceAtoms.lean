import imbrie.QASourceMajorant
import imbrie.QFEtStart
import imbrie.QUJetPref

/-! # A two-point bound in the sum of the prefix atoms' operator norms -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Matrix ImbrieModel ImbrieModel.Prefix ImbrieModel.CrowdedRun PX
open ImbrieModel.Birth.Stage (Numerics)

namespace QASourceAtoms

theorem diagonal_of_term {L : ℕ} {x : Term L false} (hd : x.value.IsDiag) :
    x.value = diagonal (fun s => (((if s = s + x.flip then x.row s else 0) : ℝ) : ℂ)) := by
  ext s t : 1
  by_cases h : s = t
  · subst t
    rw [diagonal_apply_eq]
    simp only [Term.value, GraphRotation.op]
    split_ifs <;> simp
  · rw [hd h, diagonal_apply_ne _ h]

theorem op {L : ℕ} {d : Setup} {ω : ℝ → Disorder} {μ : ℤ → Bool}
    {lam K : ℝ} {y₀ : ℤ} {C C₁ : ℝ}
    (h : ∀ t, QUJetOcc.Hyp d ω t lam K y₀ C C₁) (hl : 0 < lam)
    {x : Occ d L false} (hx : ∀ t, QUJetOcc.RJ d ω μ t lam K x)
    (hd : ∀ t, (x.term (ω t)).value.IsDiag) (s t : ℝ) :
    ‖(x.term (ω t)).value - (x.term (ω s)).value‖ ≤
      QASourceMajorant.rate ω lam K y₀ x * |t - s| := by
  rw [diagonal_of_term (hd t), diagonal_of_term (hd s)]
  have hn := mul_nonneg (QASourceMajorant.nonneg (h 0) x) (abs_nonneg (t - s))
  refine QFEtStart.norm_diag_sub_le _ _ hn fun w => ?_
  rw [QUJetOcc.flip_const (ω := ω) x t, QUJetOcc.flip_const (ω := ω) x s]
  split_ifs
  · exact QASourceMajorant.row h hl hx w s t
  · simpa only [sub_zero, abs_zero] using hn

variable (P : PX.Params) (nm : Numerics) (μ : ℤ → Bool) (o : ℤ) (L : ℕ)

def bill (x y : Disorder) : ℝ :=
  ∑ p : I1YDefs.PosIdxY (FC.sOutYm P μ o L),
    ‖(FC.posTermYm P nm μ y o L p.1).value - (FC.posTermYm P nm μ x o L p.1).value‖

theorem diag (x : Disorder) (i : I1ZDefs.PosIdxR (FC.sOutYm P μ o L)) :
    (FC.posTermYm P nm μ x o L i).value.IsDiag :=
  (Prefix.run_diagonal _ _ _ _ _ _ _ _ _ _ (List.get_mem _ _)).1

theorem estimate (ω : ℝ → Disorder) {lam K : ℝ} {y₀ : ℤ} {C C₁ : ℝ}
    (h : ∀ t, QUJetOcc.Hyp (QUJetPref.setup P nm o) ω t lam K y₀ C C₁) (hl : 0 < lam)
    (hBP : |P.γ| * K * AFCountInduct.prefixBase (QUJetPref.setup P nm o) (PX.SB.K P) ≤ 1)
    (s t : ℝ) :
    bill P nm μ o L (ω s) (ω t) ≤
      lam⁻¹ * ((PX.SB.K P + 1) * (|P.γ| * AFCountInduct.prefixBase (QUJetPref.setup P nm o) (PX.SB.K P))) *
      |t - s| := by
  let xs := QUJetPref.Pd P nm μ o L (ω 0)
  let X := fun p : I1YDefs.PosIdxY (FC.sOutYm P μ o L) =>
    xs[p.1.1.val]'(QUJetPref.lt_Pd P nm μ o L (ω 0) p.1)
  let g := QASourceMajorant.rate (L := L) (d := QUJetPref.setup P nm o) ω lam K y₀
  have h1 : bill P nm μ o L (ω s) (ω t) ≤ (∑ p, g (X p)) * |t - s| := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [QUJetPref.posTerm_eq P nm μ o L (ω 0), QUJetPref.posTerm_eq P nm μ o L (ω 0)]
    refine op (μ := μ) h hl (x := X p) (fun u => ?_) (fun u => ?_) _ _
    · exact (QUJetOcc.rj_run (L := L) (μ := μ) (h u) (ω 0) (PX.SB.K P) (PX.SB.K P)).2 _ (List.getElem_mem _)
    · have hd := diag P nm μ o L (ω u) p.1
      rw [QUJetPref.posTerm_eq P nm μ o L (ω 0)] at hd
      exact hd
  have h2 := QUJetPref.sum_posIdx_le P nm μ o L (ω 0) g (QASourceMajorant.nonneg (h 0))
  have h3 := QASourceMajorant.total (μ := μ) (L := L) (h 0) hl (PX.SB.K P) (PX.SB.K P) hBP
  exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) (abs_nonneg _))

theorem still {ω : ℝ → Disorder} (hl : QUPreLine.Line ω) {y₀ : ℤ} (hy : μ y₀ = false)
    (hf : QUPreLine.OnlyField ω y₀) (s t : ℝ) :
    bill P nm μ o L (ω s) (ω t) = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  obtain ⟨f, hg, he⟩ := QUPreLine.good_posTermYm hl P nm μ o L p.1
  rw [he s, he t]
  have hval (u : ℝ) : (f u).value = (f 0).value := by
    ext a b : 1
    simp only [Term.value, GraphRotation.op, hg.flip u, hg.still y₀ hy hf u a]
  rw [hval s, hval t, sub_self, norm_zero]

end QASourceAtoms
