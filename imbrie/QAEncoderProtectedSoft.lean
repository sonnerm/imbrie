import imbrie.QAEncoderProtectedDual
import imbrie.QADualSoft
import imbrie.QADualWeak
import imbrie.QADualResidual

/-! # A single pair of high-rate charges pays both weak passes -/


set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAProtected
namespace Prices

variable {L N j : ℕ} {T : QUNv.TwoRun L} {K V : ℕ → Finset (Fin L)} {W : ℝ}
  {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
variable {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}

structure Priced (T : QUNv.TwoRun L) {N : ℕ} (ok : T.OK N) (j : ℕ) (hj : j < N)
    (e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y) (V : Finset (Fin L))
    (W : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) : Prop where
  residual : QAGauge.ResidualCost T j e V (QADual.reserve W T.W.P.ε (j+1) / 4) T.W.P.ε 157 S φ dv
  motion : QAGauge.AbsMotion (QUNv.TwoRun.ctx ok j hj e) (T.πA j) (T.πB j) V
    (QADual.reserve W T.W.P.ε (j+1) / 4) 157 (QAGauge.Triangle.toll j) S φ dv

structure Prepares (T : QUNv.TwoRun L) (j : ℕ) (K V : Finset (Fin L)) : Prop where
  valid : T.W.P.Valid
  nn : QAGauge.NonnegWeights T.Y0
  heq : T.W'.P.Γ = T.W.P.Γ
  ψ : QFEcSplit.PsiPD T.par.ψ
  ϑ : ∀ s, 0 ≤ T.W.ϑ s ∧ T.W.ϑ s ≤ 1
  ψ' : QFEcSplit.PsiPD T.par'.ψ
  ϑ' : ∀ s, 0 ≤ T.W'.ϑ s ∧ T.W'.ϑ s ≤ 1
  sub : V ⊆ K
  left : QUSv.ZInv K (T.rA j).Y.st
  right : QUSv.ZInv K (T.rB j).Y.st
  grade : PX.J4 T.W.P (T.rA j).Y.st
  block : T.W.P.B = 162
  ratio : T.W.P.β = 39/40
  small : T.W.P.ε ≤ 1/32
  floor : QPConstEx.ashT j ≤ T.W.P.ashell (T.rA j).Y.st.k
  crowd : QADual.CrowdHere T.par T.W.P (T.rA j) V

theorem pass_pair (ok : T.OK N) (hj : j < N)
    (h : Prepares T j (K j) (V j)) (hw : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c)
    (hf : ∀ r, QAGauge.splitFees T j (V j) 0 T.W.P.ε r S φ dv)
    (p : Prior T K W T.W.P.ε S φ dv j e)
    (g : Priced T ok j hj e (V j) W S φ dv) :
    ∃ E, Passed T V W T.W.P.ε S φ dv j E := by
  let ε := T.W.P.ε
  have hε : 0 < ε := h.valid.ε_pos
  have hu : ε ≤ 1 := h.valid.ε_lt_one.le
  have h4 : ε ≤ 1/4 := h.small.trans (by norm_num)
  have hL (i : ℕ) := (div_nonneg hw (by norm_num : (0:ℝ) ≤ 2)).trans (QAGauge.Triangle.fund_bounds hw i).1
  have hH (i : ℕ) := hw.trans (QADual.reserve_ge hw hε hu i)
  have hl := QADual.soft (δ := 0) (M := QAGauge.Triangle.funds W j + QAGauge.Triangle.toll j * W)
    (W' := LowAfter W j) ok hj
    h.valid h.ψ h.ϑ h.ψ' h.ϑ' p.low h.sub (hL j) hd (by norm_num) (by norm_num)
    le_rfl (by rw [add_zero]; exact le_add_of_nonneg_right (mul_nonneg (QADual.toll_bounds j).1 hw))
    (QADual.low_allowance hw j) h.left h.right h.grade h.block h.ratio h.small p.major (hf 150)
    (QADual.residual h.valid hw hd h.floor g.residual)
    (QADual.slower _ _ _ h.valid h.grade h.ratio hw hd j h.floor g.motion)

  have hh := QADual.soft (δ := 0) (M := QADual.reserve W ε (j+1)/4) (W' := HighAfter W ε j) ok hj
    h.valid h.ψ h.ϑ h.ψ' h.ϑ' p.high h.sub (hH j) hd (by norm_num) (by norm_num)
    le_rfl (by rw [add_zero]; exact (le_div_iff₀' (by norm_num : (0:ℝ)<4)).mpr (QADual.reserve_four hw hε h4 j))
    (QADual.high_allowance (hH _) j) h.left h.right h.grade h.block h.ratio h.small p.major (hf 157)
    g.residual g.motion
  have low := QADual.weak (A := QAGauge.Triangle.funds W) (u := fun _ : ℕ => (150 : ℝ))
    ok h.valid h.nn h.heq h.ψ h.ϑ h.ψ' h.ϑ' hd
    (fun i _ => ⟨hL i,le_rfl⟩) hj h.crowd h.sub p.major p.low hl
  have high := QADual.weak (A := QADual.reserve W ε) (u := fun _ : ℕ => (157 : ℝ))
    ok h.valid h.nn h.heq h.ψ h.ϑ h.ψ' h.ϑ' hd
    (fun i _ => ⟨hH i,le_rfl⟩) hj h.crowd h.sub p.major p.high hh
  exact ⟨_,low.1,low.2,high.2⟩

end Prices
end QAProtected
