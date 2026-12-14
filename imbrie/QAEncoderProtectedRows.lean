import imbrie.QAEncoderProtectedRun
import imbrie.QAExcessRow

/-! # Reading the later-clock estimates for free and core radial rows -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected

section Row

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "B₀" => I1WRun.boxS (QPRun.RuleFam.bp F₀) (QPRun.RuleFam.P F₀ γ) 0 L (k+1) (I1VCompose.tS τ)
local notation "S₀" => QARadial.columns e B₀
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ

theorem free_rate {ε : ℝ} (hε : 0 ≤ ε) (h1 : ε ≤ 1/2) :
    4 * rate ε 0 ≤ 3 / 16 := by
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε h1 (2 * QPConstEx.aT 0))
    (by norm_num : (0 : ℝ) ≤ 4))
  norm_num [QPConstEx.aT_zero]

def RunBudget (T : QUNv.TwoRun L) (V U : ℕ → Finset (Fin L)) (i N : ℕ) (ε D : ℝ) : Prop :=
  ∀ ok : T.OK N, Reserves T V U i N ok ε D

def LocalCaps (T : QUNv.TwoRun L) (V U : ℕ → Finset (Fin L)) (i N : ℕ) (b : ℝ) : Prop :=
  ∃ (M : ℕ → ℝ) (Ψ : QAExcess.Frames T), (∀ j, i ≤ j → j < N → LocalMatches T j (V j) (M j)) ∧
    (∑ j ∈ Finset.Ico i N, (M j + localBill T Ψ j (U j))) ≤ b

variable {V U : ℕ → Finset (Fin L)}

theorem free_of_reserves (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    {x y : QPT1Price.coords e → ℝ} (hx : x ∈ D₀) (hy : y ∈ D₀)
    (c : QPT1Price.coords e)
    (hp : RunBudget (QARoster.pair F₀ p₀ γ L e r.1 x y) V U 0 J₀ ε₀ |y c - x c|) :
    LocalCaps (QARoster.pair F₀ p₀ γ L e r.1 x y) V U 0 J₀ (3 / 16 * |y c - x c|) := by
  have hFT : (QPConstEx.FT P.densityBound).InRange γ := QPConstEx.inRange_of_c hγ
  obtain ⟨hε,he⟩ := QPConstEx.eps_of_inRange hFT
  have h1 := he.le.trans (QPConstEx.εb_le_half _)
  have ok := QAExcess.ok_of_domain hγ hr hx hy
  obtain ⟨M,Ψ,hm,hb⟩ := paid_later ok (Nat.zero_le _) hε.le h1 (abs_nonneg _)
    (QAExcess.pair_finite (QUDRFin.legal_F3g P QUConst.qStar hγ) x y) (hp ok)
  exact ⟨M,Ψ,hm,hb.trans (mul_le_mul_of_nonneg_right (free_rate hε.le h1) (abs_nonneg _))⟩

theorem column_rescale {κ : Type} (S : Finset κ) (c : ℝ) (x : κ → ℝ) (u : ℝ) :
    c * (∑ j ∈ S, |x j - SLPolar.dil S u x j|) = (∑ j ∈ S, c * |x j|) * |u-1| := by
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : x j - SLPolar.dil S u x j = -((u-1) * x j) := by
    simp only [SLPolar.dil, hj, ↓reduceIte]; ring
  rw [he,abs_neg,abs_mul]
  ring

theorem core_of_reserves (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    {x : QPT1Price.coords e → ℝ} {u : ℝ}
    (hx : x ∈ D₀) (hy : SLPolar.dil S₀ u x ∈ D₀) (h : QAChoose.Selected J₀ r k τ)
    (hp : RunBudget (QARoster.pair F₀ p₀ γ L e r.1 x (SLPolar.dil S₀ u x)) V U (k+1) J₀ ε₀
      (∑ j ∈ S₀, |x j - SLPolar.dil S₀ u x j|)) :
    LocalCaps (QARoster.pair F₀ p₀ γ L e r.1 x (SLPolar.dil S₀ u x)) V U (k+1) J₀
      ((∑ j ∈ S₀, (8 * rate ε₀ (k+1)) * |x j|) * |u-1| / 2) := by
  have hFT : (QPConstEx.FT P.densityBound).InRange γ := QPConstEx.inRange_of_c hγ
  obtain ⟨hε,he⟩ := QPConstEx.eps_of_inRange hFT
  have h1 := he.le.trans (QPConstEx.εb_le_half _)
  have ok := QAExcess.ok_of_domain hγ hr hx hy
  obtain ⟨M,Ψ,hm,hb⟩ := paid_later (i := k+1) ok h.lt hε.le h1
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (QAExcess.pair_finite (QUDRFin.legal_F3g P QUConst.qStar hγ) x (SLPolar.dil S₀ u x)) (hp ok)
  refine ⟨M,Ψ,hm,?_⟩
  rw [← column_rescale]
  rw [show (4 : ℝ) = 8 / 2 by norm_num, div_mul_eq_mul_div, div_mul_eq_mul_div] at hb
  exact hb.trans_eq (congrArg (fun s => 8 * rate ε₀ (k+1) * s / 2)
    (Finset.sum_congr rfl fun j hj => by simp only [SLPolar.dil, hj, ↓reduceIte]))

end Row
end QAProtected
