import imbrie.ext.bounded_mbl.CoreFreeLieResponse
import imbrie.ext.bounded_mbl.SweptPulledLie

/-! # Universal field-response bound for a nonlinear Lie correction

The proof of `BoundedMBL.SweptRepairThirdFeedbackField.correction_price`
uses the following two general Lie tails. They carry no model-specific history.
-/

noncomputable section
open MBL Matrix BoundedMBL
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.ClearLiePrice
open BoundedMBL.Multiscale BoundedMBL.Interaction
variable {L : ℕ}

theorem appended {ι κ χ η : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype η]
    (A : Interaction L ι) (B : Interaction L κ) (V : Interaction L χ) (W : Interaction L η) (μ : ℝ) :
    responseMass μ (A.append V) (B.append W)≤responseMass μ A B+responseMass μ V W := by
  have eq {α β : Type} [Fintype α] [Fintype β] (P : Interaction L α) (Q : Interaction L β) (I : Region L) :
      (P.append Q).piece I=P.piece I+Q.piece I := by
    simp [piece,append,Fintype.sum_sum_type]
    rfl
  simp only [responseMass,eq,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro I _
  rw [← mul_add,add_sub_add_comm]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.exp_pos _).le

theorem kept_mass {ι κ : Type} [Fintype ι] [Fintype κ]
    (R R' : Interaction L ι) (V V' : Interaction L κ) (μ : ℝ) :
    responseMass μ (SweptPulledLie.kept R V) (SweptPulledLie.kept R' V') ≤
      responseMass μ R R'+responseMass μ V V' := by
  apply (appended R R' (scaled (-1) V) (scaled (-1) V') μ).trans_eq
  apply congrArg (responseMass μ R R'+·)
  unfold responseMass
  apply Finset.sum_congr rfl
  intro I _
  simp only [piece_scaled,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,neg_sub_neg]
  rw [norm_sub_rev]

private theorem kept_bank {ι κ : Type} [Fintype ι] [Fintype κ] (R : Interaction L ι) (V : Interaction L κ)
    {μ b : ℝ} (rb : R.Bounded μ b) (vb : V.Bounded μ b) : (SweptPulledLie.kept R V).Bounded μ (b+b) := by
  apply bounded_append rb
  intro i
  simpa [scaled,weight] using vb i

/-- A Lipschitz constant uniform at the input suffices for a field slope
of order x after the exponential if the three input site masses are O(x).
Both inputs to the Lie series carry their actual support labels. -/
theorem correction_price_variable {L : ℕ} {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]
    (A A' : Interaction L ι) (R R' : Interaction L κ) (V V' : Interaction L χ)
    {μ ν M x t : ℝ} (hν : 0≤ν) (hμ : ν<μ) (hM : 0<M) (hx : 0<x) (ht : 0≤t)
    (small : (4*Real.exp 1*M/(μ-ν))*x ≤ 1/2)
    (ba : A.Bounded μ (M*x)) (ba' : A'.Bounded μ (M*x))
    (br : R.Bounded μ (M*x)) (bv : V.Bounded μ (M*x))
    (da : responseMass μ A A'≤M*t) (dr : responseMass μ R R'≤M*t)
    (dv : responseMass μ V V'≤M*t) :
    responseMass ν (SweptPulledLie.correction A R V) (SweptPulledLie.correction A' R' V') ≤
      (18*M*(4*Real.exp 1*M/(μ-ν))*x)*t := by
  let H := 4*Real.exp 1*M/(μ-ν)
  have hH : 0<H := div_pos (by positivity) (sub_pos.mpr hμ)
  let q := H*x
  have q0 : 0≤q := mul_nonneg hH.le hx.le
  have q2 : q≤1/2 := small
  have q1 : q<1 := by linarith
  have eq : 4*Real.exp 1*(M*x)/(μ-ν)=q := by dsimp [q,H]; ring
  have slope : responseMass μ A A'≤(t/x)*(M*x) := da.trans_eq (by field_simp)
  have estimate (c : ℕ → ℝ) (zero : c 0=0) (coef : ∀ n,|c n|≤(n.factorial:ℝ)⁻¹)
      {η : Type} [Fintype η] (P Q : Interaction L η) {b : ℝ} (hb : 0≤b)
      (bound : P.Bounded μ (b*(M*x))) (delta : responseMass μ P Q≤b*(M*t)) :
      responseMass ν (lieTail A P c) (lieTail A' Q c)≤(6*b*M)*q*t := by
    have p := lieTail_response_of_responseMass A A' P Q hν
      hμ (by positivity) (by positivity)
      (by positivity : 0≤t/x) ba ba' slope bound (eq.trans_lt q1) c zero coef
    dsimp only at p
    rw [eq] at p
    have hi : q/(1-q)^2≤4*q := (div_le_iff₀ (by positivity : 0<(1-q)^2)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2)
        (by linarith : 1/2≤1-q) 2) q0])
    have lo : q/(1-q)≤2*q := (div_le_iff₀ (sub_pos.mpr q1)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left q2 q0])
    rw [mul_div_assoc (responseMass _ _ _)] at p
    apply p.trans
    calc
      _ ≤ (t/x*(b*(M*x)))*(4*q)+(b*(M*t))*(2*q) := add_le_add
        (mul_le_mul_of_nonneg_left hi (by positivity)) (mul_le_mul delta lo (by positivity) (by positivity))
      _ = _ := by field_simp; ring
  have ve := estimate elimCoeff (by norm_num [elimCoeff])
    (fun n => by simpa only [abs_of_nonneg (elimCoeff_bounds n).1] using (elimCoeff_bounds n).2) V V'
    (b:=1) (by norm_num) (by simpa using bv) (by simpa using dv)
  have re := estimate transportCoeff (by simp [transportCoeff])
    (fun n => by simpa only [abs_of_nonneg (transportCoeff_bounds n).1] using (transportCoeff_bounds n).2)
    (SweptPulledLie.kept R V) (SweptPulledLie.kept R' V') (b:=2) (by norm_num)
    (by simpa only [two_mul] using kept_bank R V br bv)
    (by rw [two_mul]; exact (kept_mass R R' V V' _).trans (add_le_add dr dv))
  exact ((appended (lieTail A V elimCoeff) (lieTail A' V' elimCoeff) _ _ _).trans (add_le_add ve re)).trans_eq (by dsimp [q,H]; ring)

theorem correction_price (M : ℝ) (hM : 0<M) :
    ∃ δ B : ℝ,0<δ ∧ 0<B ∧ ∀ {x t : ℝ},0<x → x≤δ → 0≤t →
    ∀ {L : ℕ} {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]
      (A A' : Interaction L ι) (R R' : Interaction L κ) (V V' : Interaction L χ),
      A.Bounded (1/256) (M*x) → A'.Bounded (1/256) (M*x) →
      R.Bounded (1/256) (M*x) → V.Bounded (1/256) (M*x) →
      responseMass (1/256) A A'≤M*t → responseMass (1/256) R R'≤M*t →
      responseMass (1/256) V V'≤M*t →
      responseMass (1/512) (SweptPulledLie.correction A R V) (SweptPulledLie.correction A' R' V')≤B*x*t := by
  let H := 4*Real.exp 1*M/(1/256-1/512)
  have hH : 0<H := by dsimp [H]; positivity
  refine ⟨1/(2*H),18*M*H,by positivity,by positivity,?_⟩
  intro x t hx sm ht L ι κ χ _ _ _ A A' R R' V V' ba ba' br bv da dr dv
  apply correction_price_variable A A' R R' V V' (by norm_num) (by norm_num) hM hx ht _ ba ba' br bv da dr dv
  have h := (le_div_iff₀ (by positivity : 0<2*H)).mp sm
  change H*x ≤ 1/2
  linarith

end ImbrieModel.Multiscale.ClearLiePrice
