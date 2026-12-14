import imbrie.ext.bounded_mbl.LieFieldResponse

/-! # Installing the real diagonal on the same physical support -/

open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale
variable {L : ℕ} {ι : Type} [Fintype ι]

def realDiag (T : Op L) := diagonal fun s => ((T s s).re : ℂ)

theorem norm_realDiag (T : Op L) : ‖realDiag T‖≤‖T‖ := by
  rw [realDiag,l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg T)).mpr
  intro s
  simpa using (Complex.abs_re_le_norm _).trans (entry_le_norm T s s)

private theorem norm_sub_realDiag (T : Op L) : ‖T-realDiag T‖≤2*‖T‖ := by
  calc
    _ ≤ ‖T‖+‖realDiag T‖ := norm_sub_le T (realDiag T)
    _ ≤ _ := by linarith only [norm_realDiag T]

private theorem realDiag_sub (X Y : Op L) : realDiag (X-Y)=realDiag X-realDiag Y := by
  simp only [realDiag,Matrix.sub_apply,Complex.sub_re,Complex.ofReal_sub,← diagonal_sub]

def Interaction.diagPart (A : Interaction L ι) : Interaction L ι where
  region := A.region
  term j := realDiag (A.term j)
  supported j k out P := by
    ext s t
    rw [realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases eq : ∀ l, l≠k → s l=t l
    · have h := A.diagonal_entry_congr j s t (fun l hl => eq l (fun e => out (e ▸ hl)))
      simp only [h,mul_comm]
    · simp [siteOp,eq]

def Interaction.offPart (A : Interaction L ι) := Interaction.difference A A.diagPart rfl

theorem Interaction.diagPart_total (A : Interaction L ι) :
    A.diagPart.total=realDiag A.total := by
  ext s t
  by_cases eq : s=t
  · subst t; simp [diagPart,total,realDiag,Matrix.sum_apply]
  · simp [diagPart,total,realDiag,Matrix.sum_apply,diagonal_apply_ne _ eq]

theorem Interaction.offPart_total (A : Interaction L ι) : A.offPart.total=A.total-realDiag A.total := by
  rw [← A.diagPart_total,Interaction.total,Interaction.total,Interaction.total,← Finset.sum_sub_distrib]
  rfl

omit [Fintype ι] in
theorem Interaction.diagPart_real (A : Interaction L ι) : A.diagPart.RealDiagonal := by
  intro j; simp [diagPart,realDiag]

omit [Fintype ι] in
theorem Interaction.part_intervals (A : Interaction L ι) (h : A.Intervals) :
    A.diagPart.Intervals ∧ A.offPart.Intervals := by
  constructor <;> intro j nz <;> apply h j <;> intro eq <;> apply nz
  · simp [diagPart,realDiag,eq]
  · simp [offPart,Interaction.difference,diagPart,realDiag,eq]

theorem Interaction.offPart_bound (A : Interaction L ι) {μ b : ℝ} (h : A.Bounded μ b) :
    A.offPart.Bounded μ (2*b) := by
  intro i
  apply le_trans _ (mul_le_mul_of_nonneg_left (h i) (by norm_num : (0:ℝ)≤2))
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
  by_cases inside : i∈A.region j
  · simp only [offPart,difference,diagPart,weight,inside,ite_true]
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact norm_sub_realDiag _
  · simp [inside,offPart,difference,diagPart]

theorem Multiscale.RemainderResponse.offPart {H : Disorder → Hulls L} {R : Disorder → Interaction L ι}
    {μ q : ℝ} (h : RemainderResponse H R μ q) :
    RemainderResponse H (fun ω => (R ω).offPart) μ (2*q) where
  region_measurable := h.region_measurable
  term_measurable := by
    intro j s t
    change Measurable fun ω => (R ω).term j s t - realDiag ((R ω).term j) s t
    apply (h.term_measurable ..).sub
    by_cases eq : s=t
    · subst t; simpa [realDiag,Function.comp_def] using Complex.measurable_ofReal.comp (Complex.measurable_re.comp (h.term_measurable j s s))
    · simp [realDiag,diagonal_apply_ne _ eq,measurable_const]
  secant := by
    intro i ω x y; dsimp only; intro hx hy
    let u := fun z => Function.update ω i.val z
    have eq (A : Interaction L ι) (S : Region L) : A.offPart.piece S = A.piece S-realDiag (A.piece S) := by
      calc
        _ = A.piece S-A.diagPart.piece S := Interaction.piece_difference A A.diagPart rfl S
        _ = _ := ?_
      congr 1
      let B := A.select fun j => A.region j=S
      change _ = realDiag B.total
      rw [← B.diagPart_total]
      apply Finset.sum_congr rfl; intro j _
      by_cases e : A.region j=S <;> simp [B,Interaction.select,Interaction.diagPart,e,realDiag]
    have inc := h.secant i ω x y hx hy
    apply le_trans _ ((mul_le_mul_of_nonneg_left inc (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
    unfold responseMass; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro S _
    rw [eq,eq,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    let X := (R (u x)).piece S
    let Y := (R (u y)).piece S
    change ‖X-realDiag X-(Y-realDiag Y)‖≤2*‖X-Y‖
    rw [show X-realDiag X-(Y-realDiag Y)=(X-Y)-realDiag (X-Y) by rw [realDiag_sub]; abel]
    exact norm_sub_realDiag (X-Y)

end BoundedMBL
