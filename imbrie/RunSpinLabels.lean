import imbrie.RunGap

/-! The gate and the two completed label projectors on a successful singleton birth. -/
noncomputable section
open MBL Matrix Polynomial
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RegularRun
open Prefix

/-- Display 28 in the only external context, with the two ordered off-diagonal frequencies
and exponent two. The smooth cutoff has plateaux at one quarter and one half. -/
def birthGate (M : Op 1) (threshold : ℝ) : ℝ :=
  let S := 2 / (1 + (gap₂ M / (threshold/2))^4)
  Real.smoothTransition (2-4*S)

theorem birthGate_one {M : Op 1} {s : ℝ} (hs : 0 < s) (hg : s ≤ gap₂ M) :
    birthGate M s = 1 := by
  have ratio : 2 ≤ gap₂ M / (s/2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have fourth := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ratio 4
  norm_num at fourth
  apply Real.smoothTransition.one_of_one_le
  have bound : 2 / (1 + (gap₂ M / (s/2))^4) ≤ 1/4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- In spin coordinates the upper label projector is the linear interpolation polynomial
taking values zero and one on the sorted levels. -/
def upperProjector (M : Op 1) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((gap₂ M : ℂ)⁻¹) • (spinMatrix M - (lowerLevel M : ℂ) • 1)

def lowerProjector (M : Op 1) := 1 - upperProjector M

theorem label_resolution (M : Op 1) (hM : M.IsHermitian) (hg : 0 < gap₂ M) :
    let P := lowerProjector M
    let Q := upperProjector M
    P + Q = 1 ∧ P*Q = 0 ∧ Q*P = 0 ∧ Q*Q = Q ∧ P*P = P ∧
    (lowerLevel M : ℂ) • P + (upperLevel M : ℂ) • Q = spinMatrix M := by
  intro P Q
  let lo : ℂ := lowerLevel M
  let hi : ℂ := upperLevel M
  let g : ℂ := gap₂ M
  let X := spinMatrix M - lo • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have nz : g ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have diff : hi-lo = g := by
    unfold hi lo g
    exact_mod_cast (level_spacing M).2
  have ch := (spinMatrix M).aeval_self_charpoly
  rw [level_polynomial M hM] at ch
  simp only [map_mul,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one] at ch
  have factor : spinMatrix M - hi • (1 : Matrix (Fin 2) (Fin 2) ℂ) = X - g • 1 := by
    rw [← diff]
    unfold X
    module
  change X * (spinMatrix M - hi • 1) = 0 at ch
  rw [factor,mul_sub,mul_smul_comm,mul_one,sub_eq_zero] at ch
  have QQ : Q*Q = Q := by
    change (g⁻¹ • X)*(g⁻¹ • X) = g⁻¹ • X
    rw [smul_mul_assoc,mul_smul_comm,ch,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ nz,mul_one]
  have dQ : g • Q = X := by
    change g • (g⁻¹ • X) = X
    rw [smul_smul,mul_inv_cancel₀ nz,one_smul]
  change 1-Q+Q = 1 ∧ (1-Q)*Q = 0 ∧ Q*(1-Q) = 0 ∧ Q*Q = Q ∧
    (1-Q)*(1-Q) = 1-Q ∧ lo • (1-Q) + hi • Q = spinMatrix M
  refine ⟨sub_add_cancel ..,by rw [sub_mul,one_mul,QQ,sub_self],
    by rw [mul_sub,mul_one,QQ,sub_self],QQ,?_,?_⟩
  · rw [mul_sub,mul_one,sub_mul,one_mul,QQ,sub_self,sub_zero]
  · calc lo • (1-Q) + hi • Q = lo • 1 + (hi-lo) • Q := by module
         _ = _ := by rw [diff,dQ]; unfold X; abel

theorem label_selfAdjoint (M : Op 1) (hm : M.IsHermitian) :
    (upperProjector M).IsHermitian ∧ (lowerProjector M).IsHermitian := by
  have h : (spinMatrix M).IsHermitian := by
    ext i j
    exact congrFun (congrFun hm.eq (fun _ => i)) (fun _ => j)
  have up : (upperProjector M).IsHermitian := by
    unfold upperProjector
    rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul,h.eq]
    simp
  exact ⟨up,Matrix.isHermitian_one.sub up⟩

theorem label_trace (M : Op 1) (hm : M.IsHermitian) (hg : 0 < gap₂ M) :
    (upperProjector M).trace = 1 ∧ (lowerProjector M).trace = 1 := by
  have tr : (spinMatrix M).trace = (2 : ℂ) * (center M : ℂ) := by
    have diag (i : Fin 2) : (((spinMatrix M i i).re : ℝ) : ℂ) = spinMatrix M i i := by
      apply Complex.ext
      · simp
      · have eq := congrArg Complex.im (congrFun (congrFun hm.eq (fun _ => i)) (fun _ => i))
        change (star (spinMatrix M i i)).im = (spinMatrix M i i).im at eq
        simp at eq ⊢
        linarith
    simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,center]
    push_cast
    rw [diag 0,diag 1]
    ring
  have upper : (upperProjector M).trace = 1 := by
    simp only [upperProjector,Matrix.trace_smul,Matrix.trace_sub,tr,Matrix.trace_one, Fintype.card_fin,
      lowerLevel,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,smul_eq_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hg.ne']
    ring
  refine ⟨upper,?_⟩
  norm_num [lowerProjector,upper]

/-- The one-context gate and the two pure label states read from a committed block. -/
structure StrongLabels where
  gate : ℝ
  lower : Matrix (Fin 2) (Fin 2) ℂ
  upper : Matrix (Fin 2) (Fin 2) ℂ

def Output.labels (s : Output N) : Option StrongLabels :=
  match s.ref with
  | .ordinary _ => none
  | .strong K => some ⟨birthGate K s.birthThreshold,lowerProjector K,upperProjector K⟩

theorem labels_at_birth {N : ℕ} (t : Trial N) (ω : Disorder) (o : ℤ) (b : ℕ)
    (hb : t.decision ω o b = .born) (hs : 0 < t.birthThreshold) :
    (finish ω o b t).labels =
      some ⟨1,lowerProjector (t.block ω o b),upperProjector (t.block ω o b)⟩ := by
  have hg : t.birthThreshold ≤ gap₂ (t.block ω o b) := by
    by_contra! h
    simp [Trial.decision,h] at hb
    repeat split at hb <;> simp_all
  simp only [finish,hb,↓reduceIte,Output.labels,birthGate_one hs hg]

end ImbrieModel.RegularRun
