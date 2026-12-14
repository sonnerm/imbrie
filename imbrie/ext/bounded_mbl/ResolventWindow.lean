import imbrie.ext.bounded_mbl.ChargeReturn

/-! # Uniform resolvent bounds around a tested energy -/

open MBL Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL

private theorem entry_sandwich {m n : Type*} [Fintype n] [DecidableEq n]
    (Y : Matrix m n ℂ) (H : Matrix n n ℂ) (x y : m) (hh : ‖H‖ ≤ 2) :
    ‖(Y*H*Yᴴ) x y‖ ≤ ∑ j,(‖Y x j‖^2+‖Y y j‖^2) := by
  let v (r : m) : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j => star (Y r j))
  have sq (r : m) : ‖v r‖^2=∑ j,‖Y r j‖^2 := by simp [v,EuclideanSpace.norm_sq_eq]
  have eq : (Y*H*Yᴴ) x y=inner ℂ (v x) (toEuclideanCLM (n := n) (𝕜 := ℂ) H (v y)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,dotProduct_comm,Matrix.mul_assoc]
    simp only [Matrix.mul_apply,dotProduct,mulVec,v,Pi.star_apply,star_star,conjTranspose_apply]
  rw [eq,Finset.sum_add_distrib,← sq,← sq]
  have bound := (toEuclideanCLM (n := n) (𝕜 := ℂ) H).le_opNorm (v y)
  rw [l2_opNorm_toEuclideanCLM] at bound
  calc
    _ ≤ ‖v x‖*(‖H‖*‖v y‖) := (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hh (mul_nonneg (norm_nonneg (v x)) (norm_nonneg (v y)))
      nlinarith only [sq_nonneg (‖v x‖-‖v y‖),h]

/-- If the tested inverse factors as F P F†, an energy shift with
|d| ‖F‖² ≤ 1/2 has an inverse with the same exterior factors and a
middle matrix of norm at most two. -/
private theorem shift_factor {n : Type*} [Fintype n] [DecidableEq n] (D F P : Matrix n n ℂ)
    (dr : D*(F*P*Fᴴ)=1) (hp : ‖P‖ ≤ 1) (d : ℝ) (small : |d| * ‖F‖^2 ≤ 1/2) :
    ∃ E : Matrix n n ℂ,‖E‖ ≤ 2 ∧ (D-(d:ℂ) • 1)*(F*E*Fᴴ)=1 := by
  let M := (d:ℂ) • (P*Fᴴ*F)
  have mn : ‖M‖ ≤ 1/2 := by
    dsimp only [M]
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    apply le_trans _ small
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ (‖P‖*‖Fᴴ‖)*‖F‖ := (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
      _ ≤ _ := by rw [l2_opNorm_conjTranspose,pow_two]; nlinarith only [mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg F) (norm_nonneg F))]
  let N := (↑(Units.oneSub M (by linarith : ‖M‖ < 1))⁻¹ : Matrix n n ℂ)
  have eq : (1-M)*N=1 := (Units.oneSub M (by linarith)).val_inv
  rw [sub_mul,one_mul,sub_eq_iff_eq_add] at eq
  have oneN : ‖(1:Matrix n n ℂ)‖ ≤ 1 := by
    rw [← diagonal_one,l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  have nn : ‖N‖ ≤ 2 := by
    have est : ‖N‖ ≤ ‖(1:Matrix n n ℂ)‖+‖M‖*‖N‖ := by
      calc ‖N‖ = ‖1+M*N‖ := congrArg norm eq
           _ ≤ _ := (norm_add_le ..).trans (add_le_add_right (norm_mul_le ..) _)
    linarith only [est,oneN,mul_le_mul_of_nonneg_right mn (norm_nonneg N)]
  let E := N*P
  have resol : E=P+(d:ℂ) • ((P*Fᴴ*F)*E) := by
    change N*P=_
    conv_lhs => rw [eq]
    simp only [add_mul,one_mul,M,Matrix.smul_mul,Matrix.mul_assoc,E]
  have iden : F*E*Fᴴ=F*P*Fᴴ+(d:ℂ) • ((F*P*Fᴴ)*(F*E*Fᴴ)) := by
    conv_lhs => rw [resol]
    simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  refine ⟨E,(norm_mul_le ..).trans ((mul_le_mul nn hp (norm_nonneg P) (by norm_num)).trans_eq (by norm_num)),?_⟩
  have inv := congrArg (D*·) iden
  simp only [mul_add,Matrix.mul_smul,← Matrix.mul_assoc D (F*P*Fᴴ),dr,one_mul] at inv
  rw [sub_mul,inv,Matrix.smul_mul,one_mul,add_sub_cancel_right]

/-- A weighted pole sum at one tested energy controls a fixed return
entry simultaneously over a whole interval. The output inverse need
not use the eigenvectors or weights of the shifted energy. -/
theorem channel_return_window {L : ℕ} {m : Type*} (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L))
    (i : Fin L) (hi : i ∈ S) (s : Config L) (T : Finset (Config L))
    {a : ℝ} (sign : a^2=1) (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s))
    (z : ℝ) (ω : Disorder) (B : Matrix m T ℂ) (x y : m) {g : ℝ} (hg : 0 < g)
    (gap : ∀ j,g ≤ |channelPole J Δ o S i s T a z j ω|) (d : ℝ) (hd : |d| ≤ g) :
    let W := diagonal (fun j : T => (chargeScale S s T a j:ℂ))
    let U := (channelBasis J Δ o S i s T a z ω : Matrix T T ℂ)
    let X := B*W*U
    let p (j : T) := channelPole J Δ o S i s T a z j ω
    let D := chargeChannel J Δ o S i s T (z+d) ω
    ∃ R : Matrix T T ℂ,D*R=1 ∧ R*D=1 ∧
      ‖(B*R*Bᴴ) x y‖ ≤ ∑ j,(‖X x j‖^2+‖X y j‖^2)/|p j| := by
  intro W U X p D
  let q (j : T) := (Real.sqrt |p j|)⁻¹
  let Q := diagonal (fun j : T => (q j:ℂ))
  let P := diagonal (fun j : T => if 0 < p j then (1:ℂ) else -1)
  let F := W*U*Q
  let A := chargeChannel J Δ o S i s T z ω
  have qadj : Qᴴ=Q := by simp [Q,diagonal_conjTranspose]
  have wadj : Wᴴ=W := by simp [W,diagonal_conjTranspose]
  have pp j : 0 < |p j| := hg.trans_le (gap j)
  have qs j : (q j)^2=|p j|⁻¹ := by simp only [q,inv_pow,Real.sq_sqrt (abs_nonneg _)]
  have mid : Q*P*Q=diagonal (fun j : T => (p j:ℂ)⁻¹) := by
    simp only [Q,P,diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases pos : 0 < p j
    · simp only [pos,ite_true,mul_one,← sq,← Complex.ofReal_pow,qs,abs_of_pos pos,Complex.ofReal_inv]
    · have neg := lt_of_le_of_ne (le_of_not_gt pos) (abs_pos.mp (pp j))
      simp only [pos,ite_false,mul_neg,mul_one,neg_mul,← sq,← Complex.ofReal_pow,qs,abs_of_neg neg,inv_neg,Complex.ofReal_neg,Complex.ofReal_inv,neg_neg]
  have green : F*P*Fᴴ=channelGreen J Δ o S i s T a z ω := by
    simp only [F,channelGreen,conjTranspose_mul,qadj,wadj,Matrix.mul_assoc,star_eq_conjTranspose]
    rw [← Matrix.mul_assoc Q P,← Matrix.mul_assoc (Q*P) Q,mid]
  have dr : A*(F*P*Fᴴ)=1 := by rw [green]; exact (channelGreen_inverse J Δ o S i hi s T sign side z ω hg gap).1
  have pnorm : ‖P‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by split <;> simp
  have qnorm : ‖Q‖ ≤ (Real.sqrt g)⁻¹ := by
    rw [l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    simp only [Complex.norm_real,Real.norm_eq_abs,q,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_anti₀ (Real.sqrt_pos.mpr hg) (Real.sqrt_le_sqrt (gap j))
  have fnorm : ‖F‖ ≤ (Real.sqrt 2)⁻¹*(Real.sqrt g)⁻¹ := by
    have wn : ‖W*U‖ ≤ (Real.sqrt 2)⁻¹ := by
      change ‖W*(channelBasis J Δ o S i s T a z ω).val‖ ≤ _
      rw [CStarRing.norm_mul_coe_unitary]
      exact norm_chargeScale_diagonal S s T side
    exact (norm_mul_le ..).trans (mul_le_mul wn qnorm (norm_nonneg Q) (by positivity))
  have sqb := pow_le_pow_left₀ (norm_nonneg F) fnorm 2
  rw [mul_pow,inv_pow,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt hg.le] at sqb
  have small : |d| * ‖F‖^2 ≤ 1/2 := (mul_le_mul hd sqb (sq_nonneg _) hg.le).trans_eq (by field_simp)
  obtain ⟨E,en,inverse⟩ := shift_factor A F P dr pnorm d small
  have shift : D=A-(d:ℂ) • 1 := by
    ext j k
    simp only [D,A,chargeChannel,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases eq : j=k
    · subst k; simp; ring
    · simp [eq,diagonal_apply_ne]
  rw [← shift] at inverse
  refine ⟨_,inverse,mul_eq_one_comm.mp inverse,?_⟩
  have regroup : B*(F*E*Fᴴ)*Bᴴ=(X*Q)*E*(X*Q)ᴴ := by simp only [F,X,conjTranspose_mul,Matrix.mul_assoc]
  rw [regroup]
  apply (entry_sandwich (X*Q) E x y en).trans_eq
  apply Finset.sum_congr rfl
  intro j _
  simp only [Q,mul_diagonal,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,qs,div_eq_mul_inv,add_mul]

end BoundedMBL
