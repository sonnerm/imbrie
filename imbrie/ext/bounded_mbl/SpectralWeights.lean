import imbrie.ext.bounded_mbl.ChannelAveraging
import imbrie.ext.bounded_mbl.ResolventWindow
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Measurable spectral weights through degenerate eigenvalues -/

open MBL Matrix MeasureTheory
noncomputable section
namespace BoundedMBL

variable {ι : Type*} [Fintype ι]

/-- The combined probe weight of an eigenspace is measurable whenever
all its moments are measurable. This allows an arbitrary eigenbasis at
degeneracies. -/
theorem measurable_fiber_weight (e w : ι → Disorder → ℝ) (me : ∀ j,Measurable (e j))
    (mom : ∀ k : ℕ,Measurable (fun ω => ∑ j,w j ω*(e j ω)^k)) (u : ι) :
    Measurable (fun ω => ∑ j,if e j ω=e u ω then w j ω else 0) := by
  classical
  let factor (v j : ι) (ω : Disorder) := if e v ω=e u ω then 1 else
    (e j ω-e v ω)/(e u ω-e v ω)
  have aux (A : Finset ι) (k : ℕ) : Measurable (fun ω =>
      ∑ j,(w j ω*∏ v ∈ A,factor v j ω)*(e j ω)^k) := by
    induction A using Finset.induction_on generalizing k with
    | empty => simpa using mom k
    | @insert v A hv ih =>
      have hi := ih (k+1)
      have lo := ih k
      let M (k : ℕ) (ω : Disorder) := ∑ j,(w j ω*∏ v ∈ A,factor v j ω)*(e j ω)^k
      have comb : Measurable (fun ω => if e v ω=e u ω then M k ω else
          (M (k+1) ω-e v ω*M k ω)/(e u ω-e v ω)) := lo.ite (measurableSet_eq_fun (me v) (me u))
        ((hi.sub ((me v).mul lo)).div ((me u).sub (me v)))
      convert comb using 1
      funext ω
      dsimp only [M]
      by_cases he : e v ω=e u ω
      · simp [factor,he,Finset.prod_insert hv]
      · simp only [he,ite_false,Finset.prod_insert hv,factor,
          Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div] 
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]
        ring
  convert aux Finset.univ 0 using 1
  funext ω
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : e j ω=e u ω
  · have all_one (v : ι) : factor v j ω=1 := by
      by_cases same : e v ω=e u ω
      · simp [factor,same]
      · simp [factor,same,eq,sub_ne_zero.mpr (Ne.symm same)]
    simp [all_one,eq]
  · have zero : ∏ v,factor v j ω=0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [factor,eq])
    simp [zero,eq]

/-- Split the weight of a repeated eigenvalue evenly among its labels. -/
def fiberWeight (e w : ι → Disorder → ℝ) (u : ι) (ω : Disorder) : ℝ :=
  (∑ j,if e j ω=e u ω then w j ω else 0) / (∑ j : ι,if e j ω=e u ω then (1:ℝ) else 0)

theorem measurable_fiberWeight (e w : ι → Disorder → ℝ) (me : ∀ j,Measurable (e j))
    (mom : ∀ k : ℕ,Measurable (fun ω => ∑ j,w j ω*(e j ω)^k)) (u : ι) :
    Measurable (fiberWeight e w u) :=
  (measurable_fiber_weight e w me mom u).div (Finset.measurable_sum _ fun j _ =>
    measurable_const.ite (measurableSet_eq_fun (me j) (me u)) measurable_const)

theorem sum_fiberWeight (e w : ι → Disorder → ℝ) (ω : Disorder) (f : ℝ → ℝ) :
    ∑ u,fiberWeight e w u ω*f (e u ω)=∑ u,w u ω*f (e u ω) := by
  classical
  let N (x : ℝ) := ∑ j,if e j ω=x then (1:ℝ) else 0
  have nz (j : ι) : N (e j ω) ≠ 0 := by
    have := Finset.single_le_sum (f := fun u => if e u ω=e j ω then (1:ℝ) else 0)
      (fun u _ => by split <;> norm_num) (Finset.mem_univ j)
    simp only [ite_true] at this
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one this)
  simp only [fiberWeight,Finset.sum_div,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ u,(if e u ω=e j ω then (1:ℝ) else 0)*(w j ω*f (e j ω)/N (e j ω)) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases eq : e u ω=e j ω <;> simp [eq,Ne.symm,N]
      ring
    _ = _ := by rw [← Finset.sum_mul]; change N (e j ω)*_= _; field_simp [nz j]

theorem row_spectral_sum {m n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) (x : m) (f : n → ℝ) :
    (X*diagonal (fun j => (f j:ℂ))*Xᴴ) x x=((∑ j,‖X x j‖^2*f j:ℝ):ℂ) := by
  rw [Matrix.mul_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_diagonal,conjTranspose_apply,mul_right_comm]
  exact congrArg (· * (f j:ℂ)) (Complex.mul_conj' _)

private theorem measurable_row_moments {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Disorder → Matrix n n ℂ) (B : Disorder → Matrix m n ℂ) (x : m)
    (U : Disorder → unitaryGroup n ℂ) (e : n → Disorder → ℝ)
    (ma : Measurable A) (mb : Measurable B)
    (spec : ∀ ω,A ω=(U ω:Matrix n n ℂ)*diagonal (fun j => (e j ω:ℂ))*star (U ω:Matrix n n ℂ))
    (k : ℕ) : Measurable (fun ω => ∑ j,‖(B ω*(U ω:Matrix n n ℂ)) x j‖^2*(e j ω)^k) := by
  have entries (ω : Disorder) :
      (B ω*(A ω)^k*(B ω)ᴴ) x x=((∑ j,‖(B ω*(U ω:Matrix n n ℂ)) x j‖^2*(e j ω)^k:ℝ):ℂ) := by
    let D := diagonal (fun j => (e j ω:ℂ))
    have eq : A ω=Unitary.conjStarAlgAut ℂ _ (U ω) D := spec ω
    rw [eq,← map_pow,Unitary.conjStarAlgAut_apply,diagonal_pow]
    rw [← row_spectral_sum]
    simp only [conjTranspose_mul,star_eq_conjTranspose,Matrix.mul_assoc,Complex.ofReal_pow]
    rfl
  have mp : Measurable (fun ω => (B ω*(A ω)^k*(B ω)ᴴ) x x) := by
    have pm : Measurable (fun ω => (A ω)^k) := by
      clear entries
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [pow_succ]
        exact Measurable.of_eval_matrix _ fun j l => Finset.measurable_sum _ fun y _ => ih.eval_matrix.mul ma.eval_matrix
    have bm : Measurable (fun ω => B ω*(A ω)^k) := Measurable.of_eval_matrix _ fun j l =>
      Finset.measurable_sum _ fun y _ => mb.eval_matrix.mul pm.eval_matrix
    exact Finset.measurable_sum _ fun y _ => bm.eval_matrix.mul (Complex.continuous_conj.measurable.comp mb.eval_matrix)
  have real := Complex.continuous_re.measurable.comp mp
  simpa only [Function.comp_def,entries,Complex.ofReal_re] using real

open scoped Matrix.Norms.L2Operator

/-- A return passes at an energy if the physical channel has an inverse
and the specified Schur entry is below the threshold. -/
def ReturnBelow {m n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) (B : Matrix m n ℂ) (x y : m) (t : ℝ) : Prop :=
  ∃ R : Matrix n n ℂ,D*R=1 ∧ R*D=1 ∧ ‖(B*R*Bᴴ) x y‖ < t

/-- Squared mass of a probe in the eigenbasis of a normalized one-sided channel. -/
theorem charge_scaled_row {L : ℕ} {m : Type*} (S : Finset (Fin L)) (s : Config L)
    (T : Finset (Config L)) {a : ℝ} (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s))
    (B : Matrix m T ℂ) (U : unitaryGroup T ℂ) (r : m) {b : ℝ} (bd : ∑ j,‖B r j‖^2 ≤ b) :
    let W := diagonal (fun j : T => (chargeScale S s T a j:ℂ))
    let C := B*W
    let X := C*(U:Matrix T T ℂ)
    ∑ j,‖X r j‖^2 ≤ b/2 := by
  intro W C X
  have massX := row_spectral_sum (X) r (fun _ => 1)
  have massC := row_spectral_sum (C) r (fun _ => 1)
  simp only [Complex.ofReal_one,diagonal_one,Matrix.mul_one,mul_one] at massX massC
  have XX : X*(X)ᴴ=C*(C)ᴴ := by
    simp only [X,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (U:Matrix T T ℂ),
      show (U:Matrix T T ℂ)*(U:Matrix T T ℂ)ᴴ=1 from Unitary.coe_mul_star_self _,Matrix.one_mul]
  rw [XX,massC] at massX
  have val : ∑ j,‖X r j‖^2=∑ j,‖C r j‖^2 := by exact_mod_cast massX.symm
  rw [val]
  calc
    _ ≤ ∑ j,‖B r j‖^2/2 := by
      apply Finset.sum_le_sum
      intro j _
      have d := side j
      have dp : 0 < a*(blockCharge S j.val-blockCharge S s) := by linarith
      simp only [C,W,mul_diagonal,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
        chargeScale,inv_pow,Real.sq_sqrt dp.le]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) d) (sq_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_div]; linarith only [bd]

/-- A matrix entry of the Schur return through the physical one-sided channel.
The two source rows may depend measurably on the centered fields.
Their total squared couplings control the weighted sum over intermediate levels. -/
theorem channel_return_majorant {L : ℕ} {m : Type*} (J Δ : ℝ) (o : ℕ)
    (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S) (s : Config L) (T : Finset (Config L))
    {a : ℝ} (sgn : |a|=1) (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s))
    (z : Disorder → ℝ) (mz : Measurable z)
    (zf : ∀ ω h,z (shiftFields (regionFields o S) h ω)=z ω) (B : Disorder → Matrix m T ℂ) (mb : Measurable B) (x y : m)
    (fixed : ∀ ω h,B (shiftFields (regionFields o S) h ω)=B ω)
    {b : ℝ} (bd : ∀ ω r,r=x ∨ r=y → ∑ j,‖B ω r j‖^2 ≤ b) (K : ℕ) {t : ℝ} (_ht : 0 < t) :
    let pass (ω : Disorder) (d t' : ℝ) := ReturnBelow (chargeChannel J Δ o S i s T (z ω+d) ω) (B ω) x y t'
    let p (j : T) (ω : Disorder) := channelPole J Δ o S i s T a (z ω) j ω
    ∃ w : T → Disorder → ℝ, (∀ j, Measurable (w j)) ∧
      (∀ j ω h, w j (shiftFields (regionFields o S) h ω)=w j ω) ∧
      (∀ j ω, 0 ≤ w j ω) ∧ (∀ ω, ∑ j, w j ω ≤ b/2) ∧
      {ω | ¬ (pass ω 0 t ∧ ∀ d, |d| ≤ ((2:ℝ)^K)⁻¹ → pass ω d (2*t))} ⊆
      {ω | (∃ j, |p j ω| ≤ ((2:ℝ)^K)⁻¹) ∨ t ≤ ∑ j,w j ω / |p j ω|} := by
  classical
  intro pass p
  let U (ω : Disorder) := channelBasis J Δ o S i s T a (z ω) ω
  let W := diagonal (fun j : T => (chargeScale S s T a j:ℂ))
  let C (ω : Disorder) := B ω*W
  let X (ω : Disorder) := C ω*(U ω:Matrix T T ℂ)
  let v (j : T) (ω : Disorder) := (‖X ω x j‖^2+‖X ω y j‖^2)/2
  let w := fiberWeight p v
  have sign : a^2=1 := by rw [← sq_abs,sgn]; norm_num
  have spec (ω : Disorder) := channel_diagonalization J Δ o S i hi s T sign side (z ω) ω
  have ma := Measurable.of_eval_matrix _ (measurable_scaledChannel_offset J Δ o S i s T a z mz)
  have mc : Measurable C := Measurable.of_eval_matrix _ fun j l =>
    Finset.measurable_sum _ fun y _ => mb.eval_matrix.mul measurable_const
  have mom (k : ℕ) : Measurable (fun ω => ∑ j,v j ω*(p j ω)^k) := by
    have pair := ((measurable_row_moments _ C x U p ma mc spec k).add
      (measurable_row_moments _ C y U p ma mc spec k)).div_const 2
    convert pair using 1
    funext ω
    simp only [v,Pi.add_apply,← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have mw := measurable_fiberWeight p v (measurable_channelPole_offset J Δ o S i s T a z mz) mom
  have shiftU ω h : U (shiftFields (regionFields o S) h ω)=U ω := by
    simp only [U,channelBasis,zf,center_shift S o i hi]
  have wfixed j ω h : w j (shiftFields (regionFields o S) h ω)=w j ω := by
    simp only [w,fiberWeight,p,zf,channelPole_shift J Δ o S i hi,add_left_inj,v,X,C,shiftU,fixed]
  have wp j ω : 0 ≤ w j ω := by
    unfold w fiberWeight
    have vp (j : T) : 0 ≤ v j ω := by dsimp [v]; positivity
    exact div_nonneg (Finset.sum_nonneg fun j _ => by split <;> simp [vp])
      (Finset.sum_nonneg fun j _ => by split <;> norm_num)
  have ww : Wᴴ=W := by simp [W,diagonal_conjTranspose]
  have row (ω : Disorder) (r : m) (hr : r=x ∨ r=y) : ∑ j,‖X ω r j‖^2 ≤ b/2 :=
    charge_scaled_row S s T side (B ω) (U ω) r (bd ω r hr)
  have mass (ω : Disorder) : ∑ j,w j ω ≤ b/2 := by
    have grp := sum_fiberWeight p v ω (fun _ => 1)
    simp only [mul_one] at grp
    change ∑ j,fiberWeight p v j ω ≤ _
    rw [grp]
    simp only [v,← Finset.sum_div,Finset.sum_add_distrib]
    linarith only [row ω x (Or.inl rfl),row ω y (Or.inr rfl)]
  refine ⟨w,mw,wfixed,wp,mass,?_⟩
  intro ω bad
  by_contra passing
  change ¬ ((∃ j,|p j ω| ≤ ((2:ℝ)^K)⁻¹) ∨ t ≤ ∑ j,w j ω/|p j ω|) at passing
  push Not at passing
  obtain ⟨far,small⟩ := passing
  let R := channelGreen J Δ o S i s T a (z ω) ω
  obtain ⟨dr,rd,_⟩ := channelGreen_inverse J Δ o S i hi s T sign side (z ω) ω
    (by positivity : 0 < ((2:ℝ)^K)⁻¹) (fun j => (far j).le)
  have central : pass ω 0 t := by
    change ReturnBelow (chargeChannel J Δ o S i s T (z ω+0) ω) (B ω) x y t
    rw [add_zero]
    unfold ReturnBelow
    refine ⟨R,dr,rd,?_⟩
    have decomp : B ω*R*(B ω)ᴴ=X ω*diagonal (fun j => (((p j ω)⁻¹:ℝ):ℂ))*(X ω)ᴴ := by
      simp only [X,C,R,channelGreen,U,p,conjTranspose_mul,star_eq_conjTranspose,ww,Complex.ofReal_inv,Matrix.mul_assoc]
      rfl
    rw [decomp,Matrix.mul_apply]
    have grp := sum_fiberWeight p v ω (fun r => |r|⁻¹)
    calc
      _ ≤ ∑ j,‖(X ω*diagonal (fun j => (((p j ω)⁻¹:ℝ):ℂ))) x j*(X ω)ᴴ j y‖ := norm_sum_le ..
      _ ≤ ∑ j,v j ω*|p j ω|⁻¹ := by
        apply Finset.sum_le_sum
        intro j _
        simp only [mul_diagonal,conjTranspose_apply,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_inv]
        rw [mul_right_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [v]
        nlinarith only [sq_nonneg (‖X ω x j‖-‖X ω y j‖)]
      _ = ∑ j,w j ω/|p j ω| := by simpa only [div_eq_mul_inv] using grp.symm
      _ < _ := small
  apply bad ⟨central,?_⟩
  intro d hd
  obtain ⟨R',ok,ok',entry⟩ := channel_return_window J Δ o S i hi s T sign side (z ω) ω (B ω) x y
    (by positivity : 0 < ((2:ℝ)^K)⁻¹) (fun j => (far j).le) d hd
  refine ⟨R',ok,ok',entry.trans_lt ?_⟩
  have grp := sum_fiberWeight p v ω (fun r => |r|⁻¹)
  calc
    _ = 2 * ∑ j,v j ω*|p j ω|⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (‖X ω x j‖^2+‖X ω y j‖^2)/|p j ω|=_
      dsimp only [v]
      ring
    _ = 2 * ∑ j,w j ω/|p j ω| := by simpa only [div_eq_mul_inv] using congrArg (2*·) grp.symm
    _ < _ := by linarith only [small]

theorem law_channel_return_window {L : ℕ} {m : Type*} (J Δ : ℝ) (o : ℕ)
    (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S) (s : Config L) (T : Finset (Config L))
    {a : ℝ} (sgn : |a|=1) (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s))
    (z : Disorder → ℝ) (mz : Measurable z)
    (zf : ∀ ω h,z (shiftFields (regionFields o S) h ω)=z ω) (B : Disorder → Matrix m T ℂ) (mb : Measurable B) (x y : m)
    (fixed : ∀ ω h,B (shiftFields (regionFields o S) h ω)=B ω)
    {b : ℝ} (bd : ∀ ω r,r=x ∨ r=y → ∑ j,‖B ω r j‖^2 ≤ b) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    let pass (ω : Disorder) (d t' : ℝ) := ReturnBelow (chargeChannel J Δ o S i s T (z ω+d) ω) (B ω) x y t'
    law.real {ω | ¬ (pass ω 0 t ∧ ∀ d,|d| ≤ ((2:ℝ)^K)⁻¹ → pass ω d (2*t))} ≤
      T.card*(S.card*((2:ℝ)^K)⁻¹)+(b/2)*(1+3*S.card*K)/t := by
  intro pass
  obtain ⟨w,mw,wfixed,wp,mass,sub⟩ := channel_return_majorant J Δ o S i hi s T sgn side z mz zf B mb x y fixed bd K ht
  exact (measureReal_mono sub).trans (law_channel_inverse_offset J Δ o S i hi s T sgn z mz zf w mw wfixed wp mass K ht)

theorem law_channel_return_entry {L : ℕ} {m : Type*} (J Δ : ℝ) (o : ℕ)
    (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S) (s : Config L) (T : Finset (Config L))
    {a : ℝ} (sgn : |a|=1) (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s))
    (z : ℝ) (B : Disorder → Matrix m T ℂ) (mb : Measurable B) (x y : m)
    (fixed : ∀ ω h,B (shiftFields (regionFields o S) h ω)=B ω)
    {b : ℝ} (bd : ∀ ω r,r=x ∨ r=y → ∑ j,‖B ω r j‖^2 ≤ b) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    law.real {ω | let D := chargeChannel J Δ o S i s T z ω
      ¬ ∃ R : Matrix T T ℂ,D*R=1 ∧ R*D=1 ∧ ‖(B ω*R*(B ω)ᴴ) x y‖ < t} ≤
      T.card*(S.card*((2:ℝ)^K)⁻¹)+(b/2)*(1+3*S.card*K)/t := by
  have est := law_channel_return_window J Δ o S i hi s T sgn side (fun _ => z) measurable_const
    (fun _ _ => rfl) B mb x y fixed bd K ht
  refine (measureReal_mono ?_).trans est
  intro ω bad pass
  exact bad (by simpa only [add_zero,ReturnBelow] using pass.1)

/-- For a restored physical hopping bond, the two external couplings give
a quadratic hopping cost. Choosing the cutoff depth L+k absorbs the
entire channel dimension in the small-pole probability. -/
theorem law_bond_return_depth {L : ℕ} (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L))
    (i : Fin L) (hi : i ∈ S) (s : Config L) (T : Finset (Config L)) {a : ℝ}
    (sgn : |a|=1) (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s))
    (z : Disorder → ℝ) (mz : Measurable z)
    (zf : ∀ ω h,z (shiftFields (regionFields o S) h ω)=z ω) (c : Fin L) (x y : Config L) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    let B := (cutBond J 0 c).submatrix id (fun j : T => j.val)
    let pass (ω : Disorder) (d t' : ℝ) := ReturnBelow (chargeChannel J Δ o S i s T (z ω+d) ω) B x y t'
    law.real {ω | ¬ (pass ω 0 t ∧ ∀ d,|d| ≤ ((2:ℝ)^k)⁻¹ → pass ω d (2*t))} ≤
      T.card*(S.card*((2:ℝ)^k)⁻¹) + (2*J^2)*(1+3*S.card*k)/t := by
  intro B pass
  have bd (r : Config L) : ∑ j : T,‖B r j‖^2 ≤ 4*J^2 := by
    have sub : ∑ j : T,‖B r j‖^2 ≤ ∑ j : Config L,‖cutBond J 0 c r j‖^2 := by
      change ∑ j : T,‖cutBond J 0 c r j.val‖^2 ≤ _
      have eq := Finset.sum_attach T (fun j => ‖cutBond J 0 c r j‖^2)
      rw [Finset.attach_eq_univ] at eq
      exact eq.le.trans (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _)
    have row := column_sq_le (cutBond J 0 c)ᴴ r
    simp only [conjTranspose_apply,norm_star,Matrix.l2_opNorm_conjTranspose] at row
    have norm : ‖cutBond J 0 c‖ ≤ 2*|J| := by simpa using norm_cutBond_le J 0 c
    refine (sub.trans row).trans ((pow_le_pow_left₀ (norm_nonneg _) norm 2).trans_eq ?_)
    rw [mul_pow,sq_abs]; ring
  have est := law_channel_return_window J Δ o S i hi s T sgn side z mz zf (fun _ => B)
    measurable_const x y (fun _ _ => rfl) (fun _ r _ => bd r) k ht
  exact est.trans_eq (by ring)

theorem law_bond_return_window {L : ℕ} (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L))
    (i : Fin L) (hi : i ∈ S) (s : Config L) (T : Finset (Config L)) {a : ℝ}
    (sgn : |a|=1) (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s))
    (z : Disorder → ℝ) (mz : Measurable z)
    (zf : ∀ ω h,z (shiftFields (regionFields o S) h ω)=z ω) (c : Fin L) (x y : Config L) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    let B := (cutBond J 0 c).submatrix id (fun j : T => j.val)
    let pass (ω : Disorder) (d t' : ℝ) := ReturnBelow (chargeChannel J Δ o S i s T (z ω+d) ω) B x y t'
    law.real {ω | ¬ (pass ω 0 t ∧ ∀ d,|d| ≤ ((2:ℝ)^(L+k))⁻¹ → pass ω d (2*t))} ≤
      S.card*((2:ℝ)^k)⁻¹ + (2*J^2)*(1+3*S.card*(L+k:ℕ))/t := by
  intro B pass
  have est := law_bond_return_depth J Δ o S i hi s T sgn side z mz zf c x y (L+k) ht
  have card : (T.card:ℝ) ≤ (2:ℝ)^L := by
    exact_mod_cast (show T.card ≤ 2^L by simpa [Config] using T.card_le_univ)
  apply est.trans
  apply add_le_add
  · calc
      _ ≤ (2:ℝ)^L*(S.card*((2:ℝ)^(L+k))⁻¹) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  · apply le_of_eq
    ring

theorem law_bond_return_entry {L : ℕ} (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L))
    (i : Fin L) (hi : i ∈ S) (s : Config L) (T : Finset (Config L)) {a : ℝ}
    (sgn : |a|=1) (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s))
    (z : ℝ) (c : Fin L) (x y : Config L) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    let B := (cutBond J 0 c).submatrix id (fun j : T => j.val)
    law.real {ω | let D := chargeChannel J Δ o S i s T z ω
      ¬ ∃ R : Matrix T T ℂ,D*R=1 ∧ R*D=1 ∧ ‖(B*R*Bᴴ) x y‖ < t} ≤
      S.card*((2:ℝ)^k)⁻¹ + (2*J^2)*(1+3*S.card*(L+k:ℕ))/t := by
  intro B
  have est := law_bond_return_window J Δ o S i hi s T sgn side (fun _ => z) measurable_const
    (fun _ _ => rfl) c x y k ht
  refine (measureReal_mono ?_).trans est
  intro ω bad pass
  exact bad (by simpa only [add_zero,ReturnBelow] using pass.1)

end BoundedMBL
