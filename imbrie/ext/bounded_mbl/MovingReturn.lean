import imbrie.ext.bounded_mbl.PointReturn
import imbrie.ext.bounded_mbl.LabelChargeSecant
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # Schur returns at a moving energy in a single transferred charge sector -/

open MBL Matrix MBL.Imbrie MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL

/-- Only pairs of passing field values pay for the change of parameter.
No extension of the selected energy across failed samples is needed. -/
theorem unif_pullback_on (G B : Set ℝ) (f : ℝ → ℝ)
    (sec : ∀ x ∈ G, ∀ y ∈ G, |x-y| ≤ 2*|f x-f y|) :
    WeakLink.unif (G ∩ f ⁻¹' B) ≤ 2*PoleLaw.halfVolume B := by
  let E := G ∩ f ⁻¹' B
  let g := Function.invFunOn f E
  have inj : Set.InjOn f E := by
    intro x hx y hy eq
    have h := sec x hx.1 y hy.1
    rw [eq,sub_self,abs_zero,mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  have lip : LipschitzOnWith 2 g (f '' E) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa only [g,inj.leftInvOn_invFunOn hx,inj.leftInvOn_invFunOn hy,Real.dist_eq,NNReal.coe_ofNat]
      using sec x hx.1 y hy.1
  have bound := lip.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1)
  rw [hausdorffMeasure_real,ENNReal.rpow_one] at bound
  change volume (Function.invFunOn f E '' f '' E) ≤ _ at bound
  rw [inj.invFunOn_image (Set.Subset.rfl (s := E))] at bound
  have sub : f '' E ⊆ B := Set.image_subset_iff.mpr fun _ hx => hx.2
  apply (PoleLaw.unif_le_halfVolume _).trans
  simp only [PoleLaw.halfVolume,Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ (2:ℝ≥0∞)⁻¹*(2 * volume B) := by
      apply mul_le_mul_right
      exact bound.trans (mul_le_mul_right (measure_mono sub) _)
    _ = _ := by ac_rfl

/-- Within one charge sector, changing the offset can be absorbed exactly
into a field shift. The full hopping internal to the sector is retained. -/
theorem chargeChannel_move {L : ℕ} (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L)
    (hi : i∈S) (s : Config L) (T : Finset (Config L)) {q : ℝ} (hq : q≠0)
    (single : ∀ u : T,blockCharge S u.val-blockCharge S s=q)
    (ω : Disorder) (h d : ℝ) :
    chargeChannel J Δ o S i s T d (shiftFields (regionFields o S) h ω) =
      chargeChannel J Δ o S i s T 0 (shiftFields (regionFields o S) (h-d/q) ω) := by
  ext u v
  simp only [chargeChannel,boxHam_shiftFields,chargeEnergy_shift J Δ o S i hi,add_zero,
    Matrix.sub_apply,submatrix_apply,Matrix.add_apply]
  by_cases eq : u=v
  · subst v
    simp only [diagonal_apply_eq]
    have h : h*blockCharge S u.val - (chargeEnergy J Δ o S i ω s + h*blockCharge S s+d) =
        (h-d/q)*blockCharge S u.val - (chargeEnergy J Δ o S i ω s + (h-d/q)*blockCharge S s) := by
      rw [show blockCharge S u.val=q+blockCharge S s by linarith only [single u]]
      field_simp
      ring
    have eq := congrArg ((↑) : ℝ → ℂ) h
    push_cast at eq ⊢
    linear_combination eq
  · simp [diagonal_apply_ne _ eq,diagonal_apply_ne _ (Subtype.val_injective.ne eq)]

/-- Pull back any fixed-offset estimate for a single transferred charge. -/
theorem moving_channel_line_of_volume {L : ℕ} {m : Type*} (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L))
    (i : Fin L) (hi : i∈S) (s : Config L) (T : Finset (Config L))
    {q : ℝ} (hq : q≠0) (single : ∀ u : T,blockCharge S u.val-blockCharge S s=q)
    (ω : Disorder) (G : Set ℝ) (d : ℝ → ℝ)
    (drift : ∀ u ∈ G, ∀ v ∈ G, |d u-d v| ≤ |q|/2*|u-v|)
    (V : Matrix m T ℂ) (x y : m) (t c : ℝ) :
    let line (v : ℝ) := shiftFields (regionFields o S) (v+1) ω
    PoleLaw.halfVolume {v | ¬ ReturnBelow (chargeChannel J Δ o S i s T 0 (line v)) V x y t} ≤ ENNReal.ofReal c →
    WeakLink.unif {v | v ∈ G ∧ ¬ ReturnBelow (chargeChannel J Δ o S i s T (d v) (line v)) V x y t}
      ≤ ENNReal.ofReal (2*c) := by
  intro line bound
  let f v := v-d v/q
  let B := {v : ℝ | ¬ ReturnBelow (chargeChannel J Δ o S i s T 0 (line v)) V x y t}
  have sec (u) (hu : u∈G) (v) (hv : v∈G) : |u-v| ≤ 2*|f u-f v| := by
    have small : |(d u-d v)/q| ≤ |u-v|/2 := by
      rw [abs_div,div_le_iff₀ (abs_pos.mpr hq)]
      linarith only [drift u hu v hv]
    have eq : u-v = (f u-f v)+(d u-d v)/q := by dsimp only [f]; ring
    have tr := abs_add_le (f u-f v) ((d u-d v)/q)
    rw [← eq] at tr
    linarith
  have line_eq (v : ℝ) : chargeChannel J Δ o S i s T (d v) (line v) =
      chargeChannel J Δ o S i s T 0 (line (f v)) := by
    unfold line f
    rw [chargeChannel_move J Δ o S i hi s T hq single]
    congr 2
    ring
  have iden : {v | v ∈ G ∧ ¬ ReturnBelow (chargeChannel J Δ o S i s T (d v) (line v)) V x y t}
      = G ∩ f ⁻¹' B := by ext v; simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,B,line_eq]
  rw [iden]
  apply (unif_pullback_on G B f sec).trans ((mul_le_mul_right bound 2).trans_eq ?_)
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]

/-- A field-dependent energy offset may follow any curve on the good samples
whose secants consume at most half the change of the transferred charge. -/
theorem moving_channel_line {L : ℕ} {m : Type*} (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L))
    (i : Fin L) (hi : i∈S) (s : Config L) (T : Finset (Config L))
    {q a : ℝ} (sgn : |a|=1) (gap : 2 ≤ a*q)
    (single : ∀ u : T,blockCharge S u.val-blockCharge S s=q)
    (ω : Disorder) (G : Set ℝ) (d : ℝ → ℝ)
    (drift : ∀ u ∈ G, ∀ v ∈ G, |d u-d v| ≤ |q|/2*|u-v|)
    (V : Matrix m T ℂ) (x y : m) {b : ℝ} (bd : ∀ r,r=x ∨ r=y → ∑ j,‖V r j‖^2 ≤ b)
    {t : ℝ} (ht : 0<t) :
    let line (v : ℝ) := shiftFields (regionFields o S) (v+1) ω
    WeakLink.unif {v | v ∈ G ∧ ¬ ReturnBelow (chargeChannel J Δ o S i s T (d v) (line v)) V x y t}
      ≤ ENNReal.ofReal (8*b/t) := by
  intro line
  have hq : q ≠ 0 := by rintro rfl; norm_num at gap
  have fixed := channel_point_line_volume J Δ o S i hi s T sgn (by norm_num : |(1:ℝ)|=1)
    (fun u => by rw [single u]; exact gap) 0 ω V x y bd ht
  have bound := moving_channel_line_of_volume J Δ o S i hi s T hq single ω G d drift V x y t (4*b/t)
    (by simpa only [one_mul] using fixed)
  simpa only [show 2*(4*b/t)=8*b/t by ring] using bound

/-- Evaluate the return at an exact restored eigenvalue. Only the frames
at pairs of passing samples enter the overlap and charge hypotheses. -/
theorem exact_level_return_line {L : ℕ} {m : Type*} (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L))
    (i : Fin L) (hi : i∈S) (s : Config L) (T : Finset (Config L))
    {q a : ℝ} (sgn : |a|=1) (gap : 2 ≤ a*q)
    (single : ∀ u : T,blockCharge S u.val-blockCharge S s=q) (ω : Disorder)
    (G : Set ℝ) (U : ℝ → unitaryGroup (Config L) ℂ)
    (V : Matrix m T ℂ) (x y : m) {b : ℝ} (bd : ∀ r,r=x ∨ r=y → ∑ j,‖V r j‖^2 ≤ b)
    {t : ℝ} (ht : 0<t) :
    let line (v : ℝ) := shiftFields (regionFields o S) (v+1) ω
    let H (v : ℝ) := boxHam J Δ (line v) o L
    let D (v : ℝ) := inEigenbasis (U v) (H v)
    (∀ v∈G, (D v).IsDiag) →
    (∀ v∈G, ‖(U v:Op L)*regionZ S-regionZ S*(U v:Op L)‖ ≤ 1/2) →
    (∀ u∈G,∀ v∈G, 1/2 ≤ ‖((U u:Op L)*star (U v:Op L)) s s‖) →
    WeakLink.unif {v | v∈G ∧ ¬ ReturnBelow ((H v).submatrix (Subtype.val : T → Config L) Subtype.val -
      diagonal (fun _ => D v s s)) V x y t} ≤ ENNReal.ofReal (8*b/t) := by
  intro line H D diag disturb overlap
  let d v := (D v s s).re-chargeEnergy J Δ o S i (line v) s
  have qbig : 2 ≤ |q| := by simpa only [abs_mul,sgn,one_mul] using gap.trans (le_abs_self (a*q))
  have drift (u) (hu : u∈G) (v) (hv : v∈G) : |d u-d v| ≤ |q|/2*|u-v| := by
    have shift : shiftFields (regionFields o S) (u-v) (line v)=line u := by
      funext n
      by_cases h : n ∈ regionFields o S <;> simp [line,shiftFields,h]
      ring
    have sec := block_charge_level_secant J Δ o S (line v) (u-v) (U u) (U v)
      (by rw [shift]; exact diag u hu) (diag v hv) s
    dsimp only at sec
    rw [shift] at sec
    let err := D u s s-D v s s-((u-v:ℝ):ℂ)*(blockCharge S s:ℂ)
    change ‖err‖ * _ ≤ _ at sec
    have err_bd : ‖err‖ ≤ |u-v| := by
      linarith only [sec,mul_le_mul_of_nonneg_left (overlap u hu v hv) (norm_nonneg err),
        mul_le_mul_of_nonneg_left (disturb u hu) (abs_nonneg (u-v))]
    have re : d u-d v=err.re := by
      dsimp only [d,err,line]
      rw [chargeEnergy_shift J Δ o S i hi,chargeEnergy_shift J Δ o S i hi]
      simp only [Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re]
      ring
    rw [re]
    apply ((Complex.abs_re_le_norm _).trans err_bd).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr qbig) (abs_nonneg (u-v))]
  have h := moving_channel_line J Δ o S i hi s T sgn gap single ω G d drift V x y bd ht
  apply le_trans (measure_mono _) h
  intro v bad
  refine ⟨bad.1,?_⟩
  have realD : ((D v s s).re:ℂ)=D v s s := (LightCone.isHermitian_inEigenbasis (boxHam_isHermitian ..)).coe_re_apply_self s
  simpa only [chargeChannel,d,show ∀ u v : ℝ,u+(v-u)=v by intros; ring,realD,line,H] using bad.2

/-- On matched samples the physical return at the source's exact energy
retains the total variation of the two-probe spectral measure. Only this
row needs a small charge moment and a common reference along the line. -/
theorem matched_level_return_residues {L : ℕ} {m : Type*} (J Δ : ℝ) (o : ℕ)
    (S : Finset (Fin L)) (i : Fin L) (hi : i∈S) (s : Config L) (T : Finset (Config L))
    {q a : ℝ} (sgn : |a|=1) (gap : 2 ≤ a*q)
    (single : ∀ u : T,blockCharge S u.val-blockCharge S s=q) (ω : Disorder)
    (G : Set ℝ) (U : ℝ → unitaryGroup (Config L) ℂ) (P : unitaryGroup (Config L) ℂ)
    (r : Config L) (V : Matrix m T ℂ) (x y : m) {t : ℝ} (ht : 0<t) :
    let line (v : ℝ) := shiftFields (regionFields o S) (v+1) ω
    let H (v : ℝ) := boxHam J Δ (line v) o L
    let D (v : ℝ) := inEigenbasis (U v) (H v)
    let X := V*diagonal (fun j : T => (chargeScale S s T a j:ℂ))*(channelBasis J Δ o S i s T a 0 ω : Matrix T T ℂ)
    let p := fun j => channelPole J Δ o S i s T a 0 j ω
    (∀ v∈G, (D v).IsDiag) →
    (∀ v∈G, 3/4 ≤ ‖((U v:Op L)*star (P:Op L)) s r‖^2) →
    (∀ v∈G, labelChargeMoment S (U v) s ≤ 1/16) →
    WeakLink.unif {v | v∈G ∧ ¬ ReturnBelow ((H v).submatrix (Subtype.val : T → Config L) Subtype.val -
      diagonal (fun _ => D v s s)) V x y t} ≤ ENNReal.ofReal (16*PoleLaw.residueMass p (fun j => X x j*star (X y j))/t) := by
  intro line H D X p diag overlap moment
  let mass := PoleLaw.residueMass p (fun j => X x j*star (X y j))
  let d v := (D v s s).re-chargeEnergy J Δ o S i (line v) s
  have hq : q≠0 := by rintro rfl; norm_num at gap
  have qbig : 2 ≤ |q| := by simpa only [abs_mul,sgn,one_mul] using gap.trans (le_abs_self (a*q))
  have drift (u) (hu : u∈G) (v) (hv : v∈G) : |d u-d v| ≤ |q|/2*|u-v| := by
    have shift : shiftFields (regionFields o S) (u-v) (line v)=line u := by
      funext n
      by_cases mem : n ∈ regionFields o S <;> simp [line,shiftFields,mem]
      ring
    have sec := label_charge_secant J Δ o S (line v) (u-v) (U u) (U v) P s r
      (by rw [shift]; exact diag u hu) (diag v hv) (overlap u hu) (overlap v hv) (moment u hu)
    dsimp only at sec
    rw [shift] at sec
    let err := D u s s-D v s s-((u-v:ℝ):ℂ)*(blockCharge S s:ℂ)
    have re : d u-d v=err.re := by
      dsimp only [d,err,line]
      rw [chargeEnergy_shift J Δ o S i hi,chargeEnergy_shift J Δ o S i hi]
      simp only [Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re]
      ring
    rw [re]
    apply ((Complex.abs_re_le_norm err).trans sec).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr qbig) (abs_nonneg (u-v)),abs_nonneg (u-v)]
  have fixed := channel_point_line_residues J Δ o S i hi s T sgn (by norm_num : |(1:ℝ)|=1)
    (fun u => by rw [single u]; exact gap) 0 ω V x y ht
  have est := moving_channel_line_of_volume J Δ o S i hi s T hq single ω G d drift V x y t (8*mass/t)
    (by simpa only [one_mul] using fixed)
  rw [show 2*(8*mass/t)=16*mass/t by ring] at est
  apply (measure_mono _).trans est
  intro v bad
  refine ⟨bad.1,?_⟩
  have realD : ((D v s s).re:ℂ)=D v s s := (LightCone.isHermitian_inEigenbasis (boxHam_isHermitian ..)).coe_re_apply_self s
  simpa only [chargeChannel,d,show ∀ u v : ℝ,u+(v-u)=v by intros; ring,realD,line,H] using bad.2

end BoundedMBL
