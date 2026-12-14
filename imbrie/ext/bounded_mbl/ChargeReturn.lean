import imbrie.ext.bounded_mbl.ChargeSpectrum

/-! # First returns through a one-sided charge channel of the full XXZ Hamiltonian -/

open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- The Dirichlet channel includes all original hopping between its
configurations. The reference energy is one exactly resolved cut level
plus a prescribed real offset. -/
def chargeChannel (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (s : Config L)
    (T : Finset (Config L)) (z : ℝ) (ω : Disorder) : Matrix T T ℂ :=
  (boxHam J Δ ω o L).submatrix Subtype.val Subtype.val -
    diagonal (fun _ => ((chargeEnergy J Δ o S i ω s+z:ℝ):ℂ))

def chargeScale (S : Finset (Fin L)) (s : Config L) (T : Finset (Config L))
    (a : ℝ) (u : T) := (Real.sqrt (a*(blockCharge S u.val-blockCharge S s)))⁻¹

def scaledChannel (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (s : Config L)
    (T : Finset (Config L)) (a z : ℝ) (ω : Disorder) : Matrix T T ℂ :=
  let W := diagonal (fun u : T => (chargeScale S s T a u:ℂ))
  W * chargeChannel J Δ o S i s T z ω * W

private theorem real_diagonal_hermitian {n : Type*} [DecidableEq n] (v : n → ℝ) :
    (diagonal (fun j => (v j:ℂ))).IsHermitian := by
  rw [IsHermitian,diagonal_conjTranspose]
  simp

private theorem scaled_hermitian (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L)
    (s : Config L) (T : Finset (Config L)) (a z : ℝ) (ω : Disorder) :
    (scaledChannel J Δ o S i s T a z ω).IsHermitian := by
  let W := diagonal (fun u : T => (chargeScale S s T a u:ℂ))
  have hW : W.IsHermitian := real_diagonal_hermitian _
  have hc : (chargeChannel J Δ o S i s T z ω).IsHermitian :=
    ((boxHam_isHermitian J Δ ω o L).submatrix _).sub (real_diagonal_hermitian _)
  change (W * chargeChannel J Δ o S i s T z ω * W).IsHermitian
  simpa only [hW.eq] using isHermitian_conjTranspose_mul_mul W hc

private theorem scale_sq (S : Finset (Fin L)) (s : Config L) (T : Finset (Config L))
    {a : ℝ} (sign : a^2=1) (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s)) (u : T) :
    (chargeScale S s T a u)^2 * (blockCharge S u.val-blockCharge S s)=a := by
  let d := blockCharge S u.val-blockCharge S s
  have pos : 0 < a*d := lt_of_lt_of_le (by norm_num) (side u)
  have sq := Real.sq_sqrt pos.le
  change (Real.sqrt (a*d))⁻¹^2*d=a
  rw [inv_pow,sq,inv_mul_eq_div,div_eq_iff pos.ne']
  linear_combination -d*sign

private theorem scaled_shift (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S)
    (s : Config L) (T : Finset (Config L)) {a : ℝ} (sign : a^2=1)
    (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s)) (z : ℝ) (ω : Disorder) (h : ℝ) :
    scaledChannel J Δ o S i s T a z (shiftFields (regionFields o S) h ω)=
      scaledChannel J Δ o S i s T a z ω+diagonal (fun _ => ((a*h:ℝ):ℂ)) := by
  ext u v
  simp only [scaledChannel,chargeChannel,diagonal_mul,mul_diagonal,Matrix.sub_apply,submatrix_apply,
    boxHam_shiftFields,chargeEnergy_shift J Δ o S i hi,Matrix.add_apply]
  by_cases eq : u=v
  · subst v
    simp only [diagonal_apply_eq,Complex.ofReal_add,Complex.ofReal_mul]
    have scaled : (chargeScale S s T a u:ℂ)^2*((blockCharge S u.val:ℂ)-(blockCharge S s:ℂ))=a := by
      exact_mod_cast scale_sq S s T sign side u
    linear_combination (h:ℂ)*scaled
  · simp [diagonal_apply_ne _ eq,diagonal_apply_ne _ (Subtype.val_injective.ne eq)]

/-- A pole of the normalized one-sided channel. Every intermediate
excursion that stays in T is included in this matrix pencil. -/
def channelPole (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (s : Config L)
    (T : Finset (Config L)) (a z : ℝ) (u : T) (ω : Disorder) :=
  (scaled_hermitian J Δ o S i s T a z (centerFields S o i ω)).eigenvalues u + a*ω (o+i.val)

theorem channelPole_shift (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S)
    (s : Config L) (T : Finset (Config L)) (a z : ℝ) (u : T) (ω : Disorder) (h : ℝ) :
    channelPole J Δ o S i s T a z u (shiftFields (regionFields o S) h ω)=
      channelPole J Δ o S i s T a z u ω+a*h := by
  unfold channelPole
  simp only [center_shift S o i hi,shiftFields,mem_regionFields,hi,ite_true]
  ring

theorem measurable_scaledChannel_at (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L)
    (s : Config L) (T : Finset (Config L)) (a : ℝ) (z : Disorder → ℝ) (mz : Measurable z)
    (fields : Disorder → Disorder) (mf : Measurable fields) (j k : T) : Measurable (fun ω => scaledChannel J Δ o S i s T a (z ω) (fields ω) j k) := by
  have me := (measurable_chargeEnergy J Δ o S i s).comp mf
  have mh : Measurable fun ω => boxHam J Δ (fields ω) o L j.val k.val :=
    (measurable_sweep_entry (fun _ => id) (fun _ => 0) J Δ o 0 j.val k.val).comp mf
  simp only [scaledChannel,chargeChannel,diagonal_mul,mul_diagonal,Matrix.sub_apply,submatrix_apply]
  by_cases eq : j=k
  · subst k; simp only [diagonal_apply_eq]; fun_prop (disch := assumption)
  · simp only [diagonal_apply_ne _ eq,sub_zero]; fun_prop (disch := assumption)

theorem measurable_scaledChannel_offset (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L)
    (s : Config L) (T : Finset (Config L)) (a : ℝ) (z : Disorder → ℝ) (mz : Measurable z)
    (j k : T) : Measurable (fun ω => scaledChannel J Δ o S i s T a (z ω) ω j k) :=
  measurable_scaledChannel_at J Δ o S i s T a z mz id measurable_id j k

theorem measurable_scaledChannel_entry (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (s : Config L)
    (T : Finset (Config L)) (a z : ℝ) (j k : T) :
    Measurable (fun ω => scaledChannel J Δ o S i s T a z ω j k) :=
  measurable_scaledChannel_offset J Δ o S i s T a (fun _ => z) measurable_const j k

theorem measurable_channelPole_offset (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L)
    (s : Config L) (T : Finset (Config L)) (a : ℝ) (z : Disorder → ℝ) (mz : Measurable z)
    (u : T) : Measurable (fun ω => channelPole J Δ o S i s T a (z ω) u ω) := by
  let M (ω : Disorder) := scaledChannel J Δ o S i s T a (z ω) (centerFields S o i ω)
  have herm (ω : Disorder) : (M ω).IsHermitian := scaled_hermitian J Δ o S i s T a (z ω) _
  have eigen := WeakLink.measurable_eigenvalues M herm
    (measurable_scaledChannel_at J Δ o S i s T a z mz _ (measurable_centerFields S o i)) u
  exact eigen.add (measurable_const.mul (measurable_pi_apply _))

theorem measurable_channelPole (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (s : Config L)
    (T : Finset (Config L)) (a z : ℝ) (u : T) : Measurable (channelPole J Δ o S i s T a z u) :=
  measurable_channelPole_offset J Δ o S i s T a (fun _ => z) measurable_const u

theorem law_channel_pole (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S)
    (s : Config L) (T : Finset (Config L)) {a : ℝ} (sgn : |a|=1)
    (z : ℝ) (u : T) (c ε : ℝ) (he : 0 ≤ ε) :
    law {ω | |channelPole J Δ o S i s T a z u ω-c| ≤ ε} ≤ ENNReal.ofReal (S.card*ε) := by
  have ne : a ≠ 0 := by intro eq; simp [eq] at sgn
  simpa only [regionFields,Finset.card_map,sgn,div_one] using law_window_of_block_secant
    (regionFields o S) _ (measurable_channelPole J Δ o S i s T a z u) ne
    (channelPole_shift J Δ o S i hi s T a z u) c ε he

/-- The eigenframe of the centered channel can be kept fixed under a shift. -/
def channelBasis (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (s : Config L)
    (T : Finset (Config L)) (a z : ℝ) (ω : Disorder) : unitaryGroup T ℂ :=
  (scaled_hermitian J Δ o S i s T a z (centerFields S o i ω)).eigenvectorUnitary

/-- The scaled physical channel is unitarily diagonalized by the labeled
poles, including when the physical hopping acts inside T. -/
theorem channel_diagonalization (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L)
    (hi : i ∈ S) (s : Config L) (T : Finset (Config L)) {a : ℝ} (sign : a^2=1)
    (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s)) (z : ℝ) (ω : Disorder) :
    let U := channelBasis J Δ o S i s T a z ω
    scaledChannel J Δ o S i s T a z ω =
      (U:Matrix T T ℂ)*diagonal (fun j => (channelPole J Δ o S i s T a z j ω:ℂ))*star (U:Matrix T T ℂ) := by
  let M := scaledChannel J Δ o S i s T a z
  let H := scaled_hermitian J Δ o S i s T a z (centerFields S o i ω)
  let U := H.eigenvectorUnitary
  have spectral : M (centerFields S o i ω)=(U:Matrix T T ℂ)*diagonal (fun u => (H.eigenvalues u:ℂ))*star (U:Matrix T T ℂ) :=
    H.spectral_theorem
  have recov := scaled_shift J Δ o S i hi s T sign side z ω (-(ω (o+i.val)))
  change M (centerFields S o i ω)=M ω+_ at recov
  have iden (r : ℂ) : (diagonal (fun _ : T => r))=r • (1:Matrix T T ℂ) := by
    ext j k; by_cases e : j=k <;> simp [e,diagonal_apply_ne]
  dsimp only
  change M ω=_
  change M ω= (U:Matrix T T ℂ) * diagonal (fun u => ((H.eigenvalues u+a*ω (o+i.val):ℝ):ℂ)) * star (U:Matrix T T ℂ)
  simp only [Complex.ofReal_add,← diagonal_add,mul_add,add_mul]
  rw [← spectral,iden,Matrix.mul_smul,mul_one,Matrix.smul_mul,
    show (U:Matrix T T ℂ)*star (U:Matrix T T ℂ)=1 from Unitary.coe_mul_star_self U]
  rw [iden] at recov
  simp only [mul_neg,Complex.ofReal_neg,neg_smul] at recov
  rw [recov]
  abel

def channelGreen (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (s : Config L)
    (T : Finset (Config L)) (a z : ℝ) (ω : Disorder) : Matrix T T ℂ :=
  let W := diagonal (fun u : T => (chargeScale S s T a u:ℂ))
  let U := (channelBasis J Δ o S i s T a z ω : Matrix T T ℂ)
  W*(U*diagonal (fun u => ((channelPole J Δ o S i s T a z u ω:ℂ))⁻¹)*star U)*W

theorem norm_chargeScale_diagonal (S : Finset (Fin L)) (s : Config L) (T : Finset (Config L)) {a : ℝ}
    (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s)) :
    ‖diagonal (fun u : T => (chargeScale S s T a u:ℂ))‖ ≤ (Real.sqrt 2)⁻¹ := by
  rw [l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro u
  simp only [Complex.norm_real,Real.norm_eq_abs,chargeScale,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (side u))

/-- Away from all normalized poles, the inverse of the physical channel
has an operator norm bound independent of its number of states. -/
theorem channelGreen_inverse (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L)
    (hi : i ∈ S) (s : Config L) (T : Finset (Config L)) {a : ℝ} (sign : a^2=1)
    (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s)) (z : ℝ) (ω : Disorder)
    {g : ℝ} (hg : 0 < g) (gap : ∀ u,g ≤ |channelPole J Δ o S i s T a z u ω|) :
    let D := chargeChannel J Δ o S i s T z ω
    let R := channelGreen J Δ o S i s T a z ω
    D*R=1 ∧ R*D=1 ∧ ‖R‖ ≤ 1/(2*g) := by
  intro D R
  let w := chargeScale S s T a
  let W := diagonal (fun u => (w u:ℂ))
  let V := diagonal (fun u : T => ((Real.sqrt (a*(blockCharge S u.val-blockCharge S s)):ℝ):ℂ))
  have pos (u : T) : 0 < a*(blockCharge S u.val-blockCharge S s) := lt_of_lt_of_le (by norm_num) (side u)
  have vw : V*W=1 := by
    rw [diagonal_mul_diagonal]
    ext u v
    by_cases eq : u=v
    · subst v; simp [w,chargeScale,(Real.sqrt_pos.mpr (pos u)).ne']
    · simp [eq]
  have wnorm : ‖W‖ ≤ (Real.sqrt 2)⁻¹ := norm_chargeScale_diagonal S s T side
  let e (u : T) := channelPole J Δ o S i s T a z u ω
  let G := diagonal (fun u => (e u:ℂ))
  let F := diagonal (fun u => ((e u:ℂ))⁻¹)
  have gf : G*F=1 := by
    rw [diagonal_mul_diagonal]
    ext u v
    by_cases eq : u=v
    · subst v
      have nz : e u ≠ 0 := abs_pos.mp (hg.trans_le (gap u))
      simp [nz]
    · simp [eq]
  let U := channelBasis J Δ o S i s T a z ω
  have spectral := channel_diagonalization J Δ o S i hi s T sign side z ω
  let X := (U:Matrix T T ℂ)*F*star (U:Matrix T T ℂ)
  have hU : star (U:Matrix T T ℂ)*(U:Matrix T T ℂ)=1 := Unitary.coe_star_mul_self U
  have hu : (U:Matrix T T ℂ)*star (U:Matrix T T ℂ)=1 := Unitary.coe_mul_star_self U
  have cancel : (W*D*W)*X=1 := by
    change scaledChannel J Δ o S i s T a z ω*X=1
    rw [spectral]
    change ((U:Matrix T T ℂ)*G*star (U:Matrix T T ℂ))*((U:Matrix T T ℂ)*F*star (U:Matrix T T ℂ))=1
    simp only [mul_assoc,← mul_assoc (star (U:Matrix T T ℂ)) (U:Matrix T T ℂ),hU,one_mul,
      ← mul_assoc G F,gf,hu]
  have inv : D*(W*X*W)=1 := by
    calc
      _ = (V*W)*D*(W*X*W) := by rw [vw,one_mul]
      _ = V*((W*D*W)*X)*W := by noncomm_ring
      _ = _ := by rw [cancel,mul_one,vw]
  have xnorm : ‖X‖ ≤ 1/g := by
    change ‖(U:Matrix T T ℂ)*F*(star U:unitaryGroup T ℂ).val‖ ≤ _
    rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro u
    simpa [e,one_div] using inv_anti₀ hg (gap u)
  refine ⟨inv,mul_eq_one_comm.mp inv,?_⟩
  calc
    ‖W*X*W‖ ≤ (‖W‖*‖X‖)*‖W‖ := (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg W))
    _ ≤ ((Real.sqrt 2)⁻¹*(1/g))*(Real.sqrt 2)⁻¹ := by gcongr
    _ = _ := by
      rw [show ((Real.sqrt 2)⁻¹*(1/g))*(Real.sqrt 2)⁻¹=((Real.sqrt 2)^2*g)⁻¹ by ring,
        Real.sq_sqrt (by norm_num)]
      ring

theorem chargeChannel_inverse (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L)
    (hi : i ∈ S) (s : Config L) (T : Finset (Config L)) {a : ℝ} (sign : a^2=1)
    (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s)) (z : ℝ) (ω : Disorder)
    {g : ℝ} (hg : 0 < g) (gap : ∀ u,g ≤ |channelPole J Δ o S i s T a z u ω|) :
    let D := chargeChannel J Δ o S i s T z ω
    ∃ R : Matrix T T ℂ,D*R=1 ∧ R*D=1 ∧ ‖R‖ ≤ 1/(2*g) := by
  exact ⟨_,channelGreen_inverse J Δ o S i hi s T sign side z ω hg gap⟩

/-- Schur reduction resums all returns through an invertible channel.
For the full equation, the channel component is determined by the source
component. The correction sums over all intermediate states. -/
theorem return_kernel_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D R : Matrix n n ℂ)
    (dr : D*R=1) (rd : R*D=1) (x : m → ℂ) (y : n → ℂ) :
    (fromBlocks A B Bᴴ D)*ᵥ Sum.elim x y=0 ↔
      (A-B*R*Bᴴ)*ᵥ x=0 ∧ y= -(R*ᵥ (Bᴴ*ᵥ x)) := by
  have eq : (fromBlocks A B Bᴴ D)*ᵥ Sum.elim x y=0 ↔ A*ᵥ x+B*ᵥ y=0 ∧ Bᴴ*ᵥ x+D*ᵥ y=0 := by
    rw [fromBlocks_mulVec]
    exact ⟨fun h => ⟨congrArg (· ∘ Sum.inl) h,congrArg (· ∘ Sum.inr) h⟩,fun ⟨h,k⟩ => by
      ext j; cases j <;> simp [h,k]⟩
  rw [eq,sub_mulVec]
  simp only [← mulVec_mulVec]
  constructor
  · rintro ⟨h,k⟩
    have z := congrArg (R*ᵥ ·) k
    rw [mulVec_add,mulVec_mulVec y R D,rd,one_mulVec,mulVec_zero] at z
    have hy : y= -(R*ᵥ (Bᴴ*ᵥ x)) := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact z
    refine ⟨?_,hy⟩
    rw [hy,mulVec_neg] at h
    simpa [sub_eq_add_neg] using h
  · rintro ⟨h,rfl⟩
    refine ⟨?_,?_⟩
    · rw [mulVec_neg]
      simpa only [sub_eq_add_neg] using h
    · rw [mulVec_neg,mulVec_mulVec,dr,one_mulVec,add_neg_cancel]

/-- The Schur correction for all intermediate states has a quadratic
operator norm cost on the collective channel gap event. -/
theorem norm_channel_return {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B : Matrix m n ℂ) (R : Matrix n n ℂ) {g b : ℝ} (hg : 0 < g) (hb : ‖B‖ ≤ b) (hr : ‖R‖ ≤ 1/(2*g)) :
    ‖B*R*Bᴴ‖ ≤ b^2/(2*g) := by
  calc
    _ ≤ (‖B‖*‖R‖)*‖Bᴴ‖ := (Matrix.l2_opNorm_mul ..).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul ..) (norm_nonneg _))
    _ ≤ (b*(1/(2*g)))*b := by
      have bpos := (norm_nonneg B).trans hb
      rw [Matrix.l2_opNorm_conjTranspose]
      gcongr
    _ = _ := by ring

/-- A union over normalized poles pays the channel dimension once, irrespective
of the number of excursions resummed by the inverse. -/
theorem law_bad_chargeChannel (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S)
    (s : Config L) (T : Finset (Config L)) {a : ℝ} (sgn : |a|=1)
    (side : ∀ u : T,2 ≤ a*(blockCharge S u.val-blockCharge S s)) (z : ℝ) {g : ℝ} (hg : 0 < g) :
    law {ω | let D := chargeChannel J Δ o S i s T z ω
      ¬ ∃ R : Matrix T T ℂ,D*R=1 ∧ R*D=1 ∧ ‖R‖ ≤ 1/(2*g)} ≤ ENNReal.ofReal (T.card*(S.card*g)) := by
  let bad (u : T) := {ω | |channelPole J Δ o S i s T a z u ω-0| ≤ g}
  have sign : a^2=1 := by rw [← sq_abs,sgn]; norm_num
  refine (measure_mono (t := ⋃ u,bad u) ?_).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  · intro ω fail
    by_contra no
    apply fail (chargeChannel_inverse J Δ o S i hi s T sign side z ω hg ?_)
    intro u
    by_contra! lt
    exact no (Set.mem_iUnion.mpr ⟨u,by simpa [bad] using lt.le⟩)
  · calc
      _ ≤ ∑ _u : T,ENNReal.ofReal (S.card*g) := Finset.sum_le_sum fun u _ => law_channel_pole J Δ o S i hi s T sgn z u 0 g hg.le
      _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp [nsmul_eq_mul]

end BoundedMBL
