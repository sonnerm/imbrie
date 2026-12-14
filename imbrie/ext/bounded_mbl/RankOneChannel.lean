import imbrie.ext.bounded_mbl.RankOneMatching
import imbrie.ext.bounded_mbl.InteriorCut

/-! # Eigenvectors at a rank-one source coupled to a physical charge channel -/

open MBL Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL.RankOne
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma norm_mass (v : ι → ℂ) : (star v ⬝ᵥ v)=((∑ j,‖v j‖^2:ℝ):ℂ) := by
  simp only [dotProduct,Pi.star_apply,Complex.ofReal_sum,Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun j _ => Complex.conj_mul' _

private lemma unitary_mass (U : unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∑ j,‖((U:Matrix ι ι ℂ) *ᵥ v) j‖^2=∑ j,‖v j‖^2 := by
  apply Complex.ofReal_injective
  rw [← norm_mass,← norm_mass,star_mulVec,dotProduct_mulVec,vecMul_vecMul,
    show (U:Matrix ι ι ℂ)ᴴ*(U:Matrix ι ι ℂ)=1 from Unitary.coe_star_mul_self U,vecMul_one]

/-- In the channel eigenbasis these are the couplings of the physical
source column. Degenerate channel eigenvalues are allowed. -/
def amplitudes {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (b : ι → ℂ) : ι → ℝ :=
  fun j => ‖((hd.eigenvectorUnitary:Matrix ι ι ℂ)ᴴ *ᵥ b) j‖

theorem amplitudes_sum_le {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (b : ι → ℂ)
    {g : ℝ} (hg : 0 ≤ g) (mass : ∑ j,‖b j‖^2 ≤ g^2) :
    ∑ j,amplitudes hd b j ≤ Real.sqrt (Fintype.card ι)*g := by
  have norm := unitary_mass (star hd.eigenvectorUnitary) b
  change ∑ j,(amplitudes hd b j)^2=∑ j,‖b j‖^2 at norm
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) (amplitudes hd b)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,norm] at cs
  have sq : (∑ j,amplitudes hd b j)^2 ≤ (Real.sqrt (Fintype.card ι)*g)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]; exact cs.trans (mul_le_mul_of_nonneg_left mass (by positivity))
  exact (le_abs_self _).trans ((sq_le_sq.mp sq).trans_eq (abs_of_nonneg (by positivity)))

/-- Channel coordinates of the restored eigenstate with source amplitude one. -/
def channelTail {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (b : ι → ℂ) (E : ℝ) :=
  let U : Matrix ι ι ℂ := hd.eigenvectorUnitary
  U *ᵥ (fun j => (Uᴴ *ᵥ b) j/((E-hd.eigenvalues j:ℝ):ℂ))

theorem channel_root_state {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (b : ι → ℂ) {E τ : ℝ}
    (hE : E ∈ goodEnergy hd.eigenvalues (amplitudes hd b) τ) :
    let z := channelTail hd b E
    (sourceField hd.eigenvalues (amplitudes hd b) E:ℂ)+(star b ⬝ᵥ z)=(E:ℂ) ∧
      b+D *ᵥ z=(E:ℂ) • z ∧ ∑ j,‖z j‖^2 ≤ τ^2 := by
  let U := hd.eigenvectorUnitary
  let v := (U:Matrix ι ι ℂ)ᴴ *ᵥ b
  let p := hd.eigenvalues
  let w (j : ι) := v j/((E-p j:ℝ):ℂ)
  have nz j : ((E-p j:ℝ):ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr (hE.1 j)
  have src : star b ⬝ᵥ ((U:Matrix ι ι ℂ) *ᵥ w) = (∑ j, (amplitudes hd b j)^2/(E-p j):ℝ) := by
    rw [dotProduct_mulVec,show star b ᵥ* (U:Matrix ι ι ℂ)=star v by simp [v,star_mulVec]]
    simp only [dotProduct,Pi.star_apply,w,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_pow]
    apply Finset.sum_congr rfl; intro j _
    rw [← mul_div_assoc,show star (v j)*v j=(‖v j‖:ℂ)^2 from Complex.conj_mul' _]
    rfl
  have coord : v+diagonal (fun j => (p j:ℂ)) *ᵥ w=(E:ℂ) • w := by
    ext j
    simp [Pi.add_apply,mulVec,dotProduct,diagonal_apply,Pi.smul_apply,w]
    have nd : (E:ℂ)-(p j:ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr (hE.1 j)
    field_simp [nd]; ring
  have back : (U:Matrix ι ι ℂ) *ᵥ v=b := by
    rw [show v=_ from rfl,mulVec_mulVec,show (U:Matrix ι ι ℂ)*(U:Matrix ι ι ℂ)ᴴ=1 from Unitary.coe_mul_star_self U,one_mulVec]
  change _ + (star b ⬝ᵥ ((U:Matrix ι ι ℂ) *ᵥ w))=_ ∧ _ ∧ _
  change _ ∧ b+D *ᵥ ((U:Matrix ι ι ℂ) *ᵥ w)=(E:ℂ) • ((U:Matrix ι ι ℂ) *ᵥ w) ∧ ∑ j,‖((U:Matrix ι ι ℂ) *ᵥ w) j‖^2 ≤ τ^2
  refine ⟨?_,?_,?_⟩
  · rw [src]; simp [sourceField,p]
  · have dt : D*(U:Matrix ι ι ℂ)=(U:Matrix ι ι ℂ)*diagonal (fun j => (p j:ℂ)) := by
      conv_lhs => rw [hd.spectral_theorem]
      change (((U:Matrix ι ι ℂ)*diagonal (fun j => (p j:ℂ)))*star (U:Matrix ι ι ℂ))*(U:Matrix ι ι ℂ)=_
      simp only [Matrix.mul_assoc,show star (U:Matrix ι ι ℂ)*(U:Matrix ι ι ℂ)=1 from Unitary.coe_star_mul_self U,mul_one]
    have tr := congrArg ((U:Matrix ι ι ℂ) *ᵥ ·) coord
    rw [mulVec_mulVec,dt,← mulVec_mulVec]
    simpa only [mulVec_add,back,mulVec_smul] using tr
  · rw [unitary_mass]
    calc _ = leakage p (amplitudes hd b) E := by
           apply Finset.sum_congr rfl; intro j _
           simp only [w,norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs]; rfl
         _ ≤ _ := hE.2

/-- An exact eigenvector with source component one, in the original
channel coordinates. The tail is bounded relative to that source. -/
theorem channel_eigenvector {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (b : ι → ℂ) (h τ : ℝ)
    (pass : h ∈ sourceField hd.eigenvalues (amplitudes hd b) '' goodEnergy hd.eigenvalues (amplitudes hd b) τ) :
    ∃ (E : ℝ) (z : ι → ℂ), (h:ℂ)+(star b ⬝ᵥ z)=(E:ℂ) ∧
      b+D *ᵥ z=(E:ℂ) • z ∧ ∑ j,‖z j‖^2 ≤ τ^2 := by
  obtain ⟨E,hE,rfl⟩ := pass
  exact ⟨E,channelTail hd b E,channel_root_state hd b hE⟩

/-- Shifting the source relative to a whole channel produces a strongly
matched exact state outside a coupling-weighted exceptional set. -/
theorem unif_channel_match {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (b : ι → ℂ)
    {τ : ℝ} (pos : 0<τ) (small : τ^2<1) (h q : ℝ) (hq : q≠0) :
    WeakLink.unif {x | ¬∃ (E : ℝ) (z : ι → ℂ), ((h+q*x:ℝ):ℂ)+(star b ⬝ᵥ z)=(E:ℂ) ∧
      b+D *ᵥ z=(E:ℂ) • z ∧ ∑ j,‖z j‖^2 ≤ τ^2} ≤
      ENNReal.ofReal ((Real.pi/τ+τ)*(∑ j,amplitudes hd b j)/|q|) := by
  apply (measure_mono _).trans (unif_missing_root hd.eigenvalues (amplitudes hd b) (fun _ => norm_nonneg _) pos small h q hq)
  exact fun _ fail pass => fail (channel_eigenvector hd b _ τ pass)

/-- The contribution of the channel eigenmodes to a fixed target. -/
def targetWeight {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (b : ι → ℂ) (k : ι) :=
  ∑ j,‖(hd.eigenvectorUnitary:Matrix ι ι ℂ) k j‖*amplitudes hd b j

/-- Absolute eigenfunction correlator of the exact complementary block. -/
def channelCorrelator {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (k l : ι) :=
  ∑ j, ‖(hd.eigenvectorUnitary:Matrix ι ι ℂ) k j‖ * ‖(hd.eigenvectorUnitary:Matrix ι ι ℂ) l j‖

theorem targetWeight_le_correlator {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (b : ι → ℂ) (k : ι) :
    targetWeight hd b k ≤ ∑ l,‖b l‖*channelCorrelator hd k l := by
  let U : Matrix ι ι ℂ := hd.eigenvectorUnitary
  have probe (j) : amplitudes hd b j ≤ ∑ l, ‖U l j‖*‖b l‖ := by
    change ‖∑ l,star (U l j)*b l‖ ≤ _
    simpa only [norm_mul,norm_star] using norm_sum_le (Finset.univ : Finset ι) (fun l => star (U l j)*b l)
  calc targetWeight hd b k ≤ ∑ j, ‖U k j‖*(∑ l,‖U l j‖*‖b l‖) := Finset.sum_le_sum fun j _ =>
         mul_le_mul_of_nonneg_left (probe j) (norm_nonneg _)
       _ = _ := by
         simp only [channelCorrelator,Finset.mul_sum]; rw [Finset.sum_comm]
         apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro j _; ring

/-- A summable correlator also controls the total matching cost. -/
theorem amplitudes_le_correlator {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (b : ι → ℂ) :
    (∑ j,amplitudes hd b j) ≤ ∑ k,∑ l,‖b l‖*channelCorrelator hd k l := by
  let U : Matrix ι ι ℂ := hd.eigenvectorUnitary
  have col (j : ι) : 1 ≤ ∑ k,‖U k j‖ := by
    have mass := column_sq_eq_one U (Unitary.coe_star_mul_self hd.eigenvectorUnitary) j
    have sq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun k => ‖U k j‖) (fun _ _ => norm_nonneg _)
    rw [mass] at sq
    exact (sq_le_sq₀ zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp (by simpa using sq)
  calc _ ≤ ∑ j,(∑ k,‖U k j‖)*amplitudes hd b j := Finset.sum_le_sum fun j _ =>
             le_mul_of_one_le_left (norm_nonneg _) (col j)
       _ = ∑ k,targetWeight hd b k := by simp only [Finset.sum_mul]; rw [Finset.sum_comm]; rfl
       _ ≤ _ := Finset.sum_le_sum fun k _ => targetWeight_le_correlator hd b k

/-- A distant physical coordinate of the exact matched source pays for
propagation to that coordinate through the channel eigenfunctions. -/
theorem unif_matched_target {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (b : ι → ℂ)
    (k : ι) (τ h q : ℝ) (hq : q≠0) {t : ℝ} (ht : 0<t) :
    let a := amplitudes hd b
    let p := hd.eigenvalues
    WeakLink.unif {x | ∃ E ∈ goodEnergy p a τ, sourceField p a E=h+q*x ∧ t ≤ ‖channelTail hd b E k‖} ≤
      ENNReal.ofReal ((1+τ^2)*8*targetWeight hd b k/(t*|q|)) := by
  intro a p
  let U : Matrix ι ι ℂ := hd.eigenvectorUnitary
  let v := Uᴴ *ᵥ b
  let w j := U k j*v j
  have val (E : ℝ) : channelTail hd b E k=∑ j,w j/((E-p j:ℝ):ℂ) :=
    Finset.sum_congr rfl fun j _ => (mul_div_assoc (U k j) (v j) _).symm
  simpa only [val,w,norm_mul,targetWeight,U,v,amplitudes] using unif_matched_pole p a w τ h q hq ht

/-- One exact eigenvector meets every target threshold on the passing
sample. The source-matching cost is paid once for the whole family. -/
theorem unif_channel_match_with_tails {D : Matrix ι ι ℂ} (hd : D.IsHermitian) (b : ι → ℂ)
    {τ : ℝ} (pos : 0<τ) (small : τ^2<1) (h q : ℝ) (hq : q≠0)
    (K : Finset ι) (t : ι → ℝ) (ht : ∀ k ∈ K,0 < t k) :
    WeakLink.unif {x | ¬∃ (E : ℝ) (z : ι → ℂ), ((h+q*x:ℝ):ℂ)+(star b ⬝ᵥ z)=(E:ℂ) ∧
      b+D *ᵥ z=(E:ℂ) • z ∧ ∑ j,‖z j‖^2 ≤ τ^2 ∧ ∀ k ∈ K,‖z k‖ < t k} ≤
      ENNReal.ofReal ((Real.pi/τ+τ)*(∑ j,amplitudes hd b j)/|q|) +
      ∑ k ∈ K, ENNReal.ofReal ((1+τ^2)*8*targetWeight hd b k/(t k*|q|)) := by
  let a := amplitudes hd b
  let p := hd.eigenvalues
  let B k := {x : ℝ | ∃ E ∈ goodEnergy p a τ, sourceField p a E=h+q*x ∧ t k ≤ ‖channelTail hd b E k‖}
  let M := {x : ℝ | h+q*x ∉ sourceField p a '' goodEnergy p a τ}
  apply (measure_mono (t := M ∪ ⋃ k ∈ K,B k) _).trans ((measure_union_le ..).trans (add_le_add
    (unif_missing_root p a (fun _ => norm_nonneg _) pos small h q hq)
    ((measure_biUnion_finset_le K _).trans (Finset.sum_le_sum fun k hk =>
      unif_matched_target hd b k τ h q hq (ht k hk)))))
  intro x fail
  by_cases missing : x∈M
  · exact Or.inl missing
  · have hit : h+q*x ∈ sourceField p a '' goodEnergy p a τ := Classical.not_not.mp missing
    obtain ⟨E,good,eq⟩ := hit
    obtain ⟨src,tail,leak⟩ := channel_root_state hd b good
    have bad : ¬∀ k ∈ K,‖channelTail hd b E k‖ < t k := fun ok =>
      fail ⟨E,_,eq ▸ src,tail,leak,ok⟩
    push Not at bad
    obtain ⟨k,hk,off⟩ := bad
    exact Or.inr (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hk,E,good,eq,off⟩⟩)

end BoundedMBL.RankOne
