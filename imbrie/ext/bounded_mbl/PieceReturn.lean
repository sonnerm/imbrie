import imbrie.ext.bounded_mbl.SeparatedPieces
import imbrie.ext.bounded_mbl.PointReturn

/-! # Spectral residues for a one-site separator -/
open MBL Matrix MeasureTheory
open scoped ENNReal Kronecker
noncomputable section
namespace BoundedMBL

/-- Total variation of the convolution of two finite complex spectral
measures. Degenerate child levels and coincident sums of levels are allowed. -/
theorem PoleLaw.residueMass_add {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → ℝ) (q : κ → ℝ)
    (w : ι → ℂ) (v : κ → ℂ) :
    residueMass (fun k : ι × κ => p k.1+q k.2) (fun k => w k.1*v k.2) ≤ residueMass p w*residueMass q v := by
  classical
  let P := Finset.univ.image p
  let Q := Finset.univ.image q
  let F (k : ι × κ) := (p k.1,q k.2)
  let add (z : ℝ × ℝ) := z.1+z.2
  let E := Finset.univ.image (fun k : ι × κ => add (F k))
  let I a := Finset.univ.filter (fun i => p i=a)
  let K b := Finset.univ.filter (fun j => q j=b)
  let W (z : ℝ × ℝ) := (∑ i ∈ I z.1,w i)*(∑ j ∈ K z.2,v j)
  have maps (z : ℝ × ℝ) (hz : z∈P ×ˢ Q) : add z∈E := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.mem_product.mp hz).1
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.mem_product.mp hz).2
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,by simp [add,F,hi,hj]⟩
  have group (t : ℝ) :
      (∑ k ∈ Finset.univ.filter (fun k : ι × κ => add (F k)=t),w k.1*v k.2) =
        ∑ z ∈ (P ×ˢ Q).filter (fun z => add z=t),W z := by
    let s := Finset.univ.filter (fun k : ι × κ => add (F k)=t)
    let T := (P ×ˢ Q).filter (fun z => add z=t)
    have mapF (k : ι × κ) (hk : k∈s) : F k∈T := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,(Finset.mem_filter.mp hk).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to mapF (fun k => w k.1*v k.2)]
    apply Finset.sum_congr rfl; intro z hz
    have val := (Finset.mem_filter.mp hz).2
    have fiber : s.filter (fun k => F k=z)=I z.1 ×ˢ K z.2 := by
      ext k
      simp only [s,I,K,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and]
      exact ⟨fun h => ⟨congrArg Prod.fst h.2,congrArg Prod.snd h.2⟩,
        fun h => by have he : F k=z := Prod.ext h.1 h.2; exact ⟨he ▸ val,he⟩⟩
    rw [fiber,Finset.sum_product]
    simp only [W,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  change (∑ t ∈ E,‖∑ k ∈ Finset.univ.filter (fun k : ι × κ => add (F k)=t),w k.1*v k.2‖) ≤ _
  simp_rw [group]
  calc
    _ ≤ ∑ t ∈ E,∑ z ∈ (P ×ˢ Q).filter (fun z => add z=t),‖W z‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ = ∑ z ∈ P ×ˢ Q,‖W z‖ := Finset.sum_fiberwise_of_maps_to maps _
    _ = _ := by
      rw [Finset.sum_product]
      simp only [W,norm_mul]
      simp only [residueMass,Finset.sum_mul,Finset.mul_sum,P,Q,I,K]
      rw [Finset.sum_comm]

/-- Spatial entries of the projector measure of the product eigenbasis. -/
theorem piece_projectorCorrelator {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → ℝ) (q : κ → ℝ)
    (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (a b : ι × κ) :
    projectorCorrelator (fun k : ι × κ => p k.1+q k.2) (U ⊗ₖ V) a b ≤
      projectorCorrelator p U a.1 b.1 * projectorCorrelator q V a.2 b.2 := by
  unfold projectorCorrelator
  convert PoleLaw.residueMass_add p q (fun i => U a.1 i*star (U b.1 i)) (fun j => V a.2 j*star (V b.2 j)) using 1
  congr 1
  funext k
  simp only [kroneckerMap_apply,star_mul']
  ring

/-- Resolvent of an exact eigenbasis under a scalar field shift. Singular
shift values are included in the event. -/
theorem halfVolume_inverse_probe {ι m : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (U : unitaryGroup ι ℂ) (p : ι → ℝ)
    (eig : ∀ k,H *ᵥ U.val.col k=(p k:ℂ) • U.val.col k)
    (T : Matrix m ι ℂ) (a b : m) (h d : ℝ) (hd : d≠0) {t : ℝ} (ht : 0<t) :
    let shifted (x : ℝ) := H+((h+d*x:ℝ):ℂ) • 1
    PoleLaw.halfVolume {x | (shifted x).det=0 ∨ t ≤ ‖(T*(shifted x)⁻¹*Tᴴ) a b‖} ≤
      ENNReal.ofReal (8*PoleLaw.residueMass p (fun k => (T*U.val) a k*star ((T*U.val) b k))/t/|d|) := by
  classical
  intro shifted
  let w j := (T*U.val) a j*star ((T*U.val) b j)
  let bad := {x : ℝ | (∃ j,p j+(x+1)=0) ∨ t ≤ ‖∑ j,w j/((p j+(x+1):ℝ):ℂ)‖}
  have vol : PoleLaw.halfVolume bad ≤ ENNReal.ofReal (8*PoleLaw.residueMass p (fun k => (T*U.val) a k*star ((T*U.val) b k))/t) := by
    simpa only [bad,w,one_mul] using PoleLaw.halfVolume_affine_residues p w (by norm_num : |(1:ℝ)|=1) ht
  have sub : {x | (shifted x).det=0 ∨ t ≤ ‖(T*(shifted x)⁻¹*Tᴴ) a b‖} ⊆
      (d*·) ⁻¹' (((h-1)+·) ⁻¹' bad) := by
    intro x hit
    change (∃ j,p j+(h-1+d*x+1)=0) ∨ t ≤ ‖∑ j,w j/((p j+(h-1+d*x+1):ℝ):ℂ)‖
    rw [show h-1+d*x+1=h+d*x by ring]
    by_cases pole : ∃ j,p j+(h+d*x)=0
    · exact Or.inl pole
    push Not at pole
    let e (j : ι) := ((p j+(h+d*x):ℝ):ℂ)
    let D := diagonal e
    let F := diagonal (fun j => (e j)⁻¹)
    let R := U.val*F*star U.val
    have diag : shifted x*U.val=U.val*D := by
      ext i j
      have row := congrFun (eig j) i
      change (H*U.val) i j=(p j:ℂ)*U.val i j at row
      simp only [shifted,D,e,add_mul,Matrix.smul_mul,one_mul,Matrix.add_apply,Matrix.smul_apply,
        smul_eq_mul,mul_diagonal,row,Complex.ofReal_add]
      ring
    have df : D*F=1 := by
      dsimp only [D,F]
      rw [diagonal_mul_diagonal,← diagonal_one]
      congr 1; funext j; exact mul_inv_cancel₀ (by dsimp only [e]; exact_mod_cast pole j)
    have inv : shifted x*R=1 := by
      calc
        _ = ((shifted x*U.val)*F)*star U.val := by simp [R,Matrix.mul_assoc]
        _ = _ := by rw [diag,Matrix.mul_assoc U.val,df,mul_one]; exact Unitary.coe_mul_star_self U
    have form : T*R*Tᴴ=(T*U.val)*F*(T*U.val)ᴴ := by
      simp only [R,conjTranspose_mul,Matrix.star_eq_conjTranspose,Matrix.mul_assoc]
    have ent : (T*R*Tᴴ) a b=∑ j,w j/e j := by
      rw [form,Matrix.mul_apply]
      simp only [F,mul_diagonal,conjTranspose_apply,w,div_eq_mul_inv]
      apply Finset.sum_congr rfl; intro j _; ring
    rcases hit with singular|large
    · exact False.elim ((isUnit_det_of_right_inverse inv).ne_zero singular)
    · right; rwa [inv_eq_right_inv inv,ent] at large
  apply (measure_mono sub).trans
  change (2:ℝ≥0∞)⁻¹*volume ((d*·) ⁻¹' (((h-1)+·) ⁻¹' bad)) ≤ _
  rw [Real.volume_preimage_mul_left hd,measure_preimage_add,mul_left_comm]
  have est := mul_le_mul_right vol (ENNReal.ofReal |d⁻¹|)
  apply est.trans_eq
  rw [← ENNReal.ofReal_mul (abs_nonneg _),abs_inv]
  congr 1; ring

namespace FrozenExterior

/-- An exact product eigenbasis of the physical Dirichlet matrix. -/
theorem pieces_spectrum {L : ℕ} {A B : Finset (Fin L)} (sep : Separated A B) (c : Config L)
    (a₀ : Inner A) (b₀ : Inner B) (J Δ : ℝ) (ω : Disorder) (o : ℕ) :
    let H := boxHam J Δ ω o L
    let left := centered A (fill B c b₀) a₀ H
    let right := H.submatrix (fun w => pieces A B c (a₀,w)) (fun w => pieces A B c (a₀,w))
    ∃ (U : unitaryGroup (Inner A) ℂ) (V : unitaryGroup (Inner B) ℂ) (p : Inner A → ℝ) (q : Inner B → ℝ),
      (∀ k,left *ᵥ U.val.col k=(p k:ℂ) • U.val.col k) ∧
      (∀ k,right *ᵥ V.val.col k=(q k:ℂ) • V.val.col k) ∧
      (U.val ⊗ₖ V.val) ∈ unitaryGroup (Inner A × Inner B) ℂ ∧
      (∀ k : Inner A × Inner B,(H.submatrix (pieces A B c) (pieces A B c)) *ᵥ (U.val ⊗ₖ V.val).col k =
        ((p k.1+q k.2:ℝ):ℂ) • (U.val ⊗ₖ V.val).col k) := by
  classical
  intro H left right
  have hh : H.IsHermitian := boxHam_isHermitian ..
  let i := fill A (fill B c b₀)
  have realE := hh.coe_re_apply_self (i a₀)
  have hl : left.IsHermitian := by
    change (H.submatrix i i-H (i a₀) (i a₀) • 1).IsHermitian
    rw [← realE]
    apply (hh.submatrix i).sub
    simp [Matrix.IsHermitian,Matrix.conjTranspose_smul]
  have hr : right.IsHermitian := hh.submatrix _
  let U := hl.eigenvectorUnitary
  let V := hr.eigenvectorUnitary
  have lu (k) : left *ᵥ U.val.col k=(hl.eigenvalues k:ℂ) • U.val.col k := hl.mulVec_eigenvectorBasis k
  have rv (k) : right *ᵥ V.val.col k=(hr.eigenvalues k:ℂ) • V.val.col k := hr.mulVec_eigenvectorBasis k
  refine ⟨U,V,hl.eigenvalues,hr.eigenvalues,lu,rv,?_,?_⟩
  · rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,conjTranspose_kronecker,← mul_kronecker_mul]
    rw [← Matrix.star_eq_conjTranspose,← Matrix.star_eq_conjTranspose,show U.val*star U.val=1 from Unitary.coe_mul_star_self U,
      show V.val*star V.val=1 from Unitary.coe_mul_star_self V,one_kronecker_one]
  · intro k
    exact_mod_cast pieces_eigenvector sep c a₀ b₀ J Δ ω o (U.val.col k.1) (V.val.col k.2)
      (hl.eigenvalues k.1:ℂ) (hr.eigenvalues k.2:ℂ) (lu _) (rv _)

/-- Child projector correlators weighted by the actual input and output
probe rows in channel coordinates. -/
def probeCost {ι κ m : Type*} [Fintype ι] [Fintype κ] (p : ι → ℝ) (q : κ → ℝ)
    (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (T : Matrix m (ι × κ) ℂ) (a b : m) :=
  ∑ l,∑ r,(‖T a l‖*‖T b r‖)*(projectorCorrelator p U l.1 r.1*projectorCorrelator q V l.2 r.2)

theorem probeCost_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : ι → ℝ) (q : κ → ℝ) (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (a b : ι × κ) :
    probeCost p q U V 1 a b=projectorCorrelator p U a.1 b.1*projectorCorrelator q V a.2 b.2 := by
  simp [probeCost,one_apply,apply_ite norm,ite_mul,mul_ite]

/-- In a separated physical channel, one uniform energy shift controls a
return entry by the product of the two child projector correlators. -/
theorem pieces_inverse_volume {m : Type*} {L : ℕ} {A B : Finset (Fin L)} (sep : Separated A B) (c : Config L)
    (a₀ : Inner A) (b₀ : Inner B) (J Δ : ℝ) (ω : Disorder) (o : ℕ) :
    let H := boxHam J Δ ω o L
    let left := centered A (fill B c b₀) a₀ H
    let right := H.submatrix (fun w => pieces A B c (a₀,w)) (fun w => pieces A B c (a₀,w))
    ∃ (U : unitaryGroup (Inner A) ℂ) (V : unitaryGroup (Inner B) ℂ) (p : Inner A → ℝ) (q : Inner B → ℝ),
      (∀ k,left *ᵥ U.val.col k=(p k:ℂ) • U.val.col k) ∧
      (∀ k,right *ᵥ V.val.col k=(q k:ℂ) • V.val.col k) ∧
      ∀ (T : Matrix m (Inner A × Inner B) ℂ) (a b : m) (h d t : ℝ),d≠0 → 0<t →
        let M x := H.submatrix (pieces A B c) (pieces A B c)+((h+d*x:ℝ):ℂ) • 1
        PoleLaw.halfVolume {x | (M x).det=0 ∨ t ≤ ‖(T*(M x)⁻¹*Tᴴ) a b‖} ≤ ENNReal.ofReal
          (8*probeCost p q U.val V.val T a b/t/|d|) := by
  intro H left right
  obtain ⟨U,V,p,q,hl,hr,unit,eig⟩ := pieces_spectrum sep c a₀ b₀ J Δ ω o
  refine ⟨U,V,p,q,hl,hr,?_⟩
  intro T a b h d t hd ht M
  have est := halfVolume_inverse_probe (H.submatrix (pieces A B c) (pieces A B c)) ⟨_,unit⟩ _ eig T a b h d hd ht
  apply est.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  apply (probe_residueMass_le _ (U.val ⊗ₖ V.val) T a b).trans
  unfold probeCost
  apply Finset.sum_le_sum; intro l _; apply Finset.sum_le_sum; intro r _
  exact mul_le_mul_of_nonneg_left (piece_projectorCorrelator p q U.val V.val l r) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end FrozenExterior
end BoundedMBL
