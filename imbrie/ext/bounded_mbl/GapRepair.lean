import imbrie.ext.bounded_mbl.GapMultiplier
import imbrie.ext.properties.light_cone.LightCone

/-! # Dimension-independent repair of a physical box basis -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

/-- A unitary close to its diagonal is close to a diagonal unitary after
normalizing the phase of each diagonal entry. -/
theorem diagonal_phase {n : Type*} [Fintype n] [DecidableEq n] (X : unitaryGroup n ℂ) :
    ∃ Q : unitaryGroup n ℂ, (Q : Matrix n n ℂ).IsDiag ∧
      ‖(X : Matrix n n ℂ)-Q‖ ≤ 2*‖(X : Matrix n n ℂ)-diagonal (X : Matrix n n ℂ).diag‖ := by
  let d := (X : Matrix n n ℂ).diag
  let p (i : n) := if d i = 0 then 1 else d i / (‖d i‖ : ℂ)
  have hp (i : n) : ‖p i‖ = 1 := by
    by_cases h : d i = 0 <;> simp [p,h]
  have hpd (i : n) : p i * (‖d i‖ : ℂ) = d i := by
    by_cases h : d i = 0 <;> simp [p,h]
  let Q : unitaryGroup n ℂ := ⟨diagonal p, by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal]
    convert diagonal_one (n := n) (α := ℂ) using 1
    congr 1
    funext i
    simpa [hp] using Complex.mul_conj' (p i)⟩
  let Off := (X : Matrix n n ℂ)-diagonal d
  have hcol (i : n) : ∑ j, ‖(X : Matrix n n ℂ) j i‖^2 = 1 := by
    have h := congrFun (congrFun (show star (X : Matrix n n ℂ) * (X : Matrix n n ℂ) = 1 from
      Unitary.coe_star_mul_self X) i) i
    simp only [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply_eq] at h
    have hc : ((∑ j, ‖(X : Matrix n n ℂ) j i‖^2 : ℝ) : ℂ) = 1 := by
      rw [← h]; push_cast
      exact Finset.sum_congr rfl fun j _ => (Complex.conj_mul' _).symm
    exact_mod_cast hc
  have hentry (i : n) : ‖d i - p i‖ ≤ ‖Off‖ := by
    have he (j : n) (hj : j ∈ Finset.univ.erase i) : Off j i = (X : Matrix n n ℂ) j i := by
      simp [Off,Finset.ne_of_mem_erase hj]
    have hz : Off i i = 0 := by simp [Off,d]
    have hmass := hcol i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hmass
    have hbound := column_sq_le Off i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
      Finset.sum_congr rfl (fun j hj => congrArg (fun z : ℂ => ‖z‖^2) (he j hj))] at hbound
    change ‖d i‖^2 + _ = 1 at hmass
    have hle : ‖d i‖ ≤ 1 := by
      nlinarith [Finset.sum_nonneg (s := Finset.univ.erase i) (fun j _ => sq_nonneg ‖(X : Matrix n n ℂ) j i‖)]
    have hnorm : ‖d i-p i‖ = 1-‖d i‖ := by
      rw [show d i-p i = p i * ((‖d i‖ : ℂ)-1) by rw [mul_sub,mul_one,hpd]]
      rw [norm_mul,hp,one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      ring
    rw [hnorm]
    nlinarith [norm_nonneg Off,mul_nonneg (norm_nonneg (d i)) (sub_nonneg.mpr hle)]
  have hdiag : ‖diagonal d - (Q : Matrix n n ℂ)‖ ≤ ‖Off‖ := by
    change ‖diagonal d - diagonal p‖ ≤ _
    rw [diagonal_sub, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg Off)).mpr hentry
  refine ⟨Q,isDiag_diagonal _,?_⟩
  have htri := dist_triangle (X : Matrix n n ℂ) (diagonal d) (Q : Matrix n n ℂ)
  simp only [dist_eq_norm] at htri
  change ‖(X : Matrix n n ℂ)-Q‖ ≤ 2*‖Off‖
  change _ ≤ ‖Off‖ + _ at htri
  linarith

theorem reorder_diagonal {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n)
    (e : n → ℝ) :
    ∃ T : unitaryGroup n ℂ, (T : Matrix n n ℂ) * diagonal (fun j => (e j : ℂ)) * star (T : Matrix n n ℂ) =
      diagonal (fun j => (e (σ j) : ℂ)) := by
  let T : unitaryGroup n ℂ := ⟨σ.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose,conjTranspose_permMatrix,← permMatrix_mul]
    simp⟩
  have heq : (T : Matrix n n ℂ)*diagonal (fun j => (e j : ℂ)) =
      diagonal (fun j => (e (σ j) : ℂ))*(T : Matrix n n ℂ) := by
    ext i j
    simp only [mul_diagonal,diagonal_mul,T,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,
      Option.mem_some_iff]
    split_ifs with h
    · subst j; simp
    · simp
  exact ⟨T,by rw [heq,Matrix.mul_assoc,show (T : Matrix n n ℂ)*star (T : Matrix n n ℂ) = 1 from
    Unitary.coe_mul_star_self T,mul_one]⟩

/-- For a physical gap `δ`, residual `η ≤ δ/4` gives an exact eigenbasis
within `8η/δ` of the trial basis, uniformly in the number of configurations. -/
theorem BoxSep.correct_matched_basis {J Δ δ η : ℝ} {ω : Disorder} {o L : ℕ}
    (hbox : BoxSep J Δ ω o L δ) (hδ : 0 < δ) (hsmall : 4*η ≤ δ)
    (P : unitaryGroup (Config L) ℂ) (e : Config L → ℝ)
    (herr : ‖inEigenbasis P (boxHam J Δ ω o L) - diagonal (fun i => (e i : ℂ))‖ ≤ η) :
    ∃ (V : unitaryGroup (Config L) ℂ) (σ : Config L ≃ Config L),
      (∀ s, |boxEig J Δ ω o L (σ s)-e s| ≤ η) ∧
      inEigenbasis V (boxHam J Δ ω o L) = diagonal (fun s => (boxEig J Δ ω o L (σ s):ℂ)) ∧
      ‖(V : Op L)-(P : Op L)‖ ≤ 8*η/δ := by
  let H := boxHam J Δ ω o L
  let d (f : Config L → ℝ) := diagonal (fun i => (f i : ℂ))
  let E := boxEig J Δ ω o L
  have hη := (norm_nonneg _).trans herr
  have hP : star (P : Op L)*(P : Op L) = 1 := Unitary.coe_star_mul_self P
  have hP' : (P : Op L)*star (P : Op L) = 1 := Unitary.coe_mul_star_self P
  have htrial : H*star (P : Op L)-star (P : Op L)*d e = star (P : Op L)*(inEigenbasis P H-d e) := by
    rw [mul_sub,inEigenbasis]
    simp only [← Matrix.mul_assoc,hP,one_mul]
  obtain ⟨φ,hφ⟩ := hbox.match_of_residual hδ hsmall (star (P : Op L))
    (by simpa only [← star_eq_conjTranspose,star_star] using hP') e (by
      change ‖H*star (P : Op L)-star (P : Op L)*d e‖ ≤ η
      rw [htrial,← Unitary.coe_star,CStarRing.norm_coe_unitary_mul]; exact herr)
  let σ := Equiv.ofBijective φ ⟨φ.injective,Finite.surjective_of_injective φ.injective⟩
  let levels := E ∘ σ
  obtain ⟨T,hT⟩ := reorder_diagonal σ E
  let W := star (boxHam_isHermitian J Δ ω o L).eigenvectorUnitary
  let A := T*W
  have hW : inEigenbasis W H = d E := by
    have hh := (boxHam_isHermitian J Δ ω o L).conjStarAlgAut_star_eigenvectorUnitary
    simpa [inEigenbasis,W,H,d,E,boxEig,Unitary.conjStarAlgAut_star_apply,Function.comp_def] using hh
  have hA : inEigenbasis A H = d levels := by
    change inEigenbasis (T*W) H = _
    have he : inEigenbasis (T*W) H = inEigenbasis T (inEigenbasis W H) := by
      simp only [inEigenbasis,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
    rw [he,hW]; exact hT
  let X := A * star P
  have hX : (X : Op L) = (A : Op L)*star (P : Op L) := rfl
  have heig : d levels*(X : Op L) = (X : Op L)*inEigenbasis P H := by
    rw [← hA,hX,inEigenbasis,inEigenbasis]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (A : Op L)),Unitary.coe_star_mul_self,one_mul,
      ← Matrix.mul_assoc (star (P : Op L)),hP,one_mul]
  have hlevel : ‖d e - d levels‖ ≤ η := by
    unfold d
    rw [diagonal_sub,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hη).mpr
    intro i
    change ‖(e i : ℂ)-(levels i : ℂ)‖ ≤ η
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact hφ i
  have hcomm : ‖d levels*(X : Op L)-(X : Op L)*d levels‖ ≤ 2*η := by
    rw [heig,← mul_sub,CStarRing.norm_coe_unitary_mul]
    have h := dist_triangle (inEigenbasis P H) (d e) (d levels)
    simp only [dist_eq_norm] at h
    exact h.trans ((add_le_add herr hlevel).trans_eq (by ring))
  have hoff := norm_offdiag_le_commutator levels hδ (fun i j hij => hbox _ _ (σ.injective.ne hij)) (X : Op L)
  obtain ⟨Q,hQ,hnear⟩ := diagonal_phase X
  have hnear' : ‖(X : Op L)-(Q : Op L)‖ ≤ 8*η/δ := by
    change ‖(X : Op L)-diagonal (X : Op L).diag‖ ≤ (2/δ)*‖d levels*(X : Op L)-(X : Op L)*d levels‖ at hoff
    refine hnear.trans ((mul_le_mul_of_nonneg_left (hoff.trans (mul_le_mul_of_nonneg_left hcomm (by positivity)))
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))
  refine ⟨star Q * A,σ,hφ,?_,?_⟩
  · have he : inEigenbasis (star Q*A) H = star (Q : Op L)*inEigenbasis A H*(Q : Op L) := by
      simp only [inEigenbasis,Submonoid.coe_mul,Unitary.coe_star,star_mul,star_star,Matrix.mul_assoc]
    rw [he,hA,← hQ.diagonal_diag]
    simp only [d,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal]
    ext s t
    by_cases eq : s=t
    · subst t
      have unit := congrArg (fun M : Op L => M s s) (Unitary.coe_star_mul_self Q)
      change (star (Q:Op L)*(Q:Op L)) s s = (1:Op L) s s at unit
      rw [← hQ.diagonal_diag] at unit
      simp only [star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,diagonal_apply_eq,one_apply_eq] at unit ⊢
      change star ((Q:Op L) s s) * _ * (Q:Op L) s s = _
      rw [mul_right_comm]
      change star ((Q:Op L) s s) * (Q:Op L) s s = 1 at unit
      rw [unit,one_mul]; rfl
    · simp [diagonal_apply_ne _ eq]
  · have hdiff : ((star Q*A : unitaryGroup (Config L) ℂ) : Op L)-(P : Op L) =
        star (Q : Op L)*((X : Op L)-(Q : Op L))*(P : Op L) := by
      rw [hX,mul_sub,sub_mul,Unitary.coe_star_mul_self,one_mul]
      simp only [Submonoid.coe_mul,Unitary.coe_star,Matrix.mul_assoc,hP,mul_one]
    rw [hdiff,CStarRing.norm_mul_coe_unitary,← Unitary.coe_star,CStarRing.norm_coe_unitary_mul]
    exact hnear'

theorem BoxSep.correct_basis_uniform {J Δ δ η : ℝ} {ω : Disorder} {o L : ℕ}
    (hbox : BoxSep J Δ ω o L δ) (hδ : 0 < δ) (hsmall : 4*η ≤ δ)
    (P : unitaryGroup (Config L) ℂ) (e : Config L → ℝ)
    (herr : ‖inEigenbasis P (boxHam J Δ ω o L) - diagonal (fun i => (e i : ℂ))‖ ≤ η) :
    ∃ V : unitaryGroup (Config L) ℂ, (inEigenbasis V (boxHam J Δ ω o L)).IsDiag ∧
      ‖(V : Op L)-(P : Op L)‖ ≤ 8*η/δ := by
  obtain ⟨V,σ,_,diag,near⟩ := hbox.correct_matched_basis hδ hsmall P e herr
  exact ⟨V,diag ▸ isDiag_diagonal _,near⟩

end BoundedMBL
