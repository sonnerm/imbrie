import imbrie.ext.bounded_mbl.GapRepair

/-! # Exact spectator-sector rotations with a uniform displacement bound -/

open MBL Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL

/-- Match the perturbed eigenvalues to the unperturbed labels. The commutator
of the matched eigenframe with the original diagonal controls its off-diagonal
operator norm, uniformly in the size of the block. -/
theorem uniform_diagonal_repair_matched {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (e : n → ℝ) (V : Matrix n n ℂ) (herm : V.IsHermitian) {g v : ℝ} (hg : 0 < g)
    (sep : ∀ i j, i ≠ j → g ≤ |e i-e j|) (small : ‖V‖ ≤ v) (room : 4*v ≤ g) :
    ∃ (U : unitaryGroup n ℂ) (d : n → ℝ),
      U.val*(diagonal (fun i => (e i:ℂ))+V)*star U.val = diagonal (fun i => (d i : ℂ)) ∧
      (∀ i, |d i - e i| ≤ v) ∧ ‖U.val-1‖ ≤ 8*v/g := by
  classical
  let D := diagonal (fun i => (e i:ℂ))
  have dh : D.IsHermitian := by
    rw [Matrix.IsHermitian,diagonal_conjTranspose]
    congr 1; ext; simp
  let H := D+V
  have hh : H.IsHermitian := dh.add herm
  let W := hh.eigenvectorUnitary
  let levels := hh.eigenvalues
  let Λ := diagonal (fun i => (levels i:ℂ))
  have spec : H = W.val*Λ*star W.val := by
    simpa only [W,Λ,levels,Unitary.conjStarAlgAut_apply,Matrix.mul_assoc,
      RCLike.ofReal_eq_complex_ofReal,Function.comp_def] using hh.spectral_theorem
  have wunit : star W.val*W.val=1 := Unitary.coe_star_mul_self W
  have eig : H*W.val=W.val*Λ := by rw [spec,Matrix.mul_assoc,wunit,Matrix.mul_one]
  have resid : D*W.val-W.val*Λ= -(V*W.val) := by
    change (D+V)*W.val=W.val*Λ at eig
    rw [add_mul] at eig
    rw [← eig]; abel
  have hv := (norm_nonneg _).trans small
  have cols (a : n) : ∑ j,(e j-levels a)^2*‖W.val j a‖^2 ≤ v^2 := by
    have h := column_sq_le (D*W.val-W.val*Λ) a
    simp only [D,Λ,Matrix.sub_apply,diagonal_mul,mul_diagonal,mul_comm (W.val _ a),
      ← sub_mul,← Complex.ofReal_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
    apply h.trans
    rw [resid,norm_neg,CStarRing.norm_mul_coe_unitary]
    exact pow_le_pow_left₀ (norm_nonneg _) small 2
  obtain ⟨σ,matched⟩ := match_levels e levels W.val wunit hg hv room sep cols
  let p := (Equiv.ofBijective σ ((Finite.injective_iff_bijective).mp σ.injective)).symm
  obtain ⟨P,reorder⟩ := reorder_diagonal p levels
  let X := P * star W
  let D' := diagonal (fun i => (levels (p i):ℂ))
  have exactX : X.val*H*star X.val=D' := by
    rw [spec]
    change (P.val*star W.val)*(W.val*Λ*star W.val)*star (P.val*star W.val)=_
    rw [star_mul,star_star]
    simpa only [Matrix.mul_assoc,wunit,Matrix.one_mul,Matrix.mul_one,
      ← Matrix.mul_assoc (star W.val) W.val] using reorder
  have hm (i : n) : |e i - levels (p i)| ≤ v := by
    have inv : σ (p i)=i := (Equiv.ofBijective σ ((Finite.injective_iff_bijective).mp σ.injective)).apply_symm_apply i
    simpa only [inv] using matched (p i)
  have drift : ‖D-D'‖ ≤ v := by
    rw [diagonal_sub,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hv).mpr
    intro i
    change ‖(e i:ℂ)-(levels (p i):ℂ)‖ ≤ v
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hm i
  have left : X.val*H=D'*X.val := by
    rw [← exactX,Matrix.mul_assoc,show star X.val*X.val=1 from Unitary.coe_star_mul_self X,Matrix.mul_one]
  have comm : D*X.val-X.val*D=(D-D')*X.val+X.val*V := by
    change X.val*(D+V)=D'*X.val at left
    rw [sub_mul,← left,mul_add]; abel
  have bound : ‖D*X.val-X.val*D‖ ≤ 2*v := by
    rw [comm]
    refine (norm_add_le ..).trans ?_
    rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
    linarith
  obtain ⟨Q,qdiag,near⟩ := diagonal_phase X
  have off := norm_offdiag_le_commutator e hg sep X.val
  have move : ‖X.val-Q.val‖ ≤ 8*v/g := near.trans (calc
    _ ≤ 2*((2/g)*(2*v)) := by gcongr; exact off.trans (mul_le_mul_of_nonneg_left bound (by positivity))
    _ = _ := by ring)
  let U := star Q*X
  have qc : Commute Q.val D' := by
    rw [← qdiag.diagonal_diag]
    change Commute (diagonal _) (diagonal _)
    change _ * _ = _ * _
    simp only [diagonal_mul_diagonal,mul_comm]
  have uq := Unitary.coe_star_mul_self Q
  refine ⟨U,fun i => levels (p i),?_,fun i => (abs_sub_comm ..).trans_le (hm i),?_⟩
  · change (star Q.val*X.val)*H*star (star Q.val*X.val)=D'
    calc
      _ = star Q.val*(X.val*H*star X.val)*Q.val := by simp only [star_mul,star_star,Matrix.mul_assoc]
      _ = D' := by rw [exactX,Matrix.mul_assoc,← qc.eq,← Matrix.mul_assoc,uq,Matrix.one_mul]
  · change ‖star Q.val*X.val-1‖ ≤ _
    rw [show star Q.val*X.val-1 = star Q.val*(X.val-Q.val) by rw [mul_sub,uq],
      ← Unitary.coe_star,CStarRing.norm_coe_unitary_mul]
    exact move

/-- Exact rotation when the caller needs only the new diagonal. -/
theorem uniform_diagonal_repair {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (e : n → ℝ) (V : Matrix n n ℂ) (herm : V.IsHermitian) {g v : ℝ} (hg : 0 < g)
    (sep : ∀ i j, i ≠ j → g ≤ |e i-e j|) (small : ‖V‖ ≤ v) (room : 4*v ≤ g) :
    ∃ U : unitaryGroup n ℂ, (∃ d : n → ℂ,
      U.val*(diagonal (fun i => (e i:ℂ))+V)*star U.val = diagonal d) ∧ ‖U.val-1‖ ≤ 8*v/g := by
  obtain ⟨U,d,hd,_,hU⟩ := uniform_diagonal_repair_matched e V herm hg sep small room
  exact ⟨U,⟨_,hd⟩,hU⟩

/-- The same exact gate works on all spectator patterns, with no active-site
cardinality in the displacement. -/
theorem uniform_sector_repair {L : ℕ} (F : Finset (Fin L)) (e : Config L → ℝ) (V : Op L)
    (herm : V.IsHermitian) (flip : FlipsIn F V) {g v : ℝ} (hg : 0 < g)
    (gap : ∀ s t, s ≠ t → (∀ j ∉ F, s j=t j) → g ≤ |e s-e t|)
    (small : ‖V‖ ≤ v) (room : 4*v ≤ g) :
    ∃ S : unitaryGroup (Config L) ℂ, FlipsIn F S.val ∧
      (∃ d : Config L → ℂ, S.val*(diagonal (fun s => (e s:ℂ))+V)*star S.val=diagonal d) ∧
      ‖S.val-1‖ ≤ 8*v/g := by
  let φ : Config L ≃ ({j // j ∈ F} → Fin 2) × ({j // j ∉ F} → Fin 2) :=
    Equiv.piEquivPiSubtypeProd (fun j => j ∈ F) (fun _ => Fin 2)
  have hv := (norm_nonneg _).trans small
  obtain ⟨S,hs,diag,near⟩ := exists_block_unitary_of_solver φ e V herm
    (fun s t ne => by
      obtain ⟨⟨j,hj⟩,diff⟩ := Function.ne_iff.mp ne
      exact flip s t ⟨j,hj,diff⟩) g v
    (fun s t ne eq => gap s t ne (fun j hj => congrFun eq ⟨j,hj⟩)) small
    (by positivity : 0 ≤ 8*v/g) (fun E B hh sep hb => uniform_diagonal_repair E B hh hg sep hb room)
  refine ⟨S,?_,diag,near⟩
  rintro s t ⟨j,hj,ne⟩
  exact hs s t (fun eq => ne (congrFun eq ⟨j,hj⟩))

end BoundedMBL
