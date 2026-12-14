import imbrie.ext.bounded_mbl.GapMultiplier
import imbrie.ext.bounded_mbl.ResidualWindow

/-! # Physical level spacing seen by a local transition operator -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open WeakLink (blockOp blockRes)
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

/-- A small square still forces a transition to have an off-diagonal part. -/
private theorem approx_offdiag {L : ℕ} (X : Op L) {δ : ℝ} (hd₀ : 0 ≤ δ) (hz : ‖X*X‖ ≤ δ^2) :
    ‖X‖ ≤ 2*‖X-diagonal X.diag‖+δ := by
  let D := diagonal X.diag
  let E := X-D
  have bound (s : Config L) : ‖X s s‖ ≤ ‖E‖+δ := by
    have hsq : X s s*X s s = (X*X) s s-(E*E) s s := by
      simp only [E,D,sub_mul,mul_sub,Matrix.sub_apply,Matrix.mul_diagonal,
        Matrix.diagonal_mul,Matrix.diagonal_apply_eq,Matrix.diag]
      ring
    have h := (norm_sub_le ((X*X) s s) ((E*E) s s)).trans
      (add_le_add ((entry_le_norm _ s s).trans hz) ((entry_le_norm _ s s).trans (norm_mul_le E E)))
    rw [← hsq,norm_mul] at h
    nlinarith only [h,norm_nonneg E,hd₀,norm_nonneg (X s s),mul_nonneg hd₀ (norm_nonneg E)]
  have hd : ‖D‖ ≤ ‖E‖+δ := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg E) hd₀)).mpr bound
  have tri := norm_add_le E D
  rw [show E+D=X by dsimp [E]; abel] at tri
  change ‖X‖ ≤ 2*‖E‖+δ
  linarith

/-- A physical gap bounds the commutator of a transition with a controlled square. -/
theorem BoxSep.approx_commutator {J Δ g : ℝ} {ω : Disorder} {o L : ℕ}
    (box : BoxSep J Δ ω o L g) (hg : 0 < g) {X : Op L} {δ : ℝ} (hd : 0 ≤ δ) (hz : ‖X*X‖ ≤ δ^2) :
    g*‖X‖ ≤ 4*‖boxHam J Δ ω o L*X-X*boxHam J Δ ω o L‖+g*δ := by
  let H := boxHam J Δ ω o L
  let P := star (boxHam_isHermitian J Δ ω o L).eigenvectorUnitary
  let E := boxEig J Δ ω o L
  have hP : inEigenbasis P H = diagonal (fun s => (E s : ℂ)) := by
    simpa [inEigenbasis,P,H,E,boxEig,Unitary.conjStarAlgAut_star_apply,Function.comp_def] using
      (boxHam_isHermitian J Δ ω o L).conjStarAlgAut_star_eigenvectorUnitary
  let Y := inEigenbasis P X
  have hy : ‖Y*Y‖ ≤ δ^2 := by simpa only [Y,← inEigenbasis_mul,norm_inEigenbasis] using hz
  have ho := norm_offdiag_le_commutator E hg box Y
  have hc : ‖diagonal (fun s => (E s : ℂ))*Y-Y*diagonal (fun s => (E s : ℂ))‖ = ‖H*X-X*H‖ := by
    rw [← hP,← inEigenbasis_mul,← inEigenbasis_mul,← inEigenbasis_sub,norm_inEigenbasis]
  rw [hc,div_mul_eq_mul_div,le_div_iff₀ hg] at ho
  have h := mul_le_mul_of_nonneg_left (approx_offdiag Y hd hy) hg.le
  change g*‖inEigenbasis P X‖ ≤ _ at h
  rw [norm_inEigenbasis] at h
  change g*‖X‖ ≤ 4*‖H*X-X*H‖+g*δ
  linarith only [h,ho]

theorem BoxSep.square_zero_commutator {J Δ g : ℝ} {ω : Disorder} {o L : ℕ}
    (box : BoxSep J Δ ω o L g) (hg : 0 < g) {X : Op L} (hz : X*X=0) :
    g*‖X‖ ≤ 4*‖boxHam J Δ ω o L*X-X*boxHam J Δ ω o L‖ := by
  simpa using box.approx_commutator hg (δ := 0) le_rfl (by simp [hz])

set_option maxHeartbeats 800000 in
/-- Tensoring a block operator with the identity is isometric, including for
non-Hermitian transitions and commutators. -/
theorem norm_blockOp_eq {L : ℕ} (c : Composition L) (b : Fin c.length) (X : Op (c.blocksFun b)) :
    ‖blockOp c b X‖ = ‖X‖ := by
  let fill (s : Config (c.blocksFun b)) := Function.update (fun i : Fin c.length => (0 : Config (c.blocksFun i))) b s
  let emb (s : Config (c.blocksFun b)) := (WeakLink.blockEquiv c).symm (fill s)
  have hres (s) (a : Fin c.length) : blockRes c a (emb s) = fill s a :=
    congrFun ((WeakLink.blockEquiv c).apply_symm_apply (fill s)) a
  have hinj : Function.Injective emb := by
    intro s t h
    have eq := (WeakLink.blockEquiv c).symm.injective h
    simpa [fill] using congrFun eq b
  have slice : (blockOp c b X).submatrix emb emb = X := by
    ext s t
    change (∏ d, Function.update (fun i : Fin c.length => (1 : Op (c.blocksFun i))) b X d
      (blockRes c d (emb s)) (blockRes c d (emb t))) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
    simp only [hres,fill,Function.update_self]
    rw [Finset.prod_eq_one (fun d hd => by simp only [Function.update_of_ne (Finset.ne_of_mem_erase hd),Matrix.one_apply_eq]),mul_one]
  have down := norm_submatrix_le (blockOp c b X) emb hinj
  rw [slice] at down
  exact le_antisymm (HeavyTail.norm_blockOp_le c b X) down

/-- When the excluded terms commute with the physical transition, the gap
of the smaller interval controls its commutator in the full chain. -/
theorem BoxSep.local_transition_approx {L : ℕ} (c : Composition L) (b : Fin c.length)
    {J Δ g : ℝ} {ω : Disorder} {o : ℕ} (hg : 0 < g)
    (box : BoxSep J Δ ω (o+c.sizeUpTo b) (c.blocksFun b) g)
    {X : Op L} (xs : MFI.SupportedOn (HeavyTail.blockSites c b) X) {δ : ℝ} (hd : 0 ≤ δ) (hz : ‖X*X‖ ≤ δ^2)
    (cut : Commute (boxHam J Δ ω o L-blockOp c b (boxHam J Δ ω (o+c.sizeUpTo b) (c.blocksFun b))) X) :
    g*‖X‖ ≤ 4*‖boxHam J Δ ω o L*X-X*boxHam J Δ ω o L‖+g*δ := by
  let H := boxHam J Δ ω o L
  let h := boxHam J Δ ω (o+c.sizeUpTo b) (c.blocksFun b)
  obtain ⟨Y,hY,_,_,_⟩ := compress_operator_to_block c b xs (Finset.Subset.refl _)
  have z : ‖Y*Y‖ ≤ δ^2 := by rwa [← norm_blockOp_eq c b,WeakLink.blockOp_mul,hY]
  have hc : H*X-X*H = blockOp c b (h*Y-Y*h) := by
    rw [HeavyTail.blockOp_sub,WeakLink.blockOp_mul,WeakLink.blockOp_mul,hY]
    have e := cut.eq
    change (H-blockOp c b h)*X = X*(H-blockOp c b h) at e
    rw [sub_mul,mul_sub] at e
    apply sub_eq_zero.mp
    calc
      _ = (H*X - blockOp c b h*X) - (X*H - X*blockOp c b h) := by abel
      _ = 0 := sub_eq_zero.mpr e
  change g*‖X‖ ≤ 4*‖H*X-X*H‖+g*δ
  rw [hc,← hY,norm_blockOp_eq,norm_blockOp_eq]
  exact box.approx_commutator hg hd z

theorem BoxSep.local_transition {L : ℕ} (c : Composition L) (b : Fin c.length)
    {J Δ g : ℝ} {ω : Disorder} {o : ℕ} (hg : 0 < g)
    (box : BoxSep J Δ ω (o+c.sizeUpTo b) (c.blocksFun b) g)
    {X : Op L} (xs : MFI.SupportedOn (HeavyTail.blockSites c b) X) (hz : X*X=0)
    (cut : Commute (boxHam J Δ ω o L-blockOp c b (boxHam J Δ ω (o+c.sizeUpTo b) (c.blocksFun b))) X) :
    g*‖X‖ ≤ 4*‖boxHam J Δ ω o L*X-X*boxHam J Δ ω o L‖ := by
  simpa using BoxSep.local_transition_approx c b hg box xs (δ := 0) le_rfl (by simp [hz]) cut

private theorem uniform_chain_eq (L : ℕ) (f : ℕ → ℝ) (J Δ : ℝ) :
    WeakLink.chainHam L (fun k a => if a = 2 then f k else 0)
      (fun _ => 1) (fun _ a => if a = 2 then Δ else J) = chainHam J Δ L f := by
  unfold WeakLink.chainHam chainHam
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [hop,zz,Fin.sum_univ_succ,smul_add,add_assoc]

private theorem physical_decompose {L : ℕ} (c : Composition L) (J Δ : ℝ) (ω : Disorder) (o : ℕ) :
    boxHam J Δ ω o L =
      (∑ b, blockOp c b (boxHam J Δ ω (o+c.sizeUpTo b) (c.blocksFun b))) +
      ∑ k : Fin L, if ∃ h : k.val+1 < L, c.index k ≠ c.index ⟨k.val+1,h⟩ then cutBond J Δ k else 0 := by
  let f := fun j => ω (o+j)
  have he := WeakLink.chainHam_decompose c (fun k a => if a = 2 then f k else 0)
    (fun _ => 1) (fun _ a => if a = 2 then Δ else J)
  rw [uniform_chain_eq] at he
  refine he.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ => ?_) (Finset.sum_congr rfl fun k _ => ?_))
  · apply congrArg (blockOp c b)
    simpa only [boxHam,f,Nat.add_assoc] using uniform_chain_eq (c.blocksFun b) (fun k => f (c.sizeUpTo b+k)) J Δ
  · split_ifs with h
    · obtain ⟨hp,_⟩ := h
      simp [WeakLink.bondTerm,cutBond,hp,hop,zz,Fin.sum_univ_succ,smul_add,add_assoc]
    · rfl

/-- A one-site collar suffices to read the physical commutator on a
clipped interval, including at either end of the chain. -/
theorem BoxSep.ball_transition_approx {L : ℕ} {J Δ g : ℝ} {ω : Disorder} {o p : ℕ} (i : Fin L)
    (box : BoxSep J Δ ω (o+residualStart i p) (residualLength i p) g) (hg : 0 < g)
    {X : Op L} (xs : MFI.SupportedOn (ball i p) X) {δ : ℝ} (hd : 0 ≤ δ) (hz : ‖X*X‖ ≤ δ^2) :
    g*‖X‖ ≤ 4*‖boxHam J Δ ω o L*X-X*boxHam J Δ ω o L‖+g*δ := by
  have hi := i.isLt
  obtain ⟨c,b,ha,hm⟩ := exists_block (residualStart i p) (residualLength i p)
    (by unfold residualLength residualStart; omega) (by unfold residualLength residualStart; omega : _ ≤ L)
  have inside (x : Fin L) (h : x ∈ ball i (p+1)) : c.index x = b := by
    rw [HeavyTail.index_eq_iff,ha,hm]
    simp [ball] at h
    unfold residualLength residualStart
    omega
  have sub : ball i p ⊆ HeavyTail.blockSites c b := by
    intro x hx
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,inside x (by simp [ball] at hx ⊢; omega)⟩
  apply BoxSep.local_transition_approx c b hg (by simpa only [ha,hm] using box) (xs.mono sub) hd hz
  apply Commute.symm
  rw [physical_decompose c,← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
  rw [show ∀ (A B C : Op L), A+B+C-A = B+C by intros; abel]
  apply Commute.add_right
  · obtain ⟨Y,hY,_,_,_⟩ := compress_operator_to_block c b xs sub
    rw [← hY]
    exact Commute.sum_right _ _ _ fun d hd => WeakLink.blockOp_commute c (Finset.ne_of_mem_erase hd).symm _ _
  · apply Commute.sum_right
    intro k _
    split_ifs with cross
    · obtain ⟨hp,neq⟩ := cross
      let j : Fin L := ⟨k.val+1,hp⟩
      have out : k ∉ ball i p ∧ j ∉ ball i p := by
        constructor <;> intro h <;> apply neq
        all_goals exact (inside k (by simp [ball,j] at h ⊢; omega)).trans (inside j (by simp [ball,j] at h ⊢; omega)).symm
      have pair (a : Fin 3) := ((xs k out.1 (pauli a)).symm).mul_right ((xs j out.2 (pauli a)).symm)
      simp only [cutBond,dite_eq_left hp]
      exact (((pair 0).add_right (pair 1)).smul_right _).add_right ((pair 2).smul_right _)
    · exact Commute.zero_right _

theorem BoxSep.ball_transition {L : ℕ} {J Δ g : ℝ} {ω : Disorder} {o p : ℕ} (i : Fin L)
    (box : BoxSep J Δ ω (o+residualStart i p) (residualLength i p) g) (hg : 0 < g)
    {X : Op L} (xs : MFI.SupportedOn (ball i p) X) (hz : X*X=0) :
    g*‖X‖ ≤ 4*‖boxHam J Δ ω o L*X-X*boxHam J Δ ω o L‖ := by
  simpa using box.ball_transition_approx i hg xs (δ := 0) le_rfl (by simp [hz])

set_option maxHeartbeats 800000 in
/-- A transition with tails can use a finite physical box. The two errors are
the relative norm of its discarded part and the relative norm of the
commutator of that part with the physical Hamiltonian. -/
theorem BoxSep.ball_transition_tail {L : ℕ} {J Δ g : ℝ} {ω : Disorder} {o p : ℕ} (i : Fin L)
    (box : BoxSep J Δ ω (o+residualStart i p) (residualLength i p) g) (hg : 0 < g)
    {Y Z : Op L} (hz : Y*Y=0) (supp : MFI.SupportedOn (ball i p) Z)
    {ε k : ℝ} (he : 0 ≤ ε) (tail : ‖Z-Y‖ ≤ ε*‖Y‖)
    (commTail : let H := boxHam J Δ ω o L; ‖H*(Z-Y)-(Z-Y)*H‖ ≤ k*‖Y‖) :
    let H := boxHam J Δ ω o L
    (g*(1-ε-Real.sqrt (ε*(2+ε)))-4*k)*‖Y‖ ≤ 4*‖H*Y-Y*H‖ := by
  let H := boxHam J Δ ω o L
  change ‖H*(Z-Y)-(Z-Y)*H‖ ≤ k*‖Y‖ at commTail
  let t := Real.sqrt (ε*(2+ε))
  have tn : 0 ≤ t := Real.sqrt_nonneg _
  have ts : t^2 = ε*(2+ε) := Real.sq_sqrt (by positivity)
  have up : ‖Z‖ ≤ (1+ε)*‖Y‖ := by
    have h := norm_add_le (Z-Y) Y
    rw [sub_add_cancel] at h
    linarith
  have down := norm_sub_norm_le Y Z
  rw [norm_sub_rev Y Z] at down
  have sq : ‖Z*Z‖ ≤ (t*‖Y‖)^2 := by
    have eq : Z*Z = (Z-Y)*Z+Y*(Z-Y) := by rw [sub_mul,mul_sub,hz]; abel
    rw [eq]
    refine (norm_add_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
    refine (add_le_add (mul_le_mul tail up (norm_nonneg _) (mul_nonneg he (norm_nonneg Y)))
      (mul_le_mul_of_nonneg_left tail (norm_nonneg Y))).trans_eq ?_
    rw [mul_pow,ts]; ring
  have hbox := box.ball_transition_approx i hg supp (mul_nonneg tn (norm_nonneg _)) sq
  change g*‖Z‖ ≤ 4*‖H*Z-Z*H‖+g*(t*‖Y‖) at hbox
  have hc : ‖H*Z-Z*H‖ ≤ ‖H*Y-Y*H‖+k*‖Y‖ := by
    rw [show H*Z-Z*H = (H*Y-Y*H)+(H*(Z-Y)-(Z-Y)*H) by rw [mul_sub,sub_mul]; abel]
    exact (norm_add_le (H*Y-Y*H) (H*(Z-Y)-(Z-Y)*H)).trans (add_le_add_right commTail _)
  change (g*(1-ε-t)-4*k)*‖Y‖ ≤ 4*‖H*Y-Y*H‖
  linarith only [hbox,hc,mul_le_mul_of_nonneg_left (down.trans tail) hg.le]

end BoundedMBL
