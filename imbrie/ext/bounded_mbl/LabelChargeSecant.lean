import imbrie.ext.bounded_mbl.BoundaryCharge
import imbrie.ext.bounded_mbl.SpectralComparison
import imbrie.ext.bounded_mbl.SpectralWeights

/-! # Two-shift matching and the charge moment of a single label -/
open MBL Matrix MBL.Imbrie
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
variable {L : ℕ}

private theorem row_mass (U : unitaryGroup (Config L) ℂ) (s : Config L) :
    ∑ j,‖(U:Op L) s j‖^2=1 := by
  have eq : (U:Op L)ᴴᴴ*(U:Op L)ᴴ=1 := by
    rw [conjTranspose_conjTranspose]; exact Unitary.coe_mul_star_self U
  simpa only [conjTranspose_apply,norm_star] using column_sq_eq_one (U:Op L)ᴴ eq s

/-- Both states are compared with a single column of the same cut basis.
All other columns can rotate arbitrarily between the two samples. -/
theorem common_cut_overlap (U V P : unitaryGroup (Config L) ℂ) (s r : Config L) (ε : ℝ)
    (hu : 1-ε ≤ ‖((U:Op L)*star (P:Op L)) s r‖^2)
    (hv : 1-ε ≤ ‖((V:Op L)*star (P:Op L)) s r‖^2) :
    1-2*ε ≤ ‖((U:Op L)*star (V:Op L)) s s‖ := by
  let X := U*star P
  let Y := V*star P
  let A := Finset.univ.erase r
  have off (W : unitaryGroup (Config L) ℂ) (hw : 1-ε ≤ ‖(W:Op L) s r‖^2) :
      ∑ j ∈ A,‖(W:Op L) s j‖^2 ≤ ε := by
    have m := row_mass W s
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at m
    dsimp only [A]; linarith
  let z j := (X:Op L) s j*star ((Y:Op L) s j)
  have tail : ‖∑ j ∈ A,z j‖ ≤ ε := by
    calc
      _ ≤ ∑ j ∈ A,‖z j‖ := norm_sum_le .. 
      _ ≤ ∑ j ∈ A,(‖(X:Op L) s j‖^2+‖(Y:Op L) s j‖^2)/2 := by
        apply Finset.sum_le_sum
        intro j _
        simp only [z,norm_mul,norm_star]
        nlinarith only [sq_nonneg (‖(X:Op L) s j‖-‖(Y:Op L) s j‖)]
      _ ≤ ε := by rw [← Finset.sum_div,Finset.sum_add_distrib]; linarith only [off X hu,off Y hv]
  have main : 1-ε ≤ ‖z r‖ := by
    rw [show z r=_ from rfl,norm_mul,norm_star]
    rcases le_total ‖(X:Op L) s r‖ ‖(Y:Op L) s r‖ with h|h
    · exact (show 1-ε ≤ ‖(X:Op L) s r‖^2 from hu).trans (by rw [sq]; gcongr)
    · exact (show 1-ε ≤ ‖(Y:Op L) s r‖^2 from hv).trans (by rw [sq]; gcongr)
  have eq : (X:Op L)*star (Y:Op L)=(U:Op L)*star (V:Op L) := by
    simp only [X,Y,Submonoid.coe_mul,Unitary.coe_star,star_mul,star_star,Matrix.mul_assoc,
      ← Matrix.mul_assoc (star (P:Op L)) (P:Op L),Unitary.coe_star_mul_self,one_mul]
  rw [← eq,Matrix.mul_apply]
  change 1-2*ε ≤ ‖∑ j,z j‖
  rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ r)]
  have lower := norm_sub_le (z r+∑ j ∈ A,z j) (∑ j ∈ A,z j)
  rw [add_sub_cancel_right] at lower
  linarith

/-- The second moment of the shifted charge relative to the assigned label. -/
def labelChargeMoment (S : Finset (Fin L)) (U : unitaryGroup (Config L) ℂ) (s : Config L) : ℝ :=
  ∑ j,‖(U:Op L) s j‖^2*(blockCharge S j-blockCharge S s)^2

/-- The charge moment can be read in any exact cut basis respecting the
charge labels, including bases with strong internal resonances. -/
theorem chargeMoment_in_cut_basis (S : Finset (Fin L)) (U P : unitaryGroup (Config L) ℂ) (s : Config L)
    (sector : ∀ i j, blockCharge S i ≠ blockCharge S j → (P:Op L) i j=0) :
    labelChargeMoment S (U*star P) s=labelChargeMoment S U s := by
  let f j := (blockCharge S j-blockCharge S s)^2
  let D := diagonal fun j => (f j:ℂ)
  have commute : (P:Op L)*D=D*(P:Op L) := by
    ext i j
    dsimp only [D]
    rw [mul_diagonal,diagonal_mul]
    by_cases h : blockCharge S i=blockCharge S j
    · simp [f,h,mul_comm]
    · simp [sector i j h]
  let X := U*star P
  have eq : (X:Op L)*D*(X:Op L)ᴴ=(U:Op L)*D*(U:Op L)ᴴ := by
    have inv : star (P:Op L)*D*(P:Op L)=D := by
      rw [Matrix.mul_assoc,← commute,← Matrix.mul_assoc,show star (P:Op L)*(P:Op L)=1 from Unitary.coe_star_mul_self P,one_mul]
    simp only [X,Submonoid.coe_mul,Unitary.coe_star,← star_eq_conjTranspose,star_mul,star_star,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D (P:Op L),← Matrix.mul_assoc (star (P:Op L)),← Matrix.mul_assoc (star (P:Op L)) D,inv]
  have val := congrArg (fun M : Op L => M s s) eq
  change ((X:Op L)*diagonal (fun j => (f j:ℂ))*(X:Op L)ᴴ) s s=
    ((U:Op L)*diagonal (fun j => (f j:ℂ))*(U:Op L)ᴴ) s s at val
  simp only [row_spectral_sum,Complex.ofReal_inj] at val
  exact val

/-- A finite shell estimate turns row tails into a charge second moment. The
shell index may count the sites changed in one or both boundary collars. -/
theorem chargeMoment_of_shells (S : Finset (Fin L)) (U : unitaryGroup (Config L) ℂ) (s : Config L)
    (r : Config L → ℕ) (N : ℕ) (maxr : ∀ j,r j≤N) {c : ℝ}
    (geom : ∀ j, |blockCharge S j-blockCharge S s| ≤ c*r j)
    (mass : ℕ → ℝ) (tail : ∀ k<N, ∑ j ∈ Finset.univ.filter (fun j => k<r j),‖(U:Op L) s j‖^2 ≤ mass k) :
    labelChargeMoment S U s ≤ c^2 * ∑ k ∈ Finset.range N,(2*k+1)*mass k := by
  classical
  let w j := ‖(U:Op L) s j‖^2
  have odd (n : ℕ) : ∑ k ∈ Finset.range n,(2*(k:ℝ)+1)=(n:ℝ)^2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring
  have sumr j : (r j:ℝ)^2 = ∑ k ∈ Finset.range N, if k<r j then (2*(k:ℝ)+1) else 0 := by
    rw [← Finset.sum_filter,← odd]
    congr 1
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => ⟨h.trans_le (maxr j),h⟩,And.right⟩
  calc
    _ ≤ ∑ j,c^2 * (w j * (r j:ℝ)^2) := by
      apply Finset.sum_le_sum
      intro j _
      have sq := pow_le_pow_left₀ (abs_nonneg _) (geom j) 2
      rw [sq_abs,mul_pow] at sq
      dsimp only [w]
      nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg (‖(U:Op L) s j‖))]
    _ = c^2 * ∑ k ∈ Finset.range N,(2*k+1)*∑ j ∈ Finset.univ.filter (fun j => k<r j),w j := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [sumr,Finset.mul_sum,Finset.sum_filter,mul_ite,mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      split <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (tail k (Finset.mem_range.mp hk)) (by positivity)

/-- A pairwise secant only consumes the charge moment of the one row.
The charge of all other eigenstates can be unrestricted. -/
theorem label_charge_secant (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (ω : Disorder) (h : ℝ)
    (U V P : unitaryGroup (Config L) ℂ) (s r : Config L)
    (du : (inEigenbasis U (boxHam J Δ (shiftFields (regionFields o S) h ω) o L)).IsDiag)
    (dv : (inEigenbasis V (boxHam J Δ ω o L)).IsDiag)
    (mu : 3/4 ≤ ‖((U:Op L)*star (P:Op L)) s r‖^2)
    (mv : 3/4 ≤ ‖((V:Op L)*star (P:Op L)) s r‖^2)
    (moment : labelChargeMoment S U s ≤ 1/16) :
    let E := inEigenbasis U (boxHam J Δ (shiftFields (regionFields o S) h ω) o L) s s
    let F := inEigenbasis V (boxHam J Δ ω o L) s s
    ‖E-F-(h:ℂ)*(blockCharge S s:ℂ)‖ ≤ |h|/2 := by
  intro E F
  let q (j : Config L) := (blockCharge S j:ℂ)
  let A := (U:Op L)*diagonal q-diagonal q*(U:Op L)
  have field : boxHam J Δ (shiftFields (regionFields o S) h ω) o L - boxHam J Δ ω o L =
      (h:ℂ) • diagonal q := by
    rw [boxHam_shiftFields,add_sub_cancel_left]
    ext i j
    by_cases eq : i=j
    · subst j; simp [q]
    · simp [diagonal_apply_ne _ eq]
  have sec := congrArg norm (diagonal_charge_secant_identity q field U V du dv s)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at sec
  let w j := ‖A s j‖
  let v j := ‖(V:Op L) s j‖
  have weight : ∑ j,(w j)^2 = labelChargeMoment S U s := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [w,A,Matrix.sub_apply,diagonal_mul,mul_diagonal]
    rw [mul_comm (q s),← mul_sub,norm_mul,mul_pow]
    simp only [q,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v
  rw [weight,show ∑ j,(v j)^2=1 from row_mass V s,mul_one] at cs
  have amp : ‖(A*star (V:Op L)) s s‖ ≤ 1/4 := by
    rw [Matrix.mul_apply]
    apply (norm_sum_le ..).trans
    simp only [norm_mul,Matrix.star_apply,norm_star]
    change ∑ j,w j*v j ≤ _
    nlinarith only [cs,moment,sq_nonneg ((∑ j,w j*v j)-1/4)]
  have ov := common_cut_overlap U V P s r (1/4) (by linarith) (by linarith)
  change ‖E-F-(h:ℂ)*q s‖ * _ = |h| * ‖(A*star (V:Op L)) s s‖ at sec
  change ‖E-F-(h:ℂ)*q s‖ ≤ _
  linarith only [sec,mul_le_mul_of_nonneg_left ov (norm_nonneg (E-F-(h:ℂ)*q s)),
    mul_le_mul_of_nonneg_left amp (abs_nonneg h)]

/-- Fable's P4 secant for a pair of coherently matched labels, with an
explicit sufficient second moment. Applies also to an interior subinterval. -/
theorem matched_gap_secant (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (ω : Disorder) (h : ℝ)
    (U V P : unitaryGroup (Config L) ℂ) (s t : Config L)
    (du : (inEigenbasis U (boxHam J Δ (shiftFields (regionFields o S) h ω) o L)).IsDiag)
    (dv : (inEigenbasis V (boxHam J Δ ω o L)).IsDiag)
    (mu : ∀ k, k=s ∨ k=t → 3/4 ≤ ‖((U:Op L)*star (P:Op L)) k k‖^2)
    (mv : ∀ k, k=s ∨ k=t → 3/4 ≤ ‖((V:Op L)*star (P:Op L)) k k‖^2)
    (moment : ∀ k, k=s ∨ k=t → labelChargeMoment S U k ≤ 1/16) :
    |h| * (|blockCharge S s-blockCharge S t|-1) ≤
      ‖frameGap U (boxHam J Δ (shiftFields (regionFields o S) h ω) o L) s t -
        frameGap V (boxHam J Δ ω o L) s t‖ := by
  let D := inEigenbasis U (boxHam J Δ (shiftFields (regionFields o S) h ω) o L)
  let F := inEigenbasis V (boxHam J Δ ω o L)
  let err k := D k k-F k k-(h:ℂ)*(blockCharge S k:ℂ)
  have small k (hk : k=s ∨ k=t) : ‖err k‖ ≤ |h|/2 :=
    label_charge_secant J Δ o S ω h U V P k k du dv (mu k hk) (mv k hk) (moment k hk)
  let g := (D s s-D t t)-(F s s-F t t)
  have eq : g-(err s-err t)=(h:ℂ)*((blockCharge S s-blockCharge S t:ℝ):ℂ) := by
    dsimp only [g,err]; push_cast; ring
  have tr := norm_sub_le g (err s-err t)
  rw [eq,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at tr
  change _ ≤ ‖g‖
  linarith only [tr,norm_sub_le (err s) (err t),small s (Or.inl rfl),small t (Or.inr rfl)]

end BoundedMBL
