import imbrie.ext.bounded_rg.Dyadic
import imbrie.ext.bounded_mbl.MergedEnergy

/-! # Probability of large rotations in the balanced XXZ sweep -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedRG
open BoundedMBL

variable {L : ℕ}

/-- The angle used by the regularized Jacobi rotation in hopSweep. -/
def angle (H : Op L) (p : Config L → Config L) (g : ℝ) (s : Config L) : ℝ :=
  (if p s = s then 0 else (H s (p s)).re) * softInverse g ((H s s).re-(H (p s) (p s)).re)

theorem rotation_mem_unitary (H : Op L) (herm : H.IsHermitian) (p : Config L → Config L)
    (inv : Function.Involutive p) (g : ℝ) : pairRows p (angle H p g) ∈ unitaryGroup _ ℂ := by
  apply pairRows_unitary _ inv
  intro s
  by_cases fixed : p s=s
  · simp [angle,fixed]
  · have symm : (H (p s) s).re = (H s (p s)).re := by
      simpa only [Complex.star_def,Complex.conj_re] using congrArg Complex.re (herm.apply s (p s))
    simp only [angle,inv s,fixed,Ne.symm fixed,ite_false,symm,
      show (H (p s) (p s)).re-(H s s).re = -((H s s).re-(H (p s) (p s)).re) by ring,
      softInverse_neg,mul_neg]

private theorem charge_frame (H : Op L) (herm : H.IsHermitian)
    (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (S : Finset (Fin L)) (n : ℕ)
    (inv : ∀ j < n, Function.Involutive (p j))
    (internal : ∀ j < n, ∀ s, blockCharge S (p j s)=blockCharge S s) :
    ∃ U : unitaryGroup (Config L) ℂ, hopSweep p g H n=inEigenbasis U H ∧
      Commute (U : Op L) (diagonal fun s => (blockCharge S s : ℂ)) := by
  induction n with
  | zero => exact ⟨1,by simp [hopSweep,inEigenbasis],Commute.one_left _⟩
  | succ n ih =>
    obtain ⟨U,frame,comm⟩ := ih (fun j hj => inv j (by omega)) (fun j hj => internal j (by omega))
    let X := hopSweep p g H n
    have hX : X.IsHermitian := by rw [show X = inEigenbasis U H from frame]; exact isHermitian_inEigenbasis herm
    let W : unitaryGroup (Config L) ℂ := ⟨_,rotation_mem_unitary X hX (p n) (inv n (by omega)) (g n)⟩
    have wc : Commute (W : Op L) (diagonal fun s => (blockCharge S s : ℂ)) := by
      ext s t
      rw [mul_diagonal,diagonal_mul]
      by_cases same : s=t
      · subst t; exact mul_comm .. 
      by_cases pair : t=p n s
      · subst t; rw [internal n (by omega) s]; exact mul_comm ..
      · simp [W,pairRows,Ne.symm same,pair]
    refine ⟨W*U,?_,wc.mul_left comm⟩
    change inEigenbasis W X=_
    rw [show X=inEigenbasis U H from frame]
    simp [inEigenbasis,mul_assoc]

/-- All rotations confined in charge to the two sides of a cut leave its
charge-transfer entries bounded by the single physical hopping norm. -/
theorem prefix_transfer_bound (J Δ : ℝ) (ω : Disorder) (o : ℕ)
    (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (cut : Fin L) (n : ℕ)
    (inv : ∀ j < n, Function.Involutive (p j))
    (internal : ∀ j < n, ∀ s, blockCharge (Finset.Iic cut) (p j s)=blockCharge (Finset.Iic cut) s)
    (s t : Config L) (transfer : blockCharge (Finset.Iic cut) s ≠ blockCharge (Finset.Iic cut) t) :
    ‖hopSweep p g (boxHam J Δ ω o L) n s t‖ ≤ 2*|J| := by
  let H := boxHam J Δ ω o L
  let S := Finset.Iic cut
  let A := chargePinch S H
  let Q := diagonal fun u => (blockCharge S u : ℂ)
  obtain ⟨U,frame,comm⟩ := charge_frame H (boxHam_isHermitian ..) p g S n inv internal
  have acomm : Commute A Q := by
    ext u v
    by_cases eq : blockCharge S u=blockCharge S v <;> simp [A,Q,chargePinch,eq,mul_comm]
  have adj : Commute (star (U : Op L)) Q := by
    have self : star Q = Q := by simp [Q,Matrix.star_eq_conjTranspose,diagonal_conjTranspose]
    simpa only [self] using (show Commute (U : Op L) Q from comm).star_star
  have comm' : Commute (inEigenbasis U A) Q := (comm.mul_left acomm).mul_left adj
  have off : (inEigenbasis U A) s t = 0 := by
    have eq := congrFun (congrFun comm'.eq s) t
    simp only [Q,mul_diagonal,diagonal_mul] at eq
    have ne : (blockCharge S t:ℂ) ≠ (blockCharge S s:ℂ) := by exact_mod_cast transfer.symm
    exact (mul_eq_zero.mp (show (inEigenbasis U A) s t * ((blockCharge S t:ℂ)-(blockCharge S s:ℂ))=0
      by linear_combination eq)).resolve_right (sub_ne_zero.mpr ne)
  have eq := boxHam_sub_chargePinch_prefix J Δ ω o cut
  change H-A=cutBond J 0 cut at eq
  have entry := congrArg (fun B : Op L => B s t) (congrArg (inEigenbasis U) eq)
  rw [inEigenbasis_sub,Matrix.sub_apply,off,sub_zero] at entry
  rw [frame,entry]
  exact (entry_le_norm _ _ _).trans ((norm_inEigenbasis ..).le.trans (by simpa using norm_cutBond_le J 0 cut))

def dyadicSwap (h j : ℕ) (u : Config (2^h)) := u ∘ Equiv.swap (leftSite h j) (rightSite h j)

theorem gap_of_large_angle (h : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 < g j)
    (J Δ : ℝ) (o : ℕ) (s : ℕ → Config (2^h))
    (active : ∀ j < (schedule 0 h).length, s j (leftSite h j) ≠ s j (rightSite h j))
    {θ : ℝ} (hθ : 0 < θ) (ω : Disorder) (j : ℕ) (hj : j < (schedule 0 h).length)
    (large : θ ≤ |angle (hopSweep (dyadicSwap h) g (boxHam J Δ ω o _) j) (dyadicSwap h j) (g j) (s j)|) :
    |sweepGap (dyadicSwap h) g J Δ o j (s j) (dyadicSwap h j (s j)) ω| ≤ 2*|J|/θ := by
  let p (j : ℕ) (u : Config (2^h)) := u ∘ Equiv.swap (leftSite h j) (rightSite h j)
  let a := leftSite h j
  let b := rightSite h j
  let S := Finset.Iic a
  have nbr := dyadic_neighbors hj
  have outside : b ∉ S := by simpa only [S,Finset.mem_Iic,b,a,Fin.le_def] using (show ¬ (rightSite h j).val ≤ (leftSite h j).val by omega)
  have inside : a ∈ S := Finset.mem_Iic.mpr le_rfl
  have flipped := active j hj
  have transfer : blockCharge S (s j) ≠ blockCharge S (p j (s j)) := by
    intro eq
    have diff := charge_swap_sub S a b (s j)
    change blockCharge S (s j)=blockCharge S (s j ∘ Equiv.swap a b) at eq
    rw [← eq,sub_self,ite_eq_left inside,ite_eq_right outside,add_zero] at diff
    change s j a ≠ s j b at flipped
    generalize s j a=x at flipped diff
    generalize s j b=y at flipped diff
    fin_cases x <;> fin_cases y <;> norm_num [Anderson.zsign] at *
  let X := hopSweep p g (boxHam J Δ ω o _) j
  let gap := sweepGap p g J Δ o j (s j) (p j (s j)) ω
  have amp : ‖X (s j) (p j (s j))‖ ≤ 2*|J| :=
    prefix_transfer_bound J Δ ω o p g a j (fun k _ u => by funext i; simp [p])
      (fun k hk => blockCharge_swap_preserved S _ _ (by simpa [S,a] using prior_bond_internal hj hk)) _ _ transfer
  have ne : p j (s j) ≠ s j := fun eq => transfer (congrArg (blockCharge S) eq.symm)
  change θ ≤ |angle X (p j) (g j) (s j)| at large
  simp only [angle,ne,ite_false,abs_mul] at large
  change θ ≤ |(X (s j) (p j (s j))).re| * |softInverse (g j) gap| at large
  change |gap| ≤ _
  apply (le_div_iff₀ hθ).mpr
  calc
    _ ≤ |gap| * (|(X (s j) (p j (s j))).re| * |softInverse (g j) gap|) :=
      mul_le_mul_of_nonneg_left large (abs_nonneg _)
    _ = |(X (s j) (p j (s j))).re| * (|gap| * |softInverse (g j) gap|) := mul_left_comm .. 
    _ ≤ |(X (s j) (p j (s j))).re| * 1 :=
      mul_le_mul_of_nonneg_left (softInverse_bounds (hg j) gap).2 (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact (Complex.abs_re_le_norm _).trans amp

/-- On a complete balanced tree, the probability that every specified row
undergoes a rotation of magnitude at least θ is at most (2|J|/θ)^(N-1)/N.
Both the numerator and gap come from the running Hamiltonian. -/
theorem law_dyadic_large_angles (h : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 0 < g j)
    (J Δ : ℝ) (o : ℕ) (s : ℕ → Config (2^h))
    (active : ∀ j < (schedule 0 h).length, s j (leftSite h j) ≠ s j (rightSite h j))
    {θ : ℝ} (hθ : 0 < θ) :
    let p (j : ℕ) (u : Config (2^h)) := u ∘ Equiv.swap (leftSite h j) (rightSite h j)
    law {ω | ∀ j < (schedule 0 h).length,
      θ ≤ |angle (hopSweep p g (boxHam J Δ ω o _) j) (p j) (g j) (s j)|} ≤
      (ENNReal.ofReal (2*|J|/θ))^(schedule 0 h).length / 2^h := by
  intro p
  apply le_trans (measure_mono ?_) (law_dyadic_exchange_history h g J Δ o s active
    (fun _ => 0) (ε := 2*|J|/θ) (by positivity))
  intro ω event j hj
  change |sweepGap (dyadicSwap h) g J Δ o j (s j) (dyadicSwap h j (s j)) ω - 0| ≤ _
  rw [sub_zero]
  exact gap_of_large_angle h g hg J Δ o s active hθ ω j hj (event j hj)

end BoundedRG
