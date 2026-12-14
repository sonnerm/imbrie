import imbrie.ext.bounded_mbl.ParentShellRepair
import imbrie.ext.bounded_mbl.SpectatorShell

/-! # Interactions transported through a repaired collar -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.ParentCollar

variable {L : ℕ} {ι : Type*} [Fintype ι]

private theorem rotation_change (P Q : unitaryGroup (Config L) ℂ) (X : Op L) :
    ‖inEigenbasis Q X-inEigenbasis P X‖ ≤ 2*‖Q.val-P.val‖*‖X‖ := by
  have eq : inEigenbasis Q X-inEigenbasis P X =
      ((Q.val-P.val)*X)*star Q.val+P.val*(X*star (Q.val-P.val)) := by
    simp only [inEigenbasis,star_sub]; noncomm_ring
  rw [eq]
  refine (norm_add_le ..).trans ?_
  rw [← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  have left := norm_mul_le (Q.val-P.val) X
  have right := norm_mul_le X (star (Q.val-P.val))
  rw [norm_star] at right
  linarith only [left,right]

private theorem fixes_disjoint {W Z : Finset (Fin L)} {P : unitaryGroup (Config L) ℂ}
    (hs : MFI.SupportedOn W P.val) {X : Op L} (hx : MFI.SupportedOn Z X) (dis : Disjoint W Z) :
    inEigenbasis P X=X := by
  have comm := commute_supported_disjoint hs hx dis
  rw [inEigenbasis,comm.eq,Matrix.mul_assoc,show P.val*star P.val=1 from Unitary.coe_mul_star_self P,Matrix.mul_one]

/-- The increment vanishes on terms missing the enlarged window. Its region includes
the original interaction support, including any part beyond that window. -/
def shellInteraction (A : Interaction L ι) (W : Finset (Fin L))
    (P Q : unitaryGroup (Config L) ℂ) (hp : MFI.SupportedOn W P.val)
    (hq : MFI.SupportedOn W Q.val) : Interaction L ι where
  region x := W ∪ A.region x
  term x := inEigenbasis Q (A.term x)-inEigenbasis P (A.term x)
  supported x := (supported_conjugate hq ((A.supported x).mono Finset.subset_union_right)
    (Or.inl Finset.subset_union_left)).sub (supported_conjugate hp
      ((A.supported x).mono Finset.subset_union_right) (Or.inl Finset.subset_union_left))

omit [Fintype ι] in
private theorem shell_weight_le (A : Interaction L ι) (W : Finset (Fin L))
    (P Q : unitaryGroup (Config L) ℂ) (hp : MFI.SupportedOn W P.val)
    (hq : MFI.SupportedOn W Q.val) {μ t : ℝ} (hμ : 0 ≤ μ) (change : ‖Q.val-P.val‖ ≤ t) (x : ι) :
    (shellInteraction A W P Q hp hq).weight μ x ≤
      (2*t*Real.exp (μ*W.card))*(if Disjoint W (A.region x) then 0 else A.weight μ x) := by
  by_cases dis : Disjoint W (A.region x)
  · simp [Interaction.weight,shellInteraction,dis,fixes_disjoint hp (A.supported x) dis,
      fixes_disjoint hq (A.supported x) dis]
  rw [ite_eq_right dis]
  have card : ((W ∪ A.region x).card : ℝ) ≤ W.card+(A.region x).card := by
    exact_mod_cast Finset.card_union_le W (A.region x)
  have ex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left card hμ)
  rw [mul_add,Real.exp_add] at ex
  have diff := (rotation_change P Q (A.term x)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left change (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _))
  exact (mul_le_mul ex diff (norm_nonneg _) (by positivity)).trans_eq (by
    dsimp [Interaction.weight]; ring)

/-- Total weighted mass produced by one shell, uniformly in the length of
the chain. The incoming interaction and the output use the same weight. -/
theorem shellInteraction_mass (A : Interaction L ι) (W : Finset (Fin L))
    (P Q : unitaryGroup (Config L) ℂ) (hp : MFI.SupportedOn W P.val)
    (hq : MFI.SupportedOn W Q.val) {μ a t : ℝ} (hμ : 0 ≤ μ) (bound : A.Bounded μ a)
    (change : ‖Q.val-P.val‖ ≤ t) :
    (∑ x, (shellInteraction A W P Q hp hq).weight μ x) ≤
      (2*t*Real.exp (μ*W.card))*(W.card*a) := by
  classical
  let fee := 2*t*Real.exp (μ*W.card)
  have tn := (norm_nonneg _).trans change
  have fnn : 0 ≤ fee := by dsimp [fee]; positivity
  refine (Finset.sum_le_sum (fun x _ => shell_weight_le A W P Q hp hq hμ change x)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Interaction.touch_sum bound W) fnn

/-- At a distant site only long input intervals can receive a correction.
Spending an additive amount of input weight gives decay in the distance
outside the shell, even when the incoming interaction varies with the cut. -/
theorem shellInteraction_exterior (A : Interaction L ι) (ints : A.Intervals)
    (i j : Fin L) (r d : ℕ) (far : j ∉ ball i (r+d))
    (P Q : unitaryGroup (Config L) ℂ) (hp : MFI.SupportedOn (ball i r) P.val)
    (hq : MFI.SupportedOn (ball i r) Q.val) {μ σ a t : ℝ} (hμ : 0 ≤ μ) (room : μ ≤ σ)
    (bound : A.Bounded σ a) (change : ‖Q.val-P.val‖ ≤ t) :
    let W := ball i r
    let R := shellInteraction A W P Q hp hq
    (∑ x, if j ∈ R.region x then R.weight μ x else 0) ≤
      (2*t*Real.exp (μ*W.card))*(Real.exp (-(σ-μ)*d)*a) := by
  intro W R
  let fee := 2*t*Real.exp (μ*W.card)
  have tn := (norm_nonneg _).trans change
  have nn : 0 ≤ fee := by dsimp [fee]; positivity
  have out : j ∉ W := by simp [W,ball] at far ⊢; omega
  refine le_trans (Finset.sum_le_sum (g := fun x => fee*
    (if j ∈ A.region x ∧ d ≤ (A.region x).card then A.weight μ x else 0)) (fun x _ => ?_)) ?_
  · by_cases mem : j ∈ A.region x
    · have inR : j ∈ R.region x := Finset.mem_union_right _ mem
      rw [ite_eq_left inR]
      have est := shell_weight_le A W P Q hp hq hμ change x
      by_cases dis : Disjoint W (A.region x)
      · refine est.trans ?_
        rw [ite_eq_left dis,mul_zero]
        split_ifs <;> first | exact mul_nonneg nn (Interaction.weight_nonneg ..) | simp
      by_cases zero : A.term x=0
      · simp [R,shellInteraction,Interaction.weight,zero,inEigenbasis]
      have size := Interaction.crossing_size (i := i) (r := r) (d := d) (ints x zero) (fun h => dis h.symm)
        (fun incl => far (incl mem))
      simpa only [ite_eq_right dis,ite_eq_left (And.intro mem size),fee] using est
    · have no : j ∉ R.region x := fun h => (Finset.mem_union.mp h).elim out mem
      simp [no,mem]
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Interaction.long_mass_le room bound j d) nn

/-- Sum all repairs of one window size at distinct centers. Inputs may be
different at every center, as in a sequential sweep. -/
theorem shellInteraction_centers (A : Fin L → Interaction L ι) (ints : ∀ i, (A i).Intervals)
    (j : Fin L) (r : ℕ) (P Q : Fin L → unitaryGroup (Config L) ℂ)
    (hp : ∀ i, MFI.SupportedOn (ball i r) (P i).val) (hq : ∀ i, MFI.SupportedOn (ball i r) (Q i).val)
    {μ σ a t : ℝ} (hμ : 0 ≤ μ) (room : μ < σ) (ha : 0 ≤ a) (bound : ∀ i, (A i).Bounded σ a)
    (change : ∀ i, ‖(Q i).val-(P i).val‖ ≤ t) :
    let v : ℝ := 2*r+1
    let R i := shellInteraction (A i) (ball i r) (P i) (Q i) (hp i) (hq i)
    (∑ i, ∑ x, if j ∈ (R i).region x then (R i).weight μ x else 0) ≤
      2*t*Real.exp (μ*v)*a*(v^2+2/(1-Real.exp (-(σ-μ)))) := by
  intro v R
  let mass (i : Fin L) := ∑ x, if j ∈ (R i).region x then (R i).weight μ x else 0
  let q := Real.exp (-(σ-μ))
  let fee := 2*t*Real.exp (μ*v)
  have tn := (norm_nonneg _).trans (change j)
  have fnn : 0 ≤ fee := by dsimp [fee]; positivity
  have vn : 0 ≤ v := by dsimp [v]; positivity
  have vol (i : Fin L) : ((ball i r).card : ℝ) ≤ v := by
    dsimp [v]; exact_mod_cast MFI.card_ball_le i r
  have fee_bound (i : Fin L) : 2*t*Real.exp (μ*(ball i r).card) ≤ fee :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (vol i) hμ)) (by positivity)
  have near (i : Fin L) : mass i ≤ fee*(v*a) := by
    have all := shellInteraction_mass (A i) _ _ _ (hp i) (hq i) hμ
      ((bound i).weaken room.le) (change i)
    refine (Finset.sum_le_sum (g := fun x => (R i).weight μ x) (fun x _ => ?_)).trans
      (all.trans (mul_le_mul (fee_bound i) (mul_le_mul_of_nonneg_right (vol i) ha) (by positivity) fnn))
    split_ifs <;> first | rfl | exact Interaction.weight_nonneg ..
  have far (i : Fin L) (out : i ∉ ball j r) : mass i ≤ (fee*a)*q^(depth j i r) := by
    let d := depth j i r
    have away : j ∉ ball i (r+d) := by
      dsimp [d,depth]; simp [ball] at out ⊢; unfold Nat.dist at *; omega
    have est := shellInteraction_exterior (A i) (ints i) i j r d away _ _ (hp i) (hq i)
      hμ room.le (bound i) (change i)
    have power : Real.exp (-(σ-μ)*d)=q^d := by rw [mul_comm,Real.exp_nat_mul]
    rw [power] at est
    exact est.trans ((mul_le_mul_of_nonneg_right (fee_bound i) (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) ha)).trans_eq (by ring))
  have qn : 0 ≤ q := (Real.exp_pos _).le
  have qs : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have inside := Finset.sum_le_sum (s := ball j r) (fun i _ => near i)
  simp only [Finset.sum_const,nsmul_eq_mul] at inside
  have outside := Finset.sum_le_sum (s := (ball j r)ᶜ) (fun i hi => far i (Finset.mem_compl.mp hi))
  rw [← Finset.mul_sum] at outside
  have geom := sum_depth_pow_le j (R := r) (r := r) le_rfl qn qs
  rw [Nat.sub_self,pow_zero,one_div] at geom
  change ∑ i, mass i ≤ _
  rw [← Finset.sum_add_sum_compl (ball j r) mass]
  refine (add_le_add (inside.trans (mul_le_mul_of_nonneg_right (vol j) (by positivity)))
    (outside.trans (mul_le_mul_of_nonneg_left geom (mul_nonneg fnn ha)))).trans_eq ?_
  dsimp [fee,q]; ring

/-- Apply the same sequence of collar frames to an entire interaction. The
first rotation may be large. Every subsequent increment has a summable
weighted budget whenever the displayed scalar shell fees are summable. -/
theorem shell_interaction_feedback (A : Interaction L ι) (N : ℕ) (W : ℕ → Finset (Fin L))
    (S : ℕ → unitaryGroup (Config L) ℂ) (t : ℕ → ℝ)
    (nested : ∀ k < N, W k ⊆ W (k+1)) (supp : ∀ k ≤ N, MFI.SupportedOn (W k) (S k).val)
    (change : ∀ k < N, ‖(S (k+1)).val-(S k).val‖ ≤ t k)
    {μ a : ℝ} (hμ : 0 ≤ μ) (bound : A.Bounded μ a) :
    ∃ R : Fin N → Interaction L ι,
      inEigenbasis (S N) A.total=inEigenbasis (S 0) A.total+∑ k, (R k).total ∧
      (∀ k x, (R k).region x=W (k.val+1) ∪ A.region x ∧
        (Disjoint (W (k.val+1)) (A.region x) → (R k).term x=0)) ∧
      (∑ k, ∑ x, (R k).weight μ x) ≤
        ∑ k : Fin N, (2*t k*Real.exp (μ*(W (k.val+1)).card))*((W (k.val+1)).card*a) := by
  let hp (k : Fin N) := (supp k.val k.isLt.le).mono (nested k k.isLt)
  let hq (k : Fin N) := supp (k.val+1) k.isLt
  let R (k : Fin N) := shellInteraction A (W (k.val+1)) (S k) (S (k.val+1)) (hp k) (hq k)
  refine ⟨R,?_,?_,Finset.sum_le_sum (fun k _ =>
    shellInteraction_mass A _ _ _ (hp k) (hq k) hμ bound (change k k.isLt))⟩
  · let Y (k : ℕ) := inEigenbasis (S k) A.total
    have step (k : Fin N) : (R k).total=Y (k.val+1)-Y k := by
      simp [R,Y,shellInteraction,Interaction.total,inEigenbasis,Finset.mul_sum,
        Finset.sum_mul,Finset.sum_sub_distrib]
    simp_rw [step]
    rw [Fin.sum_univ_eq_sum_range (fun k => Y (k+1)-Y k) N,Finset.sum_range_sub]
    change Y N=Y 0+(Y N-Y 0)
    abel
  · intro k x
    refine ⟨rfl,fun dis => ?_⟩
    simp [R,shellInteraction,fixes_disjoint (hp k) (A.supported x) dis,
      fixes_disjoint (hq k) (A.supported x) dis]

end BoundedMBL.ParentCollar
