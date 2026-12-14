import imbrie.QPConstExFam
import imbrie.I1WRun

/-!
# QFEcBox: locality and Lipschitz facts of the radius read by windows and gate scales

Round five, `engcore`, task `ec5-box`.

* `radius_sub_le`: the coordinate radius is 1-Lipschitz in the l1 norm of the coordinates of the box.
* `radius_lt_of_field`: raising one longitudinal field coordinate (others fixed) raises the radius.
* `gB_lt_of_field`: the same for the gate scale `g_B`.
* `reach_ge`, `boxS_collar_ge`: the collar numbers at the parameters of record.
* `win_withRq_rad`: the window of the shared pass at `withRq` is the radius of `boxP`.
-/

open scoped BigOperators
open Finset ImbrieModel

namespace QFEcBox

/-! ## (a) l1 / l2 -/

theorem sqrt_sum_sq_le_sum_abs {ι : Type*} (s : Finset ι) (d : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, d i ^ 2) ≤ ∑ i ∈ s, |d i| := by
  classical
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : 0 ≤ ∑ i ∈ s, |d i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have h2 : 0 ≤ |d a| := abs_nonneg _
    have : d a ^ 2 = |d a| ^ 2 := (sq_abs _).symm
    nlinarith [mul_nonneg h1 h2]

theorem sqrt_sq_sum_sub_le {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    |Real.sqrt (∑ i, f i ^ 2) - Real.sqrt (∑ i, g i ^ 2)| ≤ ∑ i, |f i - g i| := by
  have key : ∀ h : ι → ℝ, ‖(WithLp.toLp 2 h : EuclideanSpace ℝ ι)‖ = Real.sqrt (∑ i, h i ^ 2) := by
    intro h
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have h1 := abs_norm_sub_norm_le (WithLp.toLp 2 f : EuclideanSpace ℝ ι) (WithLp.toLp 2 g)
  rw [key f, key g] at h1
  have h2 : ‖(WithLp.toLp 2 f : EuclideanSpace ℝ ι) - WithLp.toLp 2 g‖ =
      Real.sqrt (∑ i, (f i - g i) ^ 2) := by
    rw [← key]; rfl
  rw [h2] at h1
  exact h1.trans (sqrt_sum_sq_le_sum_abs _ _)

/-- The coordinate radius is 1-Lipschitz for the l1 norm of the coordinates of the box. -/
theorem radius_sub_le (Q : Birth.Geometry.Ival) (ω ω' : Disorder) :
    |Birth.Records.radius Q ω - Birth.Records.radius Q ω'| ≤
      (∑ x ∈ Q.sites, (|field ω x - field ω' x| + |transverse ω x - transverse ω' x|)) +
        ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, |bond ω k - bond ω' k| := by
  let F : Disorder → (↥Q.sites ⊕ ↥Q.sites) ⊕ ↥(Finset.Icc (Q.lo - 1) Q.hi) → ℝ := fun ω i =>
    match i with
    | Sum.inl (Sum.inl x) => field ω x
    | Sum.inl (Sum.inr x) => transverse ω x
    | Sum.inr k => bond ω k
  have hsum : ∀ ω : Disorder, Birth.Records.radius Q ω = Real.sqrt (∑ i, F ω i ^ 2) := by
    intro ω
    unfold Birth.Records.radius
    congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [F]
    rw [Finset.sum_add_distrib]
    simp only [Finset.univ_eq_attach]
    rw [Finset.sum_attach Q.sites (fun x => field ω x ^ 2),
      Finset.sum_attach Q.sites (fun x => transverse ω x ^ 2),
      Finset.sum_attach (Finset.Icc (Q.lo - 1) Q.hi) (fun k => bond ω k ^ 2)]
  have habs : ∑ i, |F ω i - F ω' i| = (∑ x ∈ Q.sites, (|field ω x - field ω' x| +
      |transverse ω x - transverse ω' x|)) + ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, |bond ω k - bond ω' k| := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [F]
    rw [Finset.sum_add_distrib]
    simp only [Finset.univ_eq_attach]
    rw [Finset.sum_attach Q.sites (fun x => |field ω x - field ω' x|),
      Finset.sum_attach Q.sites (fun x => |transverse ω x - transverse ω' x|),
      Finset.sum_attach (Finset.Icc (Q.lo - 1) Q.hi) (fun k => |bond ω k - bond ω' k|)]
  rw [hsum ω, hsum ω', ← habs]
  exact sqrt_sq_sum_sub_le _ _

/-! ## (b), (c) -/

theorem radius_lt_of_field (Q : Birth.Geometry.Ival) (ω ω' : Disorder) (x : ℤ)
    (hx : x ∈ Q.sites) (hlt : (field ω x) ^ 2 < (field ω' x) ^ 2)
    (hf : ∀ z ∈ Q.sites, z ≠ x → field ω z = field ω' z)
    (ht : ∀ z ∈ Q.sites, transverse ω z = transverse ω' z)
    (hb : ∀ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k = bond ω' k) :
    Birth.Records.radius Q ω < Birth.Records.radius Q ω' := by
  unfold Birth.Records.radius
  apply Real.sqrt_lt_sqrt
  · positivity
  · have e1 : ∑ z ∈ Q.sites, (field ω z ^ 2 + transverse ω z ^ 2) <
        ∑ z ∈ Q.sites, (field ω' z ^ 2 + transverse ω' z ^ 2) := by
      apply Finset.sum_lt_sum
      · intro z hz
        by_cases hzx : z = x
        · subst hzx; rw [ht z hz]; linarith
        · rw [hf z hz hzx, ht z hz]
      · exact ⟨x, hx, by rw [ht x hx]; linarith⟩
    have e2 : ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2 =
        ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω' k ^ 2 :=
      Finset.sum_congr rfl fun k hk => by rw [hb k hk]
    linarith

theorem gB_lt_of_field (W : I1WRun.WPar) (ω ω' : Disorder) (o : ℤ) (L k : ℕ) (S : PP.Iv)
    (hε : 0 < W.P.ε)
    (x : ℤ) (hx : x ∈ (I1WRun.boxS W.bp W.P o L k S).sites)
    (hlt : (field ω x) ^ 2 < (field ω' x) ^ 2)
    (hf : ∀ z ∈ (I1WRun.boxS W.bp W.P o L k S).sites, z ≠ x → field ω z = field ω' z)
    (ht : ∀ z ∈ (I1WRun.boxS W.bp W.P o L k S).sites, transverse ω z = transverse ω' z)
    (hb : ∀ j ∈ Finset.Icc ((I1WRun.boxS W.bp W.P o L k S).lo - 1)
      (I1WRun.boxS W.bp W.P o L k S).hi, bond ω j = bond ω' j) :
    I1WRun.gB W ω o L k S < I1WRun.gB W ω' o L k S := by
  unfold I1WRun.gB PX.RP.rad
  have h := radius_lt_of_field _ ω ω' x hx hlt hf ht hb
  have hp : 0 < W.P.ε ^ (W.bp.κB * W.P.a k) := Real.rpow_pos_of_pos hε _
  have := mul_lt_mul_of_pos_right h hp
  linarith

/-! ## (d) collar arithmetic at the parameters of record -/

theorem bpT_Kcmp (ρ0 : NNReal) : (QPConstEx.bpT ρ0).Kcmp = 12145 := rfl

theorem bpT_Cinv (ρ0 : NNReal) : (QPConstEx.bpT ρ0).Cinv = 210 := rfl

theorem bpT_c (ρ0 : NNReal) :
    (QPConstEx.bpT ρ0).Cinv + (QPConstEx.bpT ρ0).Kcmp + 3 = 12358 := by
  rw [bpT_Kcmp, bpT_Cinv]

theorem bpT_k0 (ρ0 : NNReal) : (QPConstEx.bpT ρ0).k0 = 1 := rfl

theorem reach_eq (ρ0 : NNReal) (ε : ℝ) (k : ℕ) :
    PX.RP.reach (QPConstEx.bpT ρ0) (QPConstEx.PT ε) k =
      ∑ i ∈ Finset.Ico 1 k, 12358 * QPConstEx.aT i := by
  unfold PX.RP.reach
  rw [bpT_k0, bpT_Kcmp, bpT_Cinv]
  rfl

theorem reach_ge (ρ0 : NNReal) (ε : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    12358 * QPConstEx.aT (k - 1) ≤ PX.RP.reach (QPConstEx.bpT ρ0) (QPConstEx.PT ε) k := by
  rw [reach_eq]
  have hmem : k - 1 ∈ Finset.Ico 1 k := by
    rw [Finset.mem_Ico]
    omega
  exact Finset.single_le_sum (f := fun i => 12358 * QPConstEx.aT i) (fun i _ => Nat.zero_le _) hmem

theorem boxS_collar_ge (ρ0 : NNReal) (ε : ℝ) (k : ℕ) :
    12355 * (QPConstEx.PT ε).a k ≤ (QPConstEx.bpT ρ0).Kcmp * (QPConstEx.PT ε).a k +
      (PX.RP.reach (QPConstEx.bpT ρ0) (QPConstEx.PT ε) k +
        (QPConstEx.bpT ρ0).Cinv * (QPConstEx.PT ε).a k + 3) := by
  rw [bpT_Kcmp, bpT_Cinv]
  omega

/-! ## (e) the window at `withRq` -/

theorem win_withRq_rad (bp : PX.RP.BoxPar) (P : PX.Params) (ω : Disorder) (o : ℤ) {L : ℕ}
    (X : PX.State L) (i : X.ord.idx) :
    PX.Weak.win (PX.RT.withRq bp P ω o) X i =
      PX.RP.rad ω (PX.RT.boxP bp P o L X.part (X.ord.entry i).book X.k) *
        P.δ (X.ord.entry i).grade := rfl

end QFEcBox
