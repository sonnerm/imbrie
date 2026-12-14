import imbrie.QAPairRate
import imbrie.QAJetInventory

/-! # A bond can touch the visit at either endpoint -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.CrowdedRun

namespace QAPair
variable {D : Setup} {L : ℕ} {J : Move D}
variable {ι : Type} {R : ι → I1ZRoster.RT L} {B c : ℝ}

theorem grade (h : QAJet.Through R B) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hw : ∀ i, (0 : ℝ) ≤ ((R i).wt : ℝ)) (J : Move D)
    (p : ℕ) (s : Finset ι) (hs : ∀ i ∈ s, (R i).deg = p) :
    ∑ i ∈ s, rate J c (R i) ≤ 2 * ((m D)⁻¹ * (K D)⁻¹ * c) * (base D * B) ^ p := by
  let w := fun i => if Hit J.z (R i) then ((R i).wt : ℝ) else 0
  have hm : ∑ i ∈ s, w i ≤ 2 * B ^ p := by
    apply I1YInvR.real_sum_le s (fun i _ => ite_nonneg (hw i) le_rfl) (by positivity)
    rw [two_mul, ENNReal.ofReal_add (pow_nonneg hB _) (pow_nonneg hB _)]
    refine le_trans ?_ (add_le_add (h p J.z s) (h p (J.z+1) s))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    split
    next hv =>
      rcases hv with hv|hv
      · exact le_trans (le_of_eq (by simp [I1YCnt.wz, hs i hi, hv])) le_self_add
      · exact le_trans (le_of_eq (by simp [I1YCnt.wz, hs i hi, hv])) le_add_self
    next => simp
  let A := (m D)⁻¹ * (K D)⁻¹ * c * (base D) ^ p
  have hl := J.mp
  have hk := J.kp
  have hb : 0 ≤ base D := by unfold base; positivity
  have hp : 0 ≤ A := by unfold A; positivity
  calc
    _ = ∑ i ∈ s, A * w i := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold rate A w wt
      rw [hs i hi]
      split <;> ring
    _ ≤ A * (2 * B ^ p) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hm hp
    _ = _ := by rw [mul_pow (base D) B]; unfold A; ring

def budget (_J : Move D) (B c : ℝ) :=
  2 * ((m D)⁻¹ * (K D)⁻¹ * c) * (base D * B) * (1 - base D * B)⁻¹

theorem sector (h : QAJet.Through R B) (hB : 0 ≤ B) (hc : 0 < c)
    {f : ι → Disorder → Prefix.Regular L} (hf : ∀ i, Reg J c (f i) (R i))
    (hw : ∀ i, (0 : ℝ) ≤ ((R i).wt : ℝ)) (hg : base D * B < 1) (s : Finset ι) :
    ∑ i ∈ s, rate J c (R i) ≤ budget J B c := by
  have hd (i : ι) : 0 < (R i).deg :=
    ((I1ZSkel.sk_eq_iff.mp ((hf i).1 J.x)).1 ▸ (f i J.x).positive)
  let g := fun i => (R i).deg - 1
  let r := base D * B
  let A := 2 * ((m D)⁻¹ * (K D)⁻¹ * c)
  have hl := J.mp
  have hk := J.kp
  have hb : 0 ≤ base D := by unfold base; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    _ = ∑ p ∈ s.image g, ∑ i ∈ s with g i = p, rate J c (R i) :=
      (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi) _).symm
    _ ≤ ∑ p ∈ s.image g, A * r * r ^ p := by
      apply Finset.sum_le_sum
      intro p _
      have H := grade h hB hc.le hw J (p+1) (s.filter fun i => g i = p)
        (fun i hi => by
          have hi' := (Finset.mem_filter.mp hi).2
          have := hd i
          unfold g at hi'
          omega)
      exact H.trans_eq (by change A * r ^ (p+1) = _; rw [pow_succ]; ring)
    _ ≤ budget J B c := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha hr)
      exact ((summable_geometric_of_lt_one hr hg).sum_le_tsum _ (fun _ _ => pow_nonneg hr _)).trans_eq
        (tsum_geometric_of_lt_one hr hg)

end QAPair

