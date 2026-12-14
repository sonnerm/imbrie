import imbrie.FullVolumeResponseDiagonal
import imbrie.FullVolumeGeneratorBound
import imbrie.FullVolumeFieldReads
import imbrie.FullVolumeSourceFees
import imbrie.FullVolumeBanks
import imbrie.FullVolumeGeneratorMeasurable
import imbrie.FrozenEpochTrialResponse

/-! # Specialization of the exact generator response to the scheduled family -/

noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FullVolume.Family

open FiniteOrder FrozenEpoch FullVolumeInverse InstalledCollarGenerator Interaction
open LogPower LogPowerHull ClearDiagonalField

variable {P : DisorderLaw} {γ t : ℝ} {o : ℤ} {L k : ℕ}
  {paid : Disorder → Hulls L}

private theorem pad_misses {i : Fin L} {F : Region L} {R : ℕ}
    (out : Disjoint (ball i R) F) : i ∉ pad R F := by
  intro hit
  obtain ⟨j,hF,h⟩ := Finset.mem_biUnion.mp hit
  apply Finset.disjoint_left.mp out _ hF
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
  omega

set_option maxHeartbeats 1800000 in
/-- The scheduled exact inverse is field-responsive at its middle
weight. Its per-core costs sum over the pivot's finite disorder radius. -/
theorem inverse_response (f : Family P γ t o L k)
    (ht : 10000000 ≤ Real.sqrt t) (hk : k < fullDepth t)
    (fib : TrialFiber f.reference paid (f.history.certificate.pad f.oldPad).mask
      (fullGap t k) (fullWindow t k) f.radius)
    (meas : MeasurableBank (fun ω => inverseBank (f.reference.energy ω)
      (nearEnergy ω o (f.D ω) (fullCutRadius t k)) (fullGap t k) f.reference.collar
      (fullCutRadius t k) (fullWindow t k) ((f.history.certificate.pad f.oldPad).mask ω)
      (f.D ω) (f.X ω) (f.xIndex ω))) :
    BankResponse o paid (fun ω => inverseBank (f.reference.energy ω)
      (nearEnergy ω o (f.D ω) (fullCutRadius t k)) (fullGap t k) f.reference.collar
      (fullCutRadius t k) (fullWindow t k) ((f.history.certificate.pad f.oldPad).mask ω)
      (f.D ω) (f.X ω) (f.xIndex ω)) (fullMiddleWeight t k)
      ((2*Real.exp (2*fullMiddleWeight t k*(fullCutRadius t k:ℝ))*(18/nearFloor t k))*
        (2*allowance t k+(4*(18/nearFloor t k)*(2+1))*((2*(f.radius:ℝ)+1)*
          (2*Real.exp (-fullExponent t k))))) := by
  let d := f.reference.collar
  let r := fullCutRadius t k
  let W := fullWindow t k
  let v := fullMiddleWeight t k
  let A := fullExponent t k
  let a := inverseFarMass t k
  let g := nearFloor t k
  let old := (f.history.certificate.pad f.oldPad).mask
  let Y := fun ω => (f.X ω).short W
  let S := fun ω => accepted (f.reference.energy ω) (fullGap t k) d (old ω) (Y ω).offPart
  have floorEq : 2*g = fullGap t k := twice_nearFloor t k
  have g0 : 0 < g := nearFloor_pos t k
  have a0 : 0 < a := inverseFarMass_pos ht hk.le
  have room := full_rotation_room ht hk
  have v0 : 0 ≤ v := by linarith only [room.warm,room.loss]
  have vle : v ≤ fullWeight t k := room.middle
  have Dreal (ω : Disorder) : (f.D ω).RealDiagonal := by
    obtain ⟨z,eq,_⟩ := f.physical ω
    exact eq ▸ z.diag
  have Yherm (ω : Disorder) (F : Region L) : ((Y ω).term F).IsHermitian := by
    change (if _ then (f.X ω).term F else 0).IsHermitian
    split_ifs <;> first | exact f.source_herm ω F | exact isHermitian_zero
  have Sresp : BankResponse o paid S v (2*allowance t k) :=
    (f.selected_response fib).weaken_weight vle
  have Smass (ω : Disorder) : (S ω).Bounded v (2*Real.exp (-A)) :=
    (f.selected_mass ω).weaken vle
  have soff (ω : Disorder) (F : Region L) (u : Config L) : (S ω).term F u u=0 := by
    change (if _ then (Y ω).offPart.term F else 0) u u = 0
    split_ifs <;> first | exact off_zero (Y ω) (Yherm ω) F u | exact rfl
  have meas' : MeasurableBank (fun ω => inverseBank (f.reference.energy ω)
      (nearEnergy ω o (f.D ω) r) (2*g) d r W (old ω) (f.D ω) (f.X ω) (f.xIndex ω)) := by
    rw [floorEq]; exact meas
  rw [← floorEq]
  refine inverseBank_response f.reference.energy (fun ω => nearEnergy ω o (f.D ω) r)
    old f.D f.X f.dIndex f.xIndex d r W f.radius v0 g0 a0 (by positivity)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 1) (inverse_far_small ht hk.le)
    meas' (by rw [floorEq]; exact Sresp) (by rw [floorEq]; exact fun ω _ _ => Smass ω)
    (by rw [floorEq]; exact fun ω _ _ => soff ω) ?_
  rw [floorEq]
  intro ω i x y z hx hy F live
  have common (v : Disorder) (nz : (S v).term F ≠ 0) :
      Pass (f.reference.energy v) (fullGap t k) d (old v) F ∧
        F.card < W ∧ (f.X v).term F ≠ 0 ∧ F.Nonempty :=
    selected_nonzero (f.xIndex v) (f.source_herm v) nz
  obtain ⟨pass,wide,nonempty,Fint⟩ :
      (Pass (f.reference.energy (z x)) (fullGap t k) d (old (z x)) F ∨
        Pass (f.reference.energy (z y)) (fullGap t k) d (old (z y)) F) ∧
      F.card < W ∧ F.Nonempty ∧ (∀ j ∈ F, ∀ l ∈ F, Finset.Icc j l ⊆ F) := by
    rcases live with l|l
    · obtain ⟨p,w,n,ne⟩ := common _ l
      have ints := f.source_ints _ F n
      rw [f.xIndex] at ints
      exact ⟨Or.inl p,w,ne,ints⟩
    · obtain ⟨p,w,n,ne⟩ := common _ l
      have ints := f.source_ints _ F n
      rw [f.xIndex] at ints
      exact ⟨Or.inr p,w,ne,ints⟩
  have passEq := pass_eq_of_clear o f.reference.energy (fullGap t k) d f.radius old paid
    fib.reads ω i x y F hx hy (fib.old_stable ω i x y hx hy)
    (fun v eligible fail => fib.pay v F wide.le Fint eligible fail i)
  have px := pass.elim id passEq.mpr
  have py := pass.elim passEq.mp id
  have massFar (v' : Disorder) : weightedMass (farBank (f.D v') r F) v ≤ a := by
    refine (farBank_mass_le (f.D v') r F vle (f.dMass v')).trans ?_
    have card : (F.card:ℝ) ≤ (W:ℝ) := Nat.cast_le.mpr wide.le
    have h := mul_le_mul_of_nonneg_right card (show 0 ≤
      Real.exp (-(fullWeight t k-v)*r)*allowance t k by unfold allowance; positivity)
    unfold a inverseFarMass
    simpa only [mul_assoc] using h
  have sep (v' : Disorder) (p : Pass (f.reference.energy v') (fullGap t k) d (old v') F) :
      Separated (frozenEnergy (pad r F) (nearEnergy v' o (f.D v') r)) F g := by
    have sms : 2*(4/fullGap t k)*weightedMass (farBank (f.D v') r F) v ≤ 1/2 := by
      rw [← floorEq]
      have mono := mul_le_mul_of_nonneg_left (massFar v') (by positivity : 0 ≤ 2*(4/(2*g)))
      have h : 2*(4/(2*g))*a ≤ 2*a*(18/g) := by
        have swap : 2*(4/(2*g))*a = 2*a*(2/g) := by field_simp; ring
        rw [swap]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) g0.le) (by positivity)
      exact mono.trans (h.trans (inverse_far_small ht hk.le))
    exact near_sep_of_full v' o (f.D v') (f.dIntervals v') (Dreal v')
      (fullCutRadius_two ht k) v0 (Real.exp_pos _) sms p.2
  refine ⟨nonempty,Fint,sep _ px,sep _ py,massFar _,massFar _,?_⟩
  let rat := fun b : ℝ => frozenEnergy (pad r F) (nearEnergy (z b) o (f.D (z b)) r)
  have dresp := f.dResponse.enlarge_paid fib.clear_ref
  by_cases out : Disjoint (ball i f.radius) F
  · have agree := vary_agree_of_outside o ω f.radius i (pad_misses out) x y
    refine ⟨⟨fun _ => 0,fun _ => by simp [out],?_⟩,?_⟩
    · intro u w _ same
      change rat x u-rat x w-(rat y u-rat y w) = (0:ℝ)-0
      simpa only [sub_zero] using sub_eq_zero.mpr (f.near_gaps_congr agree r u w same)
    · simp only [out,ite_true,weightedMass,Interaction.totalMass,Interaction.weight,Interaction.difference]
      have each (T : Region L) :
          (farBank (f.D (z x)) r F).term T = (farBank (f.D (z y)) r F).term T :=
        f.far_congr agree r T
      simp only [each,sub_self,norm_zero,mul_zero,Finset.sum_const_zero,le_refl]
  · refine ⟨⟨fun u => rat x u-rat y u,?_ , fun u w _ _ => by dsimp only [rat]; ring⟩,?_⟩
    · intro u
      rw [ite_eq_right out]
      have h := nearEnergy_secant dresp f.weight_nonneg ω i x y r (splice (pad r F) u 0) hx hy
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [(allowance_room ht hk.le).2])
        (abs_nonneg _))
    · rw [ite_eq_right out]
      have h := farBank_weighted_secant (f.D (z x)) (f.D (z y)) (f.dIndex _) (f.dIndex _) r F vle
      refine h.trans ((mul_le_mul_of_nonneg_left (dresp.secant ω i x y hx hy)
        (Real.exp_pos _).le).trans ?_)
      have exp1 : Real.exp (-(fullWeight t k-v)*r) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr vle)) (Nat.cast_nonneg _)
      have allowance1 : allowance t k ≤ 1 := (allowance_room ht hk.le).2.trans (by norm_num)
      have fee := mul_le_mul exp1 allowance1 (by unfold allowance; positivity) (by norm_num)
      simpa only [mul_assoc,one_mul] using mul_le_mul_of_nonneg_right fee (abs_nonneg (x-y))

/-- The full scheduled inverse satisfies the uniform generator secant
used by the next physical rotation. -/
theorem rotation_response (f : Family P γ t o L k)
    (ht : 10000000 ≤ Real.sqrt t) (hk : k < fullDepth t)
    (fib : TrialFiber f.reference paid f.old.mask (fullGap t k) (fullWindow t k) f.radius)
    (centers : 2*(f.radius:ℝ)+1 ≤ Real.exp (fullExponent t k/16)) :
    BankResponse o paid f.rotationBank (fullMiddleWeight t k)
      (Real.exp (fullExponent t k/8)) :=
  by
    have h := f.inverse_response ht hk fib
      (f.generator_measurable _ _ _ _ (f.selected_response fib).measurable_bank)
    have price := inverse_response_price ht hk.le centers (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
    exact ⟨h.measurable_bank, fun ω i x y hx hy =>
      (h.secant ω i x y hx hy).trans (mul_le_mul_of_nonneg_right price (abs_nonneg _))⟩

end ImbrieModel.Multiscale.FullVolume.Family
