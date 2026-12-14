import imbrie.GraphKeyCount

/-! # A uniform column bound on the block-free full-multiset branch -/

noncomputable section
open MBL Finset
namespace ImbrieModel.GraphRotation
open GraphMultisetCount GraphFloorResponse GraphReadWindowColumn GraphPivotReservation

private def slack (k : ℕ) : ℝ := (4/5:ℝ)^k
private def fee (k : ℕ) := 2*placements k*(Real.exp (-slack k*cut k)/(1-Real.exp (-slack k)))
private def loss (k : ℕ) := 2*slack k + fee k + Real.log 2 / cut k
private def base (k : ℕ) := 2 * Real.exp (∑ j ∈ range k, loss j)

private theorem cut_real (k : ℕ) : (15/8:ℝ)^k ≤ cut k := by
  have h := Nat.le_ceil ((15/8:ℚ)^k)
  have cast := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at cast
  exact cast

private theorem slack_pos (k : ℕ) : 0 < slack k := by dsimp [slack]; positivity
private theorem slack_le (k : ℕ) : slack k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
private theorem slack_sq (k : ℕ) : 1 ≤ slack k ^ 2 * cut k := by
  calc
    _ ≤ ((4/5:ℝ)^2*(15/8))^k := one_le_pow₀ (by norm_num)
    _ = slack k ^ 2 * (15/8:ℝ)^k := by rw [mul_pow,← pow_mul, Nat.mul_comm,pow_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (cut_real _) (sq_nonneg _)

private theorem fee_nonneg (k : ℕ) : 0 ≤ fee k := by
  have h : Real.exp (-slack k) < 1 := by
    simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr (slack_pos k))
  unfold fee placements
  positivity

/-- An exponential majorant for the placement fee. Eight powers of the
exponential argument absorb the number of allowed positions at scale k. -/
private theorem fee_majorant (k : ℕ) :
    fee k ≤ (68*(8:ℕ).factorial : ℝ) * ((10:ℝ)/(3/2)^8)^k := by
  let s := slack k
  have hs : 0 < s := slack_pos k
  have s1 : s ≤ 1 := slack_le k
  have denominator : 0 < 1-Real.exp (-s) := sub_pos.mpr (by
    simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hs))
  have den : (1-Real.exp (-s))⁻¹ ≤ 2/s := by
    rw [inv_le_comm₀ denominator (by positivity)]
    rw [inv_div,Real.exp_neg]
    have inv : (Real.exp s)⁻¹ ≤ (1+s)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp s])
    have half : s/2 ≤ 1-(1+s)⁻¹ := by
      rw [le_sub_comm, inv_le_comm₀ (by positivity) (by linarith)]
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [mul_nonneg hs.le (sub_nonneg.mpr s1)]
    linarith
  have arg : (3/2:ℝ)^k ≤ s*(cut k) := by
    calc
      _ = (4/5:ℝ)^k*(15/8:ℝ)^k := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (cut_real _) hs.le
  let u := s*(cut k)
  have up : 0 < u := lt_of_lt_of_le (by positivity) arg
  have expBound : Real.exp (-u) ≤ ((8:ℕ).factorial : ℝ) / ((3/2:ℝ)^k)^8 := by
    rw [Real.exp_neg,le_div_iff₀ (by positivity),inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
    have e := (div_le_iff₀ (by positivity : (0:ℝ) < (8:ℕ).factorial)).mp
      (Real.pow_div_factorial_le_exp u up.le 8)
    exact (pow_le_pow_left₀ (by positivity) arg 8).trans (by linarith)
  have places : placements k ≤ 17*(8:ℝ)^k := by
    dsimp [placements]
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n := k)]
  calc
    fee k = 2*placements k*(Real.exp (-u)*(1-Real.exp (-s))⁻¹) := by
      dsimp [fee,u,s]; rw [neg_mul,div_eq_mul_inv]
    _ ≤ 2*(17*(8:ℝ)^k)*((((8:ℕ).factorial : ℝ)/((3/2:ℝ)^k)^8)*(2/s)) := by
      gcongr
    _ = _ := by
      dsimp [s,slack]
      rw [← pow_mul (3/2:ℝ),Nat.mul_comm k 8,pow_mul,div_pow]
      field_simp
      ring_nf
      norm_num
      rw [← mul_pow,← mul_pow]
      norm_num

private theorem losses_summable : Summable loss := by
  have hs : Summable slack := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ratio : (10:ℝ)/(3/2)^8 < 1 := by norm_num
  have hf : Summable fee := Summable.of_nonneg_of_le fee_nonneg fee_majorant
    ((summable_geometric_of_lt_one (by positivity) ratio).mul_left _)
  have hc : Summable (fun k => Real.log 2 / (cut k : ℝ)) := by
    have log0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    apply Summable.of_nonneg_of_le (fun _ => by positivity)
      (f := fun k => Real.log 2 * (8/15:ℝ)^k)
    · intro k
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ log0
      simpa only [← inv_pow,inv_div] using inv_anti₀ (by positivity) (cut_real k)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact ((hs.mul_left 2).add hf).add hc

private theorem loss_nonneg (k : ℕ) : 0 ≤ loss k := by
  have hs := slack_pos k
  have h := fee_nonneg k
  have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  dsimp [loss]
  positivity

private theorem rooted_rate (L N k m : ℕ) (z : Fin L) :
    ((rooted L N k m z).card : ℝ) ≤ (base k)^m := by
  induction k generalizing m z with
  | zero =>
    have sub : rooted L N 0 m z ⊆ {z} := fun _ hi => mem_singleton.mpr (mem_rooted.mp hi).2.1
    have one : (rooted L N 0 m z).card ≤ 1 := (card_le_card sub).trans_eq (card_singleton z)
    exact (Nat.cast_le_one.mpr one).trans (one_le_pow₀ (by norm_num [base]))
  | succ k ih =>
    have rate : 2 ≤ base k := by
      have := Real.one_le_exp (sum_nonneg (fun j (_ : j ∈ range k) => loss_nonneg j))
      dsimp [base]; linarith
    have h := class_count_step (fun m => ((rooted L N k m z).card : ℝ))
      (fun m => ((rooted L N (k+1) m z).card : ℝ)) (K := 1) (by norm_num)
      (a := base k) (by linarith) (slack_pos k).le (fee_nonneg k) (cut_pos k)
      (fun n => by simpa using ih n z)
      (fun n => grow_of_sq (slack_pos k).le (cut_pos k) (slack_sq k))
      (rooted_step L N k rate (slack_pos k) ih z) m
    simpa [base, sum_range_succ, Real.exp_add, loss, mul_assoc] using h

/-- One constant for every volume, working arity, rotation, and root. -/
theorem uniform_rooted_count : ∃ D : ℝ, 1 ≤ D ∧ ∀ L N k m (z : Fin L),
    ((rooted L N k m z).card : ℝ) ≤ D^m := by
  refine ⟨2*Real.exp (∑' k, loss k), ?_, ?_⟩
  · have : 1 ≤ Real.exp (∑' k, loss k) := Real.one_le_exp (tsum_nonneg loss_nonneg)
    linarith
  · intro L N k m z
    apply (rooted_rate L N k m z).trans
    exact pow_le_pow_left₀ (by unfold base; positivity : 0 ≤ base k)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (losses_summable.sum_le_tsum _
        (fun j _ => loss_nonneg j))) (by norm_num)) _

private theorem same_installation {L N K m : ℕ} {a b : InstallKey L N}
    (ha : a ∈ degreeKeys L N K m) (hb : b ∈ degreeKeys L N K m) : a.1 = b.1 := by
  have bounds (c : InstallKey L N) (hc : c ∈ degreeKeys L N K m) :
      cut c.1 ≤ m ∧ m < cut (c.1+1) := by
    obtain ⟨mem,deg⟩ := mem_filter.mp hc
    rw [← deg]
    exact ⟨families_lower L N c.1 c.2,((mem_prefix ..).mp mem).2.1⟩
  obtain ⟨la,ua⟩ := bounds a ha
  obtain ⟨lb,ub⟩ := bounds b hb
  apply le_antisymm <;> by_contra! late
  · exact (not_le.mpr ub) ((monotone_nat_of_le_succ cut_mono late).trans la)
  · exact (not_le.mpr ua) ((monotone_nat_of_le_succ cut_mono late).trans lb)

/-- Count the entire installed prefix at a pivot. Each positive degree can
be installed in only one band. Its reference leaf lies in the pivot window. -/
theorem uniform_site_count : ∃ A : ℝ, 1 ≤ A ∧ ∀ L N K m (z : Fin L),
    ((siteKeys L N K m z).card : ℝ) ≤ A^m := by
  obtain ⟨D,hD,rootedBound⟩ := uniform_rooted_count
  refine ⟨96*D,by linarith,?_⟩
  intro L N K m z
  classical
  rcases (siteKeys L N K m z).eq_empty_or_nonempty with empty | ⟨a,ha⟩
  · rw [empty, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨ka,_⟩ := mem_filter.mp ha
  obtain ⟨stage,lab⟩ := a
  let catalog := (ball z (m^5)).biUnion (rooted L N stage m)
  let tag (i : (families L N stage).Label) : InstallKey L N := ⟨stage,i⟩
  have sub : siteKeys L N K m z ⊆ catalog.image tag := by
    rintro ⟨r,i⟩ hi
    obtain ⟨key,pivot⟩ := mem_filter.mp hi
    obtain rfl : r = stage := same_installation key ka
    have deg := (mem_filter.mp key).2
    have hz := supportSites_subset _ pivot
    have live : ((regions L N r).row i).Nonempty := ⟨z,hz⟩
    have anchorIn := (anchored_span i live).1
    let b : InstallKey L N := ⟨r,i⟩
    have left := region_span b z hz _ anchorIn
    have right := region_span b _ anchorIn z hz
    change keyDegree L N b = m at deg
    rw [deg] at left right
    apply mem_image.mpr
    exact ⟨i,mem_biUnion.mpr ⟨anchor L N r i,mem_filter.mpr ⟨mem_univ _,left,right⟩,
      mem_rooted.mpr ⟨deg,rfl,live⟩⟩,rfl⟩
  have card := (card_le_card sub).trans card_image_le
  have positive : 1 ≤ m := (prefix_degree L N K (mem_filter.mp ka).1).1.trans_eq (mem_filter.mp ka).2
  have width : (2*(m^5 : ℕ)+1 : ℝ) ≤ (96:ℝ)^m := by
    convert polynomial_width 1 m positive using 1 <;> norm_num
  calc
    _ ≤ (catalog.card : ℝ) := Nat.cast_le.mpr card
    _ ≤ (2*(m^5 : ℕ)+1 : ℝ)*D^m := (Nat.cast_le.mpr (card_biUnion_le
      (s := ball z (m^5)) (t := rooted L N stage m))).trans (by
        push_cast
        calc
          _ ≤ ∑ _i ∈ ball z (m^5), D^m := sum_le_sum fun i _ => rootedBound L N stage m i
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast MFI.card_ball_le z (m^5)) (by positivity))
    _ ≤ _ := (mul_le_mul_of_nonneg_right width (by positivity : 0 ≤ D^m)).trans_eq (mul_pow ..).symm

private theorem read_window {L N K m : ℕ} {a : InstallKey L N} (ha : a ∈ degreeKeys L N K m)
    {i z : Fin L} (hi : i ∈ supportSites a) (hz : z ∈ supportSites a) :
    |(i.val : ℤ)-z.val| ≤ ((24*m^5 : ℕ) : ℤ) := by
  have h := key_diameter a i z hi hz
  rw [(mem_filter.mp ha).2] at h
  omega

/-- Fixed before all parameters of a run. -/
def countBase : ℝ := Classical.choose uniform_site_count

theorem countBase_one_le : 1 ≤ countBase := (Classical.choose_spec uniform_site_count).1

/-- A single positive threshold suffices in every finite box and at every
rotation. The estimate uses only the first power of ε to select it. -/
theorem uniform_column_threshold : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ε ≤ 1 ∧ 1568*(22*countBase*ε^17) < 1/100 := by
  have h := countBase_one_le
  let c := 1568*(22*countBase)
  have pos : 0 < c := by dsimp [c]; linarith
  have big : 1 ≤ 100*c := by dsimp [c]; linarith
  refine ⟨1/(100*c), by positivity, ?_⟩
  intro ε he hε
  have small := hε.le.trans (one_div_le_one_div_of_le zero_lt_one big)
  rw [div_one] at small
  refine ⟨small,?_⟩
  have room := (lt_div_iff₀ (by positivity)).mp hε
  have power : ε^17 ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one he.le small (by decide : 1 ≤ 17)
  calc
    _ = c*ε^17 := by dsimp [c]; ring
    _ ≤ c*ε := mul_le_mul_of_nonneg_left power pos.le
    _ < _ := by linarith

theorem pivot_count (L N K m : ℕ) (z : Fin L) :
    ((siteKeys L N K m z).card : ℝ) ≤ countBase^m :=
  (Classical.choose_spec uniform_site_count).2 L N K m z

/-- Every extended gap on an in-box longitudinal field line has slope at
most three, uniformly in the box and snapshot. -/
theorem physical_gap_slope (L N k : ℕ) (γ ε : ℝ) (ω : Disorder) (o : ℤ) (z : Fin L)
    (he : 0 < ε) (small : ε ≤ 1) (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19)
    (room : 22*countBase*ε^17 ≤ 1/7) (s t : Config L) :
    let D := fun x => let E := (snapshot γ (Multiscale.vary ω (o+z.val) x) o L N
      (extended ε) k).energy
      E s - E t
    ContDiff ℝ 1 D ∧ ∀ x, |deriv D x| ≤ 3 := by
  apply snapshot_gap_slope γ ε ω o z N he small (zero_le_one.trans countBase_one_le) room seed k
    (fun m => siteKeys L N k m z) _ _ k le_rfl s t
  · exact fun _ _ ha miss => lineRow_deriv_of_notMem (fun h => miss (mem_filter.mpr ⟨ha,h⟩)) γ ε ω o
  · exact fun m => (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (pivot_count L N k m z)

/-- Kernel (V) for full multiset tests, on every finite snapshot. The
constant is chosen before the box, the working arity, the path, and the
number of rotations. The bound is global on the smooth extension. -/
theorem physical_column {L N K n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
      (γ ε : ℝ) (ω : Disorder) (o : ℤ) (z : Fin L)
      (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : κ → Finset (Fin n)) (stage : κ → ℕ) :
      (∀ u, stage u ≤ K) →
      (∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) → Function.Injective J →
      (∀ u v, J u ⊂ J v → stage u ≤ stage v) →
      0 < ε → ε ≤ 1 → (∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19) →
      let t := 22*countBase*ε^17
      let r := 1568*t
      let v := fun j => o+(sites j).val
      r < 1/100 →
      (o+z.val) ∈ onceVisited v \ overloadedWith v
        (kernel (cut K) (fun m => 24*m^5) t) (r/(1-r)) 32 →
      ∀ x, (∑ w, |deriv (treeRemainder γ ε ω o N z sites rows J stage w) x|) ≤ 198*(r/(1-r)) ∧
        198*(r/(1-r)) < 2 := by
  intro stages lam inj nested he small seed t r v room good x
  exact ⟨snapshot_column γ ε ω o N K z sites rows J stage stages lam inj nested he small seed
    (fun m => 24*m^5) (zero_le_one.trans countBase_one_le) (by norm_num : (1:ℝ) ≤ 1568)
    (fun m => pivot_count L N K m z) (fun _ _ ha _ hi hz => read_window ha hi hz)
    (fun m hm => by convert polynomial_width 24 m hm using 1 <;> norm_num) room good x, column_lt_two room⟩

end ImbrieModel.GraphRotation
