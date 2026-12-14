import imbrie.ext.bounded_mbl.ScaleBase
import imbrie.ext.bounded_mbl.SweepHistory
import imbrie.ext.weak_link.Cuts

/-! # The padded cores of the first physical elimination

A cut is a passing bond. Each nonsingleton component consists of a full run
of failed bonds. Its probability estimate includes both endpoint collars.
-/

open MBL MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL.Multiscale

variable {L : ℕ}

def failedMask (J Δ g : ℝ) (L : ℕ) (ω : Disorder) : Region L :=
  open Classical in Finset.univ.filter fun j => j.val+1 < L ∧
    ¬ passingCore J Δ ω 0 id (fun _ => 5) (fun _ => g) j

private def partition (F : Region L) := (WeakLink.exists_composition_of_cuts L
  (fun j => ∀ k ∈ F, k.val ≠ j)).choose

private theorem cuts (F : Region L) (j : ℕ) (hj : j+1<L) :
    (partition F).index ⟨j,by omega⟩ ≠ (partition F).index ⟨j+1,hj⟩ ↔ ∀ k ∈ F, k.val ≠ j :=
  (WeakLink.exists_composition_of_cuts L _).choose_spec.1 j hj

def runCores (F : Region L) : Hulls L :=
  let c := partition F
  (Finset.univ.filter fun b : Fin c.length => 2 ≤ c.blocksFun b).image (HeavyTail.blockSites c)

private theorem block_card (c : Composition L) (b : Fin c.length) :
    (HeavyTail.blockSites c b).card = c.blocksFun b := by
  have eq : HeavyTail.blockSites c b = Finset.univ.map (c.embedding b).toEmbedding := by
    ext i
    simp only [HeavyTail.blockSites, Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    rw [eq_comm,← c.mem_range_embedding_iff']
    rfl
  simp [eq]

theorem run_geometry (F : Region L) : CoreGeometry (runCores F) 2 := by
  constructor
  · rintro _ hm
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
    rw [block_card]; exact (Finset.mem_filter.mp hb).2
  · rintro _ hm i hi j hj t ht
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hm
    simp only [HeavyTail.blockSites,Finset.mem_filter,Finset.mem_univ,true_and,
      HeavyTail.index_eq_iff] at hi hj ⊢
    exact ⟨hi.1.trans (Finset.mem_Icc.mp ht).1,lt_of_le_of_lt (Finset.mem_Icc.mp ht).2 hj.2⟩
  · rintro _ hm _ hn ne
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.disjoint_left.mpr fun _ hi hj => ne (congrArg _
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

theorem failed_pair_covered (F : Region L) (j : Fin L) (hj : j ∈ F) (next : j.val+1<L) :
    ∃ I ∈ runCores F, ({j,⟨j.val+1,next⟩} : Region L) ⊆ I := by
  let c := partition F
  let t : Fin L := ⟨j.val+1,next⟩
  let b := c.index j
  have same : c.index t=b := by
    by_contra ne
    exact (cuts F j next).mp (Ne.symm ne) j hj rfl
  have h1 := (HeavyTail.index_eq_iff c b j).mp rfl
  have h2 := (HeavyTail.index_eq_iff c b t).mp same
  refine ⟨HeavyTail.blockSites c b, Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by change 2 ≤ c.blocksFun b; dsimp [t] at h2; omega⟩,rfl⟩,?_⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  · obtain rfl := Finset.mem_singleton.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩

def mark (J Δ g : ℝ) (L : ℕ) (S : Finset ℕ) : Set Disorder :=
  {ω | ∀ k ∈ S, ∃ j ∈ failedMask J Δ g L ω, j.val=k}

def firstBondRate := 1/(256*Real.exp 80)

def firstGap (ν C : ℝ) := (firstBondRate^13/(1+|C|)^13)^ν⁻¹

theorem firstGap_pos (ν C : ℝ) : 0 < firstGap ν C := by unfold firstGap firstBondRate; positivity

/-- Only the clipped first-sweep boxes at one resolution enter the footprint law. -/
def FirstBoxBound (J Δ g : ℝ) : Prop :=
  ∀ (o m : ℕ), m ≤ 13 →
    law {ω | ¬ BoxSep J Δ ω o m g} ≤ ENNReal.ofReal (firstBondRate^13)

theorem firstBoxBound_of_lla {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν) :
    FirstBoxBound J Δ (firstGap ν C) := by
  intro o m size
  apply (lla o m _ (firstGap_pos ν C)).trans (ENNReal.ofReal_le_ofReal _)
  have power : C^m ≤ (1+|C|)^13 :=
      (le_abs_self _).trans (by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg C)
        (by linarith : |C| ≤ 1+|C|) _).trans (pow_le_pow_right₀ (by linarith [abs_nonneg C]) size))
  rw [show (firstGap ν C)^ν=firstBondRate^13/(1+|C|)^13 from Real.rpow_inv_rpow (by unfold firstBondRate; positivity) hν.ne']
  exact (mul_le_mul_of_nonneg_left power (by unfold firstBondRate; positivity)).trans_eq (by field_simp)

theorem mark_law_of_box_bound {J Δ g : ℝ} (boxes : FirstBoxBound J Δ g)
    (S : Finset ℕ) : law (mark J Δ g L S) ≤ ENNReal.ofReal firstBondRate ^ S.card := by
  classical
  obtain ⟨F,sub,sz,color⟩ := largest_color 13 (by decide) S
  let o (a : F) := a.val-6
  let m (a : F) := min L (a.val+7)-o a
  have dis : Function.Injective (fun p : (a : F) × Fin (m a) => o p.1+p.2.val) := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    have hc := color a a.property b b.property
    have hi := i.isLt
    have hj := j.isLt
    dsimp [o,m] at hi hj eq
    obtain rfl := Subtype.ext (show a.val=b.val by omega)
    obtain rfl := Fin.ext (show i.val=j.val by omega)
    rfl
  have incl : mark J Δ g L S ⊆
      {ω | ∀ a ∈ (Finset.univ : Finset F), ¬BoxSep J Δ ω (o a) (m a) g} := by
    intro ω hw a _
    obtain ⟨j,hj,eq⟩ := hw a (sub a.property)
    have bad := (Finset.mem_filter.mp hj).2.2
    simpa [passingCore,residualStart,residualLength,eq,o,m] using bad
  have hr : 0 ≤ firstBondRate := by unfold firstBondRate; positivity
  have one : ENNReal.ofReal firstBondRate ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (by positivity : 0<256*Real.exp 80)).mpr
    linarith [Real.add_one_le_exp (80:ℝ)]
  refine (measure_mono incl).trans ?_
  rw [law_disjoint_box_failures o m dis]
  calc
    _ ≤ ∏ _a ∈ (Finset.univ : Finset F), (ENNReal.ofReal firstBondRate)^13 := by
      apply Finset.prod_le_prod; intro a _
      rw [← ENNReal.ofReal_pow hr]
      exact boxes (o a) (m a) (by dsimp [m,o]; omega)
    _ = (ENNReal.ofReal firstBondRate)^(13*F.card) := by simp [pow_mul]
    _ ≤ _ := pow_le_pow_of_le_one (bot_le : 0 ≤ ENNReal.ofReal firstBondRate) one sz

theorem mark_law {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν)
    (S : Finset ℕ) : law (mark J Δ (firstGap ν C) L S) ≤ ENNReal.ofReal firstBondRate ^ S.card :=
  mark_law_of_box_bound (firstBoxBound_of_lla lla hν) S

theorem measurable_mask_property (J Δ g : ℝ) (P : Region L → Prop) :
    MeasurableSet {ω | P (failedMask J Δ g L ω)} := by
  classical
  have entry (k : Fin L) : MeasurableSet {ω | k ∈ failedMask J Δ g L ω} := by
    by_cases hj : k.val+1 < L
    · simpa [failedMask,hj,passingCore] using measurable_not_boxSep J Δ g
        (residualStart k 5) (residualLength k 5)
    · simp [failedMask,hj]
  have fib (F : Region L) : MeasurableSet {ω | failedMask J Δ g L ω = F} := by
    have eq : {ω | failedMask J Δ g L ω = F} =
        ⋂ j : Fin L, {ω | j ∈ failedMask J Δ g L ω ↔ j ∈ F} := by ext; simp [Finset.ext_iff]
    rw [eq]; apply MeasurableSet.iInter; intro j
    by_cases hj : j ∈ F
    · simpa [hj] using entry j
    · simp only [hj,iff_false]; exact (entry j).compl
  let good := Finset.univ.filter P
  have eq : {ω | P (failedMask J Δ g L ω)} =
      ⋃ F ∈ good, {ω | failedMask J Δ g L ω = F} := by ext; simp [good]
  rw [eq]; exact MeasurableSet.biUnion good.countable_toSet fun F _ => fib F

private def placements (i n : ℕ) := Finset.Icc (i-4*n) (i+4*n)

private theorem witness {J Δ g M : ℝ} {i : Fin L} {ω : Disorder}
    (bad : ω ∈ hullEvent (geometricSchedule J) (fun w => runCores (failedMask J Δ g L w)) i M) :
    ∃ m : ℕ, M < 2*Real.exp (4*((m:ℝ)+2)) ∧
      ∃ a ∈ placements i (m+1), ω ∈ mark J Δ g L (Finset.Ico a (a+(m+1))) := by
  obtain ⟨_,mem,⟨j,hj,near⟩,price⟩ := bad
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp mem
  let F := failedMask J Δ g L ω
  let c := partition F
  let n := c.blocksFun b
  let a := c.sizeUpTo b
  have large : 2 ≤ n := (Finset.mem_filter.mp hb).2
  have jmem : a ≤ j.val ∧ j.val<a+n := (HeavyTail.index_eq_iff c b j).mp (Finset.mem_filter.mp hj).2
  have right : a+n ≤ L := by
    dsimp [a,n]; rw [← c.sizeUpTo_succ']; exact c.sizeUpTo_le _
  have card : (HeavyTail.blockSites c b).card = n := block_card c b
  change i ∈ ball j (HeavyTail.blockSites c b).card at near
  rw [card] at near
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near
  refine ⟨n-2,?_,a,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  · change M < 2*(geometricSchedule J).weight (4*(HeavyTail.blockSites c b).card) at price
    rw [card] at price
    have eq : ((n-2:ℕ):ℝ)+2=n := by exact_mod_cast (show n-2+2=n by omega)
    simpa [Schedule.weight,geometricSchedule,eq] using price
  · intro k hk
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
    have hkL : k+1<L := by omega
    have left := (HeavyTail.index_eq_iff c b (⟨k,by omega⟩ : Fin L)).mpr
      (show a ≤ k ∧ k < a+n by omega)
    have next := (HeavyTail.index_eq_iff c b (⟨k+1,hkL⟩ : Fin L)).mpr
      (show a ≤ k+1 ∧ k+1 < a+n by omega)
    by_contra! miss
    exact (cuts F k hkL).mpr miss (left.trans next.symm)

private theorem size_price (M : ℝ) (hm : 0<M) (i m : ℕ)
    (hit : M < 2*Real.exp (4*((m:ℝ)+2))) :
    ((placements i (m+1)).card:ℝ)*firstBondRate^(m+1) ≤ (1/(8*M))*(1/2)^m := by
  have count : (placements i (m+1)).card ≤ 9^(m+1) := by
    have geom (n : ℕ) : 8*n+1 ≤ 9^n := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    unfold placements; rw [Nat.card_Icc]; exact le_trans (by omega) (geom _)
  have nn : 0 ≤ firstBondRate := by unfold firstBondRate; positivity
  have fee : M ≤ 2*(Real.exp 8)^(m+1) := by
    rw [← Real.exp_nat_mul]
    apply hit.le.trans; apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr; push_cast; linarith
  have geom : 9*Real.exp 8*firstBondRate ≤ 9/256 := by
    unfold firstBondRate; rw [mul_one_div]; apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [Real.exp_le_exp.mpr (by norm_num : (8:ℝ)≤80)]
  rw [show 1/(8*M)*(1/2:ℝ)^m = ((1/8)*(1/2)^m)/M by ring]
  apply (le_div_iff₀ hm).mpr
  calc
    _ ≤ (9:ℝ)^(m+1)*firstBondRate^(m+1)*(2*(Real.exp 8)^(m+1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (pow_nonneg nn _))
        fee hm.le (by positivity)
    _ = 2*(9*Real.exp 8*firstBondRate)^(m+1) := by rw [mul_pow,mul_pow]; ring
    _ ≤ 2*(9/256:ℝ)^(m+1) := by gcongr
    _ ≤ _ := by
      rw [pow_succ]
      nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/256)
        (by norm_num : (9:ℝ)/256 ≤ 1/2) m, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) m]

/-- The run estimate includes the full collar around the marked site. -/
theorem run_hulls_of_box_bound {J Δ g : ℝ} (boxes : FirstBoxBound J Δ g) (i : Fin L)
    (M : ℝ) (hm : 1≤M) :
    law (hullEvent (geometricSchedule J) (fun ω => runCores (failedMask J Δ g L ω)) i M)
      ≤ ENNReal.ofReal ((1/4)*M^(-(1:ℝ))) := by
  classical
  let events (m : ℕ) := if M < 2*Real.exp (4*((m:ℝ)+2)) then
    ⋃ a ∈ placements i (m+1), mark J Δ g L (Finset.Ico a (a+(m+1))) else ∅
  have sub : hullEvent (geometricSchedule J) (fun ω => runCores (failedMask J Δ g L ω)) i M
      ⊆ ⋃ m, events m := by
    intro ω hw
    obtain ⟨m,hit,a,mem,bad⟩ := witness hw
    exact Set.mem_iUnion.mpr ⟨m,by simpa only [events,ite_eq_left hit,Set.mem_iUnion] using
      (show ∃ a, ∃ _ : a ∈ placements i (m+1), ω ∈ mark J Δ g L
        (Finset.Ico a (a+(m+1))) from ⟨a,mem,bad⟩)⟩
  have pos : 0<M := by linarith
  have each (m : ℕ) : law (events m) ≤ ENNReal.ofReal (1/(8*M))*(2⁻¹:ℝ≥0∞)^m := by
    by_cases hit : M < 2*Real.exp (4*((m:ℝ)+2))
    · simp only [events,ite_eq_left hit]
      apply (measure_biUnion_finset_le ..).trans
      calc
        _ ≤ ∑ _a ∈ placements i (m+1), ENNReal.ofReal firstBondRate^(m+1) := by
          apply Finset.sum_le_sum; intro a _
          simpa using (mark_law_of_box_bound (L := L) boxes (Finset.Ico a (a+(m+1))))
        _ = ENNReal.ofReal (((placements i (m+1)).card:ℝ)*firstBondRate^(m+1)) := by
          simp [nsmul_eq_mul,ENNReal.ofReal_mul,ENNReal.ofReal_pow (show 0≤firstBondRate by unfold firstBondRate; positivity)]
        _ ≤ _ := by
          apply (ENNReal.ofReal_le_ofReal (size_price M pos i m hit)).trans_eq
          rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
          norm_num [ENNReal.ofReal_div_of_pos]
    · simp [events,hit]
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum each).trans_eq ?_))
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,Real.rpow_neg_one,
    ← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem LLA_run_hulls {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν) (i : Fin L)
    (M : ℝ) (hm : 1≤M) :
    law (hullEvent (geometricSchedule J) (fun ω => runCores (failedMask J Δ (firstGap ν C) L ω)) i M)
      ≤ ENNReal.ofReal ((1/4)*M^(-(1:ℝ))) :=
  run_hulls_of_box_bound (firstBoxBound_of_lla lla hν) i M hm

/-- Pay the windows actually read by failed tests as well as their fused
physical cores. These windows may extend outside both ends of a run. -/
def firstFootprints (F : Region L) := runCores F ∪ F.image (fun j => ball j 6)

theorem first_footprint_intervals (F : Region L) :
    ∀ I ∈ firstFootprints F, ∀ j ∈ I, ∀ k ∈ I, Finset.Icc j k ⊆ I := by
  intro I h
  rcases Finset.mem_union.mp h with core | win
  · exact (run_geometry F).intervals I core
  · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp win
    intro j hj k hk t ht
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ht
    simp [ball] at hj hk ⊢; omega

/-- A smaller physical threshold retests the same box, including when it was
selected by failure at the first threshold. -/
theorem failedMask_mono (J Δ : ℝ) {d g : ℝ} (h : d ≤ g) (ω : Disorder) :
    failedMask J Δ d L ω ⊆ failedMask J Δ g L ω := by
  classical
  intro j hj
  obtain ⟨valid,bad⟩ := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid,fun pass =>
    bad (fun s t ne => h.trans (pass s t ne))⟩

/-- On a clear two-point fiber every hard decision agrees. A test that
actually reads the pivot would charge its window at the failing endpoint. -/
theorem retestMask_eq_on_clear (J Δ g : ℝ) {d : ℝ} (smaller : d≤g) (i : Fin L) (ω : Disorder) (x y : ℝ)
    (hx : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val x)), ¬NearHull i I)
    (hy : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val y)), ¬NearHull i I) :
    failedMask J Δ d L (Function.update ω i.val x)=failedMask J Δ d L (Function.update ω i.val y) := by
  classical
  ext j
  by_cases inside : i ∈ ball j 6
  · have off (z : ℝ) (clear : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val z)),
        ¬NearHull i I) : j ∉ failedMask J Δ d L (Function.update ω i.val z) := fun hj =>
      clear _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,failedMask_mono J Δ smaller _ hj,rfl⟩)) ⟨i,inside,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_add_right ..,Nat.le_add_right ..⟩⟩
    simp [off x hx,off y hy]
  · let o := residualStart j 5
    let m := residualLength j 5
    have far (t : Fin m) : o+t.val ≠ i.val := by
      have ht := t.isLt
      simp [ball] at inside
      dsimp [m,residualLength,residualStart] at ht
      dsimp [o,residualStart]; omega
    have he : boxHam J Δ (Function.update ω i.val x) o m = boxHam J Δ (Function.update ω i.val y) o m := by
      unfold boxHam chainHam; apply Finset.sum_congr rfl; intro t _
      simp [Function.update_of_ne (far t)]
    have same : BoxSep J Δ (Function.update ω i.val x) o m d ↔ BoxSep J Δ (Function.update ω i.val y) o m d := by
      unfold BoxSep boxEig; simp_rw [he]
    simpa only [failedMask,Finset.mem_filter,Finset.mem_univ,true_and,passingCore,id_eq,zero_add]
      using and_congr_right (a := j.val+1<L) (fun _ => not_congr same)

theorem failedMask_eq_on_clear (J Δ g : ℝ) (i : Fin L) (ω : Disorder) (x y : ℝ)
    (hx : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val x)), ¬NearHull i I)
    (hy : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val y)), ¬NearHull i I) :
    failedMask J Δ g L (Function.update ω i.val x)=failedMask J Δ g L (Function.update ω i.val y) := retestMask_eq_on_clear J Δ g le_rfl i ω x y hx hy

/-- Radius-six windows alone fit the scale-two footprint budget. -/
theorem dimer_window_law_of_box_bound {J Δ g d : ℝ} (boxes : FirstBoxBound J Δ g)
    (hd : d≤g) (i : Fin L) (M : ℝ) (hm : 1≤M) :
    law (hullEvent (geometricSchedule J) (fun ω => (failedMask J Δ d L ω).image (fun j => ball j 6)) i M)
      ≤ ENNReal.ofReal ((1/8)*M^(-(1:ℝ))) := by
  classical
  let F := failedMask J Δ g L
  let W := fun ω => (F ω).image (fun j => ball j 6)
  have incl : hullEvent (geometricSchedule J) (fun ω => (failedMask J Δ d L ω).image (fun j => ball j 6)) i M ⊆
      hullEvent (geometricSchedule J) W i M := by
    rintro ω ⟨I,hI,near,big⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hI
    exact ⟨_,Finset.mem_image.mpr ⟨j,failedMask_mono J Δ hd ω hj,rfl⟩,near,big⟩
  apply (measure_mono incl).trans
  have each (j : Fin L) : law {ω | j ∈ F ω} ≤ ENNReal.ofReal (firstBondRate^13) := by
    have short : residualLength j 5 ≤ 13 := by unfold residualLength residualStart; omega
    apply (measure_mono (t := {ω | ¬BoxSep J Δ ω (residualStart j 5) (residualLength j 5) g}) _).trans
      (boxes _ _ short)
    intro ω hw
    change j ∈ failedMask J Δ g L ω at hw
    simpa [passingCore] using (Finset.mem_filter.mp hw).2.2
  have cover : hullEvent (geometricSchedule J) W i M ⊆
      {ω | M < 2*Real.exp 52 ∧ ω ∈ ⋃ j ∈ ball i 19, {w | j ∈ F w}} := by
    rintro ω ⟨_,mem,near,big⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    have sz : (ball j 6).card ≤ 13 := MFI.card_ball_le j 6
    obtain ⟨t,hw,ht⟩ := near
    refine ⟨big.trans_le ?_,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨?_,hj⟩⟩⟩
    · simp only [Schedule.weight,geometricSchedule,div_one,Real.rpow_one,Nat.cast_mul,Nat.cast_ofNat]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      exact_mod_cast (show 4*(ball j 6).card ≤ 52 by omega)
    · have ht' := (Finset.mem_filter.mp ht).2
      have hw' := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩
  apply (measure_mono cover).trans
  by_cases price : M < 2*Real.exp 52
  · simp only [price,true_and,Set.ofPred_mem_eq]
    apply (measure_biUnion_finset_le ..).trans
    calc
      _ ≤ ∑ _j ∈ ball i 19, ENNReal.ofReal (firstBondRate^13) := Finset.sum_le_sum fun j _ => each j
      _ = ENNReal.ofReal (((ball i 19).card:ℝ)*firstBondRate^13) := by simp [nsmul_eq_mul,ENNReal.ofReal_mul]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_neg_one,← div_eq_mul_inv]
        apply (le_div_iff₀ (by linarith : 0<M)).mpr
        have sz : ((ball i 19).card:ℝ) ≤ 39 := by exact_mod_cast MFI.card_ball_le i 19
        have nn : 0 ≤ firstBondRate^13 := by unfold firstBondRate; positivity
        have major := mul_le_mul (mul_le_mul_of_nonneg_right sz nn) price.le (by linarith : 0≤M)
          (mul_nonneg (by norm_num) nn)
        apply major.trans
        unfold firstBondRate; rw [div_pow,mul_pow,← Real.exp_nat_mul]
        norm_num only [Nat.cast_ofNat,one_pow]
        have order : Real.exp 52 ≤ Real.exp 1040 := Real.exp_le_exp.mpr (by norm_num)
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
        field_simp
        linarith only [order,Real.exp_pos (1040:ℝ)]
  · simp [price]

theorem dimer_window_law {J Δ ν C d : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν)
    (hd : d≤firstGap ν C) (i : Fin L) (M : ℝ) (hm : 1≤M) :
    law (hullEvent (geometricSchedule J) (fun ω => (failedMask J Δ d L ω).image (fun j => ball j 6)) i M)
      ≤ ENNReal.ofReal ((1/8)*M^(-(1:ℝ))) :=
  dimer_window_law_of_box_bound (firstBoxBound_of_lla lla hν) hd i M hm

theorem first_footprint_law_of_box_bound {J Δ g : ℝ} (boxes : FirstBoxBound J Δ g) (i : Fin L)
    (M : ℝ) (hm : 1≤M) :
    law (hullEvent (geometricSchedule J) (fun ω => firstFootprints (failedMask J Δ g L ω)) i M)
      ≤ ENNReal.ofReal ((1/2)*M^(-(1:ℝ))) := by
  classical
  let F := failedMask J Δ g L
  let W := fun ω => (F ω).image (fun j => ball j 6)
  have sub : hullEvent (geometricSchedule J) (fun ω => firstFootprints (F ω)) i M ⊆
      hullEvent (geometricSchedule J) (fun ω => runCores (F ω)) i M ∪
      hullEvent (geometricSchedule J) W i M := by
    rintro ω ⟨I,mem,near,big⟩; rcases Finset.mem_union.mp mem with old | win
    · exact Or.inl ⟨I,old,near,big⟩
    · exact Or.inr ⟨I,win,near,big⟩
  have wl : law (hullEvent (geometricSchedule J) W i M) ≤ ENNReal.ofReal ((1/4)*M^(-(1:ℝ))) :=
    (dimer_window_law_of_box_bound boxes le_rfl i M hm).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by linarith) _)))
  apply (measure_mono sub).trans ((measure_union_le ..).trans ((add_le_add (run_hulls_of_box_bound boxes i M hm) wl).trans_eq _))
  rw [← ENNReal.ofReal_add (by positivity [Real.rpow_nonneg (by linarith : 0≤M) (-1)])
    (by positivity [Real.rpow_nonneg (by linarith : 0≤M) (-1)])]
  congr 1; ring

theorem first_footprint_law {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν) (i : Fin L)
    (M : ℝ) (hm : 1≤M) :
    law (hullEvent (geometricSchedule J) (fun ω => firstFootprints (failedMask J Δ (firstGap ν C) L ω)) i M)
      ≤ ENNReal.ofReal ((1/2)*M^(-(1:ℝ))) :=
  first_footprint_law_of_box_bound (firstBoxBound_of_lla lla hν) i M hm

end BoundedMBL.Multiscale
