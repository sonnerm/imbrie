import imbrie.AFCountLocal
import imbrie.AEConstants

noncomputable section
open MBL
open scoped Classical
namespace ImbrieModel.AFCountInduct
open CrowdedRun Prefix Prefix.Inventory Birth.Geometry AFCountLocal AFCount
variable {d : Setup} {L : ℕ} {b : Bool}

def coeff (I : Ival) (u : Disorder) (w : ℕ) (xs : List (Occ d L b)) : ℝ :=
  tally xs fun x => if (x.term u).visit ≤ I ∧ (x.term u).degree = w then |x.α| else 0

def depth (u : Disorder) (xs : List (Occ d L b)) : ℕ := (xs.map fun x => (x.term u).degree+1).sum

theorem lt_depth {u : Disorder} {x : Occ d L b} {xs : List (Occ d L b)} (hx : x ∈ xs) :
    (x.term u).degree < depth u xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    change _ < (y.term u).degree+1+depth u ys
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h
      omega

theorem coeff_nonneg (I : Ival) (u : Disorder) (w : ℕ) (xs : List (Occ d L b)) : 0 ≤ coeff I u w xs := by
  unfold coeff tally
  apply List.sum_nonneg
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  split <;> positivity

theorem regroup (I : Ival) (u : Disorder) (xs : List (Occ d L b)) (N : ℕ) (r : ℝ)
    (hN : ∀ x ∈ xs, (x.term u).degree < N) :
    mass I r u xs = ∑ j ∈ Finset.range N, coeff I u j xs * r^j := by
  induction xs with
  | nil => simp [AFCountLocal.mass,coeff,tally]
  | cons x xs ih =>
    have hx := hN x List.mem_cons_self
    have ht := ih (fun y hy => hN y (List.mem_cons_of_mem x hy))
    have cons_eq (j : ℕ) : coeff I u j (x::xs) =
        (if (x.term u).visit ≤ I ∧ (x.term u).degree = j then |x.α| else 0) + coeff I u j xs := rfl
    simp_rw [cons_eq,add_mul,Finset.sum_add_distrib]
    change inside I r u x + mass I r u xs = _
    rw [ht]
    congr 1
    by_cases hi : (x.term u).visit ≤ I
    · simp [inside,hi,ite_mul,Finset.mem_range.mpr hx]
    · simp [inside,hi]

theorem interval_count (I : Ival) (u : Disorder) (xs : List (Occ d L b)) (w : ℕ) :
    coeff I u w xs ≤ ∑ z ∈ I.sites, AFCount.symbolicMass xs u w z := by
  induction xs with
  | nil => simp [coeff,tally,AFCount.symbolicMass]
  | cons x xs ih =>
    let f := fun z : ℤ => if (x.term u).degree = w ∧ (x.term u).visit.Mem z then |x.α| else 0
    have cons_eq (z : ℤ) : AFCount.symbolicMass (x::xs) u w z = f z + AFCount.symbolicMass xs u w z := rfl
    simp_rw [cons_eq,Finset.sum_add_distrib]
    change (if (x.term u).visit ≤ I ∧ (x.term u).degree = w then _ else 0) + _ ≤ _
    apply add_le_add _ ih
    have pos (z : ℤ) : 0 ≤ f z := by dsimp [f]; split <;> simp
    split
    next h =>
      let z := (x.term u).visit.lo
      have mem : (x.term u).visit.Mem z := ⟨le_rfl, by simp [z,Ival.hi]⟩
      have hi : z ∈ I.sites := Finset.mem_Icc.mpr ⟨h.1.1,mem.2.trans h.1.2⟩
      simpa [f,mem,h.2] using Finset.single_le_sum (f := f) (fun i _ => pos i) hi
    next => exact Finset.sum_nonneg (fun i _ => pos i)

theorem interval_size (I : Ival) : I.sites.card = I.len := by
  simp only [Ival.sites, Ival.hi, Ival.len, Int.card_Icc]
  omega

theorem coeff_bound (I : Ival) (u : Disorder) (xs : List (Occ d L b)) {D : ℝ}
    (h : ∀ z w, AFCount.symbolicMass xs u w z ≤ D^w) (w : ℕ) :
    coeff I u w xs ≤ I.len * D^w := by
  apply (interval_count I u xs w).trans
  apply (Finset.sum_le_sum (fun z hz => h z w)).trans_eq
  simp [interval_size]

/-- A uniform through-site exponential inventory controls local generating mass
at half its inverse radius. -/
theorem mass_half (I : Ival) (u : Disorder) (xs : List (Occ d L b)) {D : ℝ} (hD : 0 < D)
    (h : ∀ z w, AFCount.symbolicMass xs u w z ≤ D^w) :
    AFCountLocal.mass I ((1/2)/D) u xs ≤ 2 * I.len := by
  rw [regroup I u xs (depth u xs) _ (fun _ hx => lt_depth hx)]
  calc
    _ ≤ ∑ j ∈ Finset.range (depth u xs), (I.len:ℝ) * (1/2:ℝ)^j := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := mul_le_mul_of_nonneg_right (coeff_bound I u xs h j)
        (pow_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hD.le) j)
      apply hh.trans_eq
      rw [div_pow]
      field_simp
    _ ≤ 2 * I.len := by
      rw [← Finset.mul_sum]
      have hg := AEConstants.grade_tail (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1) 0 (depth u xs)
      simp only [pow_zero, one_div] at hg
      have := mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ I.len by positivity)
      norm_num at this ⊢
      nlinarith

theorem through_extract (xs : List (Occ d L b)) (u : Disorder) (w : ℕ) (z : ℤ)
    {r : ℝ} (hr : 0 ≤ r)
    (short : ∀ x ∈ xs, Short (x.term u)) :
    AFCount.symbolicMass xs u w z * r^w ≤ AFCountLocal.mass ((Ival.point z).pad w) r u xs := by
  unfold AFCount.symbolicMass AFCountLocal.mass
  rw [← tally_mul_right]
  apply tally_le
  intro x hx
  by_cases h : (x.term u).degree = w ∧ (x.term u).visit.Mem z
  · have bound := visit_in_pad (x.term u).visit z w (h.1 ▸ short x hx) h.2
    simp [inside, h, bound]
  · simp [h]
    exact inside_nonneg _ hr u x

/-- Sources of a generic prefix step, localized at any positive radius. -/
theorem inputs_mass (I : Ival) (r : ℝ) (u : Disorder) (j : ℕ) (s : Producer.Bank d L) (hr : 0 ≤ r) :
    let i := Producer.inputs u j s
    AFCountLocal.mass I r u i.gs ≤ 2 * |d.C / d.n.τ0| * AFCountLocal.mass I r u s.regular ∧
    AFCountLocal.mass I r u i.off ≤ 2 * AFCountLocal.mass I r u s.regular ∧
    AFCountLocal.mass I r u (i.diagonal ++ i.carry) ≤
      AFCountLocal.mass I r u s.diagonal + 3 * AFCountLocal.mass I r u s.regular := by
  let chosen := s.regular.filter fun x => Prefix.select j (x.term u)
  let carry := s.regular.filter fun x => !Prefix.select j (x.term u)
  have hc := filter_mass I r u s.regular (fun x => Prefix.select j (x.term u)) hr
  have hk := filter_mass I r u s.regular (fun x => !Prefix.select j (x.term u)) hr
  have ho := (split_mass I r u chosen true j hr).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hd := (split_mass I r u chosen false j hr).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  constructor
  · change AFCountLocal.mass I r u ((chosen.map (fun x => x.split true j)).map (fun x => x.inv j)) ≤ _
    rw [inverse_mass]
    have := mul_le_mul_of_nonneg_left ho (abs_nonneg (d.C / d.n.τ0))
    nlinarith
  constructor
  · exact ho
  · change AFCountLocal.mass I r u ((s.diagonal ++ chosen.map (fun x => x.split false j)) ++ carry) ≤ _
    simp only [AFCountLocal.mass,tally,List.map_append,List.sum_append]
    change AFCountLocal.mass I r u s.diagonal + AFCountLocal.mass I r u (chosen.map (fun x => x.split false j)) +
      AFCountLocal.mass I r u carry ≤ AFCountLocal.mass I r u s.diagonal + 3 * AFCountLocal.mass I r u s.regular
    linarith

theorem correction_half_sum (I : Ival) (u : Disorder) (j : ℕ) (s : Producer.Bank d L)
    {D : ℝ} (hD : 0 < D)
    (hr : ∀ z w, AFCount.symbolicMass s.regular u w z ≤ D^w)
    (hd : ∀ z w, AFCount.symbolicMass s.diagonal u w z ≤ D^w) :
    let i := Producer.inputs u j s
    let r := (1/2)/D
    Summable (fun m => AFCountLocal.mass I r u (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry) m)) ∧
      (∑' m, AFCountLocal.mass I r u (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry) m)) ≤
        Real.exp (8 * |d.C / d.n.τ0| * I.len) * (12 * I.len) := by
  intro i r
  have rr : 0 ≤ r := div_nonneg (by norm_num) hD.le
  have hh := correction_sum I r u j i.gs i.off (i.diagonal ++ i.carry) rr
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hm := inputs_mass I r u j s rr
  have hreg := mass_half I u s.regular hD hr
  have hdiag := mass_half I u s.diagonal hD hd
  have hn : 0 ≤ (I.len:ℝ) := by positivity
  have hg : 2 * AFCountLocal.mass I r u i.gs ≤ 8 * |d.C / d.n.τ0| * I.len := by
    have h := mul_le_mul_of_nonneg_left hreg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg (d.C / d.n.τ0)))
    nlinarith [hm.1]
  have hs : AFCountLocal.mass I r u i.off + AFCountLocal.mass I r u (i.diagonal ++ i.carry) ≤ 12 * I.len := by
    linarith [hm.2.1, hm.2.2]
  exact mul_le_mul (Real.exp_le_exp.mpr hg) hs
    (add_nonneg (mass_nonneg I rr u _) (mass_nonneg I rr u _)) (Real.exp_pos _).le

theorem inputs_short (u : Disorder) (j : ℕ) (s : Producer.Bank d L)
    (hr : ∀ x ∈ s.regular, Short (x.term u)) (hd : ∀ x ∈ s.diagonal, Short (x.term u)) :
    let i := Producer.inputs u j s
    (∀ g ∈ i.gs, Short (g.term u)) ∧ (∀ x ∈ i.off, Short (x.term u)) ∧
      (∀ x ∈ i.diagonal ++ i.carry, Short (x.term u)) := by
  intro i
  have splitshort (x : Occ d L false) (off : Bool) (hx : Short (x.term u)) :
      Short ((x.split off j).term u) := by
    cases off <;> simpa [Short, Occ.split, Prefix.diagonalPart, Prefix.offPart, Prefix.scale] using hx
  have hoff : ∀ x ∈ i.off, Short (x.term u) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact splitshort y true (hr y (List.mem_filter.mp hy).1)
  have hg : ∀ g ∈ i.gs, Short (g.term u) := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    simpa [Short, Occ.inv, Prefix.invert] using hoff x hx
  have ht : ∀ x ∈ i.diagonal ++ i.carry, Short (x.term u) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hd x hx
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        exact splitshort y false (hr y (List.mem_filter.mp hy).1)
    · exact hr x (List.mem_filter.mp hx).1
  exact ⟨hg,hoff,ht⟩

theorem symbolic_flat (f : ℕ → List (Occ d L b)) (u : Disorder) (w N : ℕ) (z : ℤ) :
    AFCount.symbolicMass ((List.range N).flatMap f) u w z =
      ∑ m ∈ Finset.range N, AFCount.symbolicMass (f m) u w z := by
  induction N with
  | zero => simp [AFCount.symbolicMass,tally]
  | succ N ih =>
    simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,Finset.sum_range_succ]
    simpa [AFCount.symbolicMass,tally] using congrArg (· + AFCount.symbolicMass (f N) u w z) ih

/-- All depths of a generic correction, through a site, bounded at any fixed
finite cutoff. -/
theorem correction_site (u : Disorder) (j N w : ℕ) (z : ℤ) (s : Producer.Bank d L)
    {D : ℝ} (hD : 0 < D)
    (hr : ∀ z w, AFCount.symbolicMass s.regular u w z ≤ D^w)
    (hd : ∀ z w, AFCount.symbolicMass s.diagonal u w z ≤ D^w)
    (sr : ∀ x ∈ s.regular, Short (x.term u)) (sd : ∀ x ∈ s.diagonal, Short (x.term u)) :
    let i := Producer.inputs u j s
    AFCount.symbolicMass ((List.range N).flatMap (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry))) u w z ≤
      (2*D)^w * (Real.exp (8 * |d.C / d.n.τ0| * (2*w+1)) * (12 * (2*w+1))) := by
  intro i
  let I := (Ival.point z).pad w
  let r : ℝ := (1/2)/D
  have rr : 0 < r := div_pos (by norm_num) hD
  have hs := inputs_short u j s sr sd
  have hh := correction_half_sum I u j s hD hr hd
  have bound (m : ℕ) : AFCount.symbolicMass (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry) m) u w z * r^w ≤
      AFCountLocal.mass I r u (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry) m) :=
    through_extract _ u w z rr.le (correction_short u j i.gs i.off _ m hs.1 hs.2.1 hs.2.2)
  have part := hh.1.sum_le_tsum (Finset.range N) (fun m _ => mass_nonneg I rr.le u _)
  have total : AFCount.symbolicMass ((List.range N).flatMap (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry))) u w z * r^w ≤
      Real.exp (8 * |d.C / d.n.τ0| * I.len) * (12 * I.len) := by
    rw [symbolic_flat,Finset.sum_mul]
    exact (Finset.sum_le_sum (fun m _ => bound m)).trans (part.trans hh.2)
  have fin := (le_div_iff₀ (pow_pos rr w)).mpr total
  apply fin.trans_eq
  have ri : r⁻¹ = 2*D := by dsimp [r]; field_simp
  rw [div_eq_mul_inv, ← inv_pow, ri]
  simp only [I, Ival.pad, Ival.point, Ival.len, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

def passBase (d : Setup) (D : ℝ) := 72 * D * Real.exp (24 * |d.C / d.n.τ0|)
def stepBase (d : Setup) (D : ℝ) := 2 * passBase d D

theorem passBase_pos (d : Setup) {D : ℝ} (hD : 0 < D) : 0 < passBase d D := by
  unfold passBase
  positivity

theorem correction_exp (u : Disorder) (j N w : ℕ) (z : ℤ) (s : Producer.Bank d L)
    {D : ℝ} (hD : 0 < D)
    (hr : ∀ z w, AFCount.symbolicMass s.regular u w z ≤ D^w)
    (hd : ∀ z w, AFCount.symbolicMass s.diagonal u w z ≤ D^w)
    (sr : ∀ x ∈ s.regular, Short (x.term u)) (sd : ∀ x ∈ s.diagonal, Short (x.term u))
    (hw : 1 ≤ w) :
    let i := Producer.inputs u j s
    AFCount.symbolicMass ((List.range N).flatMap (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry))) u w z ≤
      passBase d D ^ w := by
  have h := correction_site u j N w z s hD hr hd sr sd
  apply h.trans
  have h3all : ∀ v : ℕ, 2*v+1 ≤ 3^v := by
    intro v
    induction v with
    | zero => norm_num
    | succ v ih =>
      rw [pow_succ]
      have hp : 1 ≤ 3^v := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
  have hr3 : (2*(w:ℝ)+1) ≤ (3:ℝ)^w := by exact_mod_cast h3all w
  have h12 : (12:ℝ) ≤ 12^w := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 12 by norm_num) hw
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hc : 0 ≤ |d.C / d.n.τ0| := abs_nonneg _
  have he : 8 * |d.C / d.n.τ0| * (2*(w:ℝ)+1) ≤ (w:ℝ) * (24 * |d.C / d.n.τ0|) := by
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hw')]
  have hx : Real.exp (8 * |d.C / d.n.τ0| * (2*(w:ℝ)+1)) ≤
      (Real.exp (24 * |d.C / d.n.τ0|))^w := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr he
  have hh : 12 * (2*(w:ℝ)+1) ≤ (36:ℝ)^w := by
    rw [show (36:ℝ) = 12*3 by norm_num, mul_pow]
    exact mul_le_mul h12 hr3 (by positivity) (by positivity)
  unfold passBase
  rw [mul_pow, show (72:ℝ) * D = (2*D)*36 by ring, mul_pow, mul_pow]
  have hp := mul_le_mul hx hh (by positivity) (by positivity : 0 ≤ Real.exp (24 * |d.C / d.n.τ0|) ^ w)
  have hp2 := mul_le_mul_of_nonneg_left hp (pow_nonneg (show 0 ≤ 2*D by positivity) w)
  simp only [mul_pow] at hp2 ⊢
  nlinarith

/-- One full symbolic regular/diagonal step, including all stored correction
depths, preserves a uniform exponential site inventory. -/
theorem step_inventory (u : Disorder) (j N : ℕ) (s : Producer.Bank d L)
    {D : ℝ} (hD : 0 < D)
    (hr : ∀ z w, AFCount.symbolicMass s.regular u w z ≤ D^w)
    (hd : ∀ z w, AFCount.symbolicMass s.diagonal u w z ≤ D^w)
    (sr : ∀ x ∈ s.regular, Short (x.term u)) (sd : ∀ x ∈ s.diagonal, Short (x.term u)) :
    ∀ z w, AFCount.symbolicMass (Producer.step u j N s).regular u w z ≤ stepBase d D ^ w ∧
      AFCount.symbolicMass (Producer.step u j N s).diagonal u w z ≤ stepBase d D ^ w := by
  intro z w
  by_cases hw : w = 0
  · subst w
    simp [symbolic_zero]
  have hw1 := Nat.one_le_iff_ne_zero.mpr hw
  let i := Producer.inputs u j s
  let chosen := s.regular.filter fun x => Prefix.select j (x.term u)
  let carry := s.regular.filter fun x => !Prefix.select j (x.term u)
  have hc := filter_inventory s.regular (fun x => Prefix.select j (x.term u)) u w z
  have hk := filter_inventory s.regular (fun x => !Prefix.select j (x.term u)) u w z
  have hsplit := split_inventory chosen u w z false j
  have hcorr := correction_exp u j N w z s hD hr hd sr sd hw1
  have hcar : AFCount.symbolicMass carry u w z ≤ D^w := hk.trans (hr z w)
  have hdiag : AFCount.symbolicMass (s.diagonal ++ chosen.map (fun x => x.split false j)) u w z ≤ 3 * D^w := by
    rw [append_inventory]
    linarith [hd z w, hr z w]
  have he : (1:ℝ) ≤ Real.exp (24 * |d.C / d.n.τ0|) := Real.one_le_exp (by positivity)
  have hp : 3*D ≤ passBase d D := by unfold passBase; nlinarith
  have hb : 0 ≤ passBase d D := (passBase_pos d hD).le
  have h3 : (3:ℝ) ≤ 3^w := by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) hw1
  have h2 : (2:ℝ) ≤ 2^w := by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hw1
  have hDpow : 0 ≤ D^w := pow_nonneg hD.le w
  have hthree : 3 * D^w ≤ passBase d D ^ w := by
    calc
      _ ≤ 3^w * D^w := mul_le_mul_of_nonneg_right h3 hDpow
      _ = (3*D)^w := (mul_pow 3 D w).symm
      _ ≤ passBase d D ^ w := pow_le_pow_left₀ (by positivity) hp w
  have hbase : D^w ≤ passBase d D ^ w := by
    have h := pow_nonneg hD.le w
    nlinarith
  have hsum : 2 * passBase d D ^ w ≤ stepBase d D ^ w := by
    unfold stepBase
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hb w)
  constructor
  · change AFCount.symbolicMass (carry ++ (List.range N).flatMap (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry))) u w z ≤ _
    rw [append_inventory]
    linarith
  · change AFCount.symbolicMass (s.diagonal ++ chosen.map (fun x => x.split false j)) u w z ≤ _
    linarith

/-- Prefix constant after k finite steps. It depends only on C/τ₀ and k. -/
def prefixBase (d : Setup) : ℕ → ℝ
  | 0 => 1
  | k+1 => stepBase d (prefixBase d k)

theorem prefixBase_pos (d : Setup) (k : ℕ) : 0 < prefixBase d k := by
  induction k with
  | zero => norm_num [prefixBase]
  | succ k ih =>
    change 0 < stepBase d (prefixBase d k)
    unfold stepBase
    exact mul_pos (by norm_num) (passBase_pos d ih)

/-- Complete finite prefix regular and diagonal inventory, with a constant
chosen independently of volume, cutoff horizon, disorder and mask. -/
theorem run_inventory (d : Setup) (mask : ℤ → Bool) (u : Disorder) (L N k : ℕ) :
    ∀ z w, AFCount.symbolicMass (Producer.run d mask u L N k).regular u w z ≤ prefixBase d k ^ w ∧
      AFCount.symbolicMass (Producer.run d mask u L N k).diagonal u w z ≤ prefixBase d k ^ w := by
  induction k with
  | zero =>
    intro z w
    constructor
    · change AFCount.symbolicMass ((List.ofFn (Occ.leaf d : Fin L → Occ d L false)).filter _) u w z ≤ _
      exact (filter_inventory _ _ u w z).trans (by simpa [prefixBase] using leaf_inventory d L u w z)
    · simp [Producer.run,Producer.first,AFCount.symbolicMass,tally,prefixBase]
  | succ k ih =>
    have hr : ∀ z w, AFCount.symbolicMass (Producer.run d mask u L N k).regular u w z ≤ prefixBase d k ^ w :=
      fun z w => (ih z w).1
    have hd : ∀ z w, AFCount.symbolicMass (Producer.run d mask u L N k).diagonal u w z ≤ prefixBase d k ^ w :=
      fun z w => (ih z w).2
    obtain ⟨ed,er⟩ := Producer.run_eval d mask u u L N k
    obtain ⟨gd,gr⟩ := Prefix.Inventory.run_geometry d.χ d.n N mask d.γ u d.o L k
    have sr : ∀ x ∈ (Producer.run d mask u L N k).regular, Short (x.term u) := by
      intro x hx
      apply (gr _ ?_).1
      rw [← er]
      exact List.mem_map.mpr ⟨x,hx,rfl⟩
    have sd : ∀ x ∈ (Producer.run d mask u L N k).diagonal, Short (x.term u) := by
      intro x hx
      apply (gd _ ?_).1
      rw [← ed]
      exact List.mem_map.mpr ⟨x,hx,rfl⟩
    intro z w
    simpa [Producer.run,prefixBase] using
      step_inventory u (k+1) N (Producer.run d mask u L N k) (prefixBase_pos d k) hr hd sr sd z w

end ImbrieModel.AFCountInduct
