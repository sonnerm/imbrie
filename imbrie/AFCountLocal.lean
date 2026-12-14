import imbrie.AFCount

noncomputable section
open MBL
open scoped Classical
namespace ImbrieModel.AFCountLocal
open CrowdedRun Prefix Prefix.Inventory Birth.Geometry

variable {d : Setup} {L : ℕ}

def inside {b : Bool} (I : Ival) (r : ℝ) (u : Disorder) (x : Occ d L b) : ℝ :=
  if (x.term u).visit ≤ I then |x.α| * r ^ (x.term u).degree else 0

def mass {b : Bool} (I : Ival) (r : ℝ) (u : Disorder) (xs : List (Occ d L b)) : ℝ :=
  tally xs (inside I r u)

theorem inside_nonneg {b : Bool} (I : Ival) {r : ℝ} (hr : 0 ≤ r) (u : Disorder) (x : Occ d L b) :
    0 ≤ inside I r u x := by
  unfold inside
  split
  · exact mul_nonneg (abs_nonneg _) (pow_nonneg hr _)
  · rfl

theorem mass_nonneg {b : Bool} (I : Ival) {r : ℝ} (hr : 0 ≤ r) (u : Disorder) (xs : List (Occ d L b)) :
    0 ≤ mass I r u xs := by
  unfold mass tally
  exact List.sum_nonneg (by intro a ha; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha; exact inside_nonneg I hr u x)

theorem bracket (I : Ival) (r : ℝ) (u : Disorder) (g : Occ d L true) (x : Occ d L false)
    (j : ℕ) (hr : 0 ≤ r) :
    inside I r u (g.comm x j) ≤ 2 * inside I r u g * inside I r u x := by
  by_cases h : (g.term u).visit.hull (x.term u).visit ≤ I
  · have hg := Ival.le_trans' (Ival.left_le_hull ..) h
    have hx := Ival.le_trans' (Ival.right_le_hull ..) h
    simp [inside, Occ.comm, Prefix.bracket, h, hg, hx, abs_mul, pow_add]
    ring_nf
    exact le_rfl
  · have pos := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (inside_nonneg I hr u g)) (inside_nonneg I hr u x)
    simpa [inside, Occ.comm, Prefix.bracket, h] using pos

theorem next (I : Ival) (r : ℝ) (u : Disorder) (j : ℕ) (gs : List (Occ d L true))
    (xs : List (Occ d L false)) (hr : 0 ≤ r) :
    mass I r u (gs.flatMap fun g => xs.flatMap fun x =>
      if Prefix.Joins (g.term u).visit (x.term u).visit then [g.comm x j] else []) ≤
      2 * mass I r u gs * mass I r u xs := by
  unfold mass
  rw [tally_flat]
  calc
    _ ≤ tally gs (fun g => 2 * inside I r u g * tally xs (inside I r u)) := by
      apply tally_le
      intro g hg
      rw [tally_flat, ← tally_mul]
      apply tally_le
      intro x hx
      split
      · simpa [tally] using bracket I r u g x j hr
      · simpa [tally] using mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (inside_nonneg I hr u g)) (inside_nonneg I hr u x)
    _ = _ := by rw [tally_mul_right, tally_mul]

theorem layer (I : Ival) (r : ℝ) (u : Disorder) (j : ℕ) (gs : List (Occ d L true))
    (xs : List (Occ d L false)) (m : ℕ) (hr : 0 ≤ r) :
    mass I r u (Producer.layer u j gs xs m) ≤ (2 * mass I r u gs)^m * mass I r u xs := by
  induction m with
  | zero => simp [Producer.layer]
  | succ m ih =>
    apply (next I r u j gs _ hr).trans
    have hh := mul_le_mul_of_nonneg_left ih (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (mass_nonneg I hr u gs))
    apply hh.trans_eq
    rw [pow_succ]
    ring

theorem weighted (I : Ival) (r : ℝ) (u : Disorder) (xs : List (Occ d L false)) (c : ℝ) :
    mass I r u (xs.map (fun x => x.weighted c)) = |c| * mass I r u xs := by
  unfold mass tally
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp [inside, Occ.weighted, Prefix.scale, abs_mul]
  split <;> ring

theorem correction (I : Ival) (r : ℝ) (u : Disorder) (j : ℕ)
    (gs : List (Occ d L true)) (P T : List (Occ d L false)) (m : ℕ) (hr : 0 ≤ r) :
    mass I r u (Producer.correction u j gs P T m) ≤
      |((m+1 : ℕ) : ℝ) / ((m+2).factorial : ℝ)| *
        ((2 * mass I r u gs)^(m+1) * mass I r u P) +
      |(((m+1).factorial : ℝ)⁻¹)| *
        ((2 * mass I r u gs)^(m+1) * mass I r u T) := by
  simp only [Producer.correction, mass, tally, List.map_append, List.sum_append]
  change mass I r u ((Producer.layer u j gs P (m+1)).map _) +
    mass I r u ((Producer.layer u j gs T (m+1)).map _) ≤ _
  rw [weighted, weighted]
  exact add_le_add (mul_le_mul_of_nonneg_left (layer I r u j gs P (m+1) hr) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (layer I r u j gs T (m+1) hr) (abs_nonneg _))

/-- A finite interval contains at most its number of sites in prefix leaves. -/
theorem leaf_mass (I : Ival) (r : ℝ) (u : Disorder) (hr : 0 ≤ r) :
    mass I r u (List.ofFn (Occ.leaf d : Fin L → Occ d L false)) ≤ I.len * r := by
  let S : Finset (Fin L) := Finset.univ.filter fun i => (Ival.point i.val) ≤ I
  have card : S.card ≤ I.sites.card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin L => (i.val : ℤ))
    · intro i hi
      have h : Ival.point i.val ≤ I := (Finset.mem_filter.mp hi).2
      change I.lo ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ I.hi at h
      simpa [Ival.sites] using h
    · intro i hi j hj hij
      apply Fin.ext
      change (i.val : ℤ) = (j.val : ℤ) at hij
      exact_mod_cast hij
  have cardI : I.sites.card = I.len := by
    simp only [Ival.sites, Ival.hi, Ival.len, Int.card_Icc]
    omega
  have eq : mass I r u (List.ofFn (Occ.leaf d : Fin L → Occ d L false)) = (S.card : ℝ) * r := by
    simp only [mass, tally, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    simp [inside, Occ.leaf, Prefix.leaf, S, ← Finset.sum_filter]
  rw [eq, ← cardI]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) hr

theorem filter_mass {b : Bool} (I : Ival) (r : ℝ) (u : Disorder) (xs : List (Occ d L b))
    (p : Occ d L b → Bool) (hr : 0 ≤ r) : mass I r u (xs.filter p) ≤ mass I r u xs := by
  induction xs with
  | nil => simp [mass, tally]
  | cons x xs ih =>
    have hn := inside_nonneg I hr u x
    by_cases h : p x <;> simp [mass, tally, h] at ih ⊢ <;> linarith

theorem split_mass (I : Ival) (r : ℝ) (u : Disorder) (xs : List (Occ d L false))
    (off : Bool) (j : ℕ) (hr : 0 ≤ r) :
    mass I r u (xs.map (fun x => x.split off j)) ≤ 2 * mass I r u xs := by
  unfold mass tally
  rw [List.map_map, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro x hx
  have hn := inside_nonneg I hr u x
  cases off <;> simp [inside, Occ.split, Prefix.diagonalPart, Prefix.offPart, Prefix.scale, abs_mul]
  · split <;> nlinarith [abs_nonneg x.α, pow_nonneg hr (x.term u).degree,
      mul_nonneg (abs_nonneg x.α) (pow_nonneg hr (x.term u).degree)]
  · split <;> nlinarith [abs_nonneg x.α, pow_nonneg hr (x.term u).degree,
      mul_nonneg (abs_nonneg x.α) (pow_nonneg hr (x.term u).degree)]

theorem inverse_mass (I : Ival) (r : ℝ) (u : Disorder) (xs : List (Occ d L false)) (j : ℕ) :
    mass I r u (xs.map (fun x => x.inv j)) = |d.C / d.n.τ0| * mass I r u xs := by
  unfold mass tally
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp [inside, Occ.inv, prefixInverseWeight, Prefix.invert, abs_mul]
  split <;> ring

/-- Actual first-pass generators have local mass bounded by the interval length,
independently of volume and disorder. -/
theorem first_generators (I : Ival) (r : ℝ) (u : Disorder) (mask : ℤ → Bool)
    (j : ℕ) (hr : 0 ≤ r) :
    mass I r u (Producer.inputs u j (Producer.first d mask L)).gs ≤
      (2 * |d.C / d.n.τ0|) * (I.len * r) := by
  let leaves := List.ofFn (Occ.leaf d : Fin L → Occ d L false)
  let live := leaves.filter fun x => mask x.anchor
  let selected := live.filter fun x => Prefix.select j (x.term u)
  change mass I r u ((selected.map (fun x => x.split true j)).map (fun x => x.inv j)) ≤ _
  rw [inverse_mass]
  have h1 := split_mass I r u selected true j hr
  have h2 := filter_mass I r u live (fun x => Prefix.select j (x.term u)) hr
  have h3 := filter_mass I r u leaves (fun x => mask x.anchor) hr
  have h4 := leaf_mass (d := d) (L := L) I r u hr
  have ht := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) (by norm_num)))
    (abs_nonneg (d.C / d.n.τ0))
  nlinarith

/-- A visited interval of length at most w meeting z lies in the radius-w
interval around z. -/
theorem visit_in_pad (J : Ival) (z : ℤ) (w : ℕ) (hshort : J.len ≤ w) (hz : J.Mem z) :
    J ≤ (Ival.point z).pad w := by
  change ((Ival.point z).pad w).lo ≤ J.lo ∧ J.hi ≤ ((Ival.point z).pad w).hi
  unfold Ival.Mem Ival.pad Ival.point Ival.hi Ival.len at *
  push_cast at *
  omega

/-- A bounded-visit fixed-degree through-site inventory is controlled by the
local generating mass on the radius-w interval. -/
theorem through_le_local {b : Bool} (xs : List (Occ d L b)) (u : Disorder) (w : ℕ) (z : ℤ)
    (short : ∀ x ∈ xs, (x.term u).visit.len ≤ (x.term u).degree) :
    AFCount.symbolicMass xs u w z ≤ mass ((Ival.point z).pad w) 1 u xs := by
  unfold AFCount.symbolicMass mass
  apply tally_le
  intro x hx
  by_cases h : (x.term u).degree = w ∧ (x.term u).visit.Mem z
  · have bound := visit_in_pad (x.term u).visit z w (h.1 ▸ short x hx) h.2
    simp [inside, h, bound]
  · simp [h]
    exact inside_nonneg _ (by norm_num) u x

/-- The three actual first-pass source lists have local mass bounded by a
multiple of the number of sites in I. -/
theorem first_sources (I : Ival) (r : ℝ) (u : Disorder) (mask : ℤ → Bool)
    (j : ℕ) (hr : 0 ≤ r) :
    let i := Producer.inputs u j (Producer.first d mask L)
    mass I r u i.off ≤ 2 * (I.len * r) ∧
    mass I r u (i.diagonal ++ i.carry) ≤ 3 * (I.len * r) := by
  let leaves := List.ofFn (Occ.leaf d : Fin L → Occ d L false)
  let live := leaves.filter fun x => mask x.anchor
  let selected := live.filter fun x => Prefix.select j (x.term u)
  let carry := live.filter fun x => !Prefix.select j (x.term u)
  have h3 := filter_mass I r u leaves (fun x => mask x.anchor) hr
  have h4 := leaf_mass (d := d) (L := L) I r u hr
  have hs := (filter_mass I r u live (fun x => Prefix.select j (x.term u)) hr).trans (h3.trans h4)
  have hc := (filter_mass I r u live (fun x => !Prefix.select j (x.term u)) hr).trans (h3.trans h4)
  have ho := (split_mass I r u selected true j hr).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hd := (split_mass I r u selected false j hr).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  constructor
  · exact ho
  · change mass I r u (selected.map (fun x => x.split false j) ++ carry) ≤ _
    simp only [mass, tally, List.map_append, List.sum_append]
    change mass I r u (selected.map (fun x => x.split false j)) + mass I r u carry ≤ _
    linarith

/-- Explicit volume-independent local bound for every layer of the actual first
correction. -/
theorem first_correction (I : Ival) (r : ℝ) (u : Disorder) (mask : ℤ → Bool)
    (j m : ℕ) (hr : 0 ≤ r) :
    let i := Producer.inputs u j (Producer.first d mask L)
    mass I r u (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry) m) ≤
      |((m+1 : ℕ) : ℝ) / ((m+2).factorial : ℝ)| *
        ((4 * |d.C / d.n.τ0| * (I.len * r))^(m+1) * (2 * (I.len * r))) +
      |(((m+1).factorial : ℝ)⁻¹)| *
        ((4 * |d.C / d.n.τ0| * (I.len * r))^(m+1) * (3 * (I.len * r))) := by
  intro i
  have hg := first_generators (d := d) (L := L) I r u mask j hr
  have hs := first_sources (d := d) (L := L) I r u mask j hr
  have h := correction I r u j i.gs i.off (i.diagonal ++ i.carry) m hr
  have hp : 0 ≤ 2 * mass I r u i.gs := by positivity [mass_nonneg I hr u i.gs]
  have hb : 2 * mass I r u i.gs ≤ 4 * |d.C / d.n.τ0| * (I.len * r) := by nlinarith [hg]
  apply h.trans
  gcongr
  · exact mass_nonneg I hr u i.off
  · exact hs.1
  · exact mass_nonneg I hr u (i.diagonal ++ i.carry)
  · exact hs.2

/-- The joined occurrence layers preserve the sharp prefix visit bound. -/
theorem layer_short (u : Disorder) (j : ℕ) (gs : List (Occ d L true))
    (xs : List (Occ d L false)) (m : ℕ)
    (hg : ∀ g ∈ gs, Short (g.term u)) (hx : ∀ x ∈ xs, Short (x.term u)) :
    ∀ y ∈ Producer.layer u j gs xs m, Short (y.term u) := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    intro y hy
    obtain ⟨g,hgm,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨x,hxm,h⟩ := List.mem_flatMap.mp h
    split at h
    · rename_i join
      obtain rfl := List.mem_singleton.mp h
      exact (hull_len _ _ join).trans (Nat.add_le_add (hg g hgm) (ih x hxm))
    · contradiction

theorem correction_short (u : Disorder) (j : ℕ) (gs : List (Occ d L true))
    (P T : List (Occ d L false)) (m : ℕ)
    (hg : ∀ g ∈ gs, Short (g.term u)) (hp : ∀ x ∈ P, Short (x.term u))
    (ht : ∀ x ∈ T, Short (x.term u)) :
    ∀ y ∈ Producer.correction u j gs P T m, Short (y.term u) := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact layer_short u j gs P (m+1) hg hp x hx
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact layer_short u j gs T (m+1) hg ht x hx

theorem first_correction_short (u : Disorder) (mask : ℤ → Bool) (j m : ℕ) :
    let i := Producer.inputs u j (Producer.first d mask L)
    ∀ y ∈ Producer.correction u j i.gs i.off (i.diagonal ++ i.carry) m, Short (y.term u) := by
  intro i
  have leaves : ∀ x ∈ (Producer.first d mask L).regular, Short (x.term u) := by
    intro x hx
    obtain ⟨hx,_⟩ := List.mem_filter.mp hx
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hx
    simp [Short, Occ.leaf, Prefix.leaf, Ival.point, Ival.len]
  have splitshort (x : Occ d L false) (off : Bool) (hx : Short (x.term u)) :
      Short ((x.split off j).term u) := by
    cases off <;> simpa [Short, Occ.split, Prefix.diagonalPart, Prefix.offPart, Prefix.scale] using hx
  have hoff : ∀ x ∈ i.off, Short (x.term u) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact splitshort y true (leaves y (List.mem_filter.mp hy).1)
  have hg : ∀ g ∈ i.gs, Short (g.term u) := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    simpa [Short, Occ.inv, Prefix.invert] using hoff x hx
  have ht : ∀ x ∈ i.diagonal ++ i.carry, Short (x.term u) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · change x ∈ ([] : List (Occ d L false)) ++ _ at hx
      simp only [List.nil_append] at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact splitshort y false (leaves y (List.mem_filter.mp hy).1)
    · exact leaves x (List.mem_filter.mp hx).1
  exact correction_short u j i.gs i.off _ m hg hoff ht

/-- Sum all factorial correction layers in a fixed interval. -/
theorem correction_sum (I : Ival) (r : ℝ) (u : Disorder) (j : ℕ)
    (gs : List (Occ d L true)) (P T : List (Occ d L false)) (hr : 0 ≤ r) :
    Summable (fun m => mass I r u (Producer.correction u j gs P T m)) ∧
      (∑' m, mass I r u (Producer.correction u j gs P T m)) ≤
        Real.exp (2 * mass I r u gs) * (mass I r u P + mass I r u T) := by
  let A := 2 * mass I r u gs
  let B := mass I r u P + mass I r u T
  have ha : 0 ≤ A := mul_nonneg (by norm_num) (mass_nonneg I hr u gs)
  have hb : 0 ≤ B := add_nonneg (mass_nonneg I hr u P) (mass_nonneg I hr u T)
  have exp : HasSum (fun m : ℕ => A^m / m.factorial * B) (Real.exp A * B) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp A).mul_right B
  have hs := (summable_nat_add_iff 1).mpr exp.summable
  have bound (m : ℕ) : mass I r u (Producer.correction u j gs P T m) ≤
      A^(m+1) / (m+1).factorial * B := by
    apply (correction I r u j gs P T m hr).trans
    simp only [abs_of_nonneg (by positivity : 0 ≤ ((m+1:ℕ):ℝ) / (m+2).factorial),
      abs_of_nonneg (by positivity : 0 ≤ (((m+1).factorial:ℝ)⁻¹))]
    have hf : ((m+1:ℕ):ℝ)/(m+2).factorial ≤ ((m+1).factorial:ℝ)⁻¹ := by
      rw [Nat.factorial_succ (m+1),Nat.cast_mul]
      apply (div_le_iff₀ (by positivity)).mpr
      field_simp
      push_cast
      linarith
    apply (add_le_add (mul_le_mul_of_nonneg_right hf (mul_nonneg (pow_nonneg ha (m+1)) (mass_nonneg I hr u P))) (le_refl _)).trans_eq
    dsimp [A,B]; ring
  have hc := Summable.of_nonneg_of_le (fun m => mass_nonneg I hr u _) bound hs
  refine ⟨hc,?_⟩
  have hsum := hc.tsum_le_tsum bound hs
  have shift := exp.summable.sum_add_tsum_nat_add 1
  have nonneg : 0 ≤ ∑ i ∈ Finset.range 1, A^i / i.factorial * B :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (div_nonneg (pow_nonneg ha i) (by positivity)) hb)
  rw [exp.tsum_eq] at shift
  exact hsum.trans (by linarith)

/-- All first-pass correction layers, with a volume-independent local bound. -/
theorem first_sum (I : Ival) (r : ℝ) (u : Disorder) (mask : ℤ → Bool)
    (j : ℕ) (hr : 0 ≤ r) :
    let i := Producer.inputs u j (Producer.first d mask L)
    Summable (fun m => mass I r u (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry) m)) ∧
      (∑' m, mass I r u (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry) m)) ≤
        Real.exp (4 * |d.C / d.n.τ0| * (I.len * r)) * (5 * (I.len * r)) := by
  intro i
  have h := correction_sum I r u j i.gs i.off (i.diagonal ++ i.carry) hr
  refine ⟨h.1, h.2.trans ?_⟩
  have hg := first_generators (d := d) (L := L) I r u mask j hr
  have hs := first_sources (d := d) (L := L) I r u mask j hr
  have hb : 0 ≤ (I.len:ℝ) * r := mul_nonneg (by positivity) hr
  have he : 2 * mass I r u i.gs ≤ 4 * |d.C / d.n.τ0| * (I.len * r) := by nlinarith [hg]
  have hn : 0 ≤ mass I r u i.off + mass I r u (i.diagonal ++ i.carry) :=
    add_nonneg (mass_nonneg I hr u _) (mass_nonneg I hr u _)
  have hs' : mass I r u i.off + mass I r u (i.diagonal ++ i.carry) ≤ 5 * (I.len * r) := by linarith [hs.1,hs.2]
  exact mul_le_mul (Real.exp_le_exp.mpr he) hs' hn (Real.exp_pos _).le

theorem symbolic_nonneg {b : Bool} (xs : List (Occ d L b)) (u : Disorder) (w : ℕ) (z : ℤ) :
    0 ≤ AFCount.symbolicMass xs u w z := by
  unfold AFCount.symbolicMass tally
  apply List.sum_nonneg
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  split <;> positivity

/-- All depths of the actual first correction, through any site, uniformly in
volume. -/
theorem first_site_sum (u : Disorder) (mask : ℤ → Bool) (j w : ℕ) (z : ℤ) :
    let i := Producer.inputs u j (Producer.first d mask L)
    let f := fun m => AFCount.symbolicMass
      (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry) m) u w z
    Summable f ∧ ∑' m, f m ≤
      Real.exp (4 * |d.C / d.n.τ0| * (2*w+1)) * (5 * (2*w+1)) := by
  intro i f
  let I := (Ival.point z).pad w
  have hlocal := first_sum (d := d) (L := L) I 1 u mask j (by norm_num)
  have b (m : ℕ) : f m ≤ mass I 1 u (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry) m) :=
    through_le_local _ u w z (first_correction_short (d := d) (L := L) u mask j m)
  have hf := Summable.of_nonneg_of_le (fun m => symbolic_nonneg _ u w z) b hlocal.1
  refine ⟨hf, (hf.tsum_le_tsum b hlocal.1).trans ?_⟩
  simpa [I, Ival.pad, Ival.point, Ival.len] using hlocal.2

/-- An explicit constant chosen before volume, site and degree. -/
def firstD (d : Setup) : ℝ := 15 * Real.exp (12 * |d.C / d.n.τ0|)

/-- The cumulative through-site first-correction inventory is exponential in
positive bare degree, with one constant independent of L and the sample. -/
theorem first_site_exponential (u : Disorder) (mask : ℤ → Bool) (j w : ℕ) (z : ℤ)
    (hw : 1 ≤ w) :
    let i := Producer.inputs u j (Producer.first d mask L)
    (∑' m, AFCount.symbolicMass
      (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry) m) u w z) ≤ firstD d ^ w := by
  have h := (first_site_sum (d := d) (L := L) u mask j w z).2
  apply h.trans
  have h3all : ∀ v : ℕ, 2*v+1 ≤ 3^v := by
    intro v
    induction v with
    | zero => norm_num
    | succ w ih =>
      rw [pow_succ]
      have hp : 1 ≤ 3^w := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
  have hr3 : (2*(w:ℝ)+1) ≤ (3:ℝ)^w := by exact_mod_cast h3all w
  have h5 : (5:ℝ) ≤ 5^w := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 5 by norm_num) hw
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hc : 0 ≤ |d.C / d.n.τ0| := abs_nonneg _
  have he : 4 * |d.C / d.n.τ0| * (2*(w:ℝ)+1) ≤ (w:ℝ) * (12 * |d.C / d.n.τ0|) := by
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hw')]
  have hx : Real.exp (4 * |d.C / d.n.τ0| * (2*(w:ℝ)+1)) ≤
      (Real.exp (12 * |d.C / d.n.τ0|))^w := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr he
  have hh : 5 * (2*(w:ℝ)+1) ≤ (15:ℝ)^w := by
    rw [show (15:ℝ) = 5*3 by norm_num, mul_pow]
    exact mul_le_mul h5 hr3 (by positivity) (by positivity)
  unfold firstD
  rw [mul_pow]
  have h := mul_le_mul hx hh (by positivity) (by positivity : 0 ≤ Real.exp (12 * |d.C / d.n.τ0|) ^ w)
  nlinarith

theorem symbolic_zero {b : Bool} (xs : List (Occ d L b)) (u : Disorder) (z : ℤ) :
    AFCount.symbolicMass xs u 0 z = 0 := by
  unfold AFCount.symbolicMass tally
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hn : (x.term u).degree ≠ 0 := Nat.ne_of_gt (x.term u).positive
    simp [hn, ih]

/-- The single exponential constant bounds every grade, including degree zero. -/
theorem first_site_all (u : Disorder) (mask : ℤ → Bool) (j w : ℕ) (z : ℤ) :
    let i := Producer.inputs u j (Producer.first d mask L)
    (∑' m, AFCount.symbolicMass
      (Producer.correction u j i.gs i.off (i.diagonal ++ i.carry) m) u w z) ≤ firstD d ^ w := by
  by_cases hw : w = 0
  · subst w
    simp [symbolic_zero]
  · exact first_site_exponential u mask j w z (Nat.one_le_iff_ne_zero.mpr hw)

end ImbrieModel.AFCountLocal
