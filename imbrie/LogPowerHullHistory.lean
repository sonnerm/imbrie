import imbrie.LogPowerHull

/-! # Mixed-generation marks with cumulative spatial padding -/

noncomputable section
open MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal

namespace ImbrieModel.Multiscale.LogPowerHull

variable {P : DisorderLaw} {o : ℤ} {L : ℕ}

/-- Padding distributes over unions of mark sets. -/
theorem pad_union (d : ℕ) (A B : Region L) : pad d (A ∪ B) = pad d A ∪ pad d B := by
  ext i
  simp only [pad,Finset.mem_biUnion,Finset.mem_union]
  constructor
  · rintro ⟨j,h|h,near⟩
    · exact Or.inl ⟨j,h,near⟩
    · exact Or.inr ⟨j,h,near⟩
  · rintro (⟨j,h,near⟩|⟨j,h,near⟩)
    · exact ⟨j,Or.inl h,near⟩
    · exact ⟨j,Or.inr h,near⟩

/-- On the finite chain, two successive paddings are exactly one padding
by their sum, including at either end of the box. -/
theorem pad_pad (d r : ℕ) (M : Region L) : pad d (pad r M) = pad (d+r) M := by
  ext i
  simp only [pad,Finset.mem_biUnion]
  constructor
  · rintro ⟨j,⟨k,hit,near⟩,close⟩
    refine ⟨k,hit,?_⟩
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near close ⊢
    omega
  · rintro ⟨k,hit,near⟩
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near
    by_cases order : k.val ≤ i.val
    · let j : Fin L := ⟨min i.val (k.val+r),(Nat.min_le_left ..).trans_lt i.isLt⟩
      refine ⟨j,⟨k,hit,?_⟩,?_⟩
      all_goals
        simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and]
        dsimp only [j]
        omega
    · let j : Fin L := ⟨max i.val (k.val-r),(max_le (Nat.le_of_lt (Nat.lt_of_not_ge order)) (Nat.sub_le ..)).trans_lt k.isLt⟩
      refine ⟨j,⟨k,hit,?_⟩,?_⟩
      all_goals
        simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and]
        dsimp only [j]
        omega

private theorem pad_empty (d : ℕ) : pad d (∅ : Region L) = ∅ := by simp [pad]

/-- An epoch contributes one raw certificate and one accumulated padding. -/
structure Generation (P : DisorderLaw) (o : ℤ) (L : ℕ) where
  raw : LocalMarks P o L
  buffer : ℕ

abbrev History (P : DisorderLaw) (o : ℤ) (L : ℕ) := List (Generation P o L)

namespace History

/-- The probability price is a sum over generations, each charged only once
for its full buffer. -/
def certificate : History P o L → LocalMarks P o L
  | [] => LocalMarks.empty P o L
  | g :: rest => (g.raw.pad g.buffer).union (certificate rest)


/-- Start the history with the original unpadded bare certificate. -/
def seed (raw : LocalMarks P o L) : History P o L := [⟨raw,0⟩]

@[simp] theorem mask_seed (raw : LocalMarks P o L) (ω : Disorder) :
    (certificate (seed raw)).mask ω = raw.mask ω := by
  change pad 0 (raw.mask ω) ∪ ∅ = raw.mask ω
  simp [pad_zero]

/-- Enlarge every generation's buffer by the same distance. -/
def grow (d : ℕ) (H : History P o L) : History P o L :=
  H.map fun g => ⟨g.raw,d+g.buffer⟩

/-- Append fresh unpadded marks after enlarging the inherited ones. -/
def next (d : ℕ) (fresh : LocalMarks P o L) (H : History P o L) : History P o L :=
  ⟨fresh,0⟩ :: grow d H

@[simp] theorem mask_grow (d : ℕ) (H : History P o L) (ω : Disorder) :
    (certificate (grow d H)).mask ω = pad d ((certificate H).mask ω) := by
  induction H with
  | nil => exact (pad_empty d).symm
  | cons g H ih =>
    change pad (d+g.buffer) (g.raw.mask ω) ∪ (certificate (grow d H)).mask ω =
      pad d (pad g.buffer (g.raw.mask ω) ∪ (certificate H).mask ω)
    rw [pad_union,pad_pad,ih]

/-- The union used by the next epoch is exactly the padded old generations
plus the fresh marks. -/
theorem mask_next (d : ℕ) (fresh : LocalMarks P o L) (H : History P o L) (ω : Disorder) :
    (certificate (next d fresh H)).mask ω = pad d ((certificate H).mask ω) ∪ fresh.mask ω := by
  change pad 0 (fresh.mask ω) ∪ (certificate (grow d H)).mask ω = _
  rw [pad_zero,mask_grow,Finset.union_comm]

/-- The largest original footprint plus the largest current padding bounds
the mixed-generation coordinate radius. -/
theorem radius_le (H : History P o L) (r D : ℕ)
    (rad : ∀ g ∈ H, g.raw.radius ≤ r) (padding : ∀ g ∈ H, g.buffer ≤ D) :
    (certificate H).radius ≤ r+D := by
  induction H with
  | nil => exact Nat.zero_le _
  | cons g H ih =>
    exact max_le (Nat.add_le_add (rad g (List.mem_cons_self ..)) (padding g (List.mem_cons_self ..)))
      (ih (fun j hj => rad j (List.mem_cons_of_mem _ hj)) (fun j hj => padding j (List.mem_cons_of_mem _ hj)))

/-- The mixed-generation price has only a linear dependence on the number
of raw certificates and their maximum accumulated padding. -/
theorem cost_le (H : History P o L) (D : ℕ) (p : ℝ≥0∞)
    (prices : ∀ g ∈ H, g.raw.cost ≤ p) (padding : ∀ g ∈ H, g.buffer ≤ D) :
    (certificate H).cost ≤ (H.length:ℝ≥0∞)*((2*D+1:ℕ)*p) := by
  induction H with
  | nil => simp [certificate,LocalMarks.empty]
  | cons g H ih =>
    have gprice : g.raw.cost ≤ p := prices g (List.mem_cons_self ..)
    have gbuffer : g.buffer ≤ D := padding g (List.mem_cons_self ..)
    have count : ((2*g.buffer+1:ℕ):ℝ≥0∞) ≤ (2*D+1:ℕ) := by exact_mod_cast (show 2*g.buffer+1 ≤ 2*D+1 by omega)
    have others := ih (fun j hj => prices j (List.mem_cons_of_mem _ hj))
      (fun j hj => padding j (List.mem_cons_of_mem _ hj))
    change (2*g.buffer+1:ℕ)*g.raw.cost+(certificate H).cost ≤ _
    refine (add_le_add (mul_le_mul' count gprice) others).trans_eq ?_
    simp only [List.length_cons]
    push_cast
    ring

/-- A nested padding of already joined marks need not be priced again. The
final hull law pays one total pad per generation, with the same constants
at each fixed epoch count. -/
theorem law_paid (H : History P o L) {r D N : ℕ} {ρ t : ℝ}
    (radius : ∀ g ∈ H, g.raw.radius ≤ r) (padding : ∀ g ∈ H, g.buffer ≤ D)
    (prices : ∀ g ∈ H, g.raw.cost ≤ ENNReal.ofReal (Real.exp (-ρ*t)))
    (count : H.length ≤ N) (room : 4*(N:ℝ) ≤ ρ*t)
    (cold : LogCubedHullRates.footprintCost (r+D) ≤ ρ*t/4)
    (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ (certificate H).paid ω, NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  have nonneg : 0 ≤ ρ*t := by linarith only [room,Nat.cast_nonneg (α:=ℝ) N]
  have large : (N:ℝ) ≤ Real.exp (ρ*t/4) := by linarith only [room,Real.add_one_le_exp (ρ*t/4)]
  have price : ((2*D+1:ℕ):ℝ)*Real.exp (-ρ*t) ≤ Real.exp (-(ρ*t)/2) := by
    rw [neg_mul]
    exact LogCubedEpochRates.pad_price r D (by linarith only [cold,nonneg])
  have castPrice : (2*D+1:ℕ)*ENNReal.ofReal (Real.exp (-ρ*t)) ≤ ENNReal.ofReal (Real.exp (-(ρ*t)/2)) := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal price
  have total : (certificate H).cost ≤ ENNReal.ofReal (Real.exp (-(ρ*t/4))) := by
    calc
      _ ≤ (H.length:ℝ≥0∞)*((2*D+1:ℕ)*ENNReal.ofReal (Real.exp (-ρ*t))) := cost_le H D _ prices padding
      _ ≤ (N:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(ρ*t)/2)) :=
        mul_le_mul' (by exact_mod_cast count) castPrice
      _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right large (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add]
        congr 1
        ring
  have rle := radius_le H r D radius padding
  let small := 4*((certificate H).radius:ℝ)+1
  let big := 4*((r+D:ℕ):ℝ)+1
  have small1 : 1 ≤ small := by dsimp [small]; linarith only [Nat.cast_nonneg (α:=ℝ) (certificate H).radius]
  have sPos : 0 < small := zero_lt_one.trans_le small1
  have log1 : 0 ≤ Real.log small := Real.log_nonneg small1
  have compare : small ≤ big := by
    dsimp [small,big]
    have h : ((certificate H).radius:ℝ) ≤ ((r+D:ℕ):ℝ) := Nat.cast_le.mpr rle
    linarith only [h]
  have fee : LogCubedHullRates.footprintCost (certificate H).radius ≤ LogCubedHullRates.footprintCost (r+D) := by
    unfold LogCubedHullRates.footprintCost
    have h := pow_le_pow_left₀ log1 (Real.log_le_log sPos compare) 2
    change 72*(1+Real.log small^2) ≤ 72*(1+Real.log big^2)
    linarith only [h]
  exact (certificate H).law_paid (fee.trans cold) total i m


/-- The inductive bounds of a history keep each raw certificate's price
and bound all of its accumulated buffers. -/
structure Bounds (H : History P o L) (r D N : ℕ) (p : ℝ≥0∞) : Prop where
  radius : ∀ g ∈ H, g.raw.radius ≤ r
  padding : ∀ g ∈ H, g.buffer ≤ D
  count : H.length ≤ N
  prices : ∀ g ∈ H, g.raw.cost ≤ p


theorem seed_bounds (raw : LocalMarks P o L) :
    (seed raw).Bounds raw.radius 0 1 raw.cost := by
  refine ⟨?_,?_,by simp [seed],?_⟩
  all_goals
    intro g mem
    obtain rfl : g = ⟨raw,0⟩ := List.mem_singleton.mp mem
    exact le_rfl

theorem Bounds.grow {H : History P o L} {r D N : ℕ} {p : ℝ≥0∞}
    (h : H.Bounds r D N p) (d : ℕ) : (H.grow d).Bounds r (d+D) N p := by
  refine ⟨?_,?_,?_,?_⟩
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    exact h.radius j hj
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    exact Nat.add_le_add_left (h.padding j hj) d
  · simpa only [History.grow,List.length_map] using h.count
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    exact h.prices j hj

theorem Bounds.next {H : History P o L} {r D N : ℕ} {p : ℝ≥0∞}
    (h : H.Bounds r D N p) (d : ℕ) (fresh : LocalMarks P o L) (price : fresh.cost ≤ p) :
    (H.next d fresh).Bounds (max r fresh.radius) (d+D) (N+1) p := by
  have old := h.grow d
  refine ⟨?_,?_,?_,?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with eq | mem
    · subst g
      exact le_max_right ..
    · exact (old.radius g mem).trans (le_max_left ..)
  · intro g hg
    rcases List.mem_cons.mp hg with eq | mem
    · subst g
      exact Nat.zero_le _
    · exact old.padding g mem
  · change (H.grow d).length+1 ≤ N+1
    exact Nat.add_le_add_right old.count 1
  · intro g hg
    rcases List.mem_cons.mp hg with eq | mem
    · subst g
      exact price
    · exact old.prices g mem

theorem Bounds.law_paid {H : History P o L} {r D N : ℕ} {ρ t : ℝ}
    (h : H.Bounds r D N (ENNReal.ofReal (Real.exp (-ρ*t))))
    (room : 4*(N:ℝ) ≤ ρ*t) (cold : LogCubedHullRates.footprintCost (r+D) ≤ ρ*t/4)
    (i : Fin L) (m : ℕ) :
    law P {ω | ∃ I ∈ H.certificate.paid ω, NearHull i I ∧ m ≤ I.card} ≤
      ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) :=
  H.law_paid h.radius h.padding h.prices h.count room cold i m


/-- At any fixed epoch depth, a polynomial bound for the input footprint
pays the same anchored tail regardless of the box or the mark history. -/
theorem eventually_law_paid (P : DisorderLaw) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (n N : ℕ) :
    ∀ᶠ t : ℝ in Filter.atTop, ∀ (o : ℤ) (L : ℕ) (H : History P o L) (r D : ℕ),
    H.Bounds r D N (ENNReal.ofReal (Real.exp (-ρ*t))) → ((r+D:ℕ):ℝ) ≤ C*t^n →
    ∀ (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ H.certificate.paid ω, NearHull i I ∧ m ≤ I.card} ≤
        ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  open Filter in
  filter_upwards [eventually_footprint_budget hC (show 0 < ρ/4 by positivity) n,
    eventually_ge_atTop (4*(N:ℝ)/ρ)] with t foot count
  intro o L H r D data size i m
  have room : 4*(N:ℝ) ≤ ρ*t := by simpa only [mul_comm t] using (div_le_iff₀ hρ).mp count
  have cold := foot (r+D) size
  exact data.law_paid room (cold.trans_eq (by ring)) i m

end History

end ImbrieModel.Multiscale.LogPowerHull
