import imbrie.IntervalGradedHoleMoment
import imbrie.IntervalGradedRowSlope

/-! # Decay of the divisor response in the hole size, uniformly in the rotation

The change of an installed gap of `a` under a flip `b` is a sum over bridging
installed labels. Counting them by degree with `Column.collar_count` and
bounding each by the value bound `22^(d-1)·ε^(4d)` of `HoleSlope.row_value`
gives bounds that do not depend on the rotation.

* `bridge_sum_le`: the counting step, for any bound `β (degree)` per label.
* `gap_decay`: if the masks are separated by `h` sites, the change is at most
  `4·|a|·(√ε)^(h+2)`. A bridging label has `7·degree ≥ h+2` and its value is
  `ε^(4·degree)`; half a power of `ε` per degree pays the count.
* `gap_change_uniform`: with `|γ| ≤ ε^20` the change is at most `4·|a|·ε^34`
  for any separation: labels of degree at most nine by their order
  (`8·ε^39` each), the others by their value.
* `law_holed_amplitude_failure_decay`, `law_one_site_hole_uniform`: the
  resulting prices of a one-child key.

The rate of `gap_decay` is one half per hole site. The charge of a hole site
in the amplitude threshold is 19.
-/

noncomputable section
open MBL Finset MeasureTheory BoundedMBL.Interaction BoundedMBL.DressedWindowMoment
open BoundedMBL (pad)
open scoped ENNReal
namespace ImbrieModel.GraphRotation.IntervalGraded.Hole
open GraphPhysicalClasses
open Column (readBase readBase_one_le)
open _root_.ImbrieModel.GraphRotation.IntervalGraded.Erased
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-- **Counting bridging labels by degree.** -/
theorem bridge_sum_le (K : ℕ) (a b : Config L)
    (f : (m : ℕ) → (family L N m).Label → ℝ) (β : ℕ → ℝ) (β0 : ∀ n, 0 ≤ β n)
    (hf : ∀ m ∈ range K, ∀ i ∈ bridging L N m a b, f m i ≤ β ((family L N m).degree i)) :
    ∑ m ∈ range K, ∑ i ∈ bridging L N m a b, f m i ≤
      (maskSites a).card * ∑ n ∈ range (cut K), readBase^(n+1) * β (n+1) := by
  let Sg : Finset (Column.Key L N) := (range K).sigma fun m => bridging L N m a b
  let T (z : Fin L) : Finset (Column.Key L N) := (Column.prefixKeys L N K).filter fun k => z ∈ Column.collar k
  have inner (z : Fin L) : ∑ k ∈ T z, β (Column.keyDegree k) ≤
      ∑ n ∈ range (cut K), readBase^(n+1) * β (n+1) := by
    have maps : ∀ k ∈ T z, Column.keyDegree k - 1 ∈ range (cut K) := by
      intro k hk
      have := Column.prefix_degree K (mem_filter.mp hk).1
      exact mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_le_sum
    intro n _
    have sub : (T z).filter (fun k => Column.keyDegree k - 1 = n) ⊆
        (Column.degreeKeys L N K (n+1)).filter fun k => z ∈ Column.collar k := by
      intro k hk
      obtain ⟨hT, deg⟩ := mem_filter.mp hk
      obtain ⟨pre, col⟩ := mem_filter.mp hT
      have := Column.prefix_degree K pre
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨pre, by omega⟩, col⟩
    have card : (((T z).filter fun k => Column.keyDegree k - 1 = n).card : ℝ) ≤ readBase^(n+1) :=
      (Nat.cast_le.mpr (card_le_card sub)).trans (Column.collar_count K (n+1) z)
    calc ∑ k ∈ (T z).filter (fun k => Column.keyDegree k - 1 = n), β (Column.keyDegree k)
        = ∑ k ∈ (T z).filter (fun k => Column.keyDegree k - 1 = n), β (n+1) := by
          apply sum_congr rfl
          intro k hk
          obtain ⟨hT, deg⟩ := mem_filter.mp hk
          have := Column.prefix_degree K (mem_filter.mp hT).1
          rw [show Column.keyDegree k = n+1 by omega]
      _ = (((T z).filter fun k => Column.keyDegree k - 1 = n).card : ℝ) * β (n+1) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right card (β0 _)
  have each (k : Column.Key L N) (hk : k ∈ Sg) :
      f k.1 k.2 ≤ ∑ z ∈ maskSites a, if z ∈ Column.collar k then β (Column.keyDegree k) else 0 := by
    obtain ⟨hm, hi⟩ := mem_sigma.mp hk
    obtain ⟨z, zc, za⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2.2.1
    have zc' : z ∈ Column.collar k := zc
    refine (hf k.1 hm k.2 hi).trans ?_
    have single := single_le_sum
      (f := fun z => if z ∈ Column.collar k then β (Column.keyDegree k) else 0)
      (fun y _ => by split_ifs <;> [exact β0 _; exact le_rfl]) za
    simp only [zc', ↓reduceIte] at single
    exact single
  calc ∑ m ∈ range K, ∑ i ∈ bridging L N m a b, f m i
      = ∑ k ∈ Sg, f k.1 k.2 := sum_sigma' _ _ _
    _ ≤ ∑ k ∈ Sg, ∑ z ∈ maskSites a, if z ∈ Column.collar k then β (Column.keyDegree k) else 0 :=
        sum_le_sum each
    _ = ∑ z ∈ maskSites a, ∑ k ∈ Sg, if z ∈ Column.collar k then β (Column.keyDegree k) else 0 := sum_comm
    _ ≤ ∑ z ∈ maskSites a, ∑ k ∈ T z, β (Column.keyDegree k) := by
        apply sum_le_sum
        intro z _
        rw [← sum_filter]
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨hS, col⟩ := mem_filter.mp hk
          obtain ⟨hm, hi⟩ := mem_sigma.mp hS
          exact mem_filter.mpr ⟨(Column.mem_prefix K k).mpr ⟨mem_range.mp hm, (mem_filter.mp hi).2.1⟩, col⟩
        · exact fun _ _ _ => β0 _
    _ ≤ ∑ _z ∈ maskSites a, ∑ n ∈ range (cut K), readBase^(n+1) * β (n+1) :=
        sum_le_sum fun z _ => inner z
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- One term of the degree series with the value bound `22^n·ε^(4(n+1))`:
half a power of `ε` per degree pays the count, the rest is kept. -/
theorem value_term {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1)
    (room : readBase*(22*Real.sqrt ε) ≤ 1/2) (n e : ℕ) (le : e ≤ 7*(n+1)) :
    readBase^(n+1) * (4 * ((22:ℝ)^n * ε^(4*(n+1)))) ≤ 4 * (1/2)^(n+1) * Real.sqrt ε ^ e := by
  set r := Real.sqrt ε with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg ε
  have r1 : r ≤ 1 := Real.sqrt_le_one.mpr small
  have sq : r^2 = ε := Real.sq_sqrt he.le
  have rb0 : 0 ≤ readBase := zero_le_one.trans readBase_one_le
  have e4 : ε^(4*(n+1)) = r^(n+1) * r^(7*(n+1)) := by
    calc ε^(4*(n+1)) = (r^2)^(4*(n+1)) := by rw [sq]
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have p22 : (22:ℝ)^n ≤ 22^(n+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  have t1 : readBase^(n+1) * 22^n * r^(n+1) ≤ (readBase*(22*r))^(n+1) := by
    rw [mul_pow, mul_pow]
    calc readBase^(n+1) * 22^n * r^(n+1) ≤ readBase^(n+1) * 22^(n+1) * r^(n+1) := by gcongr
      _ = _ := by ring
  have t2 : (readBase*(22*r))^(n+1) ≤ (1/2)^(n+1) :=
    pow_le_pow_left₀ (by positivity) room _
  have t3 : r^(7*(n+1)) ≤ r^e := pow_le_pow_of_le_one r0 r1 le
  rw [e4]
  calc readBase^(n+1) * (4 * ((22:ℝ)^n * (r^(n+1) * r^(7*(n+1)))))
      = 4 * (readBase^(n+1) * 22^n * r^(n+1)) * r^(7*(n+1)) := by ring
    _ ≤ 4 * (1/2)^(n+1) * r^e := by
        apply mul_le_mul _ t3 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (t1.trans t2) (by norm_num)

/-- A series dominated termwise by `4·2^{-(n+1)}·T` sums to at most `4·T`. -/
theorem series_le (C : ℕ) (u : ℕ → ℝ) {T : ℝ} (T0 : 0 ≤ T)
    (h : ∀ n, u n ≤ 4 * (1/2)^(n+1) * T) : ∑ n ∈ range C, u n ≤ 4 * T := by
  have geo := sum_geometric_two_le C
  calc ∑ n ∈ range C, u n ≤ ∑ n ∈ range C, 4 * (1/2)^(n+1) * T := sum_le_sum fun n _ => h n
    _ = 2 * T * ∑ n ∈ range C, (1/(2:ℝ))^n := by
        rw [mul_sum]; apply sum_congr rfl; intro n _; ring
    _ ≤ 2 * T * 2 := mul_le_mul_of_nonneg_left geo (by positivity)
    _ = 4 * T := by ring

variable (γ : ℝ) (ω : Disorder) (o : ℤ)

/-- The four values of a mixed second difference. -/
private theorem four {x1 x2 x3 x4 V : ℝ} (h1 : |x1| ≤ V) (h2 : |x2| ≤ V) (h3 : |x3| ≤ V)
    (h4 : |x4| ≤ V) : |x1 - x2 - (x3 - x4)| ≤ 4 * V := by
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have a3 := abs_le.mp h3
  have a4 := abs_le.mp h4
  rw [abs_le]
  constructor <;> linarith

/-- **Decay of the divisor response in the hole size, uniformly in the
rotation.** On the pass event, if every flipped site of `a` is more than `h`
sites away from every flipped site of `b`, the installed gap of `a` changes
under `b` by at most `4·|a|·(√ε)^(h+2)`. -/
theorem gap_decay {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19)
    (room : readBase*(22*Real.sqrt ε) ≤ 1/2) (K : ℕ) (pass : passing γ ω o L N ε K)
    (a b s : Config L) (sep : Disjoint (pad 1 (maskSites a)) (maskSites b)) (h : ℕ)
    (far : ∀ x ∈ maskSites a, ∀ y ∈ maskSites b, x.val + h < y.val ∨ y.val + h < x.val) :
    |gap (snapshot γ ω o L N physical K).energy a (s+b) -
        gap (snapshot γ ω o L N physical K).energy a s| ≤
      4 * (maskSites a).card * Real.sqrt ε ^ (h+2) := by
  rw [run_gap_bridge γ ω o L N physical K a b s sep]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun m _ => abs_sum_le_sum_abs _ _).trans ?_)
  let β : ℕ → ℝ := fun n => if h+2 ≤ 7*n then 4 * ((22:ℝ)^(n-1) * ε^(4*n)) else 0
  have β0 (n : ℕ) : 0 ≤ β n := by
    dsimp only [β]; split_ifs <;> positivity
  refine (bridge_sum_le K a b (fun m i =>
    |gap ((snapshot γ ω o L N physical m).rows i) a (s+b) -
      gap ((snapshot γ ω o L N physical m).rows i) a s|) β β0 ?_).trans ?_
  · intro m hm i hi
    obtain ⟨x, hx, y, hy, h1, h2⟩ := bridging_span_degree m a b i hi
    have big : h+2 ≤ 7 * (family L N m).degree i := by
      rcases far x hx y hy with c | c <;> omega
    have passm : passing γ ω o L N ε m :=
      Moment.passing_before γ o ε ω L N (mem_range.mp hm).le pass
    have v (t : Config L) : |(snapshot γ ω o L N physical m).rows i t| ≤
        22^((family L N m).degree i-1) * ε^(4*(family L N m).degree i) := by
      rw [← Moment.snapshot_agrees γ o he ω L N m passm]
      exact HoleSlope.row_value he small seed room x m i t
    dsimp only [β]
    rw [ite_eq_left big]
    exact four (v _) (v _) (v _) (v _)
  · have T0 : 0 ≤ Real.sqrt ε ^ (h+2) := by positivity
    have ser := series_le (cut K) (fun n => readBase^(n+1) * β (n+1)) T0 (fun n => by
      dsimp only [β]
      split_ifs with c
      · rw [Nat.add_sub_cancel]
        exact value_term he small room n (h+2) c
      · rw [mul_zero]; positivity)
    calc ((maskSites a).card : ℝ) * ∑ n ∈ range (cut K), readBase^(n+1) * β (n+1)
        ≤ (maskSites a).card * (4 * Real.sqrt ε ^ (h+2)) :=
          mul_le_mul_of_nonneg_left ser (Nat.cast_nonneg _)
      _ = _ := by ring

/-- **A bound on the divisor response that does not depend on the rotation.**
With seeds at most `ε^20`, the installed gap of `a` changes under any flip
outside its bare collar by at most `4·|a|·ε^34`. -/
theorem gap_change_uniform {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^20)
    (room : readBase*(22*Real.sqrt ε) ≤ 1/2) (K : ℕ) (pass : passing γ ω o L N ε K)
    (a b s : Config L) (sep : Disjoint (pad 1 (maskSites a)) (maskSites b)) :
    |gap (snapshot γ ω o L N physical K).energy a (s+b) -
        gap (snapshot γ ω o L N physical K).energy a s| ≤
      4 * (maskSites a).card * ε^34 := by
  set r := Real.sqrt ε with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg ε
  have r1 : r ≤ 1 := Real.sqrt_le_one.mpr small
  have sq : r^2 = ε := Real.sq_sqrt he.le
  have rb1 := readBase_one_le
  have rsmall : readBase * r ≤ 1/44 := by nlinarith
  have rle : r ≤ 1/44 := by nlinarith
  have e19 : ε^19 ≤ ε := by
    calc ε^19 ≤ ε^1 := pow_le_pow_of_le_one he.le small (by norm_num)
      _ = ε := pow_one ε
  have eps : ε ≤ 1/4 := by nlinarith
  have tiny : 2*ε^19 ≤ 1 := by linarith
  have seed19 (i : Fin L) : |γ * transverse ω (o+i.val)| ≤ ε^19 :=
    (seed i).trans (pow_le_pow_of_le_one he.le small (by norm_num))
  have e34 : r^68 = ε^34 := by rw [← sq, ← pow_mul]
  rw [run_gap_bridge γ ω o L N physical K a b s sep]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun m _ => abs_sum_le_sum_abs _ _).trans ?_)
  let β : ℕ → ℝ := fun n => if n ≤ 9 then 8*ε^39 else 4 * ((22:ℝ)^(n-1) * ε^(4*n))
  have β0 (n : ℕ) : 0 ≤ β n := by
    dsimp only [β]; split_ifs <;> positivity
  refine (bridge_sum_le K a b (fun m i =>
    |gap ((snapshot γ ω o L N physical m).rows i) a (s+b) -
      gap ((snapshot γ ω o L N physical m).rows i) a s|) β β0 ?_).trans ?_
  · intro m hm i hi
    obtain ⟨x, hx, _⟩ := bridging_span_degree m a b i hi
    have passm : passing γ ω o L N ε m :=
      Moment.passing_before γ o ε ω L N (mem_range.mp hm).le pass
    dsimp only [β]
    split_ifs with c
    · have two := installed_order m i (mem_filter.mp hi).2.1
      have x0 : 0 ≤ 2*ε^19 := by positivity
      have pw : (2*ε^19)^(order L N m i - 1) ≤ (2*ε^19)^1 :=
        pow_le_pow_of_le_one x0 tiny (by omega)
      rw [pow_one] at pw
      have V : ε^20 * (2*ε^19)^(order L N m i - 1) ≤ 2*ε^39 := by
        calc ε^20 * (2*ε^19)^(order L N m i - 1) ≤ ε^20 * (2*ε^19) :=
              mul_le_mul_of_nonneg_left pw (by positivity)
          _ = 2*ε^39 := by ring
      have v (t : Config L) : |(snapshot γ ω o L N physical m).rows i t| ≤ 2*ε^39 :=
        (spine_bound γ ω o L N (by positivity) he.le small seed m passm i t).trans V
      exact (four (v _) (v _) (v _) (v _)).trans_eq (by ring)
    · have v (t : Config L) : |(snapshot γ ω o L N physical m).rows i t| ≤
          22^((family L N m).degree i-1) * ε^(4*(family L N m).degree i) := by
        rw [← Moment.snapshot_agrees γ o he ω L N m passm]
        exact HoleSlope.row_value he small seed19 room x m i t
      exact four (v _) (v _) (v _) (v _)
  · have T0 : 0 ≤ ε^34 := by positivity
    have ser := series_le (cut K) (fun n => readBase^(n+1) * β (n+1)) T0 (fun n => by
      dsimp only [β]
      split_ifs with c
      · have e39 : ε^39 = r^(n+1) * r^(77-n) := by
          calc ε^39 = (r^2)^39 := by rw [sq]
            _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
        have t1 : (readBase*r)^(n+1) ≤ (1/44)^(n+1) := pow_le_pow_left₀ (by positivity) rsmall _
        have t3 : r^(77-n) ≤ r^68 := pow_le_pow_of_le_one r0 r1 (by omega)
        have half : (1/44 : ℝ)^(n+1) ≤ (1/2)^(n+1) * (1/22) := by
          have : (1/44 : ℝ)^(n+1) = (1/2)^(n+1) * (1/22)^(n+1) := by
            rw [← mul_pow]; norm_num
          rw [this]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (1/22 : ℝ)^(n+1) ≤ (1/22)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (by omega)
            _ = 1/22 := pow_one _
        rw [e39, ← e34]
        calc readBase^(n+1) * (8 * (r^(n+1) * r^(77-n)))
            = 8 * (readBase*r)^(n+1) * r^(77-n) := by rw [mul_pow]; ring
          _ ≤ 8 * ((1/2)^(n+1) * (1/22)) * r^68 := by
              apply mul_le_mul _ t3 (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left (t1.trans half) (by norm_num)
          _ ≤ 4 * (1/2)^(n+1) * r^68 := by
              have : 0 ≤ (1/2 : ℝ)^(n+1) * r^68 := by positivity
              nlinarith
      · rw [Nat.add_sub_cancel, ← e34]
        exact value_term he small room n 68 (by omega))
    calc ((maskSites a).card : ℝ) * ∑ n ∈ range (cut K), readBase^(n+1) * β (n+1)
        ≤ (maskSites a).card * (4 * ε^34) :=
          mul_le_mul_of_nonneg_left ser (Nat.cast_nonneg _)
      _ = _ := by ring

/-- **Price of a one-child key with a hole of any size, uniform in the
rotation.** The bridge is paid at the proved rate `(√ε)^(h+2)`. Against the
charge `ε^(19h)` in the threshold this bound is small for no `h ≥ 1`. -/
theorem law_holed_amplitude_failure_decay (P : DisorderLaw) {ε : ℝ} (he : 0 < ε)
    (small : ε ≤ 1) (coupling : |γ| ≤ ε^19) (K : ℕ) (j : Fin N)
    (c : (layer (generators (family L N K).toFamily (cut (K+1))) (family L N K).toFamily
      (j.val+1)).Label)
    (Q : (generators (family L N K).toFamily (cut (K+1))).Label) (hc : c.val.2 = {Q})
    (s : Config L)
    (sep : Disjoint (pad 1 (maskSites ((family L N K).flip Q.val)))
      (maskSites ((family L N K).flip c.val.1)))
    (h : ℕ)
    (far : ∀ x ∈ maskSites ((family L N K).flip Q.val),
      ∀ y ∈ maskSites ((family L N K).flip c.val.1), x.val + h < y.val ∨ y.val + h < x.val)
    (m : ℕ) (sites : Fin m → Fin L) (σ : ℕ → Config L)
    (path : ∀ i : Fin m, flip (σ i.val) (sites i) = σ (i.val+1))
    (inj : Function.Injective sites) (mid : ℕ)
    (start : σ 0 = s) (middle : σ mid = s + (family L N K).flip c.val.1)
    (stop : σ m = s + (family L N K).flip c.val.1 + (family L N K).flip Q.val)
    (zP zQ : Fin m) (hP : zP.val < mid) (hQ : mid ≤ zQ.val)
    (room : 15*(readBase*(22*Real.sqrt ε)) < 1/100)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let F := family L N K
    let a := F.flip Q.val
    let b := F.flip c.val.1
    let x : (family L N (K+1)).Label := Sum.inr ⟨j,c⟩
    let η := 198*(15*(readBase*(22*Real.sqrt ε))/(1-15*(readBase*(22*Real.sqrt ε))))
    law P {ω | passing γ ω o L N ε (K+1) ∧
        (snapshot γ ω o L N physical K).rows Q.val (s+b) =
          (snapshot γ ω o L N physical K).rows Q.val s ∧
        (snapshot γ ω o L N physical K).rows c.val.1 (s+a) =
          (snapshot γ ω o L N physical K).rows c.val.1 s ∧
        ¬ |(snapshot γ ω o L N physical (K+1)).rows x s /
            gap (snapshot γ ω o L N physical (K+1)).energy ((family L N (K+1)).flip x) s| ≤
          ε ^ (19 * (family L N (K+1)).degree x)} ≤
      ENNReal.ofReal ((|γ| * (2*ε^19)^(order L N K c.val.1 - 1) * ε^(19*F.degree Q.val) *
          (4 * (maskSites a).card * Real.sqrt ε ^ (h+2)) *
          (ε ^ (19 * (family L N (K+1)).degree x))⁻¹) ^ p) *
        cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) p ^ 2 :=
  law_holed_amplitude_failure_of_bridge γ o P he small coupling K j c Q hc s (by positivity)
    (fun ω pass seed => gap_decay γ ω o he small (fun i => (seed i).trans coupling)
      (by linarith) K pass.1 _ _ s sep h far)
    m sites σ path inj mid start middle stop zP zQ hP hQ room hp0 hp1

/-- Arithmetic of the uniform price. -/
theorem price_arith_uniform {γ ε c : ℝ} (he : 0 < ε) (hγ : |γ| ≤ ε^20) (c0 : 0 ≤ c)
    (d dQ h : ℕ) (hh : 19*h ≤ 35) :
    |γ| * (2*ε^19)^d * ε^(19*dQ) * (4*c*ε^34) * (ε^(19*(d+1+dQ+h)))⁻¹ ≤
      2^(d+2) * c * ε^(35-19*h) := by
  have e : ε^(19*(d+1+dQ+h)) * ε^(35-19*h) = ε^(19*d+19*dQ+54) := by
    rw [← pow_add]; congr 1; omega
  have top : |γ| * (2*ε^19)^d * ε^(19*dQ) * (4*c*ε^34) ≤ 2^(d+2) * c * ε^(19*d+19*dQ+54) := by
    calc _ ≤ ε^20 * (2*ε^19)^d * ε^(19*dQ) * (4*c*ε^34) := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos he _)]
  refine top.trans_eq ?_
  rw [← e]; ring

/-- **A one-site hole, uniformly in the rotation.** Seed without hole charge,
`|γ| ≤ ε^20`, hole charge `h` with `19h ≤ 35`: the price is
`(2^(degree P + 1) · |a| · ε^(35−19h))^p · cost²`, exponent `16p` for `h = 1`,
with no dependence on the rotation, the box or the arity. -/
theorem law_one_site_hole_uniform (P : DisorderLaw) {ε : ℝ} (he : 0 < ε)
    (small : ε ≤ 1) (coupling : |γ| ≤ ε^20) (K : ℕ) (j : Fin N)
    (c : (layer (generators (family L N K).toFamily (cut (K+1))) (family L N K).toFamily
      (j.val+1)).Label)
    (Q : (generators (family L N K).toFamily (cut (K+1))).Label) (hc : c.val.2 = {Q})
    (s : Config L)
    (sep : Disjoint (pad 1 (maskSites ((family L N K).flip Q.val)))
      (maskSites ((family L N K).flip c.val.1)))
    (m : ℕ) (sites : Fin m → Fin L) (σ : ℕ → Config L)
    (path : ∀ i : Fin m, flip (σ i.val) (sites i) = σ (i.val+1))
    (inj : Function.Injective sites) (mid : ℕ)
    (start : σ 0 = s) (middle : σ mid = s + (family L N K).flip c.val.1)
    (stop : σ m = s + (family L N K).flip c.val.1 + (family L N K).flip Q.val)
    (zP zQ : Fin m) (hP : zP.val < mid) (hQ : mid ≤ zQ.val)
    (room : 15*(readBase*(22*Real.sqrt ε)) < 1/100)
    (full : order L N K c.val.1 = (family L N K).degree c.val.1)
    (h : ℕ) (hh : 19*h ≤ 35)
    (deg : (family L N (K+1)).degree (Sum.inr ⟨j,c⟩) =
      (family L N K).degree c.val.1 + (family L N K).degree Q.val + h)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let F := family L N K
    let a := F.flip Q.val
    let b := F.flip c.val.1
    let x : (family L N (K+1)).Label := Sum.inr ⟨j,c⟩
    let η := 198*(15*(readBase*(22*Real.sqrt ε))/(1-15*(readBase*(22*Real.sqrt ε))))
    law P {ω | passing γ ω o L N ε (K+1) ∧
        (snapshot γ ω o L N physical K).rows Q.val (s+b) =
          (snapshot γ ω o L N physical K).rows Q.val s ∧
        (snapshot γ ω o L N physical K).rows c.val.1 (s+a) =
          (snapshot γ ω o L N physical K).rows c.val.1 s ∧
        ¬ |(snapshot γ ω o L N physical (K+1)).rows x s /
            gap (snapshot γ ω o L N physical (K+1)).energy ((family L N (K+1)).flip x) s| ≤
          ε ^ (19 * (family L N (K+1)).degree x)} ≤
      ENNReal.ofReal ((2^(F.degree c.val.1 + 1) * ((maskSites a).card : ℝ) *
          ε^(35-19*h)) ^ p) *
        cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) p ^ 2 := by
  intro F a b x η
  have c19 : |γ| ≤ ε^19 := coupling.trans (pow_le_pow_of_le_one he.le small (by norm_num))
  have W0 : (0:ℝ) ≤ 4 * (maskSites a).card * ε^34 := by positivity
  refine (law_holed_amplitude_failure_of_bridge γ o P he small c19 K j c Q hc s W0
    (fun ω pass seed => gap_change_uniform γ ω o he small (fun i => (seed i).trans coupling)
      (by linarith) K pass.1 _ _ s sep)
    m sites σ path inj mid start middle stop zP zQ hP hQ room hp0 hp1).trans ?_
  have pos : 1 ≤ F.degree c.val.1 := (cut_pos K).trans (lower L N K c.val.1)
  obtain ⟨d, hd⟩ : ∃ d, F.degree c.val.1 = d+1 := ⟨F.degree c.val.1 - 1, by omega⟩
  have key := price_arith_uniform (γ := γ) (c := ((maskSites a).card : ℝ)) he coupling
    (Nat.cast_nonneg _) d (F.degree Q.val) h hh
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by positivity) W0) (by positivity)) _ hp0.le
  change |γ| * (2*ε^19)^(order L N K c.val.1 - 1) * ε^(19*F.degree Q.val) *
      (4 * ((maskSites a).card : ℝ) * ε^34) * (ε ^ (19 * (family L N (K+1)).degree x))⁻¹ ≤
    2^(F.degree c.val.1 + 1) * ((maskSites a).card : ℝ) * ε^(35-19*h)
  rw [full, deg, hd]
  simpa using key

end ImbrieModel.GraphRotation.IntervalGraded.Hole
