import imbrie.IntervalGradedRowSlopeResponse
import imbrie.IntervalGradedBridge
import imbrie.IntervalGradedColumn

/-! # A slope bound for the interval-graded run, and the column bound (V)

`Column.RowSlope` asks for slope `3·(22ε^17)^m` at degree `m`, hole charge
included. This file proves the same statement with the base `22·√ε`
(`rowSlopeAt`), on every longitudinal field line of every seeded sample, and
derives the column bound (V) from it without further hypothesis
(`columnV`, `law_gap_moment`).

The argument uses no bridge. A generator of degree `d` is capped at
`ε^(19d)` with `d` its full degree, so the children of a new key pay for
their own holes. Only the holes created by the new key are unpaid, and
`hole_bound` limits them to `3·cut k` sites per child, at most three times
the degree of that child. Hence a row of degree `m` is at most
`22^(m-1)·ε^(4m)` and its slope at most `3·22^(m-1)·ε^⌈m/2⌉` (`run_resp`).
A key whose hole charge exceeds `3·cut k` per child has an identically zero
row. The slopes of the gaps stay below `3` by the count of keys reading a
site (`gap_slope`).
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction
open BoundedMBL (pad)
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.IntervalGraded.HoleSlope
open GraphPhysicalClasses GraphFloorResponse Multiscale Column
open GraphPivotReservation GraphReadWindowColumn Multiscale.JointWindow
attribute [local instance] Classical.propDecidable

variable {L N : ℕ}

private theorem weight_budget (take : Prop) (p : ℕ) :
    |weight take p| * p.factorial ≤ 1 := by
  have pos : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  by_cases h : take
  · simp only [weight, h, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · simp [weight, h, abs_of_pos pos, ne_of_gt pos]

/-- The extended snapshot along the longitudinal field line at `z`. -/
abbrev line (γ ε : ℝ) (ω : Disorder) (o : ℤ) (z : Fin L) (N : ℕ) (x : ℝ) (k : ℕ) :=
  snapshot γ (vary ω (o+z.val) x) o L N (extended ε) k

variable {γ ε : ℝ} {ω : Disorder} {o : ℤ} {z : Fin L}

/-- **One rotation.** If the rows of stage `k` satisfy the row invariant at
their interval-graded degree and the gaps of the generators have slope at
most `3`, the rows of stage `k+1` satisfy it at theirs, hole charge included. -/
theorem next_rows (he : 0 < ε) (small : ε ≤ 1) (k : ℕ)
    (rows : ∀ i s, RowResp ε 3 ((family L N k).degree i) (fun x => (line γ ε ω o z N x k).rows i s))
    (gaps : ∀ (i : (generators (family L N k).toFamily (cut (k+1))).Label) s,
      ContDiff ℝ 1 (fun x => gap (line γ ε ω o z N x k).energy ((family L N k).flip i.val) s) ∧
      ∀ x, |deriv (fun x => gap (line γ ε ω o z N x k).energy
        ((family L N k).flip i.val) s) x| ≤ 3)
    (i : (family L N (k+1)).Label) (s : Config L) :
    RowResp ε 3 ((family L N (k+1)).degree i)
      (fun x => (line γ ε ω o z N x (k+1)).rows i s) := by
  rcases i with i | ⟨j,c⟩
  · exact rows i.val s
  let F := family L N k
  let hi := cut (k+1)
  let G := generators F.toFamily hi
  let p := j.val+1
  let kids (a : G.Label) : Child (Config L) :=
    ⟨F.degree a.val, F.flip a.val, fun t x => (line γ ε ω o z N x k).rows a.val t,
      fun t x => gap (line γ ε ω o z N x k).energy (F.flip a.val) t⟩
  let seed := c.val.1
  let h := (hull (pieces F hi p c)).card - (pieces F hi p c).card
  change RowResp ε 3 (F.degree seed + (c.val.2.map fun a : G.Label => F.degree a.val).sum + h) _
  by_cases hole : h ≤ 3 * cut k * p
  · have assoc : 3 * cut k * p = 3 * (cut k * p) := Nat.mul_assoc ..
    have word := grouped_resp he small (by norm_num : (0:ℝ) ≤ 3) p c.val kids (F.flip seed)
      (fun t x => (line γ ε ω o z N x k).rows seed t) (F.degree seed) (cut k) (cut_pos k)
      (lower L N k seed) (rows seed)
      (fun a _ => ⟨lower L N k a.val, by
        have low : F.degree a.val < cut (k+1) := a.property.1
        have dbl := cut_double k
        change F.degree a.val ≤ 2 * cut k
        omega, fun t => ⟨gaps a t, rows a.val t⟩⟩)
      (weight (accepted F.toFamily hi seed) p) (weight_budget _ p) s
      (F.degree seed + (c.val.2.map fun a : G.Label => F.degree a.val).sum + h)
      (by
        change F.degree seed + (c.val.2.map fun a : G.Label => F.degree a.val).sum + h ≤
          F.degree seed + (c.val.2.map fun a : G.Label => F.degree a.val).sum + 3 * (cut k * p)
        omega)
      (Nat.le_add_right ..)
    convert word using 1
    funext x
    change layerRows G F.toFamily _
      (fun i t => weight (accepted F.toFamily hi i) p * (line γ ε ω o z N x k).rows i t) p c s = _
    rw [layerRows_eq_ordered, ← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro w _
    rw [GraphRecursion.rowSum_eq_row]
    simp only [List.map_map, Function.comp_def]
    rfl
  · have zero : (fun x => (line γ ε ω o z N x (k+1)).rows (Sum.inr ⟨j,c⟩) s) = fun _ => 0 := by
      funext x
      by_contra nz
      exact hole (hole_bound γ (vary ω (o+z.val) x) o L N (extended ε) k j c s nz)
    rw [zero]
    exact HResp.zero _ _ he.le (by norm_num) (by positivity)

private theorem sqrt_pow {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1) (m : ℕ) :
    ε^((m+1)/2) ≤ (Real.sqrt ε)^m := by
  have h0 := Real.sqrt_nonneg ε
  have h1 : Real.sqrt ε ≤ 1 := (Real.sqrt_le_sqrt small).trans_eq Real.sqrt_one
  calc
    ε^((m+1)/2) = (Real.sqrt ε)^(2*((m+1)/2)) := by rw [pow_mul, Real.sq_sqrt he.le]
    _ ≤ _ := pow_le_pow_of_le_one h0 h1 (by omega)

/-- The slope of a row with the row invariant, in the form used for counting. -/
theorem RowResp.slope {m : ℕ} {f : ℝ → ℝ} (h : RowResp ε 3 m f) (he : 0 < ε) (small : ε ≤ 1)
    (hm : 1 ≤ m) (x : ℝ) : |deriv f x| ≤ 3*(22*Real.sqrt ε)^m/22 := by
  have eq : (22:ℝ)^m = 22^(m-1)*22 := by rw [← pow_succ, Nat.sub_add_cancel hm]
  calc
    _ ≤ 3*22^(m-1)*ε^((m+1)/2) := h.field x
    _ ≤ 3*22^(m-1)*(Real.sqrt ε)^m := by gcongr; exact sqrt_pow he small m
    _ = _ := by rw [mul_pow, eq]; ring

private theorem half_sum (n : ℕ) : ∑ i ∈ range n, (1/2 : ℝ)^(i+1) ≤ 1 := by
  have h : ∑ i ∈ range n, (1/2 : ℝ)^(i+1) = 1 - (1/2)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  linarith [pow_pos (by norm_num : (0:ℝ) < 1/2) n]

/-- **Gap slopes.** If all rows installed before stage `k` satisfy the row
invariant, the difference of the installed energy at two spin rows has
slope at most `3` along the field line. -/
theorem gap_slope (he : 0 < ε) (small : ε ≤ 1) (k : ℕ)
    (rows : ∀ r < k, ∀ i s, RowResp ε 3 ((family L N r).degree i)
      (fun x => (line γ ε ω o z N x r).rows i s))
    (room : readBase*(22*Real.sqrt ε) ≤ 1/2) (s t : Config L) :
    ContDiff ℝ 1 (fun x => (line γ ε ω o z N x k).energy s - (line γ ε ω o z N x k).energy t) ∧
    ∀ x, |deriv (fun x => (line γ ε ω o z N x k).energy s -
      (line γ ε ω o z N x k).energy t) x| ≤ 3 := by
  have fs (i : Fin L) : ContDiff ℝ 1 (fun u : ℝ => (Function.update ω.1 (o+z.val) u) (o+i.val)) := by
    by_cases hz : o+(i.val : ℤ) = o+z.val
    · simp only [hz, Function.update_self]; exact contDiff_id
    · simp only [Function.update_of_ne hz]; exact contDiff_const
  have sm (r : ℕ) := Moment.snapshot_contDiff γ o ε ω L N
    (fun u => Function.update ω.1 (o+z.val) u) fs r
  refine ⟨((sm k).1 s).sub ((sm k).1 t), fun x => ?_⟩
  let T := readBase*(22*Real.sqrt ε)
  have T0 : 0 ≤ T := mul_nonneg (zero_le_one.trans readBase_one_le)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))
  let f (a : Column.Key L N) (u : Config L) (y : ℝ) :=
    Column.keyRow γ (vary ω (o+z.val) y) o (extended ε) a u
  have fsm (a : Column.Key L N) (u : Config L) : ContDiff ℝ 1 (f a u) := (sm a.1).2 a.2 u
  have hf (a : Column.Key L N) (u : Config L) : HasDerivAt (f a u) (deriv (f a u) x) x :=
    ((fsm a u).differentiable (by norm_num) x).hasDerivAt
  have hb (u : Config L) := bare_fiber_deriv ω o u z x
  have side (u : Config L) : HasDerivAt (fun y => (line γ ε ω o z N y k).energy u)
      (spinSign (u z) + ∑ i ∈ Column.bands k k, ∑ a ∈ Column.degreeKeys L N k (i.val+1), deriv (f a u) x) x := by
    have eq : (fun y => (line γ ε ω o z N y k).energy u) = fun y =>
        bareEnergy (vary ω (o+z.val) y) o u +
          ∑ i ∈ Column.bands k k, ∑ a ∈ Column.degreeKeys L N k (i.val+1), f a u y :=
      funext fun y => Column.energy_bands γ (vary ω (o+z.val) y) o (extended ε) (le_refl k) u
    rw [eq]
    exact (hb u).add (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun a _ => hf a u)
  rw [((side s).fun_sub (side t)).deriv]
  have val : spinSign (s z) + ∑ i ∈ Column.bands k k, ∑ a ∈ Column.degreeKeys L N k (i.val+1), deriv (f a s) x -
      (spinSign (t z) + ∑ i ∈ Column.bands k k, ∑ a ∈ Column.degreeKeys L N k (i.val+1), deriv (f a t) x) =
      (spinSign (s z) - spinSign (t z)) + ∑ i ∈ Column.bands k k, ∑ a ∈ Column.degreeKeys L N k (i.val+1),
        (deriv (f a s) x - deriv (f a t) x) := by
    simp only [sum_sub_distrib]
    ring
  rw [val]
  have bare : |spinSign (s z) - spinSign (t z)| ≤ 2 := by
    unfold spinSign
    split <;> split <;> norm_num
  have band (i : Fin (cut k)) :
      |∑ a ∈ Column.degreeKeys L N k (i.val+1), (deriv (f a s) x - deriv (f a t) x)| ≤
        6/22*T^(i.val+1) := by
    let m := i.val+1
    let reads := (Column.degreeKeys L N k m).filter fun a => z ∈ collar a
    have restrict : ∑ a ∈ Column.degreeKeys L N k m, (deriv (f a s) x - deriv (f a t) x) =
        ∑ a ∈ reads, (deriv (f a s) x - deriv (f a t) x) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro a ha miss
      have hz : z ∉ collar a := fun h => miss (mem_filter.mpr ⟨ha,h⟩)
      have flat (u : Config L) : f a u = fun _ => Column.keyRow γ ω o (extended ε) a u :=
        funext fun y => key_line γ o ω _ a hz u y
      rw [flat, flat, deriv_const, deriv_const, sub_self]
    have each (a : Column.Key L N) (ha : a ∈ reads) :
        |deriv (f a s) x - deriv (f a t) x| ≤ 2*(3*(22*Real.sqrt ε)^m/22) := by
      obtain ⟨mem,deg⟩ := mem_filter.mp (mem_filter.mp ha).1
      have early := ((Column.mem_prefix ..).mp mem).1
      change Column.keyDegree a = m at deg
      have resp (u : Config L) : RowResp ε 3 m (f a u) := deg ▸ rows a.1 early a.2 u
      have h1 := (resp s).slope he small (Nat.succ_le_succ (Nat.zero_le _)) x
      have h2 := (resp t).slope he small (Nat.succ_le_succ (Nat.zero_le _)) x
      have := abs_sub (deriv (f a s) x) (deriv (f a t) x)
      linarith
    have card : (reads.card : ℝ) ≤ readBase^m := collar_count k m z
    change |∑ a ∈ Column.degreeKeys L N k m, (deriv (f a s) x - deriv (f a t) x)| ≤ 6/22*T^m
    rw [restrict]
    calc
      _ ≤ ∑ a ∈ reads, 2*(3*(22*Real.sqrt ε)^m/22) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum each)
      _ = reads.card * (6/22*(22*Real.sqrt ε)^m) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ readBase^m * (6/22*(22*Real.sqrt ε)^m) := by
        have := Real.sqrt_nonneg ε
        gcongr
      _ = _ := by dsimp only [T]; rw [mul_pow]; ring
  have tail : ∑ i ∈ Column.bands k k, T^(i.val+1) ≤ 1 := by
    calc
      _ ≤ ∑ i : Fin (cut k), T^(i.val+1) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => pow_nonneg T0 _
      _ = ∑ i ∈ range (cut k), T^(i+1) := Fin.sum_univ_eq_sum_range (fun i => T^(i+1)) (cut k)
      _ ≤ ∑ i ∈ range (cut k), (1/2 : ℝ)^(i+1) :=
        sum_le_sum fun i _ => pow_le_pow_left₀ T0 room _
      _ ≤ 1 := half_sum _
  calc
    _ ≤ |spinSign (s z) - spinSign (t z)| + ∑ i ∈ Column.bands k k,
        |∑ a ∈ Column.degreeKeys L N k (i.val+1), (deriv (f a s) x - deriv (f a t) x)| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    _ ≤ 2 + ∑ i ∈ Column.bands k k, 6/22*T^(i.val+1) := add_le_add bare (sum_le_sum fun i _ => band i)
    _ = 2 + 6/22*∑ i ∈ Column.bands k k, T^(i.val+1) := by rw [mul_sum]
    _ ≤ 3 := by nlinarith

/-- **The row invariant at every rotation.** On every longitudinal field line
of a seeded sample, every extended row of interval-graded degree `m` is at
most `22^(m-1)·ε^(4m)` and has slope at most `3·22^(m-1)·ε^⌈m/2⌉`. -/
theorem run_resp (he : 0 < ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19)
    (room : readBase*(22*Real.sqrt ε) ≤ 1/2) (k : ℕ) :
    ∀ i s, RowResp ε 3 ((family L N k).degree i) (fun x => (line γ ε ω o z N x k).rows i s) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · intro i s
      change HResp ε 3 (4*1) ((1+1)/2) (22^(1-1)) (fun _ => γ * transverse ω (o+i.val))
      apply HResp.const _ he.le (by norm_num) (by norm_num)
      refine (seed i).trans ?_
      norm_num
      exact pow_le_pow_of_le_one he.le small (by norm_num)
    · exact next_rows he small k (ih k (Nat.lt_succ_self k)) fun i s =>
        gap_slope he small k (fun r hr => ih r (Nat.lt_succ_of_lt hr)) room s
          (s + (family L N k).flip i.val)

/-- The value half of the invariant: an extended row of degree `m` is at
most `22^(m-1)·ε^(4m)` on every seeded sample. -/
theorem row_value (he : 0 < ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19)
    (room : readBase*(22*Real.sqrt ε) ≤ 1/2) (z : Fin L) (k : ℕ) (i : (family L N k).Label)
    (s : Config L) :
    |(snapshot γ ω o L N (extended ε) k).rows i s| ≤
      22^((family L N k).degree i-1) * ε^(4*(family L N k).degree i) := by
  have h := (run_resp (z := z) he small seed room k i s).value (ω.1 (o+z.val))
  have same : vary ω (o+z.val) (ω.1 (o+z.val)) = ω := by
    simp [vary, Function.update_eq_self]
  simpa only [line, same] using h

variable (γ : ℝ) (o : ℤ)

/-- **The slope bound with base `22·√ε`.** On every longitudinal field line of
a seeded sample, every installed extended row of interval-graded degree `m`
has slope at most `3·(22√ε)^m`. This is `Column.RowSlope` with `ε^17`
replaced by `√ε`. -/
theorem rowSlopeAt (ε : ℝ) (L N K : ℕ) (he : 0 < ε) (small : ε ≤ 1)
    (room : readBase*(22*Real.sqrt ε) ≤ 1/2) :
    RowSlopeAt γ o (22*Real.sqrt ε) ε L N K := by
  intro ω seed a ha z s x
  have deg := (Column.prefix_degree K ha).1
  have h := (run_resp (N := N) (z := z) he small seed room a.1 a.2 s).slope he small deg x
  refine h.trans ?_
  have : 0 ≤ 3*(22*Real.sqrt ε)^(Column.keyDegree a) := by
    have := Real.sqrt_nonneg ε
    positivity
  change 3*(22*Real.sqrt ε)^(Column.keyDegree a)/22 ≤ 3*(22*Real.sqrt ε)^(Column.keyDegree a)
  linarith

/-- **The column bound (V) for the interval-graded run.** With
`t = 22·readBase·√ε` and `15t < 1/100`, condition (V) holds with
`η = 198·15t/(1−15t) < 2`, window `7m` and `P = 15`, on every joint pivot
fiber of every seeded sample. No hypothesis on the rows remains. -/
theorem columnV (ε : ℝ) (L N K n : ℕ) (sites : Fin n → Fin L)
    (rows : Fin n → Config L) (he : 0 < ε) (small : ε ≤ 1) :
    let t := readBase*(22*Real.sqrt ε)
    let v := fun j => o+((sites j).val : ℤ)
    15*t < 1/100 →
    Moment.ColumnV (fun ω k => (snapshot γ ω o L N (extended ε) k).energy) γ ε o K sites rows
      (onceVisited v \ overloadedWith v (kernel (cut K) (fun m => 7*m) t) (15*t/(1-15*t)) 32)
      (198*(15*t/(1-15*t))) := by
  intro t v room
  have T0 : 0 ≤ t := mul_nonneg (zero_le_one.trans readBase_one_le)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))
  exact columnV_of_slope γ o (22*Real.sqrt ε) ε L N K n sites rows
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))
    (rowSlopeAt γ o ε L N K he small (by change t ≤ 1/2; linarith)) room

/-- **Joint inverse-gap moment on the interval-graded pass event, without a
slope hypothesis.** -/
theorem law_gap_moment (P : DisorderLaw) (S : Finset ℤ) (ε : ℝ) (L N K n : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (piv : S → Fin n)
    (stages : ∀ u, stage u ≤ K)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) (inj : Function.Injective J)
    (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (owns : ∀ e, piv e ∈ J e) (priv : ∀ e w, J w ⊂ J e → piv e ∉ J w)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (he : 0 < ε) (small : ε ≤ 1) (coupling : |γ| ≤ ε^19)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let t := readBase*(22*Real.sqrt ε)
    let v := fun j => o+((sites j).val : ℤ)
    let η := 198*(15*t/(1-15*t))
    15*t < 1/100 →
    (∀ e : S, e.val ∈ onceVisited v \ overloadedWith v (kernel (cut K) (fun m => 7*m) t)
      (15*t/(1-15*t)) 32) →
    (∫⁻ ω in {ω | passing γ ω o L N ε K}, ∏ u : S, ENNReal.ofReal
      ((|stepGap (snapshot γ ω o L N physical (stage u)).energy sites rows (J u)|⁻¹) ^ p)
        ∂law P) ≤
      (BoundedMBL.DressedWindowMoment.cost
        ((2*(P.densityBound : ENNReal)) * ENNReal.ofReal (1/(2-η))) p) ^ S.card := by
  intro t v η room good
  have T0 : 0 ≤ t := mul_nonneg (zero_le_one.trans readBase_one_le)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))
  exact law_gap_moment_of_slope γ o P S (22*Real.sqrt ε) ε L N K n sites rows J stage piv stages
    lam inj nested owns priv address he coupling (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))
    (rowSlopeAt γ o ε L N K he small (by change t ≤ 1/2; linarith)) hp0 hp1 room good

end ImbrieModel.GraphRotation.IntervalGraded.HoleSlope
