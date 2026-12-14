import imbrie.IntervalGradedBridge
import imbrie.IntervalGradedErased

/-! # The bridge factor of a key with a hole

A one-child key whose seed mask `b` lies outside the bare collar of its child
mask `a` has a nonzero row only through the change of the child's divisor
under `b`, when the two numerators do not read the opposite mask. This file
makes the factor explicit and bounds it from both sides.

* `row_pair`, `row_three_terms`: the one-child row without any hypothesis on
  the numerators, as a sum of three responses to the far flips.
* `bridged_abs`: with invariant numerators,
  `|row| = |U|·|B/D(s)|·|D(s+b)−D(s)|·|D(s+b)|⁻¹`.
* `bridged_lower`: if `|D(s)| ≤ |D(s+b)−D(s)|/4` then
  `|row| ≥ |U|·|B/D(s)|/2`. The hole is unpaid at such rows.
* `bridgeWeight`, `gap_change_le`: on the pass event the change of an
  installed gap under a separated flip is at most the sum over bridging
  installed labels of `4·g·(2ε^19)^(order−1)`.
* `installed_order`: a bridging label has order at least two, hence
  `bridgeWeight ≤ 8·g·ε^19·(number of bridging labels)` (`bridgeWeight_le`).
* `bridging_span`, `bridging_span_degree`: the two masks bridged by a label
  come within its number of sites plus twice its read radius, at most seven
  times its degree.
* `holed_row_general`: on the pass event, with no hypothesis on the numerators,
  the row of a one-child key with separated masks is at most
  `ε^(19·degree child)·|ΔU| + M·(|ΔB|·(|D(s)|⁻¹+|D(s+b)|⁻¹) + ε^(19·degree child)·bridgeWeight·|D(s+b)|⁻¹)`
  with `M = g·(2ε^19)^(order seed − 1)`.
* `holed_row_le`: with invariant numerators it is at most
  `M · ε^(19·degree child) · bridgeWeight · |D(s+b)|⁻¹`.
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction
open BoundedMBL (pad)
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.IntervalGraded.Hole
open GraphPhysicalClasses
open _root_.ImbrieModel.GraphRotation.IntervalGraded.Erased
open GraphRecursion (row out)
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-! ## One bracket -/

theorem row_pair (b a : Config L) (U g : Config L → ℝ) (s : Config L) :
    row b U [(a,g)] s = g s * U (s+a) - U s * g (s+b) := by
  simp [row, out]

/-- The one-child row with a physical division, with no assumption on what the
numerators read: the response of the seed to the child's flip, the response of
the child's numerator to the seed's flip, and the response of the divisor. -/
theorem row_three_terms (b a : Config L) (U B D : Config L → ℝ) (s : Config L)
    (h₁ : D s ≠ 0) (h₂ : D (s+b) ≠ 0) :
    row b U [(a, fun t => B t / D t)] s =
      B s / D s * (U (s+a) - U s) - U s * ((B (s+b) - B s) / D (s+b)) +
        U s * B s * (D (s+b) - D s) / (D s * D (s+b)) := by
  rw [row_pair]
  field_simp
  ring

/-- With invariant numerators the bridge is a visible factor of the absolute
value. -/
theorem bridged_abs (E : Config L → ℝ) (a b s : Config L) (B U : Config L → ℝ)
    (hb : B (s+b) = B s) (hu : U (s+a) = U s)
    (h₁ : gap E a s ≠ 0) (h₂ : gap E a (s+b) ≠ 0) :
    |row b U [(a, fun t => B t / gap E a t)] s| =
      |U s| * |B s / gap E a s| * |gap E a (s+b) - gap E a s| * |gap E a (s+b)|⁻¹ := by
  rw [bridged_row E a b s B U hb hu h₁ h₂]
  simp only [abs_mul, abs_div]
  field_simp

/-- A vanishing child numerator gives a zero row, also at a zero divisor. -/
theorem bridged_zero (b a : Config L) (U B D : Config L → ℝ) (s : Config L)
    (hb : B (s+b) = B s) (zero : B s = 0) :
    row b U [(a, fun t => B t / D t)] s = 0 := by
  rw [row_pair, hb, zero]
  simp

/-- **The bridge does not pay below its own size.** If the divisor at `s` is
at most a quarter of its change under the far flip, the row is at least half
of the product of the seed and the child's generator: the same size as for a
key without a hole. -/
theorem bridged_lower (E : Config L → ℝ) (a b s : Config L) (B U : Config L → ℝ)
    (hb : B (s+b) = B s) (hu : U (s+a) = U s)
    (h₁ : gap E a s ≠ 0)
    (near : |gap E a s| ≤ |gap E a (s+b) - gap E a s| / 4) :
    |U s| * |B s / gap E a s| / 2 ≤ |row b U [(a, fun t => B t / gap E a t)] s| := by
  set x := gap E a s with hx
  set y := gap E a (s+b) with hy
  have xpos : 0 < |x| := abs_pos.mpr h₁
  have tri : |y - x| ≤ |y| + |x| := abs_sub _ _
  have ylow : 3 * |x| ≤ |y| := by linarith
  have ypos : 0 < |y| := by linarith
  have h₂ : y ≠ 0 := abs_pos.mp ypos
  rw [bridged_abs E a b s B U hb hu h₁ h₂]
  have diff : |y| / 2 ≤ |y - x| := by
    have := abs_sub_abs_le_abs_sub y x
    linarith
  have fac : (1:ℝ)/2 ≤ |y - x| * |y|⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ypos]
    linarith
  have nn : 0 ≤ |U s| * |B s / x| := by positivity
  calc |U s| * |B s / x| / 2 = |U s| * |B s / x| * (1/2) := by ring
    _ ≤ |U s| * |B s / x| * (|y - x| * |y|⁻¹) := mul_le_mul_of_nonneg_left fac nn
    _ = _ := by ring

/-- Response of a physical generator `B/D` to a far flip: the response of
its numerator against either inverse divisor, plus its own size times the
relative change of the divisor. A divisor may vanish where its numerator does. -/
theorem gen_response (B D : Config L → ℝ) (s b : Config L) {cap W : ℝ} (cap0 : 0 ≤ cap)
    (nz₁ : B s ≠ 0 → D s ≠ 0) (nz₂ : B (s+b) ≠ 0 → D (s+b) ≠ 0)
    (hcap : |B s / D s| ≤ cap) (hW : |D (s+b) - D s| ≤ W) :
    |B s / D s - B (s+b) / D (s+b)| ≤
      |B (s+b) - B s| * (|D s|⁻¹ + |D (s+b)|⁻¹) + cap * W * |D (s+b)|⁻¹ := by
  have W0 : 0 ≤ W := (abs_nonneg _).trans hW
  have i1 : 0 ≤ |D s|⁻¹ := by positivity
  have i2 : 0 ≤ |D (s+b)|⁻¹ := by positivity
  have tail : 0 ≤ cap * W * |D (s+b)|⁻¹ := by positivity
  by_cases z1 : B s = 0
  · rw [z1, zero_div, zero_sub, abs_neg, sub_zero, abs_div, div_eq_mul_inv]
    nlinarith [mul_nonneg (abs_nonneg (B (s+b))) i1]
  by_cases z2 : B (s+b) = 0
  · rw [z2, zero_div, sub_zero, zero_sub, abs_neg, abs_div, div_eq_mul_inv]
    nlinarith [mul_nonneg (abs_nonneg (B s)) i2]
  have d1 := nz₁ z1
  have d2 := nz₂ z2
  have eq : B s / D s - B (s+b) / D (s+b) =
      -((B (s+b) - B s) * (D (s+b))⁻¹) + B s / D s * (D (s+b) - D s) * (D (s+b))⁻¹ := by
    field_simp
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_inv]
  have t1 : |B (s+b) - B s| * |D (s+b)|⁻¹ ≤ |B (s+b) - B s| * (|D s|⁻¹ + |D (s+b)|⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have t2 : |B s / D s| * |D (s+b) - D s| * |D (s+b)|⁻¹ ≤ cap * W * |D (s+b)|⁻¹ := by
    gcongr
  linarith

/-! ## The bridge weight of the run -/

variable (L N) in
/-- Installed labels of rotation `m+1` whose read collar meets both masks. -/
def bridging (m : ℕ) (a b : Config L) : Finset (family L N m).Label :=
  univ.filter fun i : (family L N m).Label =>
    installed (family L N m).toFamily (cut (m+1)) i ∧
    ¬Disjoint (pad (rowRadius m) ((family L N m).sites i)) (maskSites a) ∧
    ¬Disjoint (pad (rowRadius m) ((family L N m).sites i)) (maskSites b)

variable (L N) in
/-- Sum over the bridging labels of all earlier rotations of four times the
erased bound of their rows. It depends on the labels only. -/
def bridgeWeight (g ε : ℝ) (K : ℕ) (a b : Config L) : ℝ :=
  ∑ m ∈ range K, ∑ i ∈ bridging L N m a b, 4 * (g * (2*ε^19)^(order L N m i - 1))

variable (L N) in
/-- Number of bridging labels over all earlier rotations. -/
def bridgeCount (K : ℕ) (a b : Config L) : ℕ :=
  ∑ m ∈ range K, (bridging L N m a b).card

private theorem unpack_length'' {ι κ : Type} (p : ℕ) (w : Word ι κ p) :
    (unpack p w).2.length = p := by
  induction p with
  | zero => rfl
  | succ p ih => obtain ⟨a,v⟩ := w; exact congrArg Nat.succ (ih v)

/-- Every label after the first rotation has at least two bare flips. -/
theorem two_le_order (k : ℕ) (i : (family L N (k+1)).Label) : 2 ≤ order L N (k+1) i := by
  induction k with
  | zero =>
    rcases i with i | ⟨j,c⟩
    · have deg : cut 1 ≤ 1 := i.property
      rw [first_cuts.2.1] at deg
      omega
    · obtain ⟨w,_,hw⟩ := mem_image.mp c.property
      have card : c.val.2.card = j.val+1 := by
        rw [← hw]
        exact unpack_length'' _ w
      change 2 ≤ order L N 0 c.val.1 + (c.val.2.map fun i => order L N 0 i.val).sum
      have : (c.val.2.map fun i : (generators (family L N 0).toFamily (cut 1)).Label =>
          order L N 0 i.val).sum = c.val.2.card := by
        simp [order]
      rw [this, card]
      change 2 ≤ 1 + (j.val+1)
      omega
  | succ k ih =>
    rcases i with i | ⟨j,c⟩
    · exact ih i.val
    · exact (ih c.val.1).trans (Nat.le_add_right _ _)

/-- An installed label has at least two bare flips. -/
theorem installed_order (m : ℕ) (i : (family L N m).Label)
    (inst : installed (family L N m).toFamily (cut (m+1)) i) : 2 ≤ order L N m i := by
  cases m with
  | zero =>
    exfalso
    let x : Fin L := i
    have zero : (Pi.single x (1 : Fin 2) : Config L) = 0 := inst.2
    have h : (Pi.single x (1 : Fin 2) : Config L) x = 0 := congrFun zero x
    rw [Pi.single_eq_same] at h
    exact absurd h (by decide)
  | succ m => exact two_le_order m i

theorem bridgeWeight_nonneg {g ε : ℝ} (hg : 0 ≤ g) (he : 0 ≤ ε) (K : ℕ) (a b : Config L) :
    0 ≤ bridgeWeight L N g ε K a b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

/-- Each bridging label weighs at most `8·g·ε^19`. -/
theorem bridgeWeight_le {g ε : ℝ} (hg : 0 ≤ g) (he : 0 ≤ ε) (small : 2*ε^19 ≤ 1) (K : ℕ)
    (a b : Config L) :
    bridgeWeight L N g ε K a b ≤ 8 * g * ε^19 * bridgeCount L N K a b := by
  unfold bridgeWeight bridgeCount
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  have each (i) (hi : i ∈ bridging L N m a b) :
      4 * (g * (2*ε^19)^(order L N m i - 1)) ≤ 8*g*ε^19 := by
    have two := installed_order m i (mem_filter.mp hi).2.1
    have x0 : 0 ≤ 2*ε^19 := by positivity
    have pw : (2*ε^19)^(order L N m i - 1) ≤ (2*ε^19)^1 :=
      pow_le_pow_of_le_one x0 small (by omega)
    rw [pow_one] at pw
    nlinarith [mul_le_mul_of_nonneg_left pw hg]
  refine (sum_le_sum each).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

/-- **How far a bridging label reaches.** A label that bridges two masks has
flipped sites `x`, `y` of the two masks within its number of sites plus twice
its read radius. -/
theorem bridging_span (m : ℕ) (a b : Config L) (i : (family L N m).Label)
    (hi : i ∈ bridging L N m a b) :
    ∃ x ∈ maskSites a, ∃ y ∈ maskSites b,
      x.val + 1 ≤ y.val + (family L N m).degree i + 2 * rowRadius m ∧
      y.val + 1 ≤ x.val + (family L N m).degree i + 2 * rowRadius m := by
  obtain ⟨_, ha, hb⟩ := (mem_filter.mp hi).2
  obtain ⟨x, hx, xa⟩ := not_disjoint_iff.mp ha
  obtain ⟨y, hy, yb⟩ := not_disjoint_iff.mp hb
  obtain ⟨u, hu, xu⟩ := mem_biUnion.mp hx
  obtain ⟨w, hw, yw⟩ := mem_biUnion.mp hy
  simp only [ball, mem_filter, mem_univ, true_and] at xu yw
  have geo := geometry L N m
  have size := geo.size i
  have span (p q : Fin L) (hp : p ∈ (family L N m).sites i) (hq : q ∈ (family L N m).sites i)
      (le : p ≤ q) : q.val + 1 ≤ p.val + (family L N m).degree i := by
    have sub := card_le_card (geo.interval i p hp q hq)
    rw [Fin.card_Icc] at sub
    have : p.val ≤ q.val := le
    omega
  refine ⟨x, xa, y, yb, ?_⟩
  rcases le_total u w with le | le
  · have := span u w hu hw le
    have : u.val ≤ w.val := le
    omega
  · have := span w u hw hu le
    have : w.val ≤ u.val := le
    omega

/-- In terms of the degree alone: the two masks come within seven times the
degree of the bridging label. The read radius `3·cut (m-1)` is at most three
times the degree, so the collar may bridge more sites than the label has. -/
theorem bridging_span_degree (m : ℕ) (a b : Config L) (i : (family L N m).Label)
    (hi : i ∈ bridging L N m a b) :
    ∃ x ∈ maskSites a, ∃ y ∈ maskSites b,
      x.val + 1 ≤ y.val + 7 * (family L N m).degree i ∧
      y.val + 1 ≤ x.val + 7 * (family L N m).degree i := by
  obtain ⟨x, hx, y, hy, h1, h2⟩ := bridging_span m a b i hi
  have rad : rowRadius m ≤ 3 * (family L N m).degree i := by
    cases m with
    | zero => exact Nat.zero_le _
    | succ k =>
      have := lower L N (k+1) i
      have := cut_mono k
      change 3 * cut k ≤ _
      omega
  exact ⟨x, hx, y, hy, by omega, by omega⟩

variable (γ : ℝ) (ω : Disorder) (o : ℤ)

/-- **Bridge bound.** On the pass event the change of the installed gap of
`a` under a flip `b` outside its bare collar is at most the bridge weight. -/
theorem gap_change_le {g ε : ℝ} (hg : 0 ≤ g) (he : 0 ≤ ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ g) (K : ℕ)
    (pass : passing γ ω o L N ε K) (a b s : Config L)
    (sep : Disjoint (pad 1 (maskSites a)) (maskSites b)) :
    |gap (snapshot γ ω o L N physical K).energy a (s+b) -
        gap (snapshot γ ω o L N physical K).energy a s| ≤ bridgeWeight L N g ε K a b := by
  rw [run_gap_bridge γ ω o L N physical K a b s sep]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have passm : passing γ ω o L N ε m :=
    Moment.passing_before γ o ε ω L N (mem_range.mp hm).le pass
  have v (t : Config L) := spine_bound γ ω o L N hg he small seed m passm i t
  set M := g * (2*ε^19)^(order L N m i - 1)
  simp only [gap]
  have h1 := abs_le.mp (v (s+b))
  have h2 := abs_le.mp (v (s+b+a))
  have h3 := abs_le.mp (v s)
  have h4 := abs_le.mp (v (s+a))
  rw [abs_le]
  constructor <;> linarith

/-- The row of a one-child key on the pass event for any bound `W` on the
change of the child's divisor under the seed's mask. -/
theorem holed_row_of_bridge {g ε : ℝ} (hg : 0 ≤ g) (he0 : 0 < ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ g) (K : ℕ)
    (pass : passing γ ω o L N ε (K+1)) (j : Fin N)
    (c : (layer (generators (family L N K).toFamily (cut (K+1))) (family L N K).toFamily
      (j.val+1)).Label)
    (Q : (generators (family L N K).toFamily (cut (K+1))).Label) (hc : c.val.2 = {Q})
    (s : Config L) {W : ℝ}
    (ubridge : |gap (snapshot γ ω o L N physical K).energy ((family L N K).flip Q.val)
        (s + (family L N K).flip c.val.1) -
      gap (snapshot γ ω o L N physical K).energy ((family L N K).flip Q.val) s| ≤ W) :
    let X := snapshot γ ω o L N physical K
    let a := (family L N K).flip Q.val
    let b := (family L N K).flip c.val.1
    |(snapshot γ ω o L N physical (K+1)).rows (Sum.inr ⟨j,c⟩) s| ≤
      ε^(19*(family L N K).degree Q.val) * |X.rows c.val.1 (s+a) - X.rows c.val.1 s| +
      g * (2*ε^19)^(order L N K c.val.1 - 1) *
        (|X.rows Q.val (s+b) - X.rows Q.val s| *
            (|gap X.energy a s|⁻¹ + |gap X.energy a (s+b)|⁻¹) +
          ε^(19*(family L N K).degree Q.val) * W *
            |gap X.energy a (s+b)|⁻¹) := by
  intro X a b
  have he : 0 ≤ ε := he0.le
  let F := (family L N K).toFamily
  let hi := cut (K+1)
  let G := generators F hi
  let gr := genRows F hi physical X.energy X.rows
  let p := j.val+1
  let M := g * (2*ε^19)^(order L N K c.val.1 - 1)
  let cap := ε^(19*F.degree Q.val)
  let R := cap * |X.rows c.val.1 (s+a) - X.rows c.val.1 s| +
    M * (|X.rows Q.val (s+b) - X.rows Q.val s| *
        (|gap X.energy a s|⁻¹ + |gap X.energy a (s+b)|⁻¹) + cap * W * |gap X.energy a (s+b)|⁻¹)
  have W0 : 0 ≤ W := (abs_nonneg _).trans ubridge
  have M0 : 0 ≤ M := by positivity
  have cap0 : 0 ≤ cap := by positivity
  have R0 : 0 ≤ R := by positivity
  change |layerRows G F gr (fun i u => weight (accepted F hi i) p * X.rows i u) p c s| ≤ R
  rw [layerRows_eq_ordered]
  have pos : 0 < ε^(F.degree Q.val) := pow_pos he0 _
  have floor (t : Config L) (nz : X.rows Q.val t ≠ 0) : gap X.energy a t ≠ 0 :=
    abs_pos.mp (pos.trans_le (pass.2 Q t nz).1)
  have hcap : |X.rows Q.val s / gap X.energy a s| ≤ cap := gen_abs_le he pass.2 Q s
  have useed : |X.rows c.val.1 s| ≤ M :=
    spine_bound γ ω o L N hg he small seed K pass.1 c.val.1 s
  have resp := gen_response (X.rows Q.val) (gap X.energy a) s b cap0
    (floor s) (floor (s+b)) hcap ubridge
  have each (w) (hw : w ∈ orderings p c.val) :
      |weight (accepted F hi c.val.1) p * row (F.flip c.val.1) (X.rows c.val.1)
        ((unpack p w).2.map fun i => (G.flip i, gr i)) s| ≤
        |weight (accepted F hi c.val.1) p| * R := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have labels : ((unpack p w).2 : Multiset G.Label) = {Q} :=
      (congrArg Prod.snd (mem_filter.mp hw).2).trans hc
    have list : (unpack p w).2 = [Q] := Multiset.coe_eq_singleton.mp labels
    rw [list]
    change |row b (X.rows c.val.1) [(a, fun t => X.rows Q.val t / gap X.energy a t)] s| ≤ R
    rw [row_pair]
    have split : X.rows Q.val s / gap X.energy a s * X.rows c.val.1 (s+a) -
        X.rows c.val.1 s * (X.rows Q.val (s+b) / gap X.energy a (s+b)) =
        X.rows Q.val s / gap X.energy a s * (X.rows c.val.1 (s+a) - X.rows c.val.1 s) +
        X.rows c.val.1 s * (X.rows Q.val s / gap X.energy a s -
          X.rows Q.val (s+b) / gap X.energy a (s+b)) := by ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    dsimp only [R]
    gcongr
  have total := (abs_sum_le_sum_abs _ _).trans (sum_le_sum each)
  rw [sum_const, nsmul_eq_mul] at total
  refine total.trans ?_
  have wt := weight_abs_le (accepted F hi c.val.1) p
  have c1 : ((orderings p c.val).card : ℝ) ≤ p.factorial := by
    exact_mod_cast orderings_card p c.val
  have fpos : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have card : ((orderings p c.val).card : ℝ) * |weight (accepted F hi c.val.1) p| ≤ 1 := by
    calc _ ≤ (p.factorial : ℝ) * (1 / p.factorial) :=
          mul_le_mul c1 wt (abs_nonneg _) fpos.le
      _ = 1 := by field_simp
  calc _ = ((orderings p c.val).card * |weight (accepted F hi c.val.1) p|) * R := by ring
    _ ≤ 1 * R := mul_le_mul_of_nonneg_right card R0
    _ = R := one_mul R

/-- **Row of a one-child key with separated masks on the pass event, with no
hypothesis on the numerators.** Three responses to far flips: of the seed to
the child's mask, of the child's numerator to the seed's mask, and of the
child's divisor to the seed's mask. The last is bounded by the bridge weight. -/
theorem holed_row_general {g ε : ℝ} (hg : 0 ≤ g) (he0 : 0 < ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ g) (K : ℕ)
    (pass : passing γ ω o L N ε (K+1)) (j : Fin N)
    (c : (layer (generators (family L N K).toFamily (cut (K+1))) (family L N K).toFamily
      (j.val+1)).Label)
    (Q : (generators (family L N K).toFamily (cut (K+1))).Label) (hc : c.val.2 = {Q})
    (s : Config L)
    (sep : Disjoint (pad 1 (maskSites ((family L N K).flip Q.val)))
      (maskSites ((family L N K).flip c.val.1))) :
    let X := snapshot γ ω o L N physical K
    let a := (family L N K).flip Q.val
    let b := (family L N K).flip c.val.1
    |(snapshot γ ω o L N physical (K+1)).rows (Sum.inr ⟨j,c⟩) s| ≤
      ε^(19*(family L N K).degree Q.val) * |X.rows c.val.1 (s+a) - X.rows c.val.1 s| +
      g * (2*ε^19)^(order L N K c.val.1 - 1) *
        (|X.rows Q.val (s+b) - X.rows Q.val s| *
            (|gap X.energy a s|⁻¹ + |gap X.energy a (s+b)|⁻¹) +
          ε^(19*(family L N K).degree Q.val) * bridgeWeight L N g ε K a b *
            |gap X.energy a (s+b)|⁻¹) :=
  holed_row_of_bridge γ ω o hg he0 small seed K pass j c Q hc s
    (gap_change_le γ ω o hg he0.le small seed K pass.1 _ _ s sep)

/-- **Row of a one-child key with a hole on the pass event.** If neither
numerator reads the opposite mask at `s`, the seed is erased along its spine,
the child is bounded by its passed amplitude test at its full degree, and the
hole is paid by the bridge weight against one inverse divisor of the child at
the row shifted by the seed's mask. -/
theorem holed_row_le {g ε : ℝ} (hg : 0 ≤ g) (he0 : 0 < ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ g) (K : ℕ)
    (pass : passing γ ω o L N ε (K+1)) (j : Fin N)
    (c : (layer (generators (family L N K).toFamily (cut (K+1))) (family L N K).toFamily
      (j.val+1)).Label)
    (Q : (generators (family L N K).toFamily (cut (K+1))).Label) (hc : c.val.2 = {Q})
    (s : Config L)
    (sep : Disjoint (pad 1 (maskSites ((family L N K).flip Q.val)))
      (maskSites ((family L N K).flip c.val.1)))
    (hb : (snapshot γ ω o L N physical K).rows Q.val (s + (family L N K).flip c.val.1) =
      (snapshot γ ω o L N physical K).rows Q.val s)
    (hu : (snapshot γ ω o L N physical K).rows c.val.1 (s + (family L N K).flip Q.val) =
      (snapshot γ ω o L N physical K).rows c.val.1 s) :
    |(snapshot γ ω o L N physical (K+1)).rows (Sum.inr ⟨j,c⟩) s| ≤
      g * (2*ε^19)^(order L N K c.val.1 - 1) * ε^(19*(family L N K).degree Q.val) *
        bridgeWeight L N g ε K ((family L N K).flip Q.val) ((family L N K).flip c.val.1) *
        |gap (snapshot γ ω o L N physical K).energy ((family L N K).flip Q.val)
          (s + (family L N K).flip c.val.1)|⁻¹ := by
  have h := holed_row_general γ ω o hg he0 small seed K pass j c Q hc s sep
  simp only [hb, hu, sub_self, abs_zero, mul_zero, zero_mul, zero_add] at h
  refine h.trans_eq ?_
  ring

end ImbrieModel.GraphRotation.IntervalGraded.Hole
