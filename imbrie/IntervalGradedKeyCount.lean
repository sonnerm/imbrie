import imbrie.IntervalGradedReach
import imbrie.GraphMultisetCount

/-! # Rooted keys of the interval-graded run: an explicit `C^d` count

Root of a label: its *anchor*, the site of its bare seed, followed along the
distinguished seeds (`anchor`). The anchor lies in the label's interval of
sites (`anchor_mem`), every site of the label lies within its degree of the
anchor (`sites_near`), and the read window `pad (3·cut k) (sites i)` of
`linear_reach` lies within `4·degree` of the anchor (`window_near`). So every
key whose floor test reads a given site `x` is counted from the at most
`8d+1` roots near `x`.

Main results.
* `rooted_card_le`: at every rotation `k`, in every box and for every working
  arity `N`, the number of labels of degree `d` anchored at `z` is at most
  `keyBase^d` with `keyBase = 2·e^67` (`keyBase_le`), a numeral.
* `reading_card_le`: labels of degree `d` whose read window contains a given
  site number at most `(9·keyBase)^d`.

The one-rotation step (`rooted_step`) follows `GraphKeyCount.rooted_step`:
a new key is encoded by its seed and the multiplicity function of its
children among the generators anchored within `n` of the anchor. In the
interval-graded run a label of degree `n` sits in an interval of at most `n`
sites, so the placement factor is `2n+1 ≤ 3n`, with no rotation dependence.
Multisets are counted through multiplicities. The hole charge only lowers the
children's total degree; the resulting sum over totals costs a factor `2`,
absorbed by `e^{(log 2/(2 cut k)) n}`.
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction
open BoundedMBL (pad)
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.IntervalGraded.KeyCount
open GraphPhysicalClasses GraphMultisetCount
attribute [local instance] Classical.propDecidable

/-- The anchor of a label: the site of its bare seed, followed along the
distinguished seeds. -/
def anchor (L N : ℕ) : (k : ℕ) → (family L N k).Label → Fin L
  | 0, i => (i : Fin L)
  | k+1, i => match (i : (outgoing (family L N k).toFamily (cut (k+1)) N).Label) with
    | .inl i => anchor L N k i.val
    | .inr ⟨_,c⟩ => anchor L N k c.val.1

theorem anchor_mem {L N : ℕ} (k : ℕ) (i : (family L N k).Label) :
    anchor L N k i ∈ (family L N k).sites i := by
  induction k with
  | zero => exact mem_singleton_self (i : Fin L)
  | succ k ih =>
    rcases i with i | ⟨j,c⟩
    · exact ih i.val
    · exact subset_hull _ (mem_union_left _ (ih c.val.1))

private theorem interval_span {L : ℕ} {I : Region L} (hI : IsInterval I) {u v : Fin L}
    (hu : u ∈ I) (hv : v ∈ I) : u.val < v.val + I.card := by
  have count := card_le_card (hI v hv u hu)
  rw [Fin.card_Icc] at count
  have pos := card_pos.mpr ⟨u,hu⟩
  omega

/-- All sites of a label lie within its degree of its anchor. -/
theorem sites_near {L N : ℕ} (k : ℕ) (i : (family L N k).Label) {x : Fin L}
    (hx : x ∈ (family L N k).sites i) : x ∈ ball (anchor L N k i) ((family L N k).degree i) := by
  have geo := geometry L N k
  have a := anchor_mem k i
  have h₁ := interval_span (geo.interval i) hx a
  have h₂ := interval_span (geo.interval i) a hx
  have size := geo.size i
  exact mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩

/-- The read window of `linear_reach` lies within four times the degree of
the anchor. -/
theorem window_near {L N : ℕ} (k : ℕ) (i : (family L N k).Label) {x : Fin L}
    (hx : x ∈ pad (3*cut k) ((family L N k).sites i)) :
    x ∈ ball (anchor L N k i) (4*(family L N k).degree i) := by
  obtain ⟨y,hy,near⟩ := mem_biUnion.mp hx
  have h := sites_near k i hy
  have lo := lower L N k i
  simp only [ball, mem_filter, mem_univ, true_and] at h near ⊢
  omega

def rooted (L N k n : ℕ) (z : Fin L) :=
  univ.filter fun i : (family L N k).Label =>
    (family L N k).degree i = n ∧ anchor L N k i = z

theorem mem_rooted {L N k n : ℕ} {z : Fin L} {i : (family L N k).Label} :
    i ∈ rooted L N k n z ↔ (family L N k).degree i = n ∧ anchor L N k i = z := by
  simp [rooted]

variable {L N : ℕ}

private abbrev Gens (L N k : ℕ) := generators (family L N k).toFamily (cut (k+1))
private abbrev Birth (L N k : ℕ) (j : Fin N) :=
  (layer (Gens L N k) (family L N k).toFamily (j.val+1)).Label

private def nearKids (L N k n : ℕ) (z : Fin L) :=
  univ.filter (fun i : (Gens L N k).Label => anchor L N k i.val ∈ ball z n)

private theorem unpack_length {ι κ : Type} (p : ℕ) (w : Word ι κ p) :
    (unpack p w).2.length = p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    obtain ⟨_,w⟩ := w
    exact congrArg Nat.succ (ih w)

private theorem arity {k : ℕ} (j : Fin N) (c : Birth L N k j) : c.val.2.card = j.val+1 := by
  obtain ⟨w,_,hw⟩ := mem_image.mp c.property
  rw [← hw]
  change (unpack (j.val+1) w).2.length = j.val+1
  exact unpack_length _ w

private theorem birth_mem {k n : ℕ} {z : Fin L} {j : Fin N} {c : Birth L N k j}
    (h : (Sum.inr ⟨j,c⟩ : (family L N (k+1)).Label) ∈ rooted L N (k+1) n z) :
    c.val.1 ∈ rooted L N k ((family L N k).degree c.val.1) z ∧
    (∀ i ∈ c.val.2, i ∈ nearKids L N k n z) ∧
    (family L N k).degree c.val.1 + (c.val.2.map (Gens L N k).degree).sum ≤ n ∧
    (family L N k).degree c.val.1 < n ∧ 2*cut k ≤ n := by
  let G := Gens L N k
  let F := (family L N k).toFamily
  obtain ⟨deg,anchorEq⟩ := mem_rooted.mp h
  let new : (family L N (k+1)).Label := Sum.inr ⟨j,c⟩
  have degEq : (family L N (k+1)).degree new =
      (layer G F (j.val+1)).degree c +
        ((hull (pieces (family L N k) (cut (k+1)) (j.val+1) c)).card -
          (pieces (family L N k) (cut (k+1)) (j.val+1) c).card) := rfl
  have layerEq : (layer G F (j.val+1)).degree c =
      (family L N k).degree c.val.1 + (c.val.2.map (Gens L N k).degree).sum := rfl
  have size := layer_lower G F (fun g => lower L N k g.val) (lower L N k) (j.val+1) c
  change anchor L N k c.val.1 = z at anchorEq
  refine ⟨mem_rooted.mpr ⟨rfl,anchorEq⟩,?_,?_,?_,?_⟩
  · intro a ha
    have inPieces : anchor L N k a.val ∈ pieces (family L N k) (cut (k+1)) (j.val+1) c :=
      mem_union_right _ (mem_biUnion.mpr ⟨a,Multiset.mem_toFinset.mpr ha,anchor_mem k a.val⟩)
    have near := sites_near (k+1) new (subset_hull _ inPieces)
    change anchor L N k a.val ∈ ball (anchor L N k c.val.1) _ at near
    rw [anchorEq, deg] at near
    exact mem_filter.mpr ⟨mem_univ _,near⟩
  · rw [← deg, degEq, ← layerEq]; omega
  · have card := arity j c
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < c.val.2.card)
    have pos := (cut_pos k).trans (lower L N k a.val)
    have le := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (Gens L N k).degree ha)
    change 1 ≤ (Gens L N k).degree a at pos
    rw [← deg, degEq, layerEq]
    omega
  · have : 2*cut k ≤ (j.val+1+1)*cut k := Nat.mul_le_mul_right _ (by omega)
    rw [← deg, degEq]
    omega

private theorem multiplicities {ι : Type*} [DecidableEq ι] (T : Finset ι) (d : ι → ℕ)
    (m : Multiset ι) (near : ∀ a ∈ m, a ∈ T) (pos : ∀ i ∈ T, 1 ≤ d i) :
    (fun i : ↥T => m.count i.val) ∈ multisets (fun i : ↥T => d i.val) (m.map d).sum := by
  have eq : ∑ i : ↥T, m.count i.val * d i.val = (m.map d).sum := by
    calc
      _ = ∑ i ∈ T, m.count i * d i := Finset.sum_attach T _
      _ = ∑ i ∈ m.toFinset, m.count i * d i := (sum_subset
        (fun i hi => near i (Multiset.mem_toFinset.mp hi))
        (fun i _ miss => by simp [Multiset.count_eq_zero.mpr (fun h => miss (Multiset.mem_toFinset.mpr h))])).symm
      _ = _ := by simpa using (Finset.sum_multiset_map_count m d).symm
  apply mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_),eq⟩
  have single := single_le_sum (s := (univ : Finset T)) (f := fun j => m.count j.val * d j.val)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [eq] at single
  exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (pos _ i.property)).trans single)

/-- Multiplicity functions of total degree at most `M`. -/
private def upTo {τ : Type*} [Fintype τ] [DecidableEq τ] (d : τ → ℕ) (M : ℕ) :=
  (range (M+1)).biUnion (multisets d)

private theorem geom_two {x : ℝ} (x2 : 2 ≤ x) (M : ℕ) : ∑ m ∈ range (M+1), x^m ≤ 2*x^M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, pow_succ]
    have : 0 ≤ x^M := by positivity
    nlinarith

private theorem ball_count {ι : Type*} [DecidableEq ι] (z : Fin L) (r : ℕ)
    (S : Fin L → Finset ι) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ((S i).card : ℝ) ≤ b) :
    (((ball z r).biUnion S).card : ℝ) ≤ (2*r+1)*b := by
  calc
    _ ≤ ∑ i ∈ ball z r, ((S i).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := ball z r) (t := S))
    _ ≤ ∑ _i ∈ ball z r, b := sum_le_sum fun i _ => h i
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast MFI.card_ball_le z r) hb

private theorem near_count {k n : ℕ} (z : Fin L) {a : ℝ} (ha : 0 ≤ a)
    (old : ∀ m z, ((rooted L N k m z).card : ℝ) ≤ a^m) (hn : 1 ≤ n) (m : ℕ) :
    ((univ.filter (fun i : ↥(nearKids L N k n z) => (Gens L N k).degree i.val = m)).card : ℝ)
      ≤ (3*n*1)*a^m := by
  have inj := card_le_card_of_injOn (s := univ.filter (fun i : ↥(nearKids L N k n z) =>
      (Gens L N k).degree i.val = m)) (t := (ball z n).biUnion (rooted L N k m))
    (fun i => i.val.val) (fun i hi => by
      have site := (mem_filter.mp i.property).2
      exact mem_biUnion.mpr ⟨_,site,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,rfl⟩⟩)
    (fun _ _ _ _ eq => Subtype.ext (Subtype.ext eq))
  have h := (Nat.cast_le (α := ℝ)).mpr inj |>.trans (ball_count z n _ (pow_nonneg ha _) (old m))
  apply h.trans (mul_le_mul_of_nonneg_right _ (pow_nonneg ha m))
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- One rotation of the anchored count. A new key is encoded by its seed and
the multiplicities of its children among the labels anchored near the new
anchor. Its hole charge only lowers the total degree of the children. -/
theorem rooted_step (L N k : ℕ) {a s : ℝ} (a2 : 2 ≤ a) (s0 : 0 < s)
    (old : ∀ m z, ((rooted L N k m z).card : ℝ) ≤ a^m) (z : Fin L) (n : ℕ) :
    ((rooted L N (k+1) n z).card : ℝ) ≤ (rooted L N k n z).card +
      if 2*cut k ≤ n then ∑ b ∈ range n, ((rooted L N k b z).card : ℝ) *
        (a^(n-b)*Real.exp (s*((n-b : ℕ) : ℝ)) *
          Real.exp ((2*3*1*(Real.exp (-s*cut k)/(1-Real.exp (-s))) + Real.log 2/(2*cut k))*n))
        else 0 := by
  classical
  let T := nearKids L N k n z
  let G := Gens L N k
  let F := (family L N k).toFamily
  let d (i : ↥T) := G.degree i.val
  let encode : (family L N (k+1)).Label → F.Label ⊕ (F.Label × (↥T → ℕ))
    | .inl i => .inl i.val
    | .inr ⟨_,c⟩ => .inr (c.val.1,fun t => c.val.2.count t.val)
  let S := rooted L N (k+1) n z
  let target := (rooted L N k n z).disjSum (if 2*cut k ≤ n then
    (range n).biUnion (fun b => (rooted L N k b z) ×ˢ upTo d (n-b)) else ∅)
  have maps : ∀ i ∈ S, encode i ∈ target := by
    rintro (i|⟨j,c⟩) hi
    · exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
    · obtain ⟨seed,near,total,lt,large⟩ := birth_mem hi
      apply inr_mem_disjSum.mpr
      simp only [large,↓reduceIte]
      apply mem_biUnion.mpr
      refine ⟨(family L N k).degree c.val.1,mem_range.mpr lt,mem_product.mpr ⟨seed,?_⟩⟩
      apply mem_biUnion.mpr
      refine ⟨(c.val.2.map (Gens L N k).degree).sum, mem_range.mpr (by omega), ?_⟩
      exact multiplicities T G.degree _ near (fun t _ => (cut_pos k).trans (lower L N k t.val))
  have inject : Set.InjOn encode S := by
    rintro (i|⟨j,c⟩) hi (i'|⟨j',c'⟩) hi' eq
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj eq))
    · contradiction
    · contradiction
    · have pair := Sum.inr.inj eq
      have equal : c.val.2 = c'.val.2 := by
        apply Multiset.ext.mpr
        intro t
        by_cases ht : t ∈ T
        · exact congrFun (congrArg Prod.snd pair) ⟨t,ht⟩
        · have absent := fun (h : t ∈ c.val.2) => ht ((birth_mem hi).2.1 t h)
          have absent' := fun (h : t ∈ c'.val.2) => ht ((birth_mem hi').2.1 t h)
          simp [Multiset.count_eq_zero.mpr absent,Multiset.count_eq_zero.mpr absent']
      have sizes := congrArg Multiset.card equal
      rw [arity j c,arity j' c'] at sizes
      obtain rfl : j = j' := Fin.ext (by omega)
      have seedEq : c.val.1 = c'.val.1 := congrArg (Prod.fst : F.Label × (↥T → ℕ) → F.Label) pair
      have keyEq : c = c' := Subtype.ext (Prod.ext seedEq equal)
      cases keyEq
      rfl
  have bound := (Nat.cast_le (α := ℝ)).mpr (card_le_card_of_injOn encode maps inject)
  dsimp only [target] at bound
  rw [card_disjSum,Nat.cast_add] at bound
  apply bound.trans (add_le_add_right _ _)
  split_ifs with large
  · have hn := (cut_pos k).trans (by omega : cut k ≤ n)
    let ρ := 2*3*1*(Real.exp (-s*cut k)/(1-Real.exp (-s)))
    have sized (m : ℕ) := multiset_count_vertex d m (cut k) n a2 s0
      (c := 3) (by norm_num) (K := 1) (by norm_num) (cut_pos k)
      (fun t => lower L N k t.val.val)
      (near_count z (by linarith : 0 ≤ a) old hn)
    have two : (2:ℝ) ≤ Real.exp (Real.log 2/(2*cut k)*n) := by
      have c0 : (0:ℝ) < 2*cut k := by have := cut_pos k; positivity
      have : Real.log 2 ≤ Real.log 2/(2*cut k)*n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ c0]
        have ln : (2*cut k:ℝ) ≤ n := by exact_mod_cast large
        exact mul_le_mul_of_nonneg_left ln (Real.log_nonneg (by norm_num))
      calc (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.mpr this
    have upTo_count (M : ℕ) : ((upTo d M).card : ℝ) ≤
        a^M*Real.exp (s*(M : ℝ)) * Real.exp ((ρ + Real.log 2/(2*cut k))*n) := by
      have x2 : 2 ≤ a*Real.exp s := by
        have := Real.one_le_exp s0.le; nlinarith
      calc
        _ ≤ ∑ m ∈ range (M+1), ((multisets d m).card : ℝ) := by
          exact_mod_cast card_biUnion_le
        _ ≤ ∑ m ∈ range (M+1), (a*Real.exp s)^m * Real.exp (ρ*n) := by
          apply sum_le_sum
          intro m _
          refine (sized m).trans_eq ?_
          rw [mul_pow, ← Real.exp_nat_mul, mul_comm (m:ℝ) s]
        _ = (∑ m ∈ range (M+1), (a*Real.exp s)^m) * Real.exp (ρ*n) := by rw [sum_mul]
        _ ≤ (2*(a*Real.exp s)^M) * Real.exp (ρ*n) := by gcongr; exact geom_two x2 M
        _ ≤ (a*Real.exp s)^M * (Real.exp (Real.log 2/(2*cut k)*n) * Real.exp (ρ*n)) := by
          have X0 := pow_pos (by positivity : 0 < a*Real.exp s) M
          have := mul_le_mul_of_nonneg_right two (Real.exp_pos (ρ*n)).le
          rw [mul_comm 2 _, mul_assoc]
          exact mul_le_mul_of_nonneg_left this X0.le
        _ = _ := by
          rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_add, add_mul, mul_comm (M:ℝ) s, add_comm]
    calc
      _ ≤ ∑ b ∈ range n, (((rooted L N k b z) ×ˢ upTo d (n-b)).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range n) (t := fun b =>
          (rooted L N k b z) ×ˢ upTo d (n-b)))
      _ ≤ _ := sum_le_sum fun b _ => by
        rw [card_product,Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (upTo_count (n-b)) (Nat.cast_nonneg _)
  · simp


/-! ## An explicit base, uniform in box, arity and rotation -/

private def slack (k : ℕ) : ℝ := (4/5:ℝ)^k
private def fee (k : ℕ) : ℝ :=
  2*3*1*(Real.exp (-slack k*cut k)/(1-Real.exp (-slack k))) + Real.log 2/(2*cut k)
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

private theorem den_pos (k : ℕ) : 0 < 1-Real.exp (-slack k) :=
  sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr (slack_pos k)))

private theorem fee_nonneg (k : ℕ) : 0 ≤ fee k := by
  have := den_pos k
  have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold fee
  positivity

private theorem inv_cut (k : ℕ) : 1/(cut k : ℝ) ≤ (8/15:ℝ)^k := by
  rw [one_div, show (8/15:ℝ)^k = ((15/8:ℝ)^k)⁻¹ by rw [← inv_pow]; norm_num]
  exact inv_anti₀ (by positivity) (cut_real k)

/-- Two powers of the exponential argument absorb the inverse slack. -/
private theorem fee_majorant (k : ℕ) :
    fee k ≤ 24*(5/9:ℝ)^k + Real.log 2/2*(8/15:ℝ)^k := by
  let s := slack k
  have hs : 0 < s := slack_pos k
  have s1 : s ≤ 1 := slack_le k
  have denominator := den_pos k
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
  have sq : (9/4:ℝ)^k ≤ u^2 := by
    calc
      _ = ((3/2:ℝ)^k)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) arg 2
  have expBound : Real.exp (-u) ≤ 2/(9/4:ℝ)^k := by
    have quad := Real.quadratic_le_exp_of_nonneg up.le
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    nlinarith
  have log0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have logPart : Real.log 2/(2*cut k) ≤ Real.log 2/2*(8/15:ℝ)^k := by
    have c0 : (0:ℝ) < cut k := by have := cut_pos k; positivity
    have := mul_le_mul_of_nonneg_left (inv_cut k) (show 0 ≤ Real.log 2/2 by positivity)
    calc
      _ = Real.log 2/2*(1/(cut k : ℝ)) := by field_simp
      _ ≤ _ := this
  have prod : (9/4:ℝ)^k*s = (9/5:ℝ)^k := by
    dsimp [s,slack]; rw [← mul_pow]; norm_num
  have ratio : (5/9:ℝ)^k*(9/5:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
  have expPart : 2*3*1*(Real.exp (-s*cut k)/(1-Real.exp (-s))) ≤ 24*(5/9:ℝ)^k := by
    rw [neg_mul, div_eq_mul_inv]
    calc
      _ ≤ 2*3*1*((2/(9/4:ℝ)^k)*(2/s)) := by gcongr
      _ = 24*(1/((9/4:ℝ)^k*s)) := by field_simp; ring
      _ = _ := by
        rw [prod]
        field_simp
        linarith [ratio]
  exact add_le_add expPart logPart

private theorem loss_nonneg (k : ℕ) : 0 ≤ loss k := by
  have hs := slack_pos k
  have h := fee_nonneg k
  have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  dsimp [loss]
  positivity

private theorem geom_partial {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (k : ℕ) :
    ∑ j ∈ range k, r^j ≤ 1/(1-r) := by
  rw [range_eq_Ico]
  simpa using geom_sum_Ico_le_of_lt_one r0 r1 (m := 0) (n := k)

/-- The partial sums of the per-rotation exponent stay below a numeral. -/
private theorem loss_total (k : ℕ) : ∑ j ∈ range k, loss j ≤ 67 := by
  have log2 : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
  have log0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have each (j : ℕ) : loss j ≤ 2*(4/5:ℝ)^j + 24*(5/9:ℝ)^j + (3/2*Real.log 2)*(8/15:ℝ)^j := by
    have f := fee_majorant j
    have c := mul_le_mul_of_nonneg_left (inv_cut j) log0
    rw [mul_one_div] at c
    dsimp [loss, slack]
    linarith
  have g₁ := geom_partial (r := 4/5) (by norm_num) (by norm_num) k
  have g₂ := geom_partial (r := 5/9) (by norm_num) (by norm_num) k
  have g₃ := geom_partial (r := 8/15) (by norm_num) (by norm_num) k
  have sum3 : ∑ j ∈ range k, (3/2*Real.log 2)*(8/15:ℝ)^j ≤ (3/2*0.7)*(1/(1-8/15)) := by
    rw [← mul_sum]
    exact mul_le_mul (by linarith) g₃ (sum_nonneg fun _ _ => by positivity) (by norm_num)
  calc
    _ ≤ ∑ j ∈ range k, (2*(4/5:ℝ)^j + 24*(5/9:ℝ)^j + (3/2*Real.log 2)*(8/15:ℝ)^j) :=
      sum_le_sum fun j _ => each j
    _ = 2*∑ j ∈ range k, (4/5:ℝ)^j + 24*∑ j ∈ range k, (5/9:ℝ)^j +
        ∑ j ∈ range k, (3/2*Real.log 2)*(8/15:ℝ)^j := by
      rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2*(1/(1-4/5)) + 24*(1/(1-5/9)) + (3/2*0.7)*(1/(1-8/15)) := by gcongr
    _ ≤ 67 := by norm_num

private theorem rooted_rate (L N k m : ℕ) (z : Fin L) :
    ((rooted L N k m z).card : ℝ) ≤ (base k)^m := by
  induction k generalizing m z with
  | zero =>
    have sub : rooted L N 0 m z ⊆ {z} := fun _ hi => mem_singleton.mpr (mem_rooted.mp hi).2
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

/-- The explicit count base. -/
def keyBase : ℝ := 2*Real.exp 67

theorem one_le_keyBase : 1 ≤ keyBase := by
  have := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 67)
  unfold keyBase; linarith

theorem keyBase_le : keyBase ≤ 2*(3:ℝ)^67 := by
  unfold keyBase
  have e : Real.exp 67 = Real.exp 1 ^ 67 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  gcongr
  exact Real.exp_one_lt_d9.le.trans (by norm_num)

/-- **Target 1.** At every rotation, in every box and for every working
arity, at most `keyBase^d` labels of degree `d` have a given anchor. -/
theorem rooted_card_le (L N k d : ℕ) (z : Fin L) :
    ((rooted L N k d z).card : ℝ) ≤ keyBase^d := by
  apply (rooted_rate L N k d z).trans
  apply pow_le_pow_left₀ (by unfold base; positivity)
  unfold base keyBase
  gcongr
  exact loss_total k

/-- Labels of degree `d` whose read window `pad (3·cut k) (sites i)` of
`linear_reach` contains a given site. -/
def reading (L N k d : ℕ) (x : Fin L) :=
  univ.filter fun i : (family L N k).Label =>
    (family L N k).degree i = d ∧ x ∈ pad (3*cut k) ((family L N k).sites i)

theorem reading_card_le (L N k d : ℕ) (x : Fin L) :
    ((reading L N k d x).card : ℝ) ≤ (9*keyBase)^d := by
  have sub : reading L N k d x ⊆ (ball x (4*d)).biUnion (rooted L N k d) := by
    intro i hi
    obtain ⟨deg,win⟩ := (mem_filter.mp hi).2
    have near := window_near k i win
    rw [deg] at near
    refine mem_biUnion.mpr ⟨anchor L N k i,?_,mem_rooted.mpr ⟨deg,rfl⟩⟩
    simp only [ball, mem_filter, mem_univ, true_and] at near ⊢
    omega
  have width : ((2*(4*d)+1 : ℕ) : ℝ) ≤ (9:ℝ)^d := by
    have := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 8) d
    norm_num at this
    push_cast
    linarith
  calc
    _ ≤ ∑ y ∈ ball x (4*d), ((rooted L N k d y).card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _y ∈ ball x (4*d), keyBase^d := sum_le_sum fun y _ => rooted_card_le L N k d y
    _ = (ball x (4*d)).card * keyBase^d := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((2*(4*d)+1 : ℕ) : ℝ) * keyBase^d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast MFI.card_ball_le x (4*d))
        (pow_nonneg (zero_le_one.trans one_le_keyBase) d)
    _ ≤ (9:ℝ)^d * keyBase^d :=
      mul_le_mul_of_nonneg_right width (pow_nonneg (zero_le_one.trans one_le_keyBase) d)
    _ = _ := (mul_pow ..).symm

/-- Two sites of the read window of a label of degree `d` are at distance
less than `7d`. -/
theorem reading_window {L N : ℕ} (k : ℕ) (i : (family L N k).Label) {x y : Fin L}
    (hx : x ∈ pad (3*cut k) ((family L N k).sites i))
    (hy : y ∈ pad (3*cut k) ((family L N k).sites i)) :
    x.val < y.val + 7*(family L N k).degree i := by
  have geo := geometry L N k
  have I := BoundedMBL.pad_interval (geo.interval i) (3*cut k)
  have card := BoundedMBL.pad_card (geo.interval i) (3*cut k)
  have span := interval_span I hx hy
  have size := geo.size i
  have lo := lower L N k i
  omega

end ImbrieModel.GraphRotation.IntervalGraded.KeyCount
