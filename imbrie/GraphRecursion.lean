import imbrie.GraphPhysicalClasses
import imbrie.GraphBCH

/-! # The block-free order-cutoff recursion on labelled flip terms

A Hamiltonian is kept as a family of terms. Each term has a degree, a flip
mask and one real coefficient per row. One rotation divides the accepted
off-diagonal terms by the gaps of the installed diagonal and conjugates.
The new family is indexed by a seed and an ordered tuple of accepted
generators, and its sum is the conjugated matrix. No smallness is used:
the only hypothesis is that an accepted entry vanishes where its gap does.
-/

noncomputable section
open MBL Matrix NormedSpace BoundedMBL.Interaction ImbrieModel.Multiscale
open scoped Matrix.Norms.L2Operator

namespace ImbrieModel.GraphRecursion
open GraphPhysicalClasses

variable {L : ℕ}

theorem add_self (a : Config L) : a + a = 0 := by
  funext i
  have h : ∀ x : Fin 2, x + x = 0 := by decide
  exact h (a i)

theorem add_cancel_right (s a : Config L) : s + a + a = s := by
  rw [add_assoc, add_self, add_zero]

/-- The operator with entry `f s` from row `s` to column `s + a`. -/
def flipOp (a : Config L) (f : Config L → ℝ) : Op L :=
  (flipMatrix a f).map Complex.ofRealHom

theorem flipOp_apply (a : Config L) (f : Config L → ℝ) (s t : Config L) :
    flipOp a f s t = if t = s + a then (f s : ℂ) else 0 := by
  simp only [flipOp, flipMatrix, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  split <;> simp

theorem flipOp_mul (a b : Config L) (f g : Config L → ℝ) :
    flipOp a f * flipOp b g = flipOp (a+b) (fun s => f s * g (s+a)) := by
  rw [flipOp, flipOp, ← Matrix.map_mul, flipMatrix_mul]
  rfl

theorem flipOp_sub (a : Config L) (f g : Config L → ℝ) :
    flipOp a f - flipOp a g = flipOp a (fun s => f s - g s) := by
  ext s t
  simp only [Matrix.sub_apply, flipOp_apply]
  split <;> simp

theorem flipOp_smul (w : ℝ) (a : Config L) (f : Config L → ℝ) :
    (w : ℂ) • flipOp a f = flipOp a (fun s => w * f s) := by
  ext s t
  simp only [Matrix.smul_apply, flipOp_apply, smul_eq_mul]
  split <;> simp

theorem flipOp_zero (f : Config L → ℝ) :
    flipOp 0 f = Matrix.diagonal (fun s => (f s : ℂ)) := by
  ext s t
  simp only [flipOp_apply, add_zero, Matrix.diagonal_apply]
  by_cases h : s = t
  · simp [h]
  · simp [h, Ne.symm h]

theorem flipOp_star (a : Config L) (f : Config L → ℝ) :
    star (flipOp a f) = flipOp a (fun s => f (s + a)) := by
  ext s t
  simp only [Matrix.star_apply, flipOp_apply]
  by_cases h : t = s + a
  · have hs : s = t + a := by rw [h, add_cancel_right]
    simp [h, add_cancel_right]
  · have hs : ¬ s = t + a := fun e => h (by rw [e, add_cancel_right])
    simp [h, hs]

/-- Number of flipped sites modulo two. -/
def parity : Config L →+ ZMod 2 where
  toFun a := ∑ j, ((a j).val : ZMod 2)
  map_zero' := by simp
  map_add' a b := by
    have h : ∀ x y : Fin 2, (((x + y).val : ℕ) : ZMod 2) = (x.val : ZMod 2) + (y.val : ZMod 2) := by
      decide
    simp [h, Finset.sum_add_distrib]

/-- Output mask of a seed with mask `b` after the generators in `l`. -/
def out (b : Config L) (l : List (Config L × (Config L → ℝ))) : Config L :=
  b + (l.map Prod.fst).sum

/-- Row coefficient of the nested commutator, outermost generator first. -/
def row (b : Config L) (B : Config L → ℝ) :
    List (Config L × (Config L → ℝ)) → Config L → ℝ
  | [], s => B s
  | ag :: l, s => ag.2 s * row b B l (s + ag.1) - row b B l s * ag.2 (s + out b l)

/-- The nested commutator with the listed generators, outermost first. -/
def adList : List (Op L) → Op L →L[ℂ] Op L
  | [] => ContinuousLinearMap.id ℂ (Op L)
  | S :: l => (ad S).comp (adList l)

theorem adList_flip (b : Config L) (B : Config L → ℝ)
    (l : List (Config L × (Config L → ℝ))) :
    adList (l.map fun ag => flipOp ag.1 ag.2) (flipOp b B) = flipOp (out b l) (row b B l) := by
  induction l with
  | nil => simp [adList, out, row]
  | cons ag l ih =>
    have h : out b (ag :: l) = ag.1 + out b l := by simp [out, add_left_comm]
    simp only [List.map_cons, adList, ContinuousLinearMap.comp_apply, ih, ad_apply, flipOp_mul]
    rw [h, add_comm (out b l) ag.1, flipOp_sub]
    rfl

/-- A symmetric seed and antisymmetric generators give a symmetric term. -/
theorem row_symm (b : Config L) (B : Config L → ℝ) (hB : ∀ s, B (s + b) = B s)
    (l : List (Config L × (Config L → ℝ)))
    (hl : ∀ ag ∈ l, ∀ s, ag.2 (s + ag.1) = -ag.2 s) (s : Config L) :
    row b B l (s + out b l) = row b B l s := by
  induction l generalizing s with
  | nil => simpa [row, out] using hB s
  | cons ag l ih =>
    have tail := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
    have anti := hl ag List.mem_cons_self
    have h : out b (ag :: l) = out b l + ag.1 := by simp [out, add_left_comm, add_comm]
    simp only [row, h]
    have e1 : s + (out b l + ag.1) + ag.1 = s + out b l := by
      rw [← add_assoc, add_cancel_right]
    have e2 : s + (out b l + ag.1) = s + ag.1 + out b l := by abel
    have e3 : s + (out b l + ag.1) + out b l = s + ag.1 := by
      rw [e2, add_cancel_right]
    rw [e1, e3, tail s, e2, tail (s + ag.1)]
    have e4 : ag.2 (s + ag.1 + out b l) = -ag.2 (s + out b l) := by
      rw [show s + ag.1 + out b l = s + out b l + ag.1 by abel, anti]
    rw [e4, anti]
    ring

theorem ad_sum {α : Type*} (t : Finset α) (S : α → Op L) :
    ad (∑ a ∈ t, S a) = ∑ a ∈ t, ad (S a) := by
  ext1 X
  simp [ad_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

/-- A power of the commutator with a finite sum expands into ordered tuples. -/
theorem ad_sum_pow {α : Type*} [Fintype α] (S : α → Op L) (p : ℕ) :
    ad (∑ a, S a) ^ p = ∑ c : Fin p → α, adList (List.ofFn fun i => S (c i)) := by
  induction p with
  | zero =>
    rw [pow_zero, Fintype.sum_unique]
    rfl
  | succ p ih =>
    rw [pow_succ', ih, ad_sum, Finset.sum_mul,
      ← (Fin.consEquiv (fun _ : Fin (p+1) => α)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    rfl

theorem norm_ad_le (S X : Op L) : ‖ad S X‖ ≤ 2 * ‖S‖ * ‖X‖ := by
  rw [ad_apply]
  calc
    _ ≤ ‖S * X‖ + ‖X * S‖ := norm_sub_le _ _
    _ ≤ ‖S‖ * ‖X‖ + ‖X‖ * ‖S‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

theorem norm_adList_le (l : List (Op L)) (X : Op L) :
    ‖adList l X‖ ≤ (l.map fun S => 2 * ‖S‖).prod * ‖X‖ := by
  induction l with
  | nil => simp [adList]
  | cons S l ih =>
    simp only [adList, ContinuousLinearMap.comp_apply, List.map_cons, List.prod_cons]
    calc
      _ ≤ 2 * ‖S‖ * ‖adList l X‖ := norm_ad_le _ _
      _ ≤ 2 * ‖S‖ * ((l.map fun S => 2 * ‖S‖).prod * ‖X‖) := by gcongr
      _ = _ := by ring

theorem flipOp_sum {α : Type*} (t : Finset α) (a : Config L) (f : α → Config L → ℝ) :
    ∑ i ∈ t, flipOp a (f i) = flipOp a (fun s => ∑ i ∈ t, f i s) := by
  ext s u
  simp only [Matrix.sum_apply, flipOp_apply]
  split <;> simp

/-- A Hamiltonian as a family of flip terms graded by degree. -/
structure Expansion (L : ℕ) where
  ι : Type
  deg : ι → ℕ
  mask : ι → Config L
  coef : ι → Config L → ℝ
  below : ∀ n, {i | deg i < n}.Finite
  pos : ∀ i, mask i ≠ 0 → 1 ≤ deg i
  symm : ∀ i s, coef i (s + mask i) = coef i s
  summable : Summable fun i => ‖flipOp (mask i) (coef i)‖

namespace Expansion

variable (E : Expansion L) (lo hi : ℕ)

def term (i : E.ι) : Op L := flipOp (E.mask i) (E.coef i)

def total : Op L := ∑' i, E.term i

theorem hasSum : HasSum E.term E.total := (Summable.of_norm E.summable).hasSum

open Classical in
/-- Diagonal terms of degree below the cutoff. -/
def installed : Finset E.ι := (E.below lo).toFinset.filter fun i => E.mask i = 0

open Classical in
/-- Off-diagonal terms of degree below the upper cutoff. -/
def accepted : Finset E.ι := (E.below hi).toFinset.filter fun i => E.mask i ≠ 0

theorem mem_installed {i : E.ι} : i ∈ E.installed lo ↔ E.deg i < lo ∧ E.mask i = 0 := by
  simp [installed]

theorem mem_accepted {i : E.ι} : i ∈ E.accepted hi ↔ E.deg i < hi ∧ E.mask i ≠ 0 := by
  simp [accepted]

def energy (s : Config L) : ℝ := ∑ i ∈ E.installed lo, E.coef i s

/-- Generator entry: the term divided by the installed gap of its transition. -/
def gen (i : E.ι) (s : Config L) : ℝ :=
  E.coef i s / (E.energy lo s - E.energy lo (s + E.mask i))

/-- An accepted entry vanishes wherever its installed gap does. -/
def Regular : Prop :=
  ∀ i ∈ E.accepted hi, ∀ s, E.energy lo s = E.energy lo (s + E.mask i) → E.coef i s = 0

open Classical in
abbrev Rest := {j : E.ι // j ∉ E.installed lo ∪ E.accepted hi}
abbrev Seed := ↥(E.accepted hi) ⊕ E.Rest lo hi
abbrev Kept := ↥(E.installed lo) ⊕ E.Rest lo hi
abbrev Tuples := Σ p : ℕ, Fin (p+1) → ↥(E.accepted hi)
abbrev Index := E.Kept lo hi ⊕ (E.Tuples hi × E.Seed lo hi)

variable {E lo hi}

def seedIdx : E.Seed lo hi → E.ι := Sum.elim (fun a => a.val) (fun r => r.val)
def keptIdx : E.Kept lo hi → E.ι := Sum.elim (fun a => a.val) (fun r => r.val)

theorem seedIdx_injective : Function.Injective (seedIdx (E := E) (lo := lo) (hi := hi)) := by
  classical
  rintro (a | r) (b | t) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have e : a.val = t.val := h
    exact (t.property (Finset.mem_union_right _ (e ▸ a.property))).elim
  · have e : r.val = b.val := h
    exact (r.property (Finset.mem_union_right _ (e ▸ b.property))).elim
  · exact congrArg Sum.inr (Subtype.ext h)

theorem keptIdx_injective : Function.Injective (keptIdx (E := E) (lo := lo) (hi := hi)) := by
  classical
  rintro (a | r) (b | t) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have e : a.val = t.val := h
    exact (t.property (Finset.mem_union_left _ (e ▸ a.property))).elim
  · have e : r.val = b.val := h
    exact (r.property (Finset.mem_union_left _ (e ▸ b.property))).elim
  · exact congrArg Sum.inr (Subtype.ext h)

/-- BCH coefficient of a word with `p+1` generators: `(p+1)/(p+2)!` on an
accepted seed, `1/(p+1)!` on a carried one. -/
def weight (p : ℕ) : E.Seed lo hi → ℝ
  | Sum.inl _ => ((p+1 : ℕ) : ℝ) / ((p+2).factorial : ℝ)
  | Sum.inr _ => ((p+1).factorial : ℝ)⁻¹

theorem weight_abs_le (p : ℕ) (sd : E.Seed lo hi) :
    |weight p sd| ≤ ((p+1).factorial : ℝ)⁻¹ := by
  have f : (0:ℝ) < (p+1).factorial := by exact_mod_cast Nat.factorial_pos _
  rcases sd with a | r
  · simp only [weight]
    rw [abs_of_nonneg (by positivity), show (p+2).factorial = (p+2) * (p+1).factorial from
      Nat.factorial_succ (p+1)]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have e : ((p+1).factorial : ℝ)⁻¹ * (((p:ℝ)+2) * (p+1).factorial) = p + 2 := by field_simp
    linarith
  · simp only [weight]
    rw [abs_of_nonneg (by positivity)]

theorem weight_inl (p : ℕ) (a : ↥(E.accepted hi)) :
    ((weight (lo := lo) p (Sum.inl a) : ℝ) : ℂ) = ((p+1 : ℕ) : ℂ) / ((p+2).factorial : ℂ) := by
  simp [weight]

theorem weight_inr (p : ℕ) (r : E.Rest lo hi) :
    ((weight p (Sum.inr r) : ℝ) : ℂ) = (((p+1).factorial : ℂ))⁻¹ := by
  simp [weight]

variable (E lo hi)

/-- The positioned generators of a tuple, outermost first. -/
def children (c : E.Tuples hi) : List (Config L × (Config L → ℝ)) :=
  List.ofFn fun i => (E.mask (c.2 i).val, E.gen lo (c.2 i).val)

def genOp (a : ↥(E.accepted hi)) : Op L := flipOp (E.mask a.val) (E.gen lo a.val)

def rotation : Op L := ∑ a : ↥(E.accepted hi), E.genOp lo hi a

/-- The terms after one rotation: the kept ones and one per tuple and seed. -/
def rotTerm : E.Index lo hi → Op L :=
  Sum.elim (fun k => E.term (keptIdx k))
    (fun x => ((weight x.1.1 x.2 : ℝ) : ℂ) •
      adList (List.ofFn fun i => E.genOp lo hi (x.1.2 i)) (E.term (seedIdx x.2)))

theorem rotTerm_flip (c : E.Tuples hi) (sd : E.Seed lo hi) :
    E.rotTerm lo hi (Sum.inr (c, sd)) =
      flipOp (out (E.mask (seedIdx sd)) (E.children lo hi c))
        (fun s => weight c.1 sd * row (E.mask (seedIdx sd)) (E.coef (seedIdx sd))
          (E.children lo hi c) s) := by
  have h := adList_flip (E.mask (seedIdx sd)) (E.coef (seedIdx sd)) (E.children lo hi c)
  simp only [children, List.map_ofFn] at h
  simp only [rotTerm, Sum.elim_inr, term, ← flipOp_smul, children]
  exact congrArg _ h

private def installedOp : Op L := ∑ i ∈ E.installed lo, E.term i
private def acceptedOp : Op L := ∑ a : ↥(E.accepted hi), E.term a.val
private def restOp : Op L := ∑' j : E.Rest lo hi, E.term j.val

private theorem hasSum_rest : HasSum (fun j : E.Rest lo hi => E.term j.val) (E.restOp lo hi) :=
  ((Summable.of_norm E.summable).subtype _).hasSum

private theorem disjoint : Disjoint (E.installed lo) (E.accepted hi) :=
  Finset.disjoint_left.mpr fun _ hi' ha =>
    ((E.mem_accepted hi).mp ha).2 ((E.mem_installed lo).mp hi').2

open Classical in
private theorem total_split :
    E.total = E.installedOp lo + E.acceptedOp hi + E.restOp lo hi := by
  have h := (Finset.hasSum_compl_iff (E.installed lo ∪ E.accepted hi)).mp (E.hasSum_rest lo hi)
  rw [E.hasSum.unique h, Finset.sum_union (E.disjoint lo hi), installedOp, acceptedOp,
    Finset.sum_coe_sort (E.accepted hi) E.term]
  abel

private theorem installedOp_eq : E.installedOp lo = flipOp 0 (E.energy lo) := by
  rw [installedOp, show E.energy lo = fun s => ∑ i ∈ E.installed lo, E.coef i s from rfl,
    ← flipOp_sum]
  exact Finset.sum_congr rfl fun i hi' => by rw [term, ((E.mem_installed lo).mp hi').2]

private theorem cancel (h : E.Regular lo hi) :
    ad (E.rotation lo hi) (E.installedOp lo) = -E.acceptedOp hi := by
  rw [rotation, ad_sum, _root_.sum_apply, acceptedOp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ad_apply, installedOp_eq, genOp, flipOp_mul, flipOp_mul, add_zero, zero_add, flipOp_sub,
    term, ← neg_one_smul ℂ (flipOp _ _)]
  have e := flipOp_smul (-1) (E.mask a.val) (E.coef a.val)
  rw [show ((-1 : ℝ) : ℂ) = -1 by simp] at e
  rw [e]
  congr 1
  funext s
  simp only [add_zero, gen]
  by_cases z : E.energy lo s = E.energy lo (s + E.mask a.val)
  · rw [h a.val a.property s z, z]; simp
  · have nz : E.energy lo s - E.energy lo (s + E.mask a.val) ≠ 0 := sub_ne_zero.mpr z
    field_simp
    ring

private def bound (c : E.Tuples hi) : ℝ :=
  (∏ i, 2 * ‖E.genOp lo hi (c.2 i)‖) / ((c.1+1).factorial : ℝ)

private theorem bound_nonneg (c : E.Tuples hi) : 0 ≤ E.bound lo hi c :=
  div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

private theorem summable_bound : Summable (E.bound lo hi) := by
  refine (summable_sigma_of_nonneg (E.bound_nonneg lo hi)).mpr
    ⟨fun p => (hasSum_fintype _).summable, ?_⟩
  have eq (p : ℕ) : ∑' c : Fin (p+1) → ↥(E.accepted hi), E.bound lo hi ⟨p, c⟩ =
      (∑ a, 2 * ‖E.genOp lo hi a‖)^(p+1) / ((p+1).factorial : ℝ) := by
    rw [tsum_fintype, Fintype.sum_pow, Finset.sum_div]
    rfl
  simp only [eq]
  exact (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial _)

private theorem word_norm_le (c : E.Tuples hi) (sd : E.Seed lo hi) :
    ‖E.rotTerm lo hi (Sum.inr (c, sd))‖ ≤ E.bound lo hi c * ‖E.term (seedIdx sd)‖ := by
  simp only [rotTerm, Sum.elim_inr, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have f : (0:ℝ) < (c.1+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have w := weight_abs_le c.1 sd
  have n := norm_adList_le (List.ofFn fun i => E.genOp lo hi (c.2 i)) (E.term (seedIdx sd))
  rw [List.map_ofFn, List.prod_ofFn] at n
  calc
    _ ≤ ((c.1+1).factorial : ℝ)⁻¹ *
        ((∏ i, 2 * ‖E.genOp lo hi (c.2 i)‖) * ‖E.term (seedIdx sd)‖) := by
      refine mul_le_mul w n (norm_nonneg _) (by positivity)
    _ = _ := by rw [bound]; field_simp

private theorem summable_seed : Summable fun sd : E.Seed lo hi => ‖E.term (seedIdx sd)‖ :=
  E.summable.comp_injective seedIdx_injective

private theorem summable_words :
    Summable fun x : E.Tuples hi × E.Seed lo hi => ‖E.rotTerm lo hi (Sum.inr x)‖ := by
  have maj : Summable fun x : E.Tuples hi × E.Seed lo hi =>
      E.bound lo hi x.1 * ‖E.term (seedIdx x.2)‖ :=
    Summable.mul_of_nonneg (f := E.bound lo hi) (g := fun sd : E.Seed lo hi => ‖E.term (seedIdx sd)‖)
      (E.summable_bound lo hi) (E.summable_seed lo hi) (fun c => E.bound_nonneg lo hi c)
      (fun sd => norm_nonneg (E.term (seedIdx sd)))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun x => E.word_norm_le lo hi x.1 x.2) maj

/-- The words of one rotation sum to the BCH correction. -/
private theorem hasSum_words (h : E.Regular lo hi) :
    HasSum (fun x : E.Tuples hi × E.Seed lo hi => E.rotTerm lo hi (Sum.inr x))
      (exp (E.rotation lo hi) * E.total * exp (-E.rotation lo hi) -
        (E.installedOp lo + E.restOp lo hi)) := by
  let S := E.rotation lo hi
  let P := E.acceptedOp hi
  let R := E.restOp lo hi
  have joint := (Summable.of_norm (E.summable_words lo hi)).hasSum
  have seeds (c : E.Tuples hi) :
      HasSum (fun sd : E.Seed lo hi => E.rotTerm lo hi (Sum.inr (c, sd)))
        ((((c.1+1 : ℕ) : ℂ) / ((c.1+2).factorial : ℂ)) •
            adList (List.ofFn fun i => E.genOp lo hi (c.2 i)) P +
          (((c.1+1).factorial : ℂ)⁻¹) •
            adList (List.ofFn fun i => E.genOp lo hi (c.2 i)) R) := by
    let T := adList (List.ofFn fun i => E.genOp lo hi (c.2 i))
    apply HasSum.sum
    · have fin := hasSum_fintype fun a : ↥(E.accepted hi) =>
        (((c.1+1 : ℕ) : ℂ) / ((c.1+2).factorial : ℂ)) • T (E.term a.val)
      have val : ∑ a : ↥(E.accepted hi),
          (((c.1+1 : ℕ) : ℂ) / ((c.1+2).factorial : ℂ)) • T (E.term a.val) =
          (((c.1+1 : ℕ) : ℂ) / ((c.1+2).factorial : ℂ)) • T P := by
        simp only [P, acceptedOp, map_sum, Finset.smul_sum]
      rw [val] at fin
      convert fin using 1
      funext a
      simp only [Function.comp_apply, rotTerm, Sum.elim_inr, weight_inl, seedIdx, Sum.elim_inl, T]
    · have rest := ((E.hasSum_rest lo hi).mapL T).const_smul (((c.1+1).factorial : ℂ)⁻¹)
      convert rest using 1
      funext r
      simp only [Function.comp_apply, rotTerm, Sum.elim_inr, weight_inr, seedIdx, Sum.elim_inr, T]
  have tuples := joint.prod_fiberwise seeds
  have orders (p : ℕ) :
      HasSum (fun c : Fin (p+1) → ↥(E.accepted hi) =>
          (((p+1 : ℕ) : ℂ) / ((p+2).factorial : ℂ)) •
            adList (List.ofFn fun i => E.genOp lo hi (c i)) P +
          (((p+1).factorial : ℂ)⁻¹) • adList (List.ofFn fun i => E.genOp lo hi (c i)) R)
        ((((p+1 : ℕ) : ℂ) / ((p+2).factorial : ℂ)) • ((ad S ^ (p+1)) P) +
          (((p+1).factorial : ℂ)⁻¹) • ((ad S ^ (p+1)) R)) := by
    have fin := hasSum_fintype fun c : Fin (p+1) → ↥(E.accepted hi) =>
      (((p+1 : ℕ) : ℂ) / ((p+2).factorial : ℂ)) •
        adList (List.ofFn fun i => E.genOp lo hi (c i)) P +
      (((p+1).factorial : ℂ)⁻¹) • adList (List.ofFn fun i => E.genOp lo hi (c i)) R
    convert fin using 1
    simp only [S, rotation, ad_sum_pow, _root_.sum_apply, Finset.sum_add_distrib, Finset.smul_sum]
  have series := tuples.sigma orders
  have bch := graph_bch_hasSum S (E.installedOp lo) P R (E.cancel lo hi h)
  rw [series.unique bch] at joint
  rw [E.total_split lo hi]
  exact joint

/-- One rotation is exact: the kept terms and the words sum to the
conjugated Hamiltonian. -/
theorem hasSum_rotTerm (h : E.Regular lo hi) :
    HasSum (E.rotTerm lo hi)
      (exp (E.rotation lo hi) * E.total * exp (-E.rotation lo hi)) := by
  have kept : HasSum (E.rotTerm lo hi ∘ Sum.inl) (E.installedOp lo + E.restOp lo hi) := by
    apply HasSum.sum
    · have fin := hasSum_fintype (fun a : ↥(E.installed lo) => E.term a.val)
      rw [Finset.sum_coe_sort (E.installed lo) E.term] at fin
      exact fin
    · exact E.hasSum_rest lo hi
  have all := kept.sum (f := E.rotTerm lo hi) (E.hasSum_words lo hi h)
  rwa [add_sub_cancel] at all

/-! ### The rotated family as an expansion -/

def rotDeg : E.Index lo hi → ℕ :=
  Sum.elim (fun k => E.deg (keptIdx k))
    (fun x => E.deg (seedIdx x.2) + ∑ i, E.deg (x.1.2 i).val)

def rotMask : E.Index lo hi → Config L :=
  Sum.elim (fun k => E.mask (keptIdx k))
    (fun x => out (E.mask (seedIdx x.2)) (E.children lo hi x.1))

def rotCoef : E.Index lo hi → Config L → ℝ :=
  Sum.elim (fun k => E.coef (keptIdx k))
    (fun x s => weight x.1.1 x.2 *
      row (E.mask (seedIdx x.2)) (E.coef (seedIdx x.2)) (E.children lo hi x.1) s)

theorem rotTerm_eq (x : E.Index lo hi) :
    flipOp (E.rotMask lo hi x) (E.rotCoef lo hi x) = E.rotTerm lo hi x := by
  rcases x with k | ⟨c, sd⟩
  · rfl
  · exact (E.rotTerm_flip lo hi c sd).symm

theorem accepted_deg_pos (a : ↥(E.accepted hi)) : 1 ≤ E.deg a.val :=
  E.pos a.val ((E.mem_accepted hi).mp a.property).2

theorem tuple_le_deg (c : E.Tuples hi) : c.1 + 1 ≤ ∑ i, E.deg (c.2 i).val := by
  have h : ∑ _i : Fin (c.1+1), 1 ≤ ∑ i, E.deg (c.2 i).val :=
    Finset.sum_le_sum fun i _ => E.accepted_deg_pos hi (c.2 i)
  simpa using h

private theorem rot_below (n : ℕ) : {x | E.rotDeg lo hi x < n}.Finite := by
  have kept : {k : E.Kept lo hi | E.deg (keptIdx k) < n}.Finite :=
    (E.below n).preimage keptIdx_injective.injOn
  have seed : {sd : E.Seed lo hi | E.deg (seedIdx sd) < n}.Finite :=
    (E.below n).preimage seedIdx_injective.injOn
  have tuples : {c : E.Tuples hi | c.1 < n}.Finite := by
    refine (Set.Finite.biUnion
      (t := fun p => Set.range fun c : Fin (p+1) → ↥(E.accepted hi) => (⟨p, c⟩ : E.Tuples hi))
      (Set.finite_lt_nat n) fun p _ => Set.finite_range _).subset ?_
    rintro ⟨p, c⟩ hc
    exact Set.mem_biUnion (show p ∈ {i | i < n} from hc) ⟨c, rfl⟩
  refine ((kept.image Sum.inl).union ((tuples.prod seed).image Sum.inr)).subset ?_
  rintro (k | ⟨c, sd⟩) hx
  · exact Or.inl ⟨k, hx, rfl⟩
  · have hd : E.deg (seedIdx sd) + ∑ i, E.deg (c.2 i).val < n := hx
    have := E.tuple_le_deg hi c
    exact Or.inr ⟨(c, sd), ⟨show c.1 < n by omega, show E.deg (seedIdx sd) < n by omega⟩, rfl⟩

theorem gen_anti (i : E.ι) (s : Config L) : E.gen lo i (s + E.mask i) = -E.gen lo i s := by
  rw [gen, gen, E.symm, add_cancel_right, ← neg_sub, div_neg]

private theorem rot_symm (x : E.Index lo hi) (s : Config L) :
    E.rotCoef lo hi x (s + E.rotMask lo hi x) = E.rotCoef lo hi x s := by
  rcases x with k | ⟨c, sd⟩
  · exact E.symm _ s
  · change weight c.1 sd * row _ _ _ (s + out _ _) = weight c.1 sd * row _ _ _ s
    rw [row_symm _ _ (E.symm _)]
    intro ag hag t
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hag
    exact E.gen_anti lo _ t

private theorem rot_summable :
    Summable fun x => ‖flipOp (E.rotMask lo hi x) (E.rotCoef lo hi x)‖ := by
  simp only [rotTerm_eq]
  have kept : Summable fun k : E.Kept lo hi => ‖E.term (keptIdx k)‖ :=
    E.summable.comp_injective keptIdx_injective
  exact (HasSum.sum (f := fun x => ‖E.rotTerm lo hi x‖) kept.hasSum
    (E.summable_words lo hi).hasSum).summable

/-- The family after one rotation. -/
@[reducible] def rotate : Expansion L where
  ι := E.Index lo hi
  deg := E.rotDeg lo hi
  mask := E.rotMask lo hi
  coef := E.rotCoef lo hi
  below := E.rot_below lo hi
  pos := by
    rintro (k | ⟨c, sd⟩) h
    · exact E.pos _ h
    · have := E.tuple_le_deg hi c
      change 1 ≤ E.deg (seedIdx sd) + ∑ i, E.deg (c.2 i).val
      omega
  symm := E.rot_symm lo hi
  summable := E.rot_summable lo hi

theorem rotate_term (x : E.Index lo hi) : (E.rotate lo hi).term x = E.rotTerm lo hi x :=
  E.rotTerm_eq lo hi x

/-- The rotated family sums to the conjugated Hamiltonian. -/
theorem rotate_total (h : E.Regular lo hi) :
    (E.rotate lo hi).total = exp (E.rotation lo hi) * E.total * exp (-E.rotation lo hi) := by
  have s := E.hasSum_rotTerm lo hi h
  rw [← funext (E.rotate_term lo hi)] at s
  exact (E.rotate lo hi).hasSum.unique s

theorem rotation_skew : star (E.rotation lo hi) = -E.rotation lo hi := by
  rw [rotation, star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [genOp, flipOp_star]
  simp only [gen_anti]
  have e := flipOp_smul (-1) (E.mask a.val) (E.gen lo a.val)
  rw [show ((-1 : ℝ) : ℂ) = -1 by simp, neg_one_smul] at e
  rw [e]
  congr 1
  funext s
  ring

local instance : NormedAlgebra ℚ (Op L) := NormedAlgebra.restrictScalars ℚ ℂ (Op L)

theorem rotation_unitary : exp (E.rotation lo hi) ∈ unitary (Op L) :=
  exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (E.rotation_skew lo hi))

theorem exp_neg_rotation : exp (-E.rotation lo hi) = star (exp (E.rotation lo hi)) := by
  rw [star_exp, rotation_skew]

/-! ### Degrees after a rotation -/

/-- Every off-diagonal term has degree at least `lo`. -/
def OffDiagonalFrom : Prop := ∀ i, E.mask i ≠ 0 → lo ≤ E.deg i

variable {E lo hi}

theorem seed_deg_ge (inv : E.OffDiagonalFrom lo) (sd : E.Seed lo hi) :
    lo ≤ E.deg (seedIdx sd) := by
  classical
  rcases sd with a | r
  · exact inv a.val ((E.mem_accepted hi).mp a.property).2
  · by_cases m : E.mask r.val = 0
    · by_contra lt
      exact r.property (Finset.mem_union_left _
        ((E.mem_installed lo).mpr ⟨not_le.mp lt, m⟩))
    · exact inv r.val m

/-- A word has at least two factors of degree at least `lo`. -/
theorem word_deg_ge (inv : E.OffDiagonalFrom lo) (c : E.Tuples hi) (sd : E.Seed lo hi) :
    2 * lo ≤ E.rotDeg lo hi (Sum.inr (c, sd)) := by
  have s := seed_deg_ge inv sd
  have g : lo ≤ E.deg (c.2 0).val := inv _ ((E.mem_accepted hi).mp (c.2 0).property).2
  have one : E.deg (c.2 0).val ≤ ∑ i, E.deg (c.2 i).val :=
    Finset.single_le_sum (f := fun i => E.deg (c.2 i).val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ 0)
  change 2 * lo ≤ E.deg (seedIdx sd) + ∑ i, E.deg (c.2 i).val
  omega

/-- After the rotation every off-diagonal term has degree at least `hi`. -/
theorem rotate_offDiagonal (inv : E.OffDiagonalFrom lo) (h2 : hi ≤ 2 * lo) :
    (E.rotate lo hi).OffDiagonalFrom hi := by
  classical
  rintro (k | ⟨c, sd⟩) m
  · rcases k with a | r
    · exact (m ((E.mem_installed lo).mp a.property).2).elim
    · by_contra lt
      exact r.property (Finset.mem_union_right _
        ((E.mem_accepted hi).mpr ⟨not_le.mp lt, m⟩))
  · exact h2.trans (word_deg_ge inv c sd)

theorem rest_not_installed (r : E.Rest lo hi) : r.val ∉ E.installed lo := by
  classical
  exact fun h => r.property (Finset.mem_union_left _ h)

theorem rest_not_accepted (r : E.Rest lo hi) : r.val ∉ E.accepted hi := by
  classical
  exact fun h => r.property (Finset.mem_union_right _ h)

theorem exists_kept (i : E.ι) (m : E.mask i = 0) :
    ∃ k : E.Kept lo hi, keptIdx k = i := by
  classical
  by_cases h : i ∈ E.installed lo
  · exact ⟨Sum.inl ⟨i, h⟩, rfl⟩
  · refine ⟨Sum.inr ⟨i, fun hu => ?_⟩, rfl⟩
    rcases Finset.mem_union.mp hu with hI | hA
    · exact h hI
    · exact ((E.mem_accepted hi).mp hA).2 m

/-- Diagonal terms below twice the lower cutoff are those present before the
rotation. In particular the next installed energy is known beforehand. -/
theorem rotate_energy (inv : E.OffDiagonalFrom lo) (n : ℕ) (hn : n ≤ 2 * lo) :
    (E.rotate lo hi).energy n = E.energy n := by
  funext s
  let idx : E.Index lo hi → E.ι := Sum.elim keptIdx (fun x => seedIdx x.2)
  have kept (x : E.Index lo hi) (hx : x ∈ (E.rotate lo hi).installed n) :
      ∃ k, x = Sum.inl k := by
    rcases x with k | ⟨c, sd⟩
    · exact ⟨k, rfl⟩
    · have lt : E.rotDeg lo hi (Sum.inr (c, sd)) < n :=
        (((E.rotate lo hi).mem_installed n).mp hx).1
      have := word_deg_ge inv c sd
      omega
  refine Finset.sum_nbij idx ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨k, rfl⟩ := kept x hx
    exact (E.mem_installed n).mpr (((E.rotate lo hi).mem_installed n).mp hx)
  · intro x hx y hy e
    obtain ⟨k, rfl⟩ := kept x hx
    obtain ⟨j, rfl⟩ := kept y hy
    exact congrArg Sum.inl (keptIdx_injective e)
  · intro i hi'
    obtain ⟨k, rfl⟩ := exists_kept (lo := lo) (hi := hi) i ((E.mem_installed n).mp hi').2
    exact ⟨Sum.inl k, ((E.rotate lo hi).mem_installed n).mpr ((E.mem_installed n).mp hi'), rfl⟩
  · intro x hx
    obtain ⟨k, rfl⟩ := kept x hx
    rfl

/-! ### Parity of the flip mask -/

variable (E lo hi)

/-- A term of degree `n` flips `n` sites modulo two. -/
def Graded : Prop := ∀ i, parity (E.mask i) = (E.deg i : ZMod 2)

variable {E}

theorem rotate_graded (g : E.Graded) : (E.rotate lo hi).Graded := by
  rintro (k | ⟨c, sd⟩)
  · exact g _
  · change parity (out (E.mask (seedIdx sd)) (E.children lo hi c)) =
      ((E.deg (seedIdx sd) + ∑ i, E.deg (c.2 i).val : ℕ) : ZMod 2)
    rw [out, map_add, g, children, List.map_ofFn, List.sum_ofFn, map_sum]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun i _ => g _

/-- No diagonal term has odd degree. -/
theorem Graded.energy_succ (g : E.Graded) (n : ℕ) (odd : (n : ZMod 2) = 1) :
    E.energy (n+1) = E.energy n := by
  have same : E.installed (n+1) = E.installed n := by
    ext i
    rw [mem_installed, mem_installed]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h.1 with lt | eq
    · exact lt
    · have p := g i
      rw [h.2, map_zero, eq, odd] at p
      exact absurd p (by decide)
  funext s
  rw [energy, energy, same]

variable {lo hi}

/-! ### Iteration -/

/-- Rotation `k` accepts the off-diagonal degrees in `[cut k, cut (k+1))`
against the diagonal installed below `cut k`. -/
def run (E : Expansion L) (cut : ℕ → ℕ) : ℕ → Expansion L
  | 0 => E
  | k+1 => (run E cut k).rotate (cut k) (cut (k+1))

/-- All rotations together are one unitary conjugation. -/
theorem run_total (E : Expansion L) (cut : ℕ → ℕ) (k : ℕ)
    (reg : ∀ j < k, (E.run cut j).Regular (cut j) (cut (j+1))) :
    ∃ U : Op L, U ∈ unitary (Op L) ∧ (E.run cut k).total = U * E.total * star U := by
  induction k with
  | zero => exact ⟨1, one_mem _, by simp [run]⟩
  | succ k ih =>
    obtain ⟨U, hU, e⟩ := ih fun j hj => reg j (Nat.lt_succ_of_lt hj)
    refine ⟨exp ((E.run cut k).rotation (cut k) (cut (k+1))) * U,
      mul_mem (rotation_unitary ..) hU, ?_⟩
    change ((E.run cut k).rotate _ _).total = _
    rw [rotate_total _ _ _ (reg k (Nat.lt_succ_self k)), e, exp_neg_rotation, star_mul]
    simp only [mul_assoc]

theorem run_offDiagonal {E : Expansion L} {cut : ℕ → ℕ} (h0 : E.OffDiagonalFrom (cut 0))
    (h2 : ∀ j, cut (j+1) ≤ 2 * cut j) (k : ℕ) : (E.run cut k).OffDiagonalFrom (cut k) := by
  induction k with
  | zero => exact h0
  | succ k ih => exact rotate_offDiagonal ih (h2 k)

/-- The diagonal installed at a rotation was already present one rotation
earlier: a rotation creates no degree below twice its lower cutoff. -/
theorem run_energy {E : Expansion L} {cut : ℕ → ℕ} (h0 : E.OffDiagonalFrom (cut 0))
    (h2 : ∀ j, cut (j+1) ≤ 2 * cut j) (k n : ℕ) (hn : n ≤ 2 * cut k) :
    (E.run cut (k+1)).energy n = (E.run cut k).energy n :=
  rotate_energy (run_offDiagonal h0 h2 k) n hn

theorem run_graded {E : Expansion L} (g : E.Graded) (cut : ℕ → ℕ) (k : ℕ) :
    (E.run cut k).Graded := by
  induction k with
  | zero => exact g
  | succ k ih => exact rotate_graded _ _ ih

end Expansion

/-! ### Agreement with the capped class words -/

/-- The signed row sum of `GraphPhysicalClasses` is the row recursion with
the capped generators. -/
theorem rowSum_eq_row (ε : ℝ) (b : Config L) (B : Config L → ℝ → ℝ)
    (l : List (Child (Config L))) (s : Config L) (x : ℝ) :
    Child.rowSum ε b B l s x =
      row b (fun s => B s x) (l.map fun a => (a.flip, fun s => a.gen ε s x)) s := by
  induction l generalizing s with
  | nil => simp [Child.rowSum, Child.sign, Child.product, row]
  | cons a l ih =>
    rw [Child.rowSum_cons, ih, ih]
    simp [row, out, Child.outputFlip, List.map_map, Function.comp_def]

/-- At a field value where every child of a word passes its floor and its
amplitude test in every row, the coefficient produced by the rotation is
the BCH weight times the row sum of the capped extension. -/
theorem Expansion.word_coef_eq_rowSum (E : Expansion L) (lo hi : ℕ) {ε : ℝ} (he : 0 < ε)
    (c : E.Tuples hi) (sd : E.Seed lo hi) (kids : Fin (c.1+1) → Child (Config L))
    (B : Config L → ℝ → ℝ) (x : ℝ)
    (flip : ∀ i, (kids i).flip = E.mask (c.2 i).val)
    (num : ∀ i s, (kids i).numerator s x = E.coef (c.2 i).val s)
    (gap : ∀ i s, (kids i).gap s x =
      E.energy lo s - E.energy lo (s + E.mask (c.2 i).val))
    (floor : ∀ i s, ε^(kids i).degree ≤ |(kids i).gap s x|)
    (pass : ∀ i s, |(kids i).numerator s x / (kids i).gap s x| ≤ ε^(19*(kids i).degree))
    (seed : ∀ s, B s x = E.coef (Expansion.seedIdx sd) s) (s : Config L) :
    E.rotCoef lo hi (Sum.inr (c, sd)) s =
      Expansion.weight c.1 sd *
        Child.rowSum ε (E.mask (Expansion.seedIdx sd)) B (List.ofFn kids) s x := by
  rw [rowSum_eq_row, List.map_ofFn]
  change _ * row _ _ (E.children lo hi c) s = _
  have list : E.children lo hi c =
      List.ofFn ((fun a : Child (Config L) => (a.flip, fun s => a.gen ε s x)) ∘ kids) := by
    refine congrArg List.ofFn (funext fun i => Prod.ext (flip i).symm (funext fun t => ?_))
    change E.gen lo (c.2 i).val t = GraphFloorResponse.generator ε _ _ _ x
    rw [GraphFloorResponse.generator_eq he _ _ _ x (floor i t) (pass i t), num, gap]
    rfl
  rw [list, show (fun s => B s x) = E.coef (Expansion.seedIdx sd) from funext seed]

end ImbrieModel.GraphRecursion
