import imbrie.GraphClassResponse
import imbrie.ext.bounded_mbl.LocalConjugation

/-! # Physical BCH entries grouped by seed and positioned children -/

noncomputable section
open MBL Matrix BoundedMBL.Interaction
open scoped Matrix.Norms.L2Operator

namespace ImbrieModel.GraphPhysicalClasses

universe u
variable {ι κ : Type u} {L : ℕ}

/-- The ordered generator occurrences and distinguished seed in a physical word. -/
def unpack : (p : ℕ) → Word ι κ p → κ × List ι
  | 0, w => (w, [])
  | p+1, (a,w) => ((unpack p w).1, a :: (unpack p w).2)

private theorem unpack_injective (p : ℕ) : Function.Injective (@unpack ι κ p) := by
  induction p with
  | zero => exact fun _ _ h => congrArg Prod.fst h
  | succ p ih =>
    rintro ⟨a,w⟩ ⟨b,v⟩ h
    have seed := congrArg Prod.fst h
    have list := congrArg Prod.snd h
    change a :: (unpack p w).2 = b :: (unpack p v).2 at list
    obtain ⟨rfl, tail⟩ := List.cons.inj list
    exact congrArg (Prod.mk a) (ih (Prod.ext seed tail))

private theorem unpack_length (p : ℕ) (w : Word ι κ p) : (unpack p w).2.length = p := by
  induction p with
  | zero => rfl
  | succ p ih => obtain ⟨a,v⟩ := w; exact congrArg Nat.succ (ih v)

def key (p : ℕ) (w : Word ι κ p) : κ × Multiset ι :=
  ((unpack p w).1, (unpack p w).2)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def orderings (p : ℕ) (c : κ × Multiset ι) : Finset (Word ι κ p) :=
  Finset.univ.filter fun w => key p w = c

/-- Repeated child labels contribute each distinct ordering just once. -/
theorem orderings_card (p : ℕ) (c : κ × Multiset ι) :
    (orderings p c).card ≤ p.factorial := by
  classical
  rcases (orderings p c).eq_empty_or_nonempty with h | ⟨v,hv⟩
  · simp [h]
  have same {w} (hw : w ∈ orderings p c) : key p w = key p v :=
    (Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hv).2.symm
  let ls := (unpack p v).2.permutations
  have mem (w) (hw : w ∈ orderings p c) : (unpack p w).2 ∈ ls.toFinset := by
    apply List.mem_toFinset.mpr
    apply List.mem_permutations.mpr
    exact Quotient.exact (congrArg Prod.snd (same hw))
  calc
    _ ≤ ls.toFinset.card := Finset.card_le_card_of_injOn (fun w => (unpack p w).2)
      mem (fun w hw t ht h => unpack_injective p (Prod.ext
        (congrArg (Prod.fst : κ × Multiset ι → κ) ((same hw).trans (same ht).symm)) h))
    _ ≤ ls.length := List.toFinset_card_le _
    _ = p.factorial := by rw [List.length_permutations, unpack_length]

/-- Summing the multiset classes gives the physical iterated commutator,
including its diagonal entries, for every commutator depth. -/
theorem grouped_ad (A : BoundedMBL.Interaction L ι) (B : BoundedMBL.Interaction L κ) (p : ℕ) :
    (∑ c ∈ Finset.univ.image (key (ι := ι) (κ := κ) p),
      ∑ w ∈ orderings p c, (nested A B p).term w) = (ad A.total ^ p) B.total := by
  rw [ad_pow_total]
  exact Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem _ hw) _

/-- A homogeneous flip operator is determined by its one entry per row. -/
def flipMatrix {σ : Type*} [AddCommGroup σ] [DecidableEq σ] (a : σ) (f : σ → ℝ) :
    Matrix σ σ ℝ := fun s t => if t = s+a then f s else 0

theorem flipMatrix_mul {σ : Type*} [AddCommGroup σ] [Fintype σ] [DecidableEq σ]
    (a b : σ) (f g : σ → ℝ) :
    flipMatrix a f * flipMatrix b g = flipMatrix (a+b) (fun s => f s * g (s+a)) := by
  ext s t
  rw [Matrix.mul_apply, Finset.sum_eq_single (s+a)]
  · simp [flipMatrix, add_assoc, mul_ite]
  · intro i _ hi
    simp [flipMatrix, hi]
  · simp

open GraphFloorResponse

/-- One positioned child before division. Its row fixes both endpoints of its gap. -/
structure Child (σ : Type*) where
  degree : ℕ
  flip : σ
  numerator : σ → ℝ → ℝ
  gap : σ → ℝ → ℝ

namespace Child
variable {σ : Type*} [AddCommGroup σ]

def gen (ε : ℝ) (a : Child σ) (s : σ) := generator ε a.degree (a.numerator s) (a.gap s)

def outputFlip (b : σ) (l : List (Child σ)) := b + (l.map Child.flip).sum

/-- Unsigned product for one side choice at every commutator, outermost first. -/
def product (ε : ℝ) (b : σ) (B : σ → ℝ → ℝ) :
    (l : List (Child σ)) → (Fin l.length → Bool) → σ → ℝ → ℝ
  | [], _, s => B s
  | a :: l, bits, s =>
    if bits 0 then fun x => product ε b B l (Fin.tail bits) (s+a.flip) x * a.gen ε s x
    else fun x => product ε b B l (Fin.tail bits) s x * a.gen ε (s + outputFlip b l) x

/-- Construct the attachment witness from the actual intermediate rows. -/
theorem product_word (ε : ℝ) (earlier : (ℝ → ℝ) → Prop) (b : σ) (B : σ → ℝ → ℝ)
    (m : ℕ) (hm : 1 ≤ m) (seed : ∀ s, ClassWord ε earlier m 0 (B s))
    (l : List (Child σ))
    (children : ∀ a ∈ l, 1 ≤ a.degree ∧ a.degree ≤ 2*m ∧
      ∀ s, earlier (a.gap s) ∧ ClassWord ε earlier a.degree 0 (a.numerator s))
    (bits : Fin l.length → Bool) (s : σ) :
    ClassWord ε earlier (m+(l.map Child.degree).sum) l.length (product ε b B l bits s) := by
  induction l generalizing s with
  | nil => simpa [product] using seed s
  | cons a l ih =>
    obtain ⟨hd,ratio,child⟩ := children a List.mem_cons_self
    have tail := ih (fun c hc => children c (List.mem_cons_of_mem _ hc)) (Fin.tail bits)
    have attach (u v : σ) := ClassWord.attach (b := m+(l.map Child.degree).sum)
      (d := a.degree) (hm.trans (Nat.le_add_right ..)) hd (by omega)
      (child v).1 (tail u) (child v).2
    have deg : m + (a.degree+(l.map Child.degree).sum) =
      m+(l.map Child.degree).sum+a.degree := by omega
    simp only [List.map_cons, List.sum_cons, deg, List.length_cons, product]
    split
    · exact attach (s+a.flip) s
    · exact attach s (s+outputFlip b l)

def sign : (p : ℕ) → (Fin p → Bool) → ℝ
  | 0, _ => 1
  | p+1, bits => (if bits 0 then 1 else -1) * sign p (Fin.tail bits)

def rowSum (ε : ℝ) (b : σ) (B : σ → ℝ → ℝ) (l : List (Child σ)) (s : σ) (x : ℝ) :=
  ∑ bits, sign l.length bits * product ε b B l bits s x

theorem rowSum_cons (ε : ℝ) (b : σ) (B : σ → ℝ → ℝ) (a : Child σ)
    (l : List (Child σ)) (s : σ) (x : ℝ) :
    rowSum ε b B (a::l) s x = a.gen ε s x * rowSum ε b B l (s+a.flip) x -
      rowSum ε b B l s x * a.gen ε (s+outputFlip b l) x := by
  unfold rowSum
  let f (bits : Fin (l.length+1) → Bool) := sign (l.length+1) bits * product ε b B (a::l) bits s x
  change (∑ bits, f bits) = _
  rw [← (Fin.consEquiv (fun _ : Fin (l.length+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp [f, sign, product, Fin.consEquiv, Finset.mul_sum, mul_comm, mul_assoc, sub_eq_add_neg]

variable [Fintype σ] [DecidableEq σ]

def commutator (ε : ℝ) (b : σ) (B : σ → ℝ → ℝ) (x : ℝ) :
    List (Child σ) → Matrix σ σ ℝ
  | [] => flipMatrix b (fun s => B s x)
  | a::l =>
    let S := flipMatrix a.flip (fun s => a.gen ε s x)
    S * commutator ε b B x l - commutator ε b B x l * S

/-- Recover the whole matrix of an ordered BCH commutator from the signed
sum of its class products. A zero total flip selects the diagonal. -/
theorem commutator_eq (ε : ℝ) (b : σ) (B : σ → ℝ → ℝ) (x : ℝ) (l : List (Child σ)) :
    commutator ε b B x l = flipMatrix (outputFlip b l) (fun s => rowSum ε b B l s x) := by
  induction l with
  | nil => simp [commutator, rowSum, outputFlip, sign, product]
  | cons a l ih =>
    rw [commutator, ih, flipMatrix_mul, flipMatrix_mul]
    have h : outputFlip b (a::l) = a.flip + outputFlip b l := by
      simp [outputFlip, add_left_comm]
    ext s t
    simp only [Matrix.sub_apply, flipMatrix, h, add_comm (outputFlip b l) a.flip, rowSum_cons]
    split <;> simp

end Child

private theorem sign_abs (p : ℕ) (bits : Fin p → Bool) : |Child.sign p bits| = 1 := by
  induction p with
  | zero => norm_num [Child.sign]
  | succ p ih =>
    simp only [Child.sign, abs_mul, ih, mul_one]
    split <;> norm_num

private theorem collect_family {ν : Type*} [Fintype ν] {ε : ℝ} {e n p}
    (a : ν → ℝ) (f : ν → ℝ → ℝ) (h : ∑ i, |a i| ≤ 2^p)
    (word : ∀ i, ClassWord ε e n p (f i)) :
    ClassWord ε e n 0 (fun x => ∑ i, a i * f i x) := by
  let eqv := (Fintype.equivFin ν).symm
  have hc := ClassWord.collect (Fintype.card ν) (fun j => a (eqv j)) (fun j => f (eqv j))
    (by rw [eqv.sum_comp (fun i => |a i|)]; exact h) (fun j => word (eqv j))
  convert hc using 1
  funext x
  exact (eqv.sum_comp (fun i => a i * f i x)).symm

/-- The whole class indexed by a seed and a multiset, with its physical BCH
coefficient. The output degree and the coefficient budget follow from the key. -/
theorem grouped_word {σ : Type*} [AddCommGroup σ] (ε : ℝ) (e : (ℝ → ℝ) → Prop)
    (p : ℕ) (c : κ × Multiset ι) (kids : ι → Child σ) (b : σ) (B : σ → ℝ → ℝ)
    (m : ℕ) (hm : 1 ≤ m) (seed : ∀ s, ClassWord ε e m 0 (B s))
    (children : ∀ i ∈ c.2, 1 ≤ (kids i).degree ∧ (kids i).degree ≤ 2*m ∧
      ∀ s, e ((kids i).gap s) ∧ ClassWord ε e (kids i).degree 0 ((kids i).numerator s))
    (α : ℝ) (coef : |α| * p.factorial ≤ 1) (s : σ) :
    ClassWord ε e (m+(c.2.map (fun i => (kids i).degree)).sum) 0
      (fun x => ∑ w : orderings p c, α * Child.rowSum ε b B ((unpack p w.val).2.map kids) s x) := by
  let l (w : orderings p c) := (unpack p w.val).2.map kids
  have len (w : orderings p c) : (l w).length = p := by simp [l, unpack_length]
  have labels (w : orderings p c) : ((unpack p w.val).2 : Multiset ι) = c.2 :=
    congrArg Prod.snd (Finset.mem_filter.mp w.property).2
  let W := (w : orderings p c) × (Fin (l w).length → Bool)
  let a (i : W) := α * Child.sign (l i.1).length i.2
  let f (i : W) := Child.product ε b B (l i.1) i.2 s
  have budget : ∑ i, |a i| ≤ 2^p := by
    simp [W, a, sign_abs, abs_mul, Fintype.card_sigma, len]
    have card : ((orderings p c).card : ℝ) ≤ p.factorial := by exact_mod_cast orderings_card p c
    calc
      _ = (|α| * (orderings p c).card) * 2^p := by ring
      _ ≤ 1 * 2^p := by gcongr; exact (mul_le_mul_of_nonneg_left card (abs_nonneg α)).trans coef
      _ = _ := one_mul _
  have word (i : W) := Child.product_word ε e b B m hm seed (l i.1)
    (by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      exact children j (labels i.1 ▸ (show j ∈ ((unpack p i.1.val).2 : Multiset ι) from hj)))
    i.2 s
  have degree (w : orderings p c) : ((l w).map Child.degree).sum =
      (c.2.map (fun i => (kids i).degree)).sum := by rw [← labels w]; simp [l, List.map_map, Function.comp_def]
  have h := collect_family a f budget (fun i => by simpa only [degree, len, f] using word i)
  convert h using 1
  funext x
  simp [W, a, f, l, Child.rowSum, Fintype.sum_sigma, Finset.mul_sum, mul_assoc]

/-- Normalize a degree before applying the branch extension. This allows
the physical amplitude test to use finer classes within one multiset. -/
theorem grouped_generator_eq {ε M : ℝ} (he : 0 < ε) (hM : 0 < M) (d : ℕ)
    {α : Type*} (S : Finset α) (G D : ℝ → ℝ) (x : ℝ) (v : α → ℝ)
    (sum_eq : G x = ∑ a ∈ S, v a) (floor : ε^d ≤ |D x|)
    (pass : ∀ a ∈ S, |v a / D x| ≤ ε^(19*d)) (count : (S.card : ℝ) ≤ M^d) :
    M^d * GraphFloorResponse.generator ε d (fun t => G t / M^d) D x = G x / D x := by
  have pos := pow_pos hM d
  have bound : |G x / D x| ≤ M^d * ε^(19*d) := by
    rw [sum_eq, Finset.sum_div]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum pass).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]; gcongr))
  rw [GraphFloorResponse.generator_eq he d _ _ x floor]
  · field_simp
  · rw [div_right_comm, abs_div, abs_of_pos pos, div_le_iff₀ pos, mul_comm]
    exact bound

end ImbrieModel.GraphPhysicalClasses
