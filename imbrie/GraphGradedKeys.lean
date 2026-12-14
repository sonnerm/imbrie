import imbrie.GraphRecursion
import imbrie.FirstRotation

/-! # Finite labelled BCH families at one commutator depth -/

noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Interaction
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.GraphRotation
open GraphPhysicalClasses

variable {L : ℕ}

/-- A single flip mask and its real matrix entry at every input row. -/
def op (a : Config L) (f : Config L → ℝ) : Op L :=
  fun s t => if t = s+a then (f s : ℂ) else 0

theorem op_mul (a b : Config L) (f g : Config L → ℝ) :
    op a f * op b g = op (a+b) (fun s => f s * g (s+a)) := by
  ext s t
  rw [Matrix.mul_apply, Finset.sum_eq_single (s+a)]
  · simp [op, add_assoc, mul_ite]
  · intro i _ h
    simp [op, h]
  · simp

def interaction {ι : Type} (f : ι → Op L) : Interaction L ι where
  region _ := Finset.univ
  term := f
  supported _ i hi := (hi (Finset.mem_univ i)).elim

/-- Geometry and grading of a finite family. Label types survive independently
of the fields and of the choice of regularized or physical division. -/
structure Family (L : ℕ) where
  Label : Type
  finite : Fintype Label
  degree : Label → ℕ
  flip : Label → Config L

attribute [instance] Family.finite
noncomputable instance (F : Family L) : DecidableEq F.Label := Classical.decEq _

abbrev Rows (F : Family L) := F.Label → Config L → ℝ

def Family.total (F : Family L) (f : Rows F) : Op L := ∑ i, op (F.flip i) (f i)

variable (G B : Family L)

def keys (p : ℕ) := Finset.univ.image (key (ι := G.Label) (κ := B.Label) p)

def layer (p : ℕ) : Family L where
  Label := ↥(keys G B p)
  finite := inferInstance
  degree c := B.degree c.val.1 + (c.val.2.map G.degree).sum
  flip c := B.flip c.val.1 + (c.val.2.map G.flip).sum

private def mask : (p : ℕ) → Word G.Label B.Label p → Config L
  | 0, j => B.flip j
  | p+1, (i,w) => G.flip i + mask p w

private theorem mask_key (p) (w : Word G.Label B.Label p) :
    mask G B p w = B.flip (key p w).1 + ((key p w).2.map G.flip).sum := by
  induction p with
  | zero => simp [mask, key, unpack]
  | succ p ih =>
    obtain ⟨i,w⟩ := w
    simp [mask, ih, key, unpack, add_left_comm]

private def entry (g : Rows G) (b : Rows B) :
    (p : ℕ) → Word G.Label B.Label p → Config L → ℝ
  | 0, j => b j
  | p+1, (i,w) => fun s =>
    g i s * entry g b p w (s + G.flip i) -
      entry g b p w s * g i (s + mask G B p w)

private theorem nested_entry (g : Rows G) (b : Rows B) (p) (w : Word G.Label B.Label p) :
    (nested (interaction fun i => op (G.flip i) (g i))
      (interaction fun j => op (B.flip j) (b j)) p).term w =
        op (mask G B p w) (entry G B g b p w) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    obtain ⟨i,w⟩ := w
    change op _ _ * _ - _ * op _ _ = _
    rw [ih w, op_mul, op_mul, add_comm (mask G B p w) (G.flip i)]
    ext s t
    simp only [op, mask, entry, Matrix.sub_apply, Complex.ofReal_sub, Complex.ofReal_mul]
    split <;> simp

/-- Real row of one physical multiset key. -/
def layerRows (g : Rows G) (b : Rows B) (p : ℕ) : Rows (layer G B p) :=
  fun c s => ∑ w ∈ orderings p c.val, entry G B g b p w s

/-- With a seed-dependent BCH weight, the row of a multiset key is the sum
of the weighted ordered commutator rows in its fiber. -/
theorem layerRows_eq_ordered (g : Rows G) (b : Rows B) (α : B.Label → ℝ)
    (p : ℕ) (c : (layer G B p).Label) (s : Config L) :
    layerRows G B g (fun j t => α j * b j t) p c s =
      ∑ w ∈ orderings p c.val, α c.val.1 * GraphRecursion.row (B.flip c.val.1)
        (b c.val.1) ((unpack p w).2.map fun i => (G.flip i, g i)) s := by
  have ordered (n : ℕ) (w : Word G.Label B.Label n) (t : Config L) :
      entry G B g (fun j u => α j * b j u) n w t =
        α (unpack n w).1 * GraphRecursion.row (B.flip (unpack n w).1)
          (b (unpack n w).1) ((unpack n w).2.map fun i => (G.flip i, g i)) t := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      obtain ⟨i,v⟩ := w
      simp only [entry, ih, unpack, List.map_cons, GraphRecursion.row, mask_key,
        key, GraphRecursion.out, List.map_map, Function.comp_def, Multiset.map_coe,
        Multiset.sum_coe]
      ring
  apply Finset.sum_congr rfl
  intro w hw
  have seed := congrArg Prod.fst (Finset.mem_filter.mp hw).2
  change (unpack p w).1 = c.val.1 at seed
  rw [ordered, seed]

theorem layer_total (g : Rows G) (b : Rows B) (p : ℕ) :
    (layer G B p).total (layerRows G B g b p) = (ad (G.total g) ^ p) (B.total b) := by
  let A := interaction (fun i => op (G.flip i) (g i))
  let C := interaction (fun j => op (B.flip j) (b j))
  change _ = (ad A.total ^ p) C.total
  rw [← grouped_ad A C p]
  unfold Family.total
  change (∑ c : ↥(keys G B p), _) = ∑ c ∈ keys G B p, _
  rw [← Finset.sum_attach (keys G B p), Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro c _
  ext s t
  simp only [Matrix.sum_apply, A, C, nested_entry]
  have hm (w) (hw : w ∈ orderings p c.val) : mask G B p w = (layer G B p).flip c := by
    rw [mask_key, (Finset.mem_filter.mp hw).2]; rfl
  by_cases hit : t = s + (layer G B p).flip c
  · simp only [op, ite_eq_left hit, layerRows, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [hm w hw, ite_eq_left hit]
  · simp only [op, ite_eq_right hit]
    symm
    apply Finset.sum_eq_zero
    intro w hw
    rw [hm w hw, ite_eq_right hit]

theorem layer_lower {k : ℕ} (hg : ∀ i, k ≤ G.degree i) (hb : ∀ j, k ≤ B.degree j)
    (p : ℕ) (c : (layer G B p).Label) :
    (p+1)*k ≤ (layer G B p).degree c := by
  obtain ⟨w, _, eq⟩ := Finset.mem_image.mp c.property
  change _ ≤ B.degree c.val.1 + (c.val.2.map G.degree).sum
  rw [← eq]
  have bound (n) (v : Word G.Label B.Label n) : (n+1)*k ≤
      B.degree (key n v).1 + ((key n v).2.map G.degree).sum := by
    induction n with
    | zero => simpa [key, unpack] using hb v
    | succ n ih =>
      obtain ⟨i,v⟩ := v
      have h := ih v
      have hi := hg i
      simp [key, unpack] at h ⊢
      rw [Nat.succ_mul]
      omega
  exact bound p w

end ImbrieModel.GraphRotation

namespace ImbrieModel.GraphRecursion.Expansion
open GraphRotation GraphPhysicalClasses

variable {L : ℕ} (E : Expansion L) (lo hi : ℕ)

/-- The finite family of generators in an ordered-expansion rotation. -/
def generatorKeys : Family L where
  Label := ↥(E.accepted hi)
  finite := inferInstance
  degree a := E.deg a.val
  flip a := E.mask a.val

/-- A layer only needs finitely many distinguished seeds at a time. -/
def seedKeys (menu : Finset (E.Seed lo hi)) : Family L where
  Label := ↥menu
  finite := inferInstance
  degree j := E.deg (seedIdx j.val)
  flip j := E.mask (seedIdx j.val)

/-- List the generators of a nested word from the outermost bracket inward. -/
def orderedTuple {ι κ : Type} : (n : ℕ) → Word ι κ n → Fin n → ι
  | 0, _ => Fin.elim0
  | n+1, (i,w) => Fin.cons i (orderedTuple n w)

private theorem tuple_list {ι κ : Type} (n : ℕ) (w : Word ι κ n) :
    List.ofFn (orderedTuple n w) = (unpack n w).2 := by
  induction n with
  | zero => simp [unpack]
  | succ n ih =>
    obtain ⟨i,v⟩ := w
    rw [orderedTuple, List.ofFn_cons, ih]
    rfl

/-- The row of one key, including its BCH weight, is exactly the sum of
the ordered expansion's rotated coefficients over the key's distinct
orderings. The seed menu may contain any finite subset of the expansion. -/
theorem layerRows_eq_rotCoef (menu : Finset (E.Seed lo hi)) (p : ℕ)
    (c : (layer (E.generatorKeys hi) (E.seedKeys lo hi menu) (p+1)).Label) (s : Config L) :
    layerRows (E.generatorKeys hi) (E.seedKeys lo hi menu)
      (fun a => E.gen lo a.val)
      (fun j t => weight p j.val * E.coef (seedIdx j.val) t) (p+1) c s =
      ∑ w ∈ orderings (p+1) c.val,
        E.rotCoef lo hi (.inr (⟨p, orderedTuple (p+1) w⟩, c.val.1.val)) s := by
  rw [layerRows_eq_ordered]
  apply Finset.sum_congr rfl
  intro w _
  unfold rotCoef
  simp only [Sum.elim_inr]
  unfold children
  rw [← tuple_list, List.map_ofFn]
  rfl

end ImbrieModel.GraphRecursion.Expansion
