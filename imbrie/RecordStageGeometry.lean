import imbrie.RecordStageWords
import imbrie.RecordStageReference

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.RecordStage.Principal
open Birth.Geometry (Ival)
open Birth.Records (Record Support)
variable {L : ℕ}

private theorem hull_in {I J K : Ival} (hi : I ≤ K) (hj : J ≤ K) : I.hull J ≤ K := by
  simp only [Ival.le_def,Ival.hull,Ival.ofEnds,Ival.hi] at *
  constructor <;> omega

private theorem reaches {I J : Ival} (h : I.Meets J) {m : ℕ} (hlen : I.len ≤ m) : I ≤ J.pad m := by
  simp only [Ival.Meets,Ival.le_def,Ival.pad,Ival.len,Ival.hi] at *
  constructor <;> omega

private theorem fold_in (xs : List (Record L)) (I K : Ival) (hI : I ≤ K)
    (h : ∀ x ∈ xs, x.supp.ival ≤ K) :
    xs.foldl (fun J x => J.hull x.supp.ival) I ≤ K := by
  induction xs generalizing I with
  | nil => exact hI
  | cons x xs ih =>
    exact ih (I.hull x.supp.ival) (hull_in hI (h _ List.mem_cons_self))
      (fun y hy => h _ (List.mem_cons_of_mem _ hy))

private theorem support_in (xs : List (Record L)) (S : Support) (K : Ival) (hS : S.ival ≤ K)
    (h : ∀ x ∈ xs, x.supp.ival ≤ K) :
    (xs.foldl (fun S x => S.join x.supp) S).ival ≤ K := by
  induction xs generalizing S with
  | nil => exact hS
  | cons x xs ih => exact ih _ (hull_in hS (h _ List.mem_cons_self)) (fun y hy => h _ (List.mem_cons_of_mem _ hy))

/-- Extent of the actual aggregate-origin base, including both bare boundary sites. -/
theorem raw_length (p : Principal L) (principal : p.inner.len ≤ 3*p.source.paid)
    (bank : ∀ C ∈ p.bank, C.supp.ival.len ≤ 3*p.a) (inBox : p.o ≤ p.inner.hi) :
    p.rawSupport.ival.len ≤ 3*p.source.paid + 12*p.a + 2 := by
  let K := p.inner.pad (6*p.a+1)
  have base (m : ℕ) : p.inner ≤ p.inner.pad m := by
    simp only [Ival.le_def,Ival.pad,Ival.hi]; constructor <;> omega
  have near : p.span ≤ p.inner.pad (3*p.a) := fold_in _ _ _ (base _) (by
    intro x h
    obtain ⟨hm,hj⟩ := List.mem_filter.mp h
    exact reaches (of_decide_eq_true hj) (bank _ hm))
  have cmp {I : Ival} (h : I ≤ p.span.pad (3*p.a+1)) : I ≤ K := by
    dsimp [K]
    simp only [Ival.le_def,Ival.pad,Ival.hi] at *
    constructor <;> omega
  have inside : p.inner ≤ p.span := (covers_fold p.near p.inner).1
  have zone : p.barePorts.ival ≤ K := by
    apply cmp
    simp only [barePorts,Ival.le_def,Ival.clip,Ival.pad,Ival.ofEnds,Ival.hi] at *
    constructor <;> omega
  have raw : p.rawSupport.ival ≤ K := support_in _ _ _ (hull_in (base _) zone) (by
    intro C h
    obtain ⟨hm,hj⟩ := List.mem_filter.mp h
    exact cmp (reaches (of_decide_eq_true hj) ((bank C hm).trans (by omega))))
  simp only [K,Ival.le_def,Ival.pad,Ival.hi,Ival.len] at raw principal ⊢
  omega


private theorem paid_span (p : Principal L) (h : p.inner.len ≤ 3*p.source.paid) :
    p.inner.len ≤ 3*p.paid := by
  by_cases crowded : p.crowded = true
  · simp only [paid,crowded,↓reduceIte]
    have hm := Nat.le_max_left ((p.inner.len+2)/3) ⌊p.β*p.a⌋₊
    omega
  · simpa [paid,crowded] using h

private theorem add_atom (p : Principal L) (i : p.Idx) (J : Ival) (hi : p.inner ≤ J) :
    (J.hull (p.atom i).supp.ival).len ≤ J.len+(p.atom i).supp.ival.len := by
  have m := of_decide_eq_true (List.mem_filter.mp (List.get_mem p.near i)).2
  change (p.atom i).supp.ival.Meets p.inner at m
  apply Prefix.Inventory.hull_len
  obtain ⟨a,b⟩ := m
  obtain ⟨c,d⟩ := hi
  unfold Prefix.Joins
  constructor <;> omega

theorem triad_span (p : Principal L) (l r : ℕ) (k : Key p.Idx)
    (hp : p.inner.len ≤ 3*p.source.paid)
    (hb : ∀ C ∈ p.bank, C.supp.ival.len ≤ 3*C.paid) :
    (p.capped l r k).supp.ival.len ≤ 3*(p.capped l r k).paid := by
  have h0 := paid_span p hp
  have atomBound (i : p.Idx) := hb (p.atom i) (List.mem_filter.mp (List.get_mem p.near i)).1
  have one (i : p.Idx) := p.add_atom i p.inner p.inner.le_rfl'
  have out : (p.triad l r k).supp.ival.len ≤ 3*(p.triad l r k).paid := by
    cases k with
    | base => simpa [triad,inputs,Record.shell,Record.optJoin,Record.optPaid,O,Birth.Records.Record.offPart,inner] using h0
    | left i | right i | both i =>
      change (p.inner.hull (p.atom i).supp.ival).len ≤ 3*(p.paid + (p.atom i).paid+0)
      have := one i
      have := atomBound i
      omega
    | pair i j =>
      change ((p.inner.hull (p.atom i).supp.ival).hull (p.atom j).supp.ival).len ≤
        3*(p.paid + (p.atom i).paid+(p.atom j).paid)
      have two := p.add_atom j _ (Ival.left_le_hull p.inner (p.atom i).supp.ival)
      have := one i
      have := atomBound i
      have := atomBound j
      omega
  unfold capped; split <;> exact out

theorem generator_floor (p : Principal L) (l r : ℕ) (k : Key p.Idx)
    (hf : ⌊p.β*p.a⌋₊ ≤ p.source.paid) : ⌊p.β*p.a⌋₊ ≤ (p.capped l r k).paid := by
  have floor : ⌊p.β*p.a⌋₊ ≤ p.paid := by
    unfold paid; split
    · exact Nat.le_max_right ..
    · exact hf
  have h := (triad_grades p l r k).1
  have bound : ⌊p.β*p.a⌋₊ ≤ (p.triad l r k).paid := by omega
  unfold capped; split <;> exact bound

end ImbrieModel.RecordStage.Principal
