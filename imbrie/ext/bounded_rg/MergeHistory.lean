import imbrie.ext.bounded_mbl.CutConditioning
import imbrie.ext.bounded_mbl.BlockCharge

/-! # Simultaneous resonance windows along a spatial merge tree

Integrate the last transfer first. An inherited pinned field can occupy one
child of its merge. Translating the other child leaves every earlier gap fixed.
The face formula adds a single pin in that child. Laminarity keeps at most
one pin in each remaining parent, allowing the estimate to iterate.
-/

open MBL MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedRG
open BoundedMBL

variable {L : ℕ}

/-- A bottom-up list of merges. Independent branches may be interleaved.
Each earlier parent is contained in, or disjoint from, each later child. -/
structure MergeTree (L : ℕ) (n : ℕ) where
  child : ℕ → Bool → Finset (Fin L)
  nonempty : ∀ j < n, ∀ b, (child j b).Nonempty
  apart : ∀ j < n, Disjoint (child j false) (child j true)
  nested : ∀ j < n, ∀ k < j, ∀ b,
    (child k false ∪ child k true) ⊆ child j b ∨
      Disjoint (child k false ∪ child k true) (child j b)

private def pin (o : ℕ) (P : Finset (Fin L)) (ω : Disorder) : Disorder :=
  fun k => if k ∈ regionFields o P then -1 else ω k

private theorem measurable_pin (o : ℕ) (P : Finset (Fin L)) : Measurable (pin o P) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ∈ regionFields o P <;> simp [pin,hk]
  fun_prop

private theorem pin_shift (o : ℕ) {P S : Finset (Fin L)} (free : Disjoint P S)
    (ω : Disorder) (h : ℝ) :
    pin o P (shiftFields (regionFields o S) h ω) = shiftFields (regionFields o S) h (pin o P ω) := by
  have dis : Disjoint (regionFields o P) (regionFields o S) := by
    apply Finset.disjoint_left.mpr
    intro k hk hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
    exact Finset.disjoint_left.mp free hi ((mem_regionFields o S i).mp hs)
  funext k
  by_cases hp : k ∈ regionFields o P
  · simp [pin,shiftFields,hp,Finset.disjoint_left.mp dis hp]
  · simp [pin,shiftFields,hp]

private theorem pin_update (o : ℕ) (P : Finset (Fin L)) (i : Fin L) (ω : Disorder) :
    pin o P (Function.update ω (o+i.val) (-1)) = pin o (insert i P) ω := by
  funext k
  by_cases hk : k=o+i.val
  · subst k; simp [pin,mem_regionFields]
  · have ins : regionFields o (insert i P) = insert (o+i.val) (regionFields o P) := Finset.map_insert ..
    simp [pin,ins,hk,Function.update_of_ne]

/-- Joint law for scalar transfer gaps. Each gap drifts under either child
shift and all previous gaps are invariant. The slopes may have opposite signs.
The bound charges one child size per merge and allows nested shifts. -/
theorem MergeTree.law_windows {n : ℕ} (T : MergeTree L n) (o : ℕ)
    (f : ℕ → Disorder → ℝ) (mf : ∀ j < n, Measurable (f j)) (c ε d : ℕ → ℝ)
    (slope : ℕ → Bool → ℝ) (hd : ∀ j < n, 0 < d j) (he : ∀ j < n, 0 ≤ ε j)
    (speed : ∀ j < n, ∀ b, d j ≤ |slope j b|)
    (drift : ∀ j < n, ∀ b ω h, f j (shiftFields (regionFields o (T.child j b)) h ω) =
      f j ω + slope j b*h)
    (fixed : ∀ j < n, ∀ k < j, ∀ b ω h,
      f k (shiftFields (regionFields o (T.child j b)) h ω) = f k ω) :
    law {ω | ∀ j < n, |f j ω-c j| ≤ ε j} ≤
      ∏ j ∈ Finset.range n, (max (T.child j false).card (T.child j true).card : ℕ) *
        ENNReal.ofReal (ε j/d j) := by
  classical
  let parent j := T.child j false ∪ T.child j true
  let cost (j : ℕ) : ℝ≥0∞ :=
    (max (T.child j false).card (T.child j true).card : ℕ) * ENNReal.ofReal (ε j/d j)
  let event (m : ℕ) (P : Finset (Fin L)) := {ω | ∀ j < m, |f j (pin o P ω)-c j| ≤ ε j}
  have recBound (m : ℕ) (hm : m ≤ n) (P : Finset (Fin L))
      (ok : ∀ k < m, ((parent k ∩ P) : Finset _).card ≤ 1) :
      law (event m P) ≤ ∏ j ∈ Finset.range m, cost j := by
    induction m generalizing P with
    | zero => simp [event]
    | succ j ih =>
      have jn : j < n := hm
      have free : ∃ b, Disjoint P (T.child j b) := by
        by_cases h : Disjoint P (T.child j false)
        · exact ⟨false,h⟩
        refine ⟨true,?_⟩
        obtain ⟨x,xP,xS⟩ := Finset.not_disjoint_iff.mp h
        apply Finset.disjoint_left.mpr
        intro y yP yS
        have single := Finset.card_le_one.mp (ok j (Nat.lt_succ_self _))
        have eq := single x (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ xS,xP⟩)
          y (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ yS,yP⟩)
        exact Finset.disjoint_left.mp (T.apart j jn) xS (eq ▸ yS)
      obtain ⟨b,free⟩ := free
      let S := T.child j b
      have pinOK (i : Fin L) (hi : i ∈ S) (k : ℕ) (hk : k < j) :
          (parent k ∩ insert i P).card ≤ 1 := by
        rcases T.nested j jn k hk b with sub | dis
        · apply Finset.card_le_one.mpr
          intro x hx y hy
          have only (z : Fin L) (hz : z ∈ parent k ∩ insert i P) : z=i := by
            obtain ⟨par,ins⟩ := Finset.mem_inter.mp hz
            exact (Finset.mem_insert.mp ins).resolve_right fun zp =>
              Finset.disjoint_left.mp free zp (sub par)
          exact (only x hx).trans (only y hy).symm
        · apply le_trans (Finset.card_le_card ?_) (ok k (by omega))
          intro x hx
          obtain ⟨par,ins⟩ := Finset.mem_inter.mp hx
          refine Finset.mem_inter.mpr ⟨par,(Finset.mem_insert.mp ins).resolve_left ?_⟩
          rintro rfl
          exact Finset.disjoint_left.mp dis par hi
      have evMeas : MeasurableSet (event j P) := by
        simp only [event,Set.ofPred_forall]
        exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
          measurableSet_le ((((mf k (by omega)).comp (measurable_pin o P)).sub measurable_const).abs)
            measurable_const
      have split : event (j+1) P = event j P ∩ {ω | |f j (pin o P ω)-c j| ≤ ε j} := by
        ext ω
        change (∀ k < j+1, _) ↔ (∀ k < j, _) ∧ _
        exact Nat.forall_lt_succ_right
      rw [split,Finset.prod_range_succ]
      have nz := (hd j jn).trans_le (speed j jn b)
      have face := law_window_on_faces (regionFields o S)
        (T.nonempty j jn b).map (event j P) evMeas
        (fun ω h => by
          change (∀ k < j, |f k (pin o P (shiftFields (regionFields o (T.child j b)) h ω))-c k| ≤ ε k) ↔ _
          rw [pin_shift o free]
          exact forall_congr' fun k => forall_congr' fun hk => by rw [fixed j jn k hk b])
        (fun ω => f j (pin o P ω)) ((mf j jn).comp (measurable_pin o P))
        (abs_pos.mp nz) (fun ω h => by rw [pin_shift o free,drift j jn b]) (c j) (ε j)
      apply face.trans
      have faces (z : ℕ) (hz : z ∈ regionFields o S) :
          law {ω | Function.update ω z (-1) ∈ event j P} ≤ ∏ k ∈ Finset.range j,cost k := by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
        change law {ω | ∀ k < j, |f k (pin o P (Function.update ω (o+i.val) (-1)))-c k| ≤ ε k} ≤ _
        simpa only [event,pin_update] using ih (by omega) (insert i P) (pinOK i hi)
      have count : S.card ≤ max (T.child j false).card (T.child j true).card := by
        cases b <;> first | exact le_max_left .. | exact le_max_right ..
      calc
        _ ≤ ENNReal.ofReal (ε j/d j) * ∑ _z ∈ regionFields o S, (∏ k ∈ Finset.range j,cost k) := by
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left
            (he j jn) (hd j jn) (speed j jn b))) (Finset.sum_le_sum faces)
        _ = (∏ k ∈ Finset.range j,cost k) * (S.card * ENNReal.ofReal (ε j/d j)) := by
          simp [regionFields,nsmul_eq_mul]; ring
        _ ≤ _ := by
          dsimp only [cost]
          gcongr
  have empty (ω : Disorder) : pin o (∅ : Finset (Fin L)) ω = ω := by funext k; simp [pin,regionFields]
  simpa only [event,empty,cost] using recBound n le_rfl ∅ (by simp)

end BoundedRG
