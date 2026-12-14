import imbrie.ext.bounded_rg.XXZSweep

/-! # A balanced nearest-neighbor sweep at arbitrary depth -/

open MBL MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedRG
open BoundedMBL

/-- A merge of the half-open intervals [lo, mid) and [mid, hi). -/
structure Cut where
  lo : ℕ
  mid : ℕ
  hi : ℕ
  deriving Inhabited

/-- Postorder traversal. Both child intervals are processed before their joining bond. -/
def schedule (o : ℕ) : ℕ → List Cut
  | 0 => []
  | h+1 => schedule o h ++ schedule (o+2^h) h ++ [⟨o,o+2^h,o+2^(h+1)⟩]

private theorem bounds {o h : ℕ} {u : Cut} (hu : u ∈ schedule o h) :
    o ≤ u.lo ∧ u.lo < u.mid ∧ u.mid < u.hi ∧ u.hi ≤ o+2^h := by
  induction h generalizing o with
  | zero => simp [schedule] at hu
  | succ h ih =>
    simp only [schedule,List.mem_append,List.mem_singleton] at hu
    rcases hu with (left | right) | rfl
    · have := ih left
      rw [pow_succ]; omega
    · have := ih right
      rw [pow_succ]; omega
    · have pos : 0 < 2^h := by positivity
      simp only [pow_succ]; omega

private def Earlier (u v : Cut) := u.hi ≤ v.lo ∨ v.hi ≤ u.lo ∨
  (v.lo ≤ u.lo ∧ u.hi ≤ v.mid) ∨ (v.mid ≤ u.lo ∧ u.hi ≤ v.hi)

private theorem ordered (o h : ℕ) : (schedule o h).Pairwise Earlier := by
  induction h generalizing o with
  | zero => simp [schedule]
  | succ h ih =>
    rw [schedule,List.pairwise_append,List.pairwise_append]
    refine ⟨⟨ih _,ih _,?_⟩,by simp,?_⟩
    · intro u hu v hv
      exact Or.inl ((bounds hu).2.2.2.trans (bounds hv).1)
    · intro u hu v hv
      obtain rfl := List.mem_singleton.mp hv
      rcases List.mem_append.mp hu with left | right
      · exact Or.inr (Or.inr (Or.inl ⟨(bounds left).1,(bounds left).2.2.2⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨(bounds right).1,?_⟩))
        simpa [pow_succ,Nat.mul_two,Nat.add_assoc] using (bounds right).2.2.2

private def childSites (L : ℕ) (v : Cut) (b : Bool) : Finset (Fin L) :=
  Finset.univ.filter fun i => if b then v.mid ≤ i.val ∧ i.val < v.hi
    else v.lo ≤ i.val ∧ i.val < v.mid

private theorem nestedSites {L : ℕ} {u v : Cut} (rel : Earlier u v)
    (ub : u.lo < u.mid ∧ u.mid < u.hi) (vb : v.lo < v.mid ∧ v.mid < v.hi) (b : Bool) :
    childSites L u false ∪ childSites L u true ⊆ childSites L v b ∨
      Disjoint (childSites L u false ∪ childSites L u true) (childSites L v b) := by
  have range (i : Fin L) (hi : i ∈ childSites L u false ∪ childSites L u true) :
      u.lo ≤ i.val ∧ i.val < u.hi := by
    simp [childSites] at hi
    omega
  rcases rel with before | after | left | right
  all_goals cases b
  all_goals first
    | (left; intro i hi; have := range i hi; simp [childSites]; omega)
    | (right; apply Finset.disjoint_left.mpr; intro i hi inside
       have := range i hi; simp [childSites] at inside; omega)

def dyadicCut (h j : ℕ) : Cut := (schedule 0 h)[j]?.getD default

private theorem getCut {h j : ℕ} (hj : j < (schedule 0 h).length) :
    dyadicCut h j = (schedule 0 h)[j] := by simp [dyadicCut,List.getElem?_eq_getElem hj]

private theorem cutBounds {h j : ℕ} (hj : j < (schedule 0 h).length) :
    let v := dyadicCut h j
    v.lo < v.mid ∧ v.mid < v.hi ∧ v.hi ≤ 2^h := by
  simpa [getCut hj] using (bounds (List.getElem_mem (l := schedule 0 h) hj)).2

/-- Concrete balanced merge tree on the sites of a length-2^h chain. -/
def dyadicTree (h : ℕ) : MergeTree (2^h) (schedule 0 h).length where
  child j := childSites _ (dyadicCut h j)
  nonempty j hj b := by
    obtain ⟨lm,mh,hl⟩ := cutBounds hj
    cases b
    · exact ⟨⟨(dyadicCut h j).lo,by omega⟩,by simp [childSites,lm]⟩
    · exact ⟨⟨(dyadicCut h j).mid,by omega⟩,by simp [childSites,mh]⟩
  apart j _ := by
    apply Finset.disjoint_left.mpr
    intro i hl hr
    simp [childSites] at hl hr
    omega
  nested j hj k hk b := by
    have rel := (List.pairwise_iff_getElem.mp (ordered 0 h)) k j (hk.trans hj) hj hk
    rw [← getCut hj,← getCut (hk.trans hj)] at rel
    exact nestedSites rel ⟨(cutBounds (hk.trans hj)).1,(cutBounds (hk.trans hj)).2.1⟩
      ⟨(cutBounds hj).1,(cutBounds hj).2.1⟩ b

/-- The physical neighbors at the current cut. Values after the last stage
are immaterial. -/
def leftSite (h j : ℕ) : Fin (2^h) := Fin.ofNat _ ((dyadicCut h j).mid-1)
def rightSite (h j : ℕ) : Fin (2^h) := Fin.ofNat _ (dyadicCut h j).mid

theorem dyadic_endpoints {h j : ℕ} (hj : j < (schedule 0 h).length) :
    leftSite h j ∈ (dyadicTree h).child j false ∧ rightSite h j ∈ (dyadicTree h).child j true := by
  obtain ⟨lm,mh,hl⟩ := cutBounds hj
  have left : (dyadicCut h j).mid-1 < 2^h := by omega
  have right : (dyadicCut h j).mid < 2^h := by omega
  simp [dyadicTree,childSites,leftSite,rightSite,Fin.ofNat,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right]
  omega

theorem dyadic_neighbors {h j : ℕ} (hj : j < (schedule 0 h).length) :
    (leftSite h j).val+1 = (rightSite h j).val := by
  obtain ⟨lm,mh,hl⟩ := cutBounds hj
  simp only [leftSite,rightSite,Fin.ofNat, Nat.mod_eq_of_lt (show (dyadicCut h j).mid-1 < 2^h by omega),
    Nat.mod_eq_of_lt (show (dyadicCut h j).mid < 2^h by omega)]
  omega

theorem prior_bond_internal {h j k : ℕ} (hj : j < (schedule 0 h).length) (hk : k < j) :
    leftSite h k ≤ leftSite h j ↔ rightSite h k ≤ leftSite h j := by
  have rel := (List.pairwise_iff_getElem.mp (ordered 0 h)) k j (hk.trans hj) hj hk
  rw [← getCut hj,← getCut (hk.trans hj)] at rel
  obtain ⟨lm,mh,hl⟩ := cutBounds hj
  obtain ⟨lm',mh',hl'⟩ := cutBounds (hk.trans hj)
  change (leftSite h k).val ≤ (leftSite h j).val ↔ (rightSite h k).val ≤ (leftSite h j).val
  simp only [leftSite,rightSite,Fin.ofNat,
    Nat.mod_eq_of_lt (show (dyadicCut h j).mid-1 < 2^h by omega),
    Nat.mod_eq_of_lt (show (dyadicCut h k).mid-1 < 2^h by omega),
    Nat.mod_eq_of_lt (show (dyadicCut h k).mid < 2^h by omega)]
  unfold Earlier at rel
  omega

private theorem size_bound (L : ℕ) (v : Cut) :
    max (childSites L v false).card (childSites L v true).card ≤ max (v.mid-v.lo) (v.hi-v.mid) := by
  have count (a b : ℕ) :
      (Finset.univ.filter (fun i : Fin L => a ≤ i.val ∧ i.val < b)).card ≤ b-a := by
    rw [← Nat.card_Ico a b]
    exact Finset.card_le_card_of_injOn Fin.val
      (fun i hi => Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) Fin.val_injective.injOn
  simpa [childSites] using max_le_max (count v.lo v.mid) (count v.mid v.hi)

private def width (v : Cut) := max (v.mid-v.lo) (v.hi-v.mid)

/-- Kept in this form to include the one-site chain. -/
theorem schedule_length (o h : ℕ) : (schedule o h).length + 1 = 2^h := by
  induction h generalizing o with
  | zero => simp [schedule]
  | succ h ih =>
    simp only [schedule,List.length_append,List.length_singleton,pow_succ]
    have := ih o
    have := ih (o+2^h)
    omega

private theorem width_product (o h : ℕ) :
    ((schedule o h).map width).prod * 2^h = 2^(schedule o h).length := by
  induction h generalizing o with
  | zero => simp [schedule]
  | succ h ih =>
    let A := schedule o h
    let B := schedule (o+2^h) h
    have w : width ⟨o,o+2^h,o+2^(h+1)⟩=2^h := by change max ((o+2^h)-o) ((o+2^(h+1))-(o+2^h)) = 2^h; rw [pow_succ]; omega
    simp only [schedule,List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one,List.length_append,List.length_singleton,w]
    change (A.map width).prod*(B.map width).prod*2^h*2^(h+1)=2^(A.length+B.length+1)
    rw [pow_succ,pow_succ,pow_add,← ih o,← ih (o+2^h)]
    dsimp [A,B]
    ring

def childSize (h j : ℕ) := max ((dyadicTree h).child j false).card ((dyadicTree h).child j true).card

theorem dyadic_cost (h : ℕ) (ε : ℝ) :
    (∏ j ∈ Finset.range (schedule 0 h).length, (childSize h j : ℝ≥0∞) * ENNReal.ofReal (ε/2)) ≤
      ENNReal.ofReal ε ^ (schedule 0 h).length / 2^h := by
  let l := schedule 0 h
  have each (j : ℕ) (_ : j ∈ Finset.range l.length) :
      max ((dyadicTree h).child j false).card ((dyadicTree h).child j true).card ≤ width (dyadicCut h j) :=
    size_bound .. 
  have prodEq : ∏ j ∈ Finset.range l.length, width (dyadicCut h j) = (l.map width).prod := by
    rw [← Fin.prod_univ_eq_prod_range,← List.prod_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj _
    simp only [List.length_ofFn] at hj
    simp [l,getCut hj]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
  calc
    _ ≤ ((l.map width).prod : ℝ≥0∞) * ENNReal.ofReal (ε/2)^l.length := by
      apply mul_le_mul_left
      rw [← prodEq,Nat.cast_prod]
      exact Finset.prod_le_prod fun j hj => Nat.cast_le.mpr (each j hj)
    _ = _ := by
      have eq : ((l.map width).prod : ℝ≥0∞)*2^h=2^l.length := by exact_mod_cast width_product 0 h
      have two : (2:ℝ≥0∞) ≠ 0 := by norm_num
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_ofNat,div_eq_mul_inv,mul_pow,← ENNReal.inv_pow]
      apply (ENNReal.eq_div_iff (pow_ne_zero _ two) (by finiteness)).mpr
      calc
        _ = ENNReal.ofReal ε^l.length * ((l.map width).prod * 2^h) * (2^l.length : ℝ≥0∞)⁻¹ := by ring
        _ = _ := by rw [eq,mul_assoc,ENNReal.mul_inv_cancel (pow_ne_zero _ two) (by finiteness),mul_one]

/-- At common window half-width ε, all prescribed active exchanges on N=2^h
sites pass their resonance tests with probability at most ε^(N-1)/N. -/
theorem law_dyadic_exchange_history (h : ℕ) (g : ℕ → ℝ) (J Δ : ℝ) (o : ℕ)
    (s : ℕ → Config (2^h)) (active : ∀ j < (schedule 0 h).length, s j (leftSite h j) ≠ s j (rightSite h j))
    (c : ℕ → ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    let p (j : ℕ) (u : Config (2^h)) := u ∘ Equiv.swap (leftSite h j) (rightSite h j)
    law {ω | ∀ j < (schedule 0 h).length, |sweepGap p g J Δ o j (s j) (p j (s j)) ω-c j| ≤ ε} ≤
      ENNReal.ofReal ε ^ (schedule 0 h).length / 2^h := by
  intro p
  have prob := (dyadicTree h).law_exchange_sweep g J Δ o _ _ (fun _ hj => (dyadic_endpoints hj).1)
    (fun _ hj => (dyadic_endpoints hj).2) s active c (fun _ => ε) (fun _ _ => he)
  exact prob.trans (dyadic_cost h ε)

end BoundedRG
