import imbrie.ext.bounded_mbl.BondWindow

/-! # Joint probabilities for the hoppings retained in the first sweep -/

open MBL MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

/-- All the specified left endpoints are physical bonds retained by the sweep.
Endpoints are numbered relative to the box. -/
def remainingHoppings (J Δ : ℝ) (o L : ℕ) (δ : ℝ) (S : Finset ℕ) : Set Disorder :=
  {ω | ∀ k ∈ S, ∃ j : Fin L, j.val = k ∧ j.val+1 < L ∧ j ∉ goodHoppings J Δ ω o L δ}

theorem largest_color (n : ℕ) (hn : 0 < n) (S : Finset ℕ) :
    ∃ F ⊆ S, S.card ≤ n*F.card ∧ ∀ a ∈ F, ∀ b ∈ F, a%n = b%n := by
  let : NeZero n := ⟨hn.ne'⟩
  let color (k : ℕ) : Fin n := ⟨k%n,Nat.mod_lt _ hn⟩
  let fiber (i : Fin n) := S.filter fun k => color k = i
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => (fiber i).card) Finset.univ_nonempty
  refine ⟨fiber i,Finset.filter_subset ..,?_,?_⟩
  · have hs : ∑ i, (fiber i).card = S.card := by
      simpa [fiber] using Finset.sum_card_fiberwise_eq_card_filter S Finset.univ color
    rw [← hs]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun k hk => hi k hk)
  · intro a ha b hb
    exact congrArg Fin.val ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

/-- Four colors suffice for the clipped windows. In the largest color the
windows are disjoint, so the fourth power in the per-window probability pays
for all the prescribed hoppings, including consecutive ones. -/
theorem LLA.law_remainingHoppings_le {J Δ ν C δ : ℝ} (lla : LLA J Δ ν C)
    (hδ : 0 < δ) {q : ℝ≥0∞} (hq : q ≤ 1)
    (hrate : ∀ m ≤ 4, ENNReal.ofReal (δ^ν * C^m) ≤ q^4) (o L : ℕ) (S : Finset ℕ) :
    law (remainingHoppings J Δ o L δ S) ≤ q^S.card := by
  classical
  obtain ⟨F,hFS,hcard,hcolor⟩ := largest_color 4 (by decide) S
  let start (a : F) := o+(a.val-1)
  let len (a : F) := min L (a.val+3)-(a.val-1)
  have disj : Function.Injective (fun p : (i : F) × Fin (len i) => start p.1+p.2.val) := by
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    change start a+i.val = start b+j.val at he
    have hc := hcolor a a.property b b.property
    have hi := i.isLt
    have hj := j.isLt
    dsimp [start] at he
    dsimp [len] at hi hj
    have heq : a.val = b.val := by omega
    obtain rfl := Subtype.ext heq
    obtain rfl := Fin.ext (show i.val = j.val by omega)
    rfl
  have sub : remainingHoppings J Δ o L δ S ⊆
      {ω | ∀ a ∈ (Finset.univ : Finset F), ¬ BoxSep J Δ ω (start a) (len a) δ} := by
    intro ω hw a _ hbox
    obtain ⟨j,he,hj,hbad⟩ := hw a (hFS a.property)
    exact hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,by simpa [bondWindowStart,bondWindowLength,start,len,he] using hbox⟩)
  calc
    _ ≤ _ := (measure_mono sub).trans (lla.law_disjoint_box_failures_le start len disj
      (fun _ => δ) Finset.univ (fun _ _ => hδ))
    _ ≤ ∏ _a : F, q^4 := Finset.prod_le_prod fun a _ => hrate (len a) (by dsimp [len]; omega)
    _ = q^(4*F.card) := by simp [pow_mul]
    _ ≤ _ := pow_le_pow_of_le_one (bot_le : 0 ≤ q) hq hcard

/-- At the physical sweep threshold, each prescribed retained hopping costs a
factor of at most one in 128, uniformly in the chain and the placement. -/
theorem LLA.law_remainingHoppings_historyGap_le {J Δ ν C : ℝ} (lla : LLA J Δ ν C)
    (hν : 0 < ν) (o L : ℕ) (S : Finset ℕ) :
    law (remainingHoppings J Δ o L (historyGap ν C 4) S) ≤
      (ENNReal.ofReal (1/128))^S.card :=
  lla.law_remainingHoppings_le (by unfold historyGap; positivity)
    (by norm_num [ENNReal.ofReal_div_of_pos]) (fun _ hm => historyGap_rate_of_le hν C hm) o L S

/-- Collar trees of the actual retained hoppings have a stretched-exponential
span bound uniform in the chain length and offset. -/
theorem LLA.law_remainingHoppingHull_le {J Δ ν C κ : ℝ} (lla : LLA J Δ ν C)
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (o L i r : ℕ) :
    law (BondHistory.largeHull (remainingHoppings J Δ o L (historyGap ν C 4)) κ i r) ≤
      (2 : ℝ≥0∞)⁻¹ ^ ⌈(r : ℝ)^collarExponent κ⌉₊ := by
  exact BondHistory.law_largeHull_le (lla.law_remainingHoppings_historyGap_le hν o L)
    (ENNReal.ofReal_le_ofReal (by norm_num)) hκ hκ1 i r

end BoundedMBL
