import imbrie.ext.bounded_rg.MergeHistory

/-! # Resonant exchanges in the renormalized XXZ Hamiltonian -/

open MBL MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedRG
open BoundedMBL

variable {L n : ℕ}

/-- Joint window estimate for physical energy differences measured after successive
rotations of the full XXZ Hamiltonian. Each exchange connects two children. Earlier
rotations, including extra rotations between tests, must conserve their charges.
The field resampling at a merge can use either child. -/
theorem MergeTree.law_renormalized_exchanges (T : MergeTree L n)
    (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (J Δ : ℝ) (o : ℕ)
    (stage : ℕ → ℕ) (order : Monotone stage)
    (inv : ∀ j, Function.Involutive (p j))
    (internal : ∀ j < n, ∀ k < stage j, ∀ b u,
      blockCharge (T.child j b) (p k u) = blockCharge (T.child j b) u)
    (a b : ℕ → Fin L) (left : ∀ j < n, a j ∈ T.child j false)
    (right : ∀ j < n, b j ∈ T.child j true)
    (s : ℕ → Config L) (active : ∀ j < n, s j (a j) ≠ s j (b j))
    (c ε : ℕ → ℝ) (he : ∀ j < n, 0 ≤ ε j) :
    law {ω | ∀ j < n, |sweepGap p g J Δ o (stage j) (s j)
      (s j ∘ Equiv.swap (a j) (b j)) ω - c j| ≤ ε j} ≤
      ∏ j ∈ Finset.range n, (max (T.child j false).card (T.child j true).card : ℕ) *
        ENNReal.ofReal (ε j/2) := by
  let t j := s j ∘ Equiv.swap (a j) (b j)
  let f j := sweepGap p g J Δ o (stage j) (s j) (t j)
  let slope j side := blockCharge (T.child j side) (s j) - blockCharge (T.child j side) (t j)
  have measurableGap (j : ℕ) : Measurable (f j) :=
    (Complex.measurable_re.comp (measurable_sweep_entry p g J Δ o (stage j) (s j) (s j))).sub
      (Complex.measurable_re.comp (measurable_sweep_entry p g J Δ o (stage j) (t j) (t j)))
  apply T.law_windows o f (fun j _ => measurableGap j) c ε (fun _ => 2) slope
    (by intros; norm_num) he
  · intro j hj side
    have la := left j hj
    have rb := right j hj
    have ra := Finset.disjoint_left.mp (T.apart j hj) la
    have lb := Finset.disjoint_right.mp (T.apart j hj) rb
    have active' := active j hj
    dsimp only [slope,t]
    rw [abs_sub_comm,charge_swap_sub]
    cases side <;> simp only [la,rb,ra,lb,ite_true,ite_false,add_zero,zero_add]
    all_goals
      generalize s j (a j) = x at active' ⊢
      generalize s j (b j) = y at active' ⊢
      fin_cases x <;> fin_cases y <;> norm_num [Anderson.zsign] at *
  · intro j hj side
    exact sweepGap_block_shift p g J Δ o (stage j) (T.child j side) (fun k _ => inv k)
      (fun k hk => internal j hj k hk side) (s j) (t j)
  · intro j hj k hk side ω h
    have kn := hk.trans hj
    have both : a k ∈ T.child j side ↔ b k ∈ T.child j side := by
      have ha := Finset.mem_union_left (T.child k true) (left k kn)
      have hb := Finset.mem_union_right (T.child k false) (right k kn)
      rcases T.nested j hj k hk side with sub | dis
      · exact ⟨fun _ => sub hb,fun _ => sub ha⟩
      · simp [Finset.disjoint_left.mp dis ha,Finset.disjoint_left.mp dis hb]
    have eq := sweepGap_block_shift p g J Δ o (stage k) (T.child j side) (fun m _ => inv m)
      (fun m hm => internal j hj m (hm.trans_le (order hk.le)) side) (s k) (t k) ω h
    simpa only [t,blockCharge_swap_preserved _ _ _ both,sub_self,zero_mul,add_zero] using eq

/-- In a bottom-up exchange sweep, charge preservation follows from the geometry
of the merge order. The deterministic labels can be chosen for each tested bond.
Taking adjacent sites gives nearest-neighbor physical bond rotations. -/
theorem MergeTree.law_exchange_sweep (T : MergeTree L n) (g : ℕ → ℝ) (J Δ : ℝ) (o : ℕ)
    (a b : ℕ → Fin L) (left : ∀ j < n, a j ∈ T.child j false)
    (right : ∀ j < n, b j ∈ T.child j true) (s : ℕ → Config L)
    (active : ∀ j < n, s j (a j) ≠ s j (b j)) (c ε : ℕ → ℝ) (he : ∀ j < n, 0 ≤ ε j) :
    let p (j : ℕ) (u : Config L) := u ∘ Equiv.swap (a j) (b j)
    law {ω | ∀ j < n, |sweepGap p g J Δ o j (s j) (p j (s j)) ω-c j| ≤ ε j} ≤
      ∏ j ∈ Finset.range n, (max (T.child j false).card (T.child j true).card : ℕ) *
        ENNReal.ofReal (ε j/2) := by
  intro p
  apply T.law_renormalized_exchanges p g J Δ o id monotone_id _ _ a b left right s active c ε he
  · intro j u
    funext i
    simp [p]
  · intro j hj k hk side u
    apply blockCharge_swap_preserved
    have ha := Finset.mem_union_left (T.child k true) (left k (hk.trans hj))
    have hb := Finset.mem_union_right (T.child k false) (right k (hk.trans hj))
    rcases T.nested j hj k hk side with sub | dis
    · exact ⟨fun _ => sub hb,fun _ => sub ha⟩
    · simp [Finset.disjoint_left.mp dis ha,Finset.disjoint_left.mp dis hb]

/-- Marginal histories keep all intervening rotations in the physical frame.
Only the indicated subset of tests is imposed. -/
theorem MergeTree.law_exchange_subset (T : MergeTree L n) (g : ℕ → ℝ) (J Δ : ℝ) (o : ℕ)
    (a b : ℕ → Fin L) (left : ∀ j < n, a j ∈ T.child j false)
    (right : ∀ j < n, b j ∈ T.child j true) (s : ℕ → Config L)
    (active : ∀ j < n, s j (a j) ≠ s j (b j)) (c ε : ℕ → ℝ) (he : ∀ j < n, 0 ≤ ε j)
    (I : Finset ℕ) (sub : I ⊆ Finset.range n) :
    let p (j : ℕ) (u : Config L) := u ∘ Equiv.swap (a j) (b j)
    law {ω | ∀ j ∈ I, |sweepGap p g J Δ o j (s j) (p j (s j)) ω-c j| ≤ ε j} ≤
      ∏ j ∈ I, (max (T.child j false).card (T.child j true).card : ℕ) * ENNReal.ofReal (ε j/2) := by
  intro p
  let e := I.orderEmbOfFin rfl
  let stage (j : ℕ) := if hj : j < I.card then e ⟨j,hj⟩ else n+j
  have mem (j : ℕ) (hj : j < I.card) : stage j ∈ I := by
    simp [stage,hj,e]
  have lt (j : ℕ) (hj : j < I.card) := Finset.mem_range.mp (sub (mem j hj))
  have strict : StrictMono stage := by
    intro j k jk
    by_cases hk : k < I.card
    · have hj := jk.trans hk
      simpa [stage,hj,hk] using e.strictMono (show (⟨j,hj⟩ : Fin I.card) < ⟨k,hk⟩ from jk)
    · by_cases hj : j < I.card
      · have := lt j hj
        simp only [stage,hk,dite_false] at ⊢
        change stage j < n+k
        omega
      · simp [stage,hj,hk,jk]
  let selected : MergeTree L I.card := {
    child := fun j => T.child (stage j)
    nonempty := fun j hj => T.nonempty _ (lt j hj)
    apart := fun j hj => T.apart _ (lt j hj)
    nested := fun j hj k hk => T.nested _ (lt j hj) _ (strict hk) }
  have bound := selected.law_renormalized_exchanges p g J Δ o stage strict.monotone
    (fun j u => by funext i; simp [p]) (fun j hj k hk side u => by
      apply blockCharge_swap_preserved
      have ha := Finset.mem_union_left (T.child k true) (left k (hk.trans (lt j hj)))
      have hb := Finset.mem_union_right (T.child k false) (right k (hk.trans (lt j hj)))
      rcases T.nested _ (lt j hj) k hk side with h | h
      · exact ⟨fun _ => h hb,fun _ => h ha⟩
      · simp [selected,Finset.disjoint_left.mp h ha,Finset.disjoint_left.mp h hb])
    (a ∘ stage) (b ∘ stage) (fun j hj => left _ (lt j hj)) (fun j hj => right _ (lt j hj))
    (s ∘ stage) (fun j hj => active _ (lt j hj)) (c ∘ stage) (ε ∘ stage) (fun j hj => he _ (lt j hj))
  refine le_trans (measure_mono ?_) (bound.trans_eq ?_)
  · intro ω hit j hj
    exact hit (stage j) (mem j hj)
  let cost (j : ℕ) : ℝ≥0∞ := (max (T.child j false).card (T.child j true).card : ℕ) * ENNReal.ofReal (ε j/2)
  change ∏ j ∈ Finset.range I.card,cost (stage j) = ∏ j ∈ I,cost j
  rw [← Fin.prod_univ_eq_prod_range]
  calc
    _ = ∏ i : Fin I.card,cost (e i) := Finset.prod_congr rfl fun i _ => by simp [stage,i.isLt]
    _ = _ := by
      conv_rhs => rw [← I.map_orderEmbOfFin_univ rfl,Finset.prod_map]
      rfl

end BoundedRG
