import imbrie.LLAStepRestrict1

/-! # Tasks 4-6 of the locality review: rotation, product, and exit cardinality for pair expansions

`pairExpansionRotate'` and `pairExpansionHeis'` prove `PairExpansionRotate` and `PairExpansionHeis`
of `imbrie/LLAStepStatements.lean` exactly as stated, and `card_ge_of_exit` gives the exit-region
cardinality lower bound.

The two private lemmas `anchored_nested`, `anchored_mass` of `bounded_mbl/FrameProduct.lean`
are re-proved here (`anchored_nested'`, `anchored_mass'`), and `Interaction.resum_local` is used
instead of `Interaction.resum`, so that the restricted total can be read off the termwise sums. -/

open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ImbrieModel.LLAStep

open BoundedMBL (Interaction)
open ImbrieModel.IntervalAverage (restrictTo restrictTo_term_of_subset restrictTo_term_of_not_subset)

/-! ### Reproved private lemmas -/

theorem anchored_nested' {L : ℕ} {ι κ : Type} (A : Interaction L ι) {B : Interaction L κ}
    {i : Fin L} (root : B.Anchored i) (n : ℕ) : (Interaction.nested A B n).Anchored i := by
  induction n with
  | zero => exact root
  | succ n ih =>
    intro ⟨x, y⟩ nz
    apply Finset.mem_union_right
    apply ih y
    intro z
    exact nz (by simp [Interaction.nested, Interaction.bracket, z])

theorem anchored_mass' {L : ℕ} {κ : Type} [Fintype κ] {B : Interaction L κ} {i : Fin L}
    (root : B.Anchored i) (μ : ℝ) :
    Interaction.totalMass B μ = Interaction.siteMass B μ i := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hi : i ∈ B.region x
  · simp [hi]
  have z : B.term x = 0 := by by_contra nz; exact hi (root x nz)
  simp [Interaction.weight, z, hi]

/-! ### Restriction and scaling, restriction and pieces -/

theorem restrictTo_scaled {L : ℕ} {ι : Type} (z : ℝ) (V : Interaction L ι) (Y : Finset (Fin L)) :
    restrictTo (Interaction.scaled z V) Y = Interaction.scaled z (restrictTo V Y) := by
  unfold restrictTo Interaction.scaled
  congr 1
  funext x
  by_cases h : V.region x ⊆ Y <;> simp [h]

theorem sum_piece_restrict {L : ℕ} {κ : Type} [Fintype κ] (V : Interaction L κ)
    (Y : Finset (Fin L)) :
    (∑ S : Finset (Fin L), if S ⊆ Y then Interaction.piece V S else 0)
      = (restrictTo V Y).total := by
  unfold Interaction.piece Interaction.total
  calc (∑ S : Finset (Fin L), if S ⊆ Y then ∑ x, (if V.region x = S then V.term x else 0) else 0)
      = ∑ S : Finset (Fin L), ∑ x, (if V.region x = S then
          (if S ⊆ Y then V.term x else 0) else 0) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases h : S ⊆ Y <;> simp [h]
    _ = ∑ x, ∑ S : Finset (Fin L), (if V.region x = S then
          (if S ⊆ Y then V.term x else 0) else 0) := Finset.sum_comm
    _ = ∑ x, (restrictTo V Y).term x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (V.region x)]
        · simp [restrictTo]
        · intro S _ ne; simp [Ne.symm ne]
        · simp

/-! ### Task 4: one rotation -/

theorem pairExpansionRotate' : PairExpansionRotate := by
  intro L ι _ Y I μ b a X X' A hne hpair ints ha room hA
  obtain ⟨B, rfl, rfl, ib, root, hb⟩ := hpair
  let ν := μ - 2 * a
  let P (n : ℕ) := Interaction.scaled ((n.factorial : ℝ)⁻¹) (Interaction.nested A B n)
  have ser : HasSum (fun n => (P n).total)
      (exp A.total * B.total * exp (-A.total)) :=
    (Interaction.hasSum_conjugation A B).congr_fun fun n => by
      simp [P, Interaction.scaled_total]
  have pr (n : ℕ) (i : Fin L) (hi : i ∈ I) : (P n).Anchored i := by
    intro x nz
    exact anchored_nested' A (root i hi) n x (fun z => nz (by simp [P, Interaction.scaled, z]))
  have zero (n : ℕ) (x) (he : (P n).region x = ∅) : (P n).term x = 0 := by
    by_contra nz
    obtain ⟨i, hi⟩ := hne
    have p := pr n i hi x nz
    simp [he] at p
  let m (n : ℕ) := Interaction.totalMass (Interaction.nested A B n) ν / n.factorial
  obtain ⟨summ, mass⟩ := Interaction.conjugation_mass_transport A B ha room hA
  have site (j : Fin L) (n : ℕ) : Interaction.siteMass (P n) ν j ≤ m n := by
    rw [show Interaction.siteMass (P n) ν j
        = (n.factorial : ℝ)⁻¹ * Interaction.siteMass (Interaction.nested A B n) ν j from
      Interaction.scaled_mass (by positivity) _ _ _, ← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro x _
    split_ifs <;> first | exact le_rfl | exact Interaction.weight_nonneg ..
  obtain ⟨R, rt, rb, reg, terms⟩ := Interaction.resum_local (b := b) P (sub_nonneg.mpr room)
    zero (fun j => by
      have sm := Summable.of_nonneg_of_le (fun n => Interaction.siteMass_nonneg (P n) ν j)
        (site j) summ
      exact ⟨sm, (sm.tsum_le_tsum (site j) summ).trans (mass.trans hb)⟩)
  have Rtot : R.total = exp A.total * B.total * exp (-A.total) := rt.unique ser
  have anchored : ∀ i ∈ I, R.Anchored i := by
    intro i hi S nz
    rw [reg]
    by_contra no
    apply nz
    rw [(terms S).tsum_eq.symm]
    have z (n : ℕ) : Interaction.piece (P n) S = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with eq
      · by_contra ne
        exact no (eq ▸ pr n i hi x ne)
      · rfl
    simp [z]
  -- the restricted total
  have hS (S : Finset (Fin L)) : HasSum
      (fun n => if S ⊆ Y then Interaction.piece (P n) S else 0) ((restrictTo R Y).term S) := by
    by_cases h : S ⊆ Y
    · simp only [h, ↓reduceIte]
      rw [restrictTo_term_of_subset R (x := S) (by rw [reg S]; exact h)]
      exact terms S
    · simp only [h, ↓reduceIte]
      rw [restrictTo_term_of_not_subset R (x := S) (by rw [reg S]; exact h)]
      exact hasSum_zero
  have h1 : HasSum (fun n => ∑ S : Finset (Fin L), if S ⊆ Y then Interaction.piece (P n) S else 0)
      (restrictTo R Y).total :=
    hasSum_sum (s := Finset.univ) (fun S _ => hS S)
  have e (n : ℕ) : (∑ S : Finset (Fin L), if S ⊆ Y then Interaction.piece (P n) S else 0)
      = (n.factorial : ℂ)⁻¹ • (Interaction.nested (restrictTo A Y) (restrictTo B Y) n).total := by
    have := sum_piece_restrict (P n) Y
    simp only [P] at this
    rw [this, restrictTo_scaled, Interaction.scaled_total,
      nestedRestrict' L ι (Finset (Fin L)) A B Y n]
    simp
  have h2 := (Interaction.hasSum_conjugation (restrictTo A Y) (restrictTo B Y)).congr_fun e
  have rest := h1.unique h2
  refine ⟨R, Rtot, rest, ?_, anchored, ?_⟩
  · exact Interaction.resum_intervals P
      (fun n => Interaction.intervals_scaled (Interaction.nested_intervals ints ib n) _) R reg
      (fun S => (terms S).tsum_eq.symm)
  · obtain ⟨i, hi⟩ := hne
    exact (anchored_mass' (anchored i hi) ν).le.trans (rb i)

/-! ### Task 5: a product of rotations -/

theorem pairExpansionHeis' : PairExpansionHeis := by
  intro L κ _ A a n Y I μ b X X' hne
  induction n generalizing X X' μ with
  | zero =>
    intro hx _ _ _ _
    simpa [heis] using hx
  | succ n ih =>
    intro hx ints ha bounds room
    have ps : 0 ≤ ∑ j ∈ Finset.range n, a j :=
      Finset.sum_nonneg fun j hj => ha j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    rw [Finset.sum_range_succ] at room
    let G := Interaction.scaled (-1) (A n)
    have gn : G.total = -(A n).total := by simp [G, Interaction.scaled_total]
    have gr : (restrictTo G Y).total = -(restrictTo (A n) Y).total := by
      simp only [G]
      rw [restrictTo_scaled, Interaction.scaled_total]
      simp
    have bound : G.Bounded μ (a n) := by
      intro j
      calc
        _ = Interaction.siteMass (A n) μ j := by
          simp [G, Interaction.siteMass, Interaction.weight, Interaction.scaled]
        _ ≤ _ := bounds n (Nat.lt_succ_self _) j
    have rot := pairExpansionRotate' L (κ n) Y I μ b (a n) X X' G hne hx
      (Interaction.intervals_scaled (ints n (Nat.lt_succ_self _)) _)
      (ha n (Nat.lt_succ_self _)) (by linarith only [ps, room]) bound
    simp only [gn, gr, neg_neg] at rot
    have it := ih (μ - 2 * a n) _ _ rot (fun j hj => ints j (Nat.lt_succ_of_lt hj))
      (fun j hj => ha j (Nat.lt_succ_of_lt hj))
      (fun j hj => (bounds j (Nat.lt_succ_of_lt hj)).weaken
        (by linarith only [ha n (Nat.lt_succ_self _)]))
      (by linarith only [room])
    have price : μ - 2 * a n - 2 * (∑ j ∈ Finset.range n, a j)
        = μ - 2 * (∑ j ∈ Finset.range (n + 1), a j) := by
      rw [Finset.sum_range_succ]; ring
    rw [price] at it
    exact it

/-! ### Task 6: the gap -/

theorem card_ge_of_exit {L : ℕ} {I R Y : Finset (Fin L)} {d : ℕ} (hne : I.Nonempty)
    (hI : IsInterval I) (hIY : I ⊆ Y) (hfar : Far I Y d) (hR : IsInterval R) (hIR : I ⊆ R)
    {y : Fin L} (hyR : y ∈ R) (hyY : y ∉ Y) : d + I.card ≤ R.card := by
  have hyI : y ∉ I := fun h => hyY (hIY h)
  obtain ⟨m, hm, hmax⟩ : ∃ m ∈ I, ∀ z ∈ I, z ≤ m :=
    ⟨I.max' hne, Finset.max'_mem _ _, fun z hz => I.le_max' z hz⟩
  obtain ⟨m0, hm0, hmin⟩ : ∃ m ∈ I, ∀ z ∈ I, m ≤ z :=
    ⟨I.min' hne, Finset.min'_mem _ _, fun z hz => I.min'_le z hz⟩
  by_cases hup : m < y
  · have hsub : I ∪ Finset.Ioc m y ⊆ R := by
      intro z hz
      rcases Finset.mem_union.1 hz with h | h
      · exact hIR h
      · obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 h
        exact hR m (hIR hm) y hyR (Finset.mem_Icc.2 ⟨h1.le, h2⟩)
    have hdis : Disjoint I (Finset.Ioc m y) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      exact lt_irrefl _ (lt_of_lt_of_le (Finset.mem_Ioc.1 hz').1 (hmax z hz))
    have hc : (Finset.Ioc m y).card = y.val - m.val := by simp
    have hd : d ≤ y.val - m.val := by
      have h := hfar m hm y hyY
      have hlt : m.val < y.val := hup
      unfold Nat.dist at h
      omega
    have h := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, hc] at h
    omega
  · have hdown : y < m0 := by
      by_contra h
      apply hyI
      have h1 : m0 ≤ y := not_lt.1 h
      have h2 : y ≤ m := not_lt.1 hup
      exact hI m0 hm0 m hm (Finset.mem_Icc.2 ⟨h1, h2⟩)
    have hsub : I ∪ Finset.Ico y m0 ⊆ R := by
      intro z hz
      rcases Finset.mem_union.1 hz with h | h
      · exact hIR h
      · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 h
        exact hR y hyR m0 (hIR hm0) (Finset.mem_Icc.2 ⟨h1, h2.le⟩)
    have hdis : Disjoint I (Finset.Ico y m0) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      exact lt_irrefl _ (lt_of_lt_of_le (Finset.mem_Ico.1 hz').2 (hmin z hz))
    have hc : (Finset.Ico y m0).card = m0.val - y.val := by simp
    have hd : d ≤ m0.val - y.val := by
      have h := hfar m0 hm0 y hyY
      have hlt : y.val < m0.val := hdown
      unfold Nat.dist at h
      omega
    have h := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, hc] at h
    omega

end ImbrieModel.LLAStep
