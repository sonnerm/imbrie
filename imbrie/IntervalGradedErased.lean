import imbrie.IntervalGradedMoment

/-! # Erased amplitudes of ordered words in the interval-graded run

Deterministic half of E2 for one ordered BCH word, on the run's own pass
event and with physical division.

* `order`: the bare-flip order (order in `γ`) of a label, without hole charge.
  `order_le_degree`: it never exceeds the interval-graded degree.
* `spine_bound`: following the distinguished seed of every vertex down to a
  bare transverse entry and erasing each generator child by its passed
  amplitude test bounds every row by `g·(2ε^19)^(order-1)`. The BCH weight
  `≤ 1/p!` of a vertex with `p` children cancels against the at most `p!`
  orderings of its multiset. The hole charge of the spine labels is *not*
  recovered here: the test threshold `ε^(19·degree)` exceeds this bound by
  the factor `ε^(-19·(degree-order))`.
* `word_majorant`: for a single ordered word the BCH weight is kept
  (`|weight| ≤ 1/p!`); its amplitude against any divisor is bounded by the
  product of the weight, `2^p` placements, the seed spine bound and the
  children's test thresholds, times one inverse divisor.
* `word_moment`: the fractional moment of that majorant with the inverse
  installed endpoint gap integrated on the pass event, given (V) for the run.
-/

noncomputable section
open MBL Finset MeasureTheory BoundedMBL.Interaction BoundedMBL.DressedWindowMoment
open scoped ENNReal
namespace ImbrieModel.GraphRotation.IntervalGraded.Erased
open GraphPhysicalClasses GraphPivotReservation

variable {L N : ℕ}

/-- Bare-flip order of a label of the interval-graded run. Unlike the degree,
it does not include the charge for holes between the pieces of a key. -/
def order (L N : ℕ) : (k : ℕ) → (family L N k).Label → ℕ
  | 0, _ => 1
  | k+1, i => match (i : (outgoing (family L N k).toFamily (cut (k+1)) N).Label) with
    | .inl i => order L N k i.val
    | .inr ⟨_,c⟩ => order L N k c.val.1 + (c.val.2.map fun i => order L N k i.val).sum

theorem order_pos (k : ℕ) (i : (family L N k).Label) : 1 ≤ order L N k i := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rcases i with i | ⟨j,c⟩
    · exact ih i.val
    · exact (ih c.val.1).trans (Nat.le_add_right _ _)

theorem order_le_degree (k : ℕ) (i : (family L N k).Label) :
    order L N k i ≤ (family L N k).degree i := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rcases i with i | ⟨j,c⟩
    · exact ih i.val
    · change order L N k c.val.1 + (c.val.2.map fun i => order L N k i.val).sum ≤
        (family L N k).degree c.val.1 +
          (c.val.2.map fun i => (family L N k).degree i.val).sum + _
      have := Multiset.sum_map_le_sum_map _ _ (fun i _ => ih i.val) (s := c.val.2)
      have := ih c.val.1
      omega

private theorem weight_budget (take : Prop) (p : ℕ) :
    |weight take p| * p.factorial ≤ 1 := by
  classical
  have pos : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  by_cases h : take
  · simp only [weight, h, ↓reduceIte, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · simp [weight, h, abs_of_pos pos, ne_of_gt pos]

/-- The BCH weight of a vertex with `p` children, whether its seed was
eliminated or carried, is at most `1/p!`. -/
theorem weight_abs_le (take : Prop) (p : ℕ) : |weight take p| ≤ 1 / p.factorial := by
  have pos : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  rw [le_div_iff₀ pos]
  exact weight_budget take p

/-- Placement bound for a nested commutator row: `2^p` signed placements of
the seed and of each listed generator. -/
theorem row_abs_le {ι : Type*} (b : Config L) (B : Config L → ℝ) {M : ℝ}
    (hB : ∀ t, |B t| ≤ M) (mask : ι → Config L) (gen : ι → Config L → ℝ) (c : ι → ℝ)
    (l : List ι) (hc : ∀ i ∈ l, ∀ t, |gen i t| ≤ c i) (s : Config L) :
    |GraphRecursion.row b B (l.map fun i => (mask i, gen i)) s| ≤
      2^l.length * M * (l.map c).prod := by
  induction l generalizing s with
  | nil => simpa [GraphRecursion.row] using hB s
  | cons i l ih =>
    have hi := hc i List.mem_cons_self
    have rest := ih (fun j hj => hc j (List.mem_cons_of_mem _ hj))
    have c0 : 0 ≤ c i := (abs_nonneg _).trans (hi s)
    have R0 : 0 ≤ 2^l.length * M * (l.map c).prod := (abs_nonneg _).trans (rest s)
    simp only [List.map_cons, GraphRecursion.row, List.length_cons, List.prod_cons]
    calc
      _ ≤ |gen i s * GraphRecursion.row b B (l.map fun i => (mask i, gen i)) (s + mask i)| +
          |GraphRecursion.row b B (l.map fun i => (mask i, gen i)) s *
            gen i (s + GraphRecursion.out b (l.map fun i => (mask i, gen i)))| := abs_sub _ _
      _ ≤ c i * (2^l.length * M * (l.map c).prod) + (2^l.length * M * (l.map c).prod) * c i := by
        rw [abs_mul, abs_mul]
        gcongr
        · exact hi _
        · exact rest _
        · exact rest _
        · exact hi _
      _ = _ := by rw [pow_succ]; ring

/-- On a passing step every physical generator is at most its test threshold. -/
theorem gen_abs_le {ε : ℝ} (he : 0 ≤ ε) {F : Family L} {hi : ℕ} {E : Config L → ℝ} {b : Rows F}
    (pass : PassNonzero ε F hi E b) (i : (generators F hi).Label) (t : Config L) :
    |genRows F hi physical E b i t| ≤ ε^(19*F.degree i.val) := by
  by_cases zero : b i.val t = 0
  · simp only [genRows, physical, zero, zero_div, abs_zero]
    positivity
  · exact (pass i t zero).2

private theorem prod_pow_sum {ι : Type*} (m : Multiset ι) (a : ℝ) (f : ι → ℕ) :
    (m.map fun i => a^(f i)).prod = a^((m.map f).sum) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih => simp [ih, pow_add]

private theorem unpack_length {ι κ : Type} (p : ℕ) (w : Word ι κ p) :
    (unpack p w).2.length = p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    obtain ⟨_,w⟩ := w
    exact congrArg Nat.succ (ih w)

private theorem arity {k : ℕ} (j : Fin N)
    (c : (layer (generators (family L N k).toFamily (cut (k+1))) (family L N k).toFamily
      (j.val+1)).Label) : c.val.2.card = j.val+1 := by
  obtain ⟨w,_,hw⟩ := mem_image.mp c.property
  rw [← hw]
  change (unpack (j.val+1) w).2.length = j.val+1
  exact unpack_length _ w

/-- Erasing the `p` children of a vertex by their passed tests costs at most
`(2ε^19)` per bare flip of the children, including the `2^p` placements. -/
theorem children_bound {ε : ℝ} (he : 0 ≤ ε) (small : ε ≤ 1) (k : ℕ) (j : Fin N)
    (c : (layer (generators (family L N k).toFamily (cut (k+1))) (family L N k).toFamily
      (j.val+1)).Label) :
    2^(j.val+1) * (c.val.2.map fun i => ε^(19*(family L N k).degree i.val)).prod ≤
      (2*ε^19)^((c.val.2.map fun i => order L N k i.val).sum) := by
  have orders : j.val+1 ≤ (c.val.2.map fun i => order L N k i.val).sum := by
    calc j.val+1 = c.val.2.card := (arity j c).symm
      _ = (c.val.2.map fun _ => 1).sum := by simp
      _ ≤ _ := Multiset.sum_map_le_sum_map _ _ (fun i _ => order_pos k i.val)
  have C0 : 0 ≤ (c.val.2.map fun i => ε^(19*(family L N k).degree i.val)).prod :=
    Multiset.prod_nonneg fun _ h => by
      obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp h; positivity
  have le : (c.val.2.map fun i => ε^(19*(family L N k).degree i.val)).prod ≤
      (c.val.2.map fun i => (ε^19)^(order L N k i.val)).prod := by
    apply Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity)
    intro i _
    rw [← pow_mul]
    exact pow_le_pow_of_le_one he small (Nat.mul_le_mul_left _ (order_le_degree k i.val))
  have le2 := le.trans_eq (prod_pow_sum c.val.2 (ε^19) (fun i => order L N k i.val))
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) orders) le2 C0 (by positivity)

variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- One ordered word of a new key, with an explicit seed bound `M`: its row is
at most `2^p · M` times the product of the children's test thresholds. -/
theorem word_abs_le {ε M : ℝ} (he : 0 ≤ ε) (k : ℕ)
    (pass : PassNonzero ε (family L N k).toFamily (cut (k+1))
      (snapshot γ ω o L N physical k).energy (snapshot γ ω o L N physical k).rows)
    (j : Fin N)
    (c : (layer (generators (family L N k).toFamily (cut (k+1))) (family L N k).toFamily
      (j.val+1)).Label)
    (hM : ∀ t, |(snapshot γ ω o L N physical k).rows c.val.1 t| ≤ M)
    (w : Word (generators (family L N k).toFamily (cut (k+1))).Label (family L N k).Label (j.val+1))
    (hw : w ∈ orderings (j.val+1) c.val) (s : Config L) :
    let F := (family L N k).toFamily
    let G := generators F (cut (k+1))
    let X := snapshot γ ω o L N physical k
    |GraphRecursion.row (F.flip c.val.1) (X.rows c.val.1)
        ((unpack (j.val+1) w).2.map fun i => (G.flip i, genRows F (cut (k+1)) physical X.energy X.rows i)) s| ≤
      2^(j.val+1) * M * (c.val.2.map fun i : G.Label => ε^(19*F.degree i.val)).prod := by
  intro F G X
  have labels : ((unpack (j.val+1) w).2 : Multiset G.Label) = c.val.2 :=
    congrArg Prod.snd (mem_filter.mp hw).2
  have r := row_abs_le (F.flip c.val.1) (X.rows c.val.1) hM
    G.flip (genRows F (cut (k+1)) physical X.energy X.rows) (fun i => ε^(19*F.degree i.val))
    (unpack (j.val+1) w).2 (fun i _ t => gen_abs_le he pass i t) s
  rw [unpack_length] at r
  refine r.trans_eq ?_
  congr 1
  rw [← labels, Multiset.map_coe, Multiset.prod_coe]

/-- **Seed-spine erasure.** On the interval-graded pass event, every physical
row of rotation `k` is bounded by its bare transverse seed `g` times
`(2ε^19)^(order-1)`. Each erased generator child is charged its full
interval-graded degree, holes included, by its passed test; only the holes
created along the seed spine are not charged. -/
theorem spine_bound {g ε : ℝ} (hg : 0 ≤ g) (he : 0 ≤ ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ g) (k : ℕ)
    (pass : passing γ ω o L N ε k) (i : (family L N k).Label) (s : Config L) :
    |(snapshot γ ω o L N physical k).rows i s| ≤ g * (2*ε^19)^(order L N k i - 1) := by
  induction k generalizing s with
  | zero =>
    change |γ * transverse ω (o+(i : Fin L).val)| ≤ g * (2*ε^19)^(1-1)
    simpa using seed i
  | succ k ih =>
    let F := (family L N k).toFamily
    let hi := cut (k+1)
    let G := generators F hi
    let X := snapshot γ ω o L N physical k
    let gr := genRows F hi physical X.energy X.rows
    have old := ih pass.1
    rcases i with i | ⟨j,c⟩
    · exact old i.val s
    · let p := j.val+1
      change |layerRows G F gr (fun i u => weight (accepted F hi i) p * X.rows i u) p c s| ≤
        g * (2*ε^19)^(order L N k c.val.1 + (c.val.2.map fun i => order L N k i.val).sum - 1)
      rw [layerRows_eq_ordered]
      let M := g * (2*ε^19)^(order L N k c.val.1 - 1)
      let C := ((c.val.2.map fun i : G.Label => ε^(19*F.degree i.val)).prod)
      have each (w) (hw : w ∈ orderings p c.val) :
          |weight (accepted F hi c.val.1) p * GraphRecursion.row (F.flip c.val.1)
            (X.rows c.val.1) ((unpack p w).2.map fun i => (G.flip i, gr i)) s| ≤
            |weight (accepted F hi c.val.1) p| * (2^p * M * C) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (word_abs_le γ ω o L N he k pass.2 j c
          (fun t => old c.val.1 t) w hw s) (abs_nonneg _)
      have total := (abs_sum_le_sum_abs _ _).trans (sum_le_sum each)
      rw [sum_const, nsmul_eq_mul] at total
      refine total.trans ?_
      have card : ((orderings p c.val).card : ℝ) * |weight (accepted F hi c.val.1) p| ≤ 1 := by
        have := weight_budget (accepted F hi c.val.1) p
        have c1 : ((orderings p c.val).card : ℝ) ≤ p.factorial := by
          exact_mod_cast orderings_card p c.val
        nlinarith [abs_nonneg (weight (accepted F hi c.val.1) p)]
      have M0 : 0 ≤ M := by positivity
      have C0 : 0 ≤ C := Multiset.prod_nonneg fun _ h => by
        obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp h; positivity
      have kids := children_bound he small k j c
      have pos := order_pos k c.val.1
      calc
        _ = ((orderings p c.val).card * |weight (accepted F hi c.val.1) p|) * (M * (2^p * C)) := by
          ring
        _ ≤ 1 * (M * (2^p * C)) := by gcongr
        _ ≤ M * (2*ε^19)^((c.val.2.map fun i => order L N k i.val).sum) := by
          rw [one_mul]; gcongr
        _ = _ := by
          dsimp only [M]
          rw [mul_assoc, ← pow_add]
          congr 2
          omega

/-- **E2b, target 4: erased majorant of one ordered word.** For the ordered
word `w` in the fibre of the new key `⟨j,c⟩` born at rotation `k+1`, on the
pass event through rotation `k+1` (the outer test of the new key itself need
not pass), its tested amplitude against any divisor `D` is at most the BCH
weight `1/p!`, the `2^p` placements, the bare seed `g`, the erased spine of
the seed, the children's test thresholds at their full interval-graded
degree, and one inverse divisor. -/
theorem word_majorant {g ε : ℝ} (hg : 0 ≤ g) (he : 0 ≤ ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ g) (k : ℕ)
    (pass : passing γ ω o L N ε (k+1)) (j : Fin N)
    (c : (layer (generators (family L N k).toFamily (cut (k+1))) (family L N k).toFamily
      (j.val+1)).Label)
    (w : Word (generators (family L N k).toFamily (cut (k+1))).Label (family L N k).Label (j.val+1))
    (hw : w ∈ orderings (j.val+1) c.val) (s : Config L) (D : ℝ) :
    let F := (family L N k).toFamily
    let G := generators F (cut (k+1))
    let X := snapshot γ ω o L N physical k
    let p := j.val+1
    |weight (accepted F (cut (k+1)) c.val.1) p * GraphRecursion.row (F.flip c.val.1) (X.rows c.val.1)
        ((unpack p w).2.map fun i => (G.flip i, genRows F (cut (k+1)) physical X.energy X.rows i)) s / D| ≤
      (1/p.factorial) * 2^p * (g * (2*ε^19)^(order L N k c.val.1 - 1)) *
        (c.val.2.map fun i : G.Label => ε^(19*F.degree i.val)).prod * |D|⁻¹ := by
  intro F G X p
  have r := word_abs_le γ ω o L N he k pass.2 j c
    (fun t => spine_bound γ ω o L N hg he small seed k pass.1 c.val.1 t) w hw s
  rw [abs_div, abs_mul, div_eq_mul_inv]
  have wt := weight_abs_le (accepted F (cut (k+1)) c.val.1) p
  have R0 : 0 ≤ 2^(j.val+1) * (g * (2*ε^19)^(order L N k c.val.1 - 1)) *
      (c.val.2.map fun i : G.Label => ε^(19*F.degree i.val)).prod := (abs_nonneg _).trans r
  calc
    _ ≤ (1/p.factorial) * (2^(j.val+1) * (g * (2*ε^19)^(order L N k c.val.1 - 1)) *
        (c.val.2.map fun i : G.Label => ε^(19*F.degree i.val)).prod) * |D|⁻¹ := by
      gcongr
    _ = _ := by ring

/-- The same majorant in terms of the bare-flip order `n` of the new key:
`(1/p!)·g·(2ε^19)^(n-1)·|D|⁻¹`. -/
theorem word_majorant_order {g ε : ℝ} (hg : 0 ≤ g) (he : 0 ≤ ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ g) (k : ℕ)
    (pass : passing γ ω o L N ε (k+1)) (j : Fin N)
    (c : (layer (generators (family L N k).toFamily (cut (k+1))) (family L N k).toFamily
      (j.val+1)).Label)
    (w : Word (generators (family L N k).toFamily (cut (k+1))).Label (family L N k).Label (j.val+1))
    (hw : w ∈ orderings (j.val+1) c.val) (s : Config L) (D : ℝ) :
    let F := (family L N k).toFamily
    let G := generators F (cut (k+1))
    let X := snapshot γ ω o L N physical k
    let p := j.val+1
    |weight (accepted F (cut (k+1)) c.val.1) p * GraphRecursion.row (F.flip c.val.1) (X.rows c.val.1)
        ((unpack p w).2.map fun i => (G.flip i, genRows F (cut (k+1)) physical X.energy X.rows i)) s / D| ≤
      (1/p.factorial) * g * (2*ε^19)^(order L N (k+1) (Sum.inr ⟨j,c⟩) - 1) * |D|⁻¹ := by
  intro F G X p
  refine (word_majorant γ ω o L N hg he small seed k pass j c w hw s D).trans ?_
  have kids := children_bound he small k j c
  have pos := order_pos k c.val.1
  have e : order L N (k+1) (Sum.inr ⟨j,c⟩) - 1 =
      (order L N k c.val.1 - 1) + (c.val.2.map fun i => order L N k i.val).sum := by
    change order L N k c.val.1 + (c.val.2.map fun i => order L N k i.val).sum - 1 = _
    omega
  rw [e]
  have : 0 ≤ (2*ε^19)^(order L N k c.val.1 - 1) := by positivity
  calc
    _ = (1/p.factorial) * g * (2*ε^19)^(order L N k c.val.1 - 1) *
        (2^p * (c.val.2.map fun i : G.Label => ε^(19*F.degree i.val)).prod) * |D|⁻¹ := by ring
    _ ≤ (1/p.factorial) * g * (2*ε^19)^(order L N k c.val.1 - 1) *
        (2*ε^19)^((c.val.2.map fun i => order L N k i.val).sum) * |D|⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left kids (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- **E2b, target 5, one-level form.** Fractional moment of one ordered word of
a new key, tested against the installed gap of its own rotation along any
bare-flip path from `s` to `s + mask` with one once-visited good pivot, on the
pass event through that rotation, given (V) for the interval-graded run. The
BCH weight enters as `(1/p!)^t`, so summing the `≤ p!` orderings leaves
`p!^(1-t)`. All denominators except the outer gap are erased, so with
`|γ| = ε^20` the loss is `θ = (n-1)/n` for bare-flip order `n`; a uniform
`θ < 1` needs a positive fraction of retained inner denominators. -/
theorem word_moment (P : DisorderLaw) {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1)
    (coupling : |γ| ≤ ε^19) (k : ℕ) (j : Fin N)
    (c : (layer (generators (family L N k).toFamily (cut (k+1))) (family L N k).toFamily
      (j.val+1)).Label)
    (w : Word (generators (family L N k).toFamily (cut (k+1))).Label (family L N k).Label (j.val+1))
    (hw : w ∈ orderings (j.val+1) c.val) (s : Config L)
    (m : ℕ) (sites : Fin m → Fin L) (σ : ℕ → Config L)
    (path : ∀ i : Fin m, flip (σ i.val) (sites i) = σ (i.val+1))
    (start : σ 0 = s) (stop : σ m = s + (family L N (k+1)).flip (Sum.inr ⟨j,c⟩))
    (z : Fin m) (good : Finset ℤ) (usable : o + (sites z).val ∈ good)
    (once : o + (sites z).val ∈ onceVisited (fun i => o+(sites i).val))
    {η : ℝ} (η0 : 0 ≤ η) (η2 : η < 2)
    (col : Moment.ColumnV (fun ω k => (snapshot γ ω o L N (extended ε) k).energy) γ ε o (k+1)
      sites (fun i => σ i.val) good η)
    {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    let F := (family L N k).toFamily
    let G := generators F (cut (k+1))
    let p := j.val+1
    let A := fun ω => let X := snapshot γ ω o L N physical k
      weight (accepted F (cut (k+1)) c.val.1) p * GraphRecursion.row (F.flip c.val.1) (X.rows c.val.1)
        ((unpack p w).2.map fun i => (G.flip i, genRows F (cut (k+1)) physical X.energy X.rows i)) s /
        gap (snapshot γ ω o L N physical (k+1)).energy ((family L N (k+1)).flip (Sum.inr ⟨j,c⟩)) s
    (∫⁻ ω in {ω | passing γ ω o L N ε (k+1)}, ENNReal.ofReal (|A ω| ^ t) ∂law P) ≤
      ENNReal.ofReal (((1/p.factorial) * |γ| * (2*ε^19)^(order L N (k+1) (Sum.inr ⟨j,c⟩) - 1)) ^ t) *
        cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) t := by
  intro F G p A
  classical
  let S : Finset ℤ := {o + (sites z).val}
  let B := (1/p.factorial) * |γ| * (2*ε^19)^(order L N (k+1) (Sum.inr ⟨j,c⟩) - 1)
  have B0 : 0 ≤ B := by positivity
  have memS (e : S) : e.val = o + (sites z).val := mem_singleton.mp e.property
  have moment := Moment.law_endpoint_moment γ o P S ε L N (k+1) sites σ path (fun _ => 0)
    (fun _ => m) (fun _ => k+1) (fun _ => Nat.zero_le _) (fun _ => le_rfl) (fun _ => z)
    (fun _ => le_rfl) (fun e => (memS e).symm) good (fun e => memS e ▸ usable)
    (fun e => memS e ▸ once) he coupling η0 η2 col t0 t1
    (fun _ _ => Or.inr (Or.inl subset_rfl))
    (fun a b _ => Subtype.ext ((memS a).trans (memS b).symm))
    (fun _ _ _ => le_rfl) (fun _ => by simp [mem_attachFin]) (fun _ _ h => (ssubset_irrefl _ h).elim)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, S, card_singleton,
    pow_one] at moment
  · refine le_trans ?_ (mul_le_mul_right moment _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (Moment.passing_measurable γ o ε he L N (k+1)),
      ae_restrict_of_ae (ae_transverse_bound P)] with ω pass bound
    have seed (i : Fin L) : |γ * transverse ω (o+i.val)| ≤ |γ| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (bound _)
    let E := (snapshot γ ω o L N physical (k+1)).energy
    have maj := word_majorant_order γ ω o L N (abs_nonneg γ) he.le small seed k pass j c w hw s
      (gap E ((family L N (k+1)).flip (Sum.inr ⟨j,c⟩)) s)
    have gapEq : |gap E ((family L N (k+1)).flip (Sum.inr ⟨j,c⟩)) s| = |E (σ m) - E (σ 0)| := by
      rw [start, stop, gap, abs_sub_comm]
    rw [gapEq] at maj
    change ENNReal.ofReal (|A ω| ^ t) ≤ ENNReal.ofReal (B ^ t) * ENNReal.ofReal ((|E (σ m) - E (σ 0)|⁻¹) ^ t)
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow B0 (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow (abs_nonneg _) maj t0.le

end ImbrieModel.GraphRotation.IntervalGraded.Erased
