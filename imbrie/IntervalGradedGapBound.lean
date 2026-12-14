import imbrie.IntervalGradedHoleDecay
import imbrie.FlipGap

/-! # A deterministic upper bound for an installed gap

On a seeded sample of the pass event with fields and bonds bounded by one,
every installed gap of the interval-graded run is at most `8·|mask|`:

* `bare_gap_abs_le`: the bare gap is at most `6` per flipped site (a field
  and two bonds, each changing by at most two);
* `installed_gap_sum_le`: the installed rows contribute at most `2` per
  flipped site. A row whose read collar misses the mask has zero gap; the
  others are counted by degree with `bridge_sum_le` and bounded by the value
  bound `22^(d-1)·ε^(4d)` of `HoleSlope.row_value`;
* `gap_abs_le`, `ae_gap_abs_le`: the sum, and the almost sure form.
-/

noncomputable section
open MBL Finset MeasureTheory BoundedMBL.Interaction BoundedMBL.DressedWindowMoment
open BoundedMBL (pad)
open scoped ENNReal
namespace ImbrieModel.GraphRotation.IntervalGraded.Hole
open GraphPhysicalClasses
open Column (readBase readBase_one_le)
open _root_.ImbrieModel.GraphRotation.IntervalGraded.Erased
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-! ## The bare gap -/

private theorem spinSign_abs (b : Fin 2) : |spinSign b| = 1 := by
  unfold spinSign
  split <;> norm_num

private theorem leftSpin_abs (s : Config L) (k : Fin (L+1)) : |leftSpin s k| ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [leftSpin]
  · simp [leftSpin, spinSign_abs]

private theorem rightSpin_abs (s : Config L) (k : Fin (L+1)) : |rightSpin s k| ≤ 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [rightSpin]
  · simp [rightSpin, spinSign_abs]

private theorem bare_flip_le (ω : Disorder) (o : ℤ)
    (fields : ∀ x : ℤ, |field ω x| ≤ 1) (bonds : ∀ x : ℤ, |bond ω x| ≤ 1)
    (s : Config L) (i : Fin L) :
    |bareEnergy ω o s - bareEnergy ω o (flip s i)| ≤ 6 := by
  rw [abs_bareEnergy_flip_sub, abs_mul]
  have f := fields (o + (i.val : ℤ))
  have b1 : |bond ω (o + (i.val : ℤ) - 1) * leftSpin s i.castSucc| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (bonds _) (leftSpin_abs s _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have b2 : |bond ω (o + (i.val : ℤ)) * rightSpin s i.succ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (bonds _) (rightSpin_abs s _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have tri := abs_add_le (field ω (o + (i.val : ℤ)) +
    bond ω (o + (i.val : ℤ) - 1) * leftSpin s i.castSucc)
    (bond ω (o + (i.val : ℤ)) * rightSpin s i.succ)
  have tri' := abs_add_le (field ω (o + (i.val : ℤ)))
    (bond ω (o + (i.val : ℤ) - 1) * leftSpin s i.castSucc)
  rw [show |(2:ℝ)| = 2 by norm_num]
  linarith

/-- **The bare gap** is at most six per flipped site. -/
theorem bare_gap_abs_le (ω : Disorder) (o : ℤ)
    (fields : ∀ x : ℤ, |field ω x| ≤ 1) (bonds : ∀ x : ℤ, |bond ω x| ≤ 1)
    (a t : Config L) :
    |gap (bareEnergy ω o) a t| ≤ 6 * ((maskSites a).card : ℝ) := by
  induction h : (maskSites a).card generalizing a with
  | zero =>
    have e : a = 0 := by
      funext j
      by_contra ne
      have mem : j ∈ maskSites a := mem_filter.mpr ⟨mem_univ _, ne⟩
      rw [card_eq_zero.mp h] at mem
      exact notMem_empty _ mem
    simp [gap, e]
  | succ n ih =>
    obtain ⟨i, hi⟩ : (maskSites a).Nonempty := card_pos.mp (by omega)
    let a' : Config L := Function.update a i 0
    have mask : maskSites a' = (maskSites a).erase i := by
      ext j
      by_cases eq : j = i
      · subst j; simp [maskSites, a']
      · simp [maskSites, a', eq]
    have card : (maskSites a').card = n := by
      rw [mask, card_erase_of_mem hi]; omega
    have ai : a i = 1 := by
      have ne : a i ≠ 0 := (mem_filter.mp hi).2
      generalize a i = b at ne
      fin_cases b
      · exact (ne rfl).elim
      · rfl
    have shift : t + a = flip (t + a') i := by
      funext j
      by_cases eq : j = i
      · subst j
        simp only [Pi.add_apply, flip_same, a', Function.update_self, ai, add_zero]
        generalize t i = b
        fin_cases b <;> rfl
      · rw [flip_other _ eq]
        simp [a', Function.update_of_ne eq]
    have one := bare_flip_le ω o fields bonds (t + a') i
    have rest := ih a' card
    simp only [gap] at rest ⊢
    rw [shift]
    have tri := abs_sub_le (bareEnergy ω o t) (bareEnergy ω o (t + a'))
      (bareEnergy ω o (flip (t + a') i))
    push_cast
    linarith

variable (γ : ℝ) (ω : Disorder) (o : ℤ)

/-! ## The installed rows -/

/-- The installed gap is the bare gap plus the gaps of the installed rows
whose read collars meet the mask. -/
theorem gap_split (div : Division) (K : ℕ) (a t : Config L) :
    gap (snapshot γ ω o L N div K).energy a t = gap (bareEnergy ω o) a t +
      ∑ m ∈ range K, ∑ i ∈ bridging L N m a a,
        gap ((snapshot γ ω o L N div m).rows i) a t := by
  have inner (m : ℕ) : ∑ i ∈ bridging L N m a a, gap ((snapshot γ ω o L N div m).rows i) a t =
      ∑ i ∈ univ.filter (installed (family L N m).toFamily (cut (m+1))),
        gap ((snapshot γ ω o L N div m).rows i) a t := by
    apply sum_subset
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
    · intro i hi miss
      have dis : Disjoint (pad (rowRadius m) ((family L N m).sites i)) (maskSites a) := by
        by_contra meet
        exact miss (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2, meet, meet⟩)
      have reads : Reads (pad (rowRadius m) ((family L N m).sites i))
          ((snapshot γ ω o L N div m).rows i) :=
        reads_of_local ((locality γ ω o L N div m).1 i) ω.1
      simp only [gap]
      rw [reads.shift dis t, sub_self]
  simp only [inner]
  simp only [gap, sum_sub_distrib]
  rw [Column.energy_prefix, Column.energy_prefix]
  simp only [Column.prefixKeys, sum_sigma, Column.keyRow]
  ring

/-- **The installed rows** change a gap by at most two per flipped site. -/
theorem installed_gap_sum_le {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19)
    (room : readBase*(22*Real.sqrt ε) ≤ 1/2) (K : ℕ) (pass : passing γ ω o L N ε K)
    (a t : Config L) :
    |∑ m ∈ range K, ∑ i ∈ bridging L N m a a,
        gap ((snapshot γ ω o L N physical m).rows i) a t| ≤ 2 * ((maskSites a).card : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun m _ => abs_sum_le_sum_abs _ _).trans ?_)
  let β : ℕ → ℝ := fun n => 2 * ((22:ℝ)^(n-1) * ε^(4*n))
  have β0 (n : ℕ) : 0 ≤ β n := by
    dsimp only [β]; positivity
  refine (bridge_sum_le K a a (fun m i =>
    |gap ((snapshot γ ω o L N physical m).rows i) a t|) β β0 ?_).trans ?_
  · intro m hm i hi
    obtain ⟨x, _, _⟩ := bridging_span_degree m a a i hi
    have passm : passing γ ω o L N ε m :=
      Moment.passing_before γ o ε ω L N (mem_range.mp hm).le pass
    have v (u : Config L) : |(snapshot γ ω o L N physical m).rows i u| ≤
        22^((family L N m).degree i-1) * ε^(4*(family L N m).degree i) := by
      rw [← Moment.snapshot_agrees γ o he ω L N m passm]
      exact HoleSlope.row_value he small seed room x m i u
    dsimp only [β]
    simp only [gap]
    have h1 := abs_le.mp (v t)
    have h2 := abs_le.mp (v (t+a))
    rw [abs_le]
    constructor <;> linarith
  · have ser := series_le (cut K) (fun n => readBase^(n+1) * β (n+1)) (T := 1/2) (by norm_num)
      (fun n => by
        dsimp only [β]
        rw [Nat.add_sub_cancel]
        have vt := value_term he small room n 0 (Nat.zero_le _)
        rw [pow_zero, mul_one] at vt
        have e : readBase^(n+1) * (4 * ((22:ℝ)^n * ε^(4*(n+1)))) =
            2 * (readBase^(n+1) * (2 * ((22:ℝ)^n * ε^(4*(n+1))))) := by ring
        rw [e] at vt
        linarith)
    calc ((maskSites a).card : ℝ) * ∑ n ∈ range (cut K), readBase^(n+1) * β (n+1)
        ≤ (maskSites a).card * (4 * (1/2)) :=
          mul_le_mul_of_nonneg_left ser (Nat.cast_nonneg _)
      _ = _ := by ring

/-- **A deterministic upper bound for an installed gap.** On a seeded sample
of the pass event with fields and bonds bounded by one, every installed gap
is at most eight per flipped site. -/
theorem gap_abs_le {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1)
    (seed : ∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19)
    (fields : ∀ x : ℤ, |field ω x| ≤ 1) (bonds : ∀ x : ℤ, |bond ω x| ≤ 1)
    (room : readBase*(22*Real.sqrt ε) ≤ 1/2) (K : ℕ) (pass : passing γ ω o L N ε K)
    (a t : Config L) :
    |gap (snapshot γ ω o L N physical K).energy a t| ≤ 8 * ((maskSites a).card : ℝ) := by
  rw [gap_split γ ω o physical K a t]
  have bare := bare_gap_abs_le ω o fields bonds a t
  have rows := installed_gap_sum_le γ ω o he small seed room K pass a t
  have tri := abs_add_le (gap (bareEnergy ω o) a t)
    (∑ m ∈ range K, ∑ i ∈ bridging L N m a a,
      gap ((snapshot γ ω o L N physical m).rows i) a t)
  linarith

/-! ## Almost sure form -/

private theorem ae_field_bound (P : DisorderLaw) : ∀ᵐ ω ∂law P, ∀ x, |field ω x| ≤ 1 := by
  rw [ae_all_iff]
  intro x
  have h : MeasurePreserving (fun ω => field ω x) (law P) (P.marginal (x, 0)) :=
    (measurePreserving_eval_infinitePi (fun i => P.marginal (i, 0)) x).comp
      (measurePreserving_fst (μ := streamLaw P 0)
        (ν := (streamLaw P 1).prod (streamLaw P 2)))
  exact h.quasiMeasurePreserving.ae (P.supported (x,0))

private theorem ae_transverse_bound' (P : DisorderLaw) :
    ∀ᵐ ω ∂law P, ∀ x, |transverse ω x| ≤ 1 := by
  rw [ae_all_iff]
  intro x
  have h : MeasurePreserving (fun ω => transverse ω x) (law P) (P.marginal (x, 1)) :=
    (measurePreserving_eval_infinitePi (fun i => P.marginal (i, 1)) x).comp
      ((measurePreserving_fst (μ := streamLaw P 1) (ν := streamLaw P 2)).comp
      (measurePreserving_snd (μ := streamLaw P 0)
        (ν := (streamLaw P 1).prod (streamLaw P 2))))
  exact h.quasiMeasurePreserving.ae (P.supported (x,1))

private theorem ae_bond_bound (P : DisorderLaw) : ∀ᵐ ω ∂law P, ∀ x, |bond ω x| ≤ 1 := by
  rw [ae_all_iff]
  intro x
  have h : MeasurePreserving (fun ω => bond ω x) (law P) (P.marginal (x, 2)) :=
    (measurePreserving_eval_infinitePi (fun i => P.marginal (i, 2)) x).comp
      ((measurePreserving_snd (μ := streamLaw P 1) (ν := streamLaw P 2)).comp
      (measurePreserving_snd (μ := streamLaw P 0)
        (ν := (streamLaw P 1).prod (streamLaw P 2))))
  exact h.quasiMeasurePreserving.ae (P.supported (x,2))

/-- **Almost surely, every installed gap on the pass event is at most eight
per flipped site.** -/
theorem ae_gap_abs_le (P : DisorderLaw) {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1)
    (coupling : |γ| ≤ ε^19) (room : readBase*(22*Real.sqrt ε) ≤ 1/2) (K : ℕ) (a : Config L) :
    ∀ᵐ ω ∂law P, passing γ ω o L N ε K → ∀ t,
      |gap (snapshot γ ω o L N physical K).energy a t| ≤ 8 * ((maskSites a).card : ℝ) := by
  filter_upwards [ae_field_bound P, ae_transverse_bound' P, ae_bond_bound P]
    with ω fields amp bonds pass t
  refine gap_abs_le γ ω o he small (fun i => ?_) fields bonds room K pass a t
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg γ) (amp _)).trans coupling

end ImbrieModel.GraphRotation.IntervalGraded.Hole
