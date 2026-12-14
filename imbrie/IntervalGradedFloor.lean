import imbrie.IntervalGradedKeyCount

/-! # Floor price of the interval-graded tests at every degree

For the tests of rotation `K+1` (accepted labels of `family L N K`), we bound
the probability that the run passes up to rotation `K` and some generator
key of degree `m` anchored at `z` has, at some spin row, an installed gap
below its floor `ε^m`. This is the floor half of `PassNonzero`, taken over
all rows (zero numerator or not), so it is an upper bound for the floor
failures of rotation `K+1`.

There is no spectator buffer. By `linear_reach` the gap of a key `i` is
exactly a function of the spins in `W = pad (3·cut K) (sites i)`, an interval
of at most `7m` sites, with bonds, transverse and longitudinal fields fixed.
So the union over all rows is a union over at most `2^(7m)` patterns on `W`,
each represented by the pattern filled with `0` outside `W`, with identical
gaps (`gap_representative`). The count of keys is `rooted_card_le`.

The one-gap window law on the pass event is the named hypothesis
`GapWindow` (see its docstring for where it is expected to come from).

* `law_floor_rooted`: degree `m`, root `z`:
  `≤ (2^7·keyBase·ε)^m · 2ρ₀/(2-η)`.
* `law_floor_at_root`: all degrees at once:
  `≤ q^(cut K)/(1-q) · 2ρ₀/(2-η)` with `q = 2^7·keyBase·ε < 1`.
  Every constant is uniform in `L`, `N`, `K`, `m` and `z`.
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction MeasureTheory
open BoundedMBL (pad)
open BoundedMBL.Multiscale (Region)
open scoped ENNReal
namespace ImbrieModel.GraphRotation.IntervalGraded.Floor
open KeyCount
attribute [local instance] Classical.propDecidable

variable {L : ℕ}

/-- The tests of rotation `K+1` of degree `m` anchored at `z`. -/
def keys (L N K m : ℕ) (z : Fin L) :=
  (rooted L N K m z).filter fun i => accepted (family L N K).toFamily (cut (K+1)) i

/-- The read window of a label, from `linear_reach`. -/
abbrev window (L N K : ℕ) (i : (family L N K).Label) : Region L :=
  pad (3*cut K) ((family L N K).sites i)

/-- A spin row determined by its values on `W`, and `0` elsewhere. -/
def fill (W : Region L) (v : W → Fin 2) : Config L :=
  fun j => if h : j ∈ W then v ⟨j,h⟩ else 0

/-- **One-gap window law on the pass event** (named hypothesis). For every
test of rotation `K+1`, every fixed spin row and every half-width `w`, the
probability that the run passes up to rotation `K` and the installed gap of
that test at that row lies in `[-w,w]` is at most `2ρ₀·w/(2-η)`.

This is the shape of `Moment.law_endpoint_rectangle` for a single pivot,
whose only open input there is the column bound `Moment.ColumnV` with
`η < 2` for the extended interval-graded energies. -/
def GapWindow (P : DisorderLaw) (γ ε : ℝ) (o : ℤ) (L N K : ℕ) (η : ℝ) : Prop :=
  ∀ i : (family L N K).Label, accepted (family L N K).toFamily (cut (K+1)) i →
    ∀ (s : Config L) (w : ℝ),
      law P {ω | passing γ ω o L N ε K ∧
        |gap (snapshot γ ω o L N physical K).energy ((family L N K).flip i) s| ≤ w} ≤
        (2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (w/(2-η))

theorem keys_card_le (L N K m : ℕ) (z : Fin L) :
    ((keys L N K m z).card : ℝ) ≤ keyBase^m :=
  (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans (rooted_card_le L N K m z)

theorem window_card_le (L N K : ℕ) (i : (family L N K).Label) :
    (window L N K i).card ≤ 7*(family L N K).degree i :=
  (linear_reach 0 (0,0,0) 0 L N physical K i).2.1

/-- Exact spectator reduction: for a fixed sample, the gap of a label at any
row equals its gap at the representative row that keeps the spins on the
read window and sets every other spin to `0`. -/
theorem gap_representative (γ : ℝ) (ω : Disorder) (o : ℤ) (L N K : ℕ)
    (i : (family L N K).Label) (s : Config L) :
    let E := (snapshot γ ω o L N physical K).energy
    gap E ((family L N K).flip i) s =
      gap E ((family L N K).flip i) (fill (window L N K i) (fun j => s j.val)) := by
  intro E
  exact (linear_reach γ ω o L N physical K i).2.2.2 ω.1 ω.1 s _ (fun _ _ => rfl)
    (fun j hj => by simp [fill, hj])

/-- Union over all keys of a given degree at a site and all spin rows, at any window width. -/
theorem law_window_rooted (P : DisorderLaw) (γ ε : ℝ) (w : ℝ) (o : ℤ) (L N K m : ℕ) (z : Fin L)
    {η : ℝ} (window_law : GapWindow P γ ε o L N K η) (hw : 0 ≤ w) (η2 : η < 2) :
    law P {ω | passing γ ω o L N ε K ∧ ∃ i ∈ keys L N K m z, ∃ s,
      |gap (snapshot γ ω o L N physical K).energy ((family L N K).flip i) s| ≤ w} ≤
      ENNReal.ofReal ((2^7*keyBase)^m*w) *
        ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) := by
  classical
  let F := family L N K
  let c := (2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (w/(2-η))
  let A (i : F.Label) (bits : ↥(window L N K i) → Fin 2) : Set Disorder := {ω |
    passing γ ω o L N ε K ∧
      |gap (snapshot γ ω o L N physical K).energy (F.flip i) (fill _ bits)| ≤ w}
  have price (i : F.Label) (hi : i ∈ keys L N K m z) (bits) : law P (A i bits) ≤ c :=
    window_law i (mem_filter.mp hi).2 _ _
  have patterns (i : F.Label) (hi : i ∈ keys L N K m z) :
      (Fintype.card (↥(window L N K i) → Fin 2) : ℝ≥0∞) ≤ 2^(7*m) := by
    have deg := (mem_rooted.mp (mem_filter.mp hi).1).1
    have w := window_card_le L N K i
    rw [deg] at w
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact_mod_cast Nat.pow_le_pow_right (by decide) w
  have q0 : 0 ≤ 2-η := by linarith
  have kb0 : 0 ≤ keyBase := zero_le_one.trans one_le_keyBase
  have card : ((keys L N K m z).card : ℝ≥0∞) * 2^(7*m) * ENNReal.ofReal (w/(2-η)) ≤
      ENNReal.ofReal ((2^7*keyBase)^m*w) * ENNReal.ofReal (1/(2-η)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    rw [show (2:ℝ≥0∞)^(7*m) = ENNReal.ofReal ((2:ℝ)^(7*m)) by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have kb := keys_card_le L N K m z
    have e : (2^7*keyBase)^m * w * (1/(2-η)) = keyBase^m * 2^(7*m) * (w/(2-η)) := by
      rw [mul_pow, ← pow_mul]; ring
    rw [e]
    gcongr
  apply (measure_mono (t := ⋃ i ∈ keys L N K m z, ⋃ bits, A i bits) ?_).trans
  · apply (measure_biUnion_finset_le ..).trans
    calc
      _ ≤ ∑ i ∈ keys L N K m z, (2:ℝ≥0∞)^(7*m) * c := by
        apply sum_le_sum
        intro i hi
        refine (measure_iUnion_fintype_le ..).trans ?_
        refine (sum_le_sum fun bits _ => price i hi bits).trans ?_
        rw [sum_const, nsmul_eq_mul, card_univ]
        gcongr
        exact patterns i hi
      _ = ((keys L N K m z).card : ℝ≥0∞) * 2^(7*m) * c := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := by
        calc
          _ = (2*(P.densityBound : ℝ≥0∞)) * (((keys L N K m z).card : ℝ≥0∞) * 2^(7*m) *
              ENNReal.ofReal (w/(2-η))) := by dsimp only [c]; ring
          _ ≤ (2*(P.densityBound : ℝ≥0∞)) * (ENNReal.ofReal ((2^7*keyBase)^m*w) *
              ENNReal.ofReal (1/(2-η))) := by gcongr
          _ = _ := by ring
  · rintro ω ⟨pass,i,hi,s,fail⟩
    refine Set.mem_iUnion₂.mpr ⟨i,hi,Set.mem_iUnion.mpr ⟨fun j => s j.val,pass,?_⟩⟩
    rw [← gap_representative γ ω o L N K i s]
    exact fail

/-- **Target 2, one degree.** Floor failures of the degree-`m` tests of
rotation `K+1` at root `z`, over all spin rows, on the pass event. -/
theorem law_floor_rooted (P : DisorderLaw) (γ ε : ℝ) (o : ℤ) (L N K m : ℕ) (z : Fin L)
    {η : ℝ} (window_law : GapWindow P γ ε o L N K η) (he : 0 ≤ ε) (η2 : η < 2) :
    law P {ω | passing γ ω o L N ε K ∧ ∃ i ∈ keys L N K m z, ∃ s,
      |gap (snapshot γ ω o L N physical K).energy ((family L N K).flip i) s| < ε^m} ≤
      ENNReal.ofReal ((2^7*keyBase*ε)^m) *
        ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) := by
  refine (measure_mono ?_).trans ((law_window_rooted P γ ε (ε^m) o L N K m z
    window_law (pow_nonneg he _) η2).trans_eq ?_)
  · rintro ω ⟨pass,i,hi,s,fail⟩; exact ⟨pass,i,hi,s,fail.le⟩
  · rw [mul_pow (2^7*keyBase) ε m]

/-- **Target 2, all degrees.** Floor failures of all tests of rotation
`K+1` anchored at `z`, each at its own floor `ε^(degree)`, over all spin
rows, on the pass event. The test degrees lie in `[cut K, cut (K+1))`. -/
theorem law_floor_at_root (P : DisorderLaw) (γ ε : ℝ) (o : ℤ) (L N K : ℕ) (z : Fin L)
    {η : ℝ} (window_law : GapWindow P γ ε o L N K η) (he : 0 ≤ ε) (η2 : η < 2)
    (small : 2^7*keyBase*ε < 1) :
    let F := family L N K
    law P {ω | passing γ ω o L N ε K ∧ ∃ i : F.Label, KeyCount.anchor L N K i = z ∧
      accepted F.toFamily (cut (K+1)) i ∧ ∃ s,
        |gap (snapshot γ ω o L N physical K).energy (F.flip i) s| < ε^(F.degree i)} ≤
      ENNReal.ofReal ((2^7*keyBase*ε)^(cut K)/(1-2^7*keyBase*ε)) *
        ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) := by
  intro F
  let q := 2^7*keyBase*ε
  have q0 : 0 ≤ q := by have := one_le_keyBase; positivity
  let c := (2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))
  let B (m : ℕ) : Set Disorder := {ω | passing γ ω o L N ε K ∧ ∃ i ∈ keys L N K m z, ∃ s,
      |gap (snapshot γ ω o L N physical K).energy (F.flip i) s| < ε^m}
  apply (measure_mono (t := ⋃ m ∈ Ico (cut K) (cut (K+1)), B m) ?_).trans
  · apply (measure_biUnion_finset_le ..).trans
    calc
      _ ≤ ∑ m ∈ Ico (cut K) (cut (K+1)), ENNReal.ofReal (q^m) * c :=
        sum_le_sum fun m _ => law_floor_rooted P γ ε o L N K m z window_law he η2
      _ = ENNReal.ofReal (∑ m ∈ Ico (cut K) (cut (K+1)), q^m) * c := by
        rw [← sum_mul, ENNReal.ofReal_sum_of_nonneg (fun m _ => pow_nonneg q0 m)]
      _ ≤ _ := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one q0 small
  · rintro ω ⟨pass,i,root,acc,s,fail⟩
    refine Set.mem_iUnion₂.mpr ⟨F.degree i,mem_Ico.mpr ⟨lower L N K i,acc.1⟩,pass,i,?_,s,fail⟩
    exact mem_filter.mpr ⟨mem_rooted.mpr ⟨rfl,root⟩,acc⟩

/-- A numeral smallness condition: `ε ≤ 1/(2^9·3^67)` gives `q ≤ 1/2`. -/
theorem rate_le_half {ε : ℝ} (he : 0 ≤ ε) (small : ε ≤ 1/(2^9*3^67)) :
    2^7*keyBase*ε ≤ 1/2 := by
  have kb := keyBase_le
  calc
    _ ≤ 2^7*(2*(3:ℝ)^67)*ε := by gcongr
    _ ≤ 2^7*(2*(3:ℝ)^67)*(1/(2^9*3^67)) := by gcongr
    _ = 1/2 := by norm_num

/-- With the numeral smallness condition the total floor failure at a root
is at most `2·(2^7·keyBase·ε)^(cut K) · 2ρ₀/(2-η)`. -/
theorem law_floor_at_root_numeral (P : DisorderLaw) (γ ε : ℝ) (o : ℤ) (L N K : ℕ) (z : Fin L)
    {η : ℝ} (window_law : GapWindow P γ ε o L N K η) (he : 0 ≤ ε) (η2 : η < 2)
    (small : ε ≤ 1/(2^9*3^67)) :
    let F := family L N K
    law P {ω | passing γ ω o L N ε K ∧ ∃ i : F.Label, KeyCount.anchor L N K i = z ∧
      accepted F.toFamily (cut (K+1)) i ∧ ∃ s,
        |gap (snapshot γ ω o L N physical K).energy (F.flip i) s| < ε^(F.degree i)} ≤
      ENNReal.ofReal (2*(2^7*keyBase*ε)^(cut K)) *
        ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) := by
  have half := rate_le_half he small
  have q0 : 0 ≤ 2^7*keyBase*ε := by have := one_le_keyBase; positivity
  refine (law_floor_at_root P γ ε o L N K z window_law he η2 (by linarith)).trans ?_
  gcongr
  rw [div_le_iff₀ (by linarith)]
  have := pow_nonneg q0 (cut K)
  nlinarith

end ImbrieModel.GraphRotation.IntervalGraded.Floor
