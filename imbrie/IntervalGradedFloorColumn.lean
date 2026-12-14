import imbrie.IntervalGradedFloor
import imbrie.IntervalGradedMoment

/-! # The one-gap window law from the column bound (V)

`Floor.GapWindow` is the single-pivot case of
`Moment.law_endpoint_rectangle`. For a test `i` and a row `s`, flip the mask
sites of `i` one at a time in increasing order (`walk`); the endpoint gap of
this path is the installed gap of `i` at `s`. With one pivot field `o+p`,
`p` a mask site (so `p ∈ sites i`), the rectangle law gives
`2ρ₀·w/(2-η)` as soon as the column bound `Moment.ColumnV` holds for this
path with that pivot good and `η < 2`.

So `Floor.law_floor_rooted` and `Floor.law_floor_at_root` hold with
`GapWindow` replaced by `ColumnV` on these paths (`gapWindow_of_columnV`).
-/

noncomputable section
open MBL Finset BoundedMBL.Interaction MeasureTheory
open BoundedMBL.Multiscale (Region)
open scoped ENNReal
namespace ImbrieModel.GraphRotation.IntervalGraded.FloorColumn
open Floor GraphPivotReservation
attribute [local instance] Classical.propDecidable

variable {L : ℕ}

/-- The mask sites of `a` in increasing order. -/
def sites (a : Config L) : Fin (maskSites a).card → Fin L :=
  fun j => ((maskSites a).orderIsoOfFin rfl j).val

theorem sites_injective (a : Config L) : Function.Injective (sites a) :=
  fun _ _ h => ((maskSites a).orderIsoOfFin rfl).injective (Subtype.ext h)

theorem sites_mem (a : Config L) (j : Fin (maskSites a).card) : sites a j ∈ maskSites a :=
  ((maskSites a).orderIsoOfFin rfl j).property

/-- Flip the mask sites of `a` one at a time, starting from `s`. -/
def walk (a : Config L) (s : Config L) : ℕ → Config L
  | 0 => s
  | j+1 => if h : j < (maskSites a).card then flip (walk a s j) (sites a ⟨j,h⟩) else walk a s j

theorem walk_path (a s : Config L) (j : Fin (maskSites a).card) :
    flip (walk a s j.val) (sites a j) = walk a s (j.val+1) := by
  simp [walk, j.isLt]

private theorem flip_eq_add (s : Config L) (j : Fin L) : flip s j = s + Pi.single j 1 := by
  have e : ∀ x : Fin 2, 1 - x = x + 1 := by decide
  funext k
  by_cases h : k = j
  · subst h
    simp [flip, e]
  · simp [flip, Function.update_of_ne h, Pi.single_eq_of_ne h]

private def step (a : Config L) (l : ℕ) : Config L :=
  if h : l < (maskSites a).card then Pi.single (sites a ⟨l,h⟩) 1 else 0

private theorem walk_sum (a s : Config L) (j : ℕ) :
    walk a s j = s + ∑ l ∈ range j, step a l := by
  induction j with
  | zero => simp [walk]
  | succ j ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    by_cases h : j < (maskSites a).card
    · simp [walk, h, step, flip_eq_add]
    · simp [walk, h, step]

theorem walk_end (a s : Config L) : walk a s (maskSites a).card = s + a := by
  rw [walk_sum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  have each (l : Fin (maskSites a).card) : step a l.val = Pi.single (sites a l) 1 := by
    simp [step, l.isLt]
  simp_rw [each]
  have bij : ∑ l : Fin (maskSites a).card, (Pi.single (sites a l) 1 : Config L) =
      ∑ x ∈ maskSites a, (Pi.single x 1 : Config L) := by
    rw [← sum_attach (maskSites a)]
    exact Fintype.sum_equiv ((maskSites a).orderIsoOfFin rfl).toEquiv _ _
      (fun l => by rw [sites]; rfl)
  rw [bij]
  funext y
  rw [Finset.sum_apply]
  by_cases hy : y ∈ maskSites a
  · rw [sum_eq_single y (fun x _ ne => by simp [Ne.symm ne])
      (fun h => (h hy).elim)]
    have ne : a y ≠ 0 := (mem_filter.mp hy).2
    simp only [Pi.single_eq_same]
    revert ne
    generalize a y = b
    decide +revert
  · have zero : a y = 0 := by simpa [maskSites] using hy
    rw [zero, sum_eq_zero]
    intro x hx
    have ne : y ≠ x := by rintro rfl; exact hy hx
    simp [ne]

/-- **The window law from (V).** If for every test and every row some mask
site of the test is a good pivot of `Moment.ColumnV` along `walk`, with a
column budget `η < 2`, then `GapWindow` holds with that `η`. -/
theorem gapWindow_of_columnV (P : DisorderLaw) (γ ε : ℝ) (o : ℤ) (L N K : ℕ)
    (he : 0 < ε) (coupling : |γ| ≤ ε^19) {η : ℝ} (η0 : 0 ≤ η) (η2 : η < 2)
    (col : ∀ i : (family L N K).Label, accepted (family L N K).toFamily (cut (K+1)) i →
      ∀ s : Config L, ∃ (good : Finset ℤ) (p : Fin (maskSites ((family L N K).flip i)).card),
        o + (sites ((family L N K).flip i) p).val ∈ good ∧
        Moment.ColumnV (fun ω k => (snapshot γ ω o L N (extended ε) k).energy) γ ε o K
          (sites ((family L N K).flip i)) (fun j => walk ((family L N K).flip i) s j.val) good η) :
    GapWindow P γ ε o L N K η := by
  intro i acc s w
  let a := (family L N K).flip i
  let n := (maskSites a).card
  by_cases hw : w < 0
  · have empty : {ω | passing γ ω o L N ε K ∧
        |gap (snapshot γ ω o L N physical K).energy a s| ≤ w} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h
      linarith [abs_nonneg (gap (snapshot γ ω o L N physical K).energy a s)]
    rw [empty, measure_empty]
    exact zero_le
  push Not at hw
  obtain ⟨good,p,pgood,hcol⟩ := col i acc s
  let e₀ : ℤ := o + (sites a p).val
  let S : Finset ℤ := {e₀}
  have memS (e : S) : e.val = e₀ := mem_singleton.mp e.property
  have sub (e f : S) : e = f := Subtype.ext ((memS e).trans (memS f).symm)
  have once : e₀ ∈ onceVisited (fun j => o+(sites a j).val) := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_univ _,rfl⟩,?_⟩
    rw [mult, card_eq_one]
    refine ⟨p,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,?_⟩⟩
    intro j hj
    have h := (mem_filter.mp hj).2
    exact sites_injective a (Fin.ext (by dsimp only [e₀] at h; omega))
  have bound := Moment.law_endpoint_rectangle γ o P S ε L N K (sites a) (walk a s) (walk_path a s)
    (fun _ => 0) (fun _ => n) (fun _ => K) (fun _ => Nat.zero_le _) (fun _ => le_rfl) (fun _ => p)
    (fun _ => le_rfl) (fun e => (memS e).symm) good (fun e => (memS e).symm ▸ pgood)
    (fun e => (memS e).symm ▸ once) he coupling η0 η2 hcol (fun _ => 0) (fun _ => w)
    (fun _ => hw)
    (fun u v => Or.inr (Or.inl (by rw [sub u v])))
    (fun u v _ => sub u v) (fun _ _ _ => le_rfl)
    (fun _ => by simp [n])
    (fun e f lt => absurd lt (by rw [sub e f]; exact irrefl _))
  have one : ∏ _u : S, ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (w/(2-η))) =
      (2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (w/(2-η)) := by
    rw [prod_const, card_univ, Fintype.card_coe, card_singleton, pow_one]
  rw [one] at bound
  refine le_trans (measure_mono ?_) bound
  rintro ω ⟨pass,hgap⟩
  refine ⟨pass,fun _ => ?_⟩
  simp only [sub_zero]
  rw [walk_end]
  change |(snapshot γ ω o L N physical K).energy (s+a) - (snapshot γ ω o L N physical K).energy s| ≤ w
  rw [abs_sub_comm]
  exact hgap

/-- `Floor.law_floor_at_root` with the window law supplied by (V). -/
theorem law_floor_at_root_of_columnV (P : DisorderLaw) (γ ε : ℝ) (o : ℤ) (L N K : ℕ) (z : Fin L)
    (he : 0 < ε) (coupling : |γ| ≤ ε^19) {η : ℝ} (η0 : 0 ≤ η) (η2 : η < 2)
    (col : ∀ i : (family L N K).Label, accepted (family L N K).toFamily (cut (K+1)) i →
      ∀ s : Config L, ∃ (good : Finset ℤ) (p : Fin (maskSites ((family L N K).flip i)).card),
        o + (sites ((family L N K).flip i) p).val ∈ good ∧
        Moment.ColumnV (fun ω k => (snapshot γ ω o L N (extended ε) k).energy) γ ε o K
          (sites ((family L N K).flip i)) (fun j => walk ((family L N K).flip i) s j.val) good η)
    (small : 2^7*KeyCount.keyBase*ε < 1) :
    let F := family L N K
    law P {ω | passing γ ω o L N ε K ∧ ∃ i : F.Label, KeyCount.anchor L N K i = z ∧
      accepted F.toFamily (cut (K+1)) i ∧ ∃ s,
        |gap (snapshot γ ω o L N physical K).energy (F.flip i) s| < ε^(F.degree i)} ≤
      ENNReal.ofReal ((2^7*KeyCount.keyBase*ε)^(cut K)/(1-2^7*KeyCount.keyBase*ε)) *
        ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) :=
  law_floor_at_root P γ ε o L N K z
    (gapWindow_of_columnV P γ ε o L N K he coupling η0 η2 col) he.le η2 small

end ImbrieModel.GraphRotation.IntervalGraded.FloorColumn
