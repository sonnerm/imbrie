import imbrie.QPEvents
import imbrie.PNH4

/-! # QPObs · the three kinds of seed obstruction (prefix, low-frequency, cap)

Round QA (2026-12-07), designer DP. Design: `QP_design.md` §4 (price ladder, group S).

The seed hull of `QPEvents` is priced through CP2's explicit events, one kind of seed at a time
(`CP2_MachineReadout.md` §4, `cover_lemma.md` 7.1 table):

* `preObs`: a nonzero prefix seed (soft letter S1, nonzero prefix residual S2) with prefix key `e`;
  covered by the prefix events of CC D8 / CP2 prices §7 (7.2);
* `lowObs`: a selected record with a nonzero low-frequency part `PN.lo` (S3, crowded or not) with
  regular key `e`; covered by CP2's exact Type I event (prices (2.3));
* `capObs`: a selected noncrowded record with a shell that is refused or capped below `1` (S4),
  regular key `e`; covered by CP2's canonical Type II event (prices (6.9)).

`Dichotomy` (a field, package S-DICH of `QP_workorder.md`) is RS 2.3 row "cover (P-ii)" with
`PN.R_ne_zero_cases`: a nonzero seed is one of the three. Proved here: the scale of the key of each
kind (`scale_of_*`), which is what lets the price of the hull split by scale. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPEvents

namespace QPObs

variable (F : QPRun.RuleFam)

/-- Nonzero prefix seeds with prefix key `e` (S1, S2), on the hard unit sector. -/
def preObs (γ : ℝ) (L : ℕ) (e : CD.Key) : Set Disorder :=
  {ω | AJGood.UnitBox ω ∧ F.HardIn L ω ∧ e ∈ seedKeysAt F γ ω L 0}

/-- Selected records with a nonzero low-frequency part and regular key `e` (S3). -/
def lowObs (γ : ℝ) (L : ℕ) (e : CD.Key) : Set Disorder :=
  {ω | AJGood.UnitBox ω ∧ F.HardIn L ω ∧ ∃ j, ∃ i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st,
    PN.lo (F.Pr γ ω) (F.runAt γ ω L j).1.st i ≠ 0 ∧
    regKey F.bp (F.Pr γ ω) j (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i = e}

/-- Selected noncrowded records with a refused or capped shell and regular key `e` (S4). -/
def capObs (γ : ℝ) (L : ℕ) (e : CD.Key) : Set Disorder :=
  {ω | AJGood.UnitBox ω ∧ F.HardIn L ω ∧ ∃ j, ∃ i ∈ Weak.sel (F.Pr γ ω) (F.runAt γ ω L j).1.st,
    ¬ Weak.Crowded (F.Pr γ ω) (F.runAt γ ω L j).1.st i ∧
    (∃ t ∈ Weak.shells (F.runAt γ ω L j).1.st i,
      t ∉ Weak.acc (F.Pr γ ω) (F.runAt γ ω L j).1.st i ∨
        Weak.cap (F.Pr γ ω) (F.runAt γ ω L j).1.st i t < 1) ∧
    regKey F.bp (F.Pr γ ω) j (F.runAt γ ω L j).2 (F.runAt γ ω L j).1.st i = e}

/-- **The dichotomy** (RS 2.3 cover row; `PN.R_ne_zero_cases`, `PN.R_eq_lo'`): every actual seed
obstruction is a prefix seed, a low-frequency seed or a cap seed. A field: package S-DICH. -/
structure Dichotomy (γ : ℝ) : Prop where
  split : ∀ L e, seedObs F γ L e ⊆ preObs F γ L e ∪ lowObs F γ L e ∪ capObs F γ L e

/-! ## The scale of each kind of key -/

theorem scale_of_seedKey {γ : ℝ} {ω : Disorder} {L : ℕ} {e : CD.Key} :
    ∀ {j : ℕ}, e ∈ seedKeysAt F γ ω L j →
      (j = 0 ∧ CD.scale e = (F.P γ).a 0) ∨ ∃ j', j = j' + 1 ∧ CD.scale e = (F.P γ).a (j' + 1)
  | 0, h => by
    obtain ⟨s, -, -, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl⟩
  | j' + 1, h => by
    obtain ⟨i, -, -, rfl⟩ := h
    exact Or.inr ⟨j', rfl, rfl⟩

theorem scale_of_preObs {γ : ℝ} {L : ℕ} {e : CD.Key} {ω : Disorder}
    (h : ω ∈ preObs F γ L e) : CD.scale e = (F.P γ).a 0 := by
  obtain ⟨-, -, s, -, -, rfl⟩ := h
  rfl

theorem scale_of_lowObs {γ : ℝ} {L : ℕ} {e : CD.Key} {ω : Disorder}
    (h : ω ∈ lowObs F γ L e) : ∃ j, CD.scale e = (F.P γ).a (j + 1) := by
  obtain ⟨-, -, j, i, -, -, rfl⟩ := h
  exact ⟨j, rfl⟩

theorem scale_of_capObs {γ : ℝ} {L : ℕ} {e : CD.Key} {ω : Disorder}
    (h : ω ∈ capObs F γ L e) : ∃ j, CD.scale e = (F.P γ).a (j + 1) := by
  obtain ⟨-, -, j, i, -, -, -, rfl⟩ := h
  exact ⟨j, rfl⟩

end QPObs
