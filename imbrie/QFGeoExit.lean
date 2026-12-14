import imbrie.I1RLDefs
import imbrie.I1WRun
import imbrie.QPFRow
import imbrie.QPFRowGenSens
import imbrie.QPS2Inv
import imbrie.QUNearDef
import imbrie.QUO2aRun

/-! # QFGeoExit · the exit leg of W5: the readout from the S2 item invariant, atom by atom

QA workflow, geo, round 3, Fable lead (audit call). Log: `imbrie/QF_GEO_log_r3F.md` part B §B6. New file; no
existing file edited.

**Why.** The sum form of W7 (`QFGeoAgg.WSumOff`) needs a sensitivity weight `J_b` that decays in the distance
`e_b` from the block of the frozen birth `b` to the set where the row's two labels differ (the exit leg). The
weights delivered so far (`QPS2.Jinv`, `QRM12N.jS2`) are `2 W ε^{u P_b}`: the readout `QPS2.sens_of_itemInv`
bounds `|read′ − read| ≤ 2 ‖D′ − D‖` and then sums the column sector (I3) over ALL atoms, so the spatial floor
`φ b (anchor)` that the item invariant `QPS2.ItemInv` carries in its envelopes (I2) is thrown away at the last
step. No re-freeze of the S2 engine is needed to keep it: the readout is `e(u) − e(u′)` with `e s = Re D s s` and
`D = Σ_j atom_j`, so only the atoms whose contribution `Re a(u,u) − Re a(u′,u′)` MOVES between the two copies
enter, each with its own envelope.

* `Sees ρ e j`: the atom `j` of the base copy and its image in the moved copy have different readout
  contributions at the row's labels.
* `read_sub_le_sees`: `|read′ − read| ≤ Σ_{j sees} 2 ‖a′_j − a_j‖`.
* `read_exit_of_itemInv`: under `QPS2.ItemInv`, `|read′ − read| ≤ Σ_b 2 (Σ_{j sees} env_b(j)) d_b` with the
  per-item envelopes `QPS2.env W ε u α_j p_j (Pf b) (φ b (anchor j))`.
* `ExitInv` (NAMED, OPEN): the envelope mass of the atoms that see the labels is at most `J_b(y)`, at every pair.
* `sensGR_exit`: `QPFRowRad.SensGR rt D Pr J` on the real frozen run from `ItemInv` at the clock and `ExitInv`.

Nothing here says which atoms see the labels; on paper an atom supported off the set where `u` and `u′` differ
does not (its diagonal entries at `u` and `u′` agree), and an atom meeting that set with anchor at distance
`≥ e_b − (its diameter)` from the block of `b` has `φ b (anchor) ≥ (e_b − C_♯ p)/C_♯`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator BigOperators
open MBL PX.PW I1RLDefs QUNear QUO2aRun QPFRow I1WRun QPFRowGen

namespace QFGeoExit
open QPS2

variable {ρ : FormalRow}

/-- The readout contribution of an operator at the row's labels (roster `pl`). -/
def rowC (ρ : FormalRow) (pl : Config ρ.L) (A : Op ρ.L) : ℝ :=
  (A (ρ.u pl) (ρ.u pl)).re - (A (ρ.u' pl) (ρ.u' pl)).re

theorem rowC_sum {ι : Type*} (s : Finset ι) (pl : Config ρ.L) (f : ι → Op ρ.L) :
    rowC ρ pl (∑ j ∈ s, f j) = ∑ j ∈ s, rowC ρ pl (f j) := by
  simp only [rowC, Matrix.sum_apply, Complex.re_sum, Finset.sum_sub_distrib]

/-- **The atom `j` sees the labels**: its readout contribution differs between the two copies. -/
def Sees (ρ : FormalRow) {Y Y' : GState ρ.L} (e : LocIso (UL ρ.L) Y Y') (j : Y.st.aIdx) : Prop :=
  rowC ρ Y.st.plus (Y'.st.atom (eaU e j)).op ≠ rowC ρ Y.st.plus (Y.st.atom j).op

/-- The readout of a run state is the readout contribution of its reference. -/
theorem readG_eq (w : WSt ρ.L) : readG ρ w = rowC ρ w.Y.st.plus w.Y.st.D := rfl

/-- **The readout moves only through the atoms that see the labels.** -/
theorem read_sub_le_sees (w w' : WSt ρ.L) (e : LocIso (UL ρ.L) w.Y w'.Y) :
    |readG ρ w' - readG ρ w| ≤
      ∑ j, if Sees ρ e j then 2 * ‖(w'.Y.st.atom (eaU e j)).op - (w.Y.st.atom j).op‖ else 0 := by
  have hplus : w'.Y.st.plus = w.Y.st.plus := funext fun i => e.plus i (Finset.mem_univ i)
  have hD' : w'.Y.st.D = ∑ j, (w'.Y.st.atom (eaU e j)).op :=
    (Fintype.sum_equiv (eaU e) (fun j => (w'.Y.st.atom (eaU e j)).op) (fun j' => (w'.Y.st.atom j').op)
      fun _ => rfl).symm
  have hD : w.Y.st.D = ∑ j, (w.Y.st.atom j).op := rfl
  rw [readG_eq, readG_eq, hplus, hD', hD, rowC_sum, rowC_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hs : Sees ρ e j
  · simp only [hs, ↓reduceIte]
    exact QUP5.abs_row_sub_le _ _ _ _
  · simp only [hs, ↓reduceIte]
    have : rowC ρ w.Y.st.plus (w'.Y.st.atom (eaU e j)).op = rowC ρ w.Y.st.plus (w.Y.st.atom j).op :=
      not_not.1 hs
    rw [this, sub_self, abs_zero]

/-- **The exit-leg readout from the item invariant**: `|read′ − read| ≤ Σ_b 2 (Σ_{j sees} env_b(j)) d_b`, the
envelopes being those of (I2), with the spatial floor `φ b` at the atom's anchor. -/
theorem read_exit_of_itemInv {W ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin ρ.L → ℝ} {cols : Finset Bix}
    {d : Bix → ℝ} (hd : ∀ b ∈ cols, 0 ≤ d b) {w w' : WSt ρ.L} (h : ItemInv W ε u Pf φ cols d w.Y w'.Y) :
    ∃ e : LocIso (UL ρ.L) w.Y w'.Y, |readG ρ w' - readG ρ w| ≤
      ∑ b ∈ cols, 2 * (∑ j, if Sees ρ e j then
        env W ε u (w.Y.st.atom j).weight (w.Y.st.atom j).grade (Pf b) (aPhi φ b (w.Y.st.atom j)) else 0) *
          d b := by
  obtain ⟨e, ua, -, -, -, -, -, hA, -, -, hE, -⟩ := h
  refine ⟨e, (read_sub_le_sees w w' e).trans ?_⟩
  calc ∑ j, (if Sees ρ e j then 2 * ‖(w'.Y.st.atom (eaU e j)).op - (w.Y.st.atom j).op‖ else 0)
      ≤ ∑ j, ∑ b ∈ cols, (if Sees ρ e j then 2 * (ua b j * d b) else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hs : Sees ρ e j
        · simp only [hs, ↓reduceIte]
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hA j) zero_le_two
        · simp only [hs, ↓reduceIte, Finset.sum_const_zero, le_refl]
    _ = ∑ b ∈ cols, ∑ j, (if Sees ρ e j then 2 * (ua b j * d b) else 0) := Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun b hb => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hs : Sees ρ e j
        · simp only [hs, ↓reduceIte]
          have := mul_le_mul_of_nonneg_right (hE b hb j) (hd b hb)
          linarith
        · simp only [hs, ↓reduceIte, mul_zero, zero_mul, le_refl]

/-- **The local envelope mass (NAMED, OPEN)**: at every pair and every frozen birth, twice the envelope mass of
the atoms of the base copy that see the row's labels (at the row's clock, for every matching of the two copies)
is at most the weight `J_b(y)`. -/
def ExitInv (rt : RouteG ρ) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (W ε u : ℝ) (Pf : Bix → ℕ)
    (φ : Bix → Fin ρ.L → ℝ) (J : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ e : LocIso (UL ρ.L) (stG ρ rt.T rt.cn y (piR rt x x) ρ.clock).Y
      (stG ρ rt.T rt.cn y (piR rt x y) ρ.clock).Y, ∀ b ∈ IxG rt,
    2 * (∑ j, if Sees ρ e j then
      env W ε u ((stG ρ rt.T rt.cn y (piR rt x x) ρ.clock).Y.st.atom j).weight
        ((stG ρ rt.T rt.cn y (piR rt x x) ρ.clock).Y.st.atom j).grade (Pf b)
        (aPhi φ b ((stG ρ rt.T rt.cn y (piR rt x x) ρ.clock).Y.st.atom j)) else 0) ≤ J b y

/-- **P5 with an exit leg** (`QPFRowRad.SensGR` at any weights above the local envelope mass) on the real frozen
run, from the item invariant at the row's clock. -/
theorem sensGR_exit {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {W ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin ρ.L → ℝ} {J : Bix → (ρ.κ → ℝ) → ℝ}
    (hJ : ∀ b ∈ IxG rt, ∀ y ∈ D, 0 ≤ J b y)
    (h : ∀ x y, Pr x y → ItemInv W ε u Pf φ (IxG rt) (fun b => dist (piR rt x y b) (piR rt x x b))
      (stG ρ rt.T rt.cn y (piR rt x x) ρ.clock).Y (stG ρ rt.T rt.cn y (piR rt x y) ρ.clock).Y)
    (hx : ExitInv rt Pr W ε u Pf φ J) : QPFRowRad.SensGR rt D Pr J := by
  refine ⟨hJ, fun x y hxy => ?_⟩
  rw [phiR_eq, phiR_eq]
  obtain ⟨e, he⟩ := read_exit_of_itemInv (fun b _ => dist_nonneg) (h x y hxy)
  exact he.trans (Finset.sum_le_sum fun b hb =>
    mul_le_mul_of_nonneg_right (hx x y hxy e b hb) dist_nonneg)

end QFGeoExit
