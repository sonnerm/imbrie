import imbrie.QPFRowGenSens
import imbrie.QUNvRes
import imbrie.QPS6eRunZ
import imbrie.I1RLDefs
import imbrie.QUNearDef
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPFRow
import imbrie.I1WRun

/-! # QPS2Inv · the frozen per-item two-run invariant (S2, ladder step 4)

`QA_ROADMAP.md` item S2; log `QP_S2_log.md`. The statement the per-item induction has to carry, frozen
here at a generic `FormalRow`, for an arbitrary state family (the real run `stG`, the ghost-free copy
`stIsoG`, and every filtered copy `stZF fl`, `fl` any skeleton zero-filter, are instances).

**The invariant `ItemInv W ε u Pf φ cols d Y Y′`** between the state `Y` of the base-frame run (`π x x`) and
`Y′` of the moved run (`π x y`) at one clock: a correspondence `e : LocIso univ Y Y′` (same names in the
whole volume: `QUNear.locRel_wRunR`, `QUNvNF.passIsoN`, `QUNear.stepIsoU`) and nonnegative coefficients
`ua b j`, `uo b i`, `up b q` per column `b ∈ cols` (a frozen birth) and per item (atom, ordinary record,
pending record), with
* (I1) `‖Δ op_ι‖ ≤ Σ_{b ∈ cols} u b ι · d_b` for every item (`d_b` the frame distance of `b`);
* (I2) the envelope `u b ι ≤ env = W · |α_ι| · ε^{u · max(p_ι, P_b, φ_b(anchor ι))}` (weight `α`, grade `p`;
  tables: `α = 1`, `p = 0`; `φ` the optional position floor of M12, `φ ≡ 0` for P5);
* (I3) the SECTOR bound per column: `Σ_{atoms} ua b j ≤ W ε^{u P_b}`, and the same over every finite set of
  ordinary or pending records.
The energy column is not an extra input: the atoms are items, and the pass charges each shell's energy term
to the atoms meeting its window (`QPS2.ad_base_cols`), whose sector sum survives by the pointed reader count
(`QPS2.energy_sector_le`, `QPS2.readers_shell_sum`).

`W, ε, u, Pf, φ` are PARAMETERS: fixed before the row, the volume and the points. With `W` chosen after the
row the statement is empty (finitely many items, `d_b > 0`).

**Theorems.**
* `itemInv_refl`: equal states satisfy it with zero coefficients; `itemInv_start`: hence every family whose
  start does not depend on the frames satisfies it at clock `0` (the base case; witness of the hypotheses).
* `itemInv_d_zero`: with all distances `0` it forces equal atom, record and pending operators: the identity
  frame (`π x y = π x x`) cannot hide a motion, and `not_itemInv_of_ne` refutes it on any pair of states with
  one moved atom at `d = 0`.
* **`sens_of_itemInv`** (generic family) and **`sensGR_of_itemInv`** (`stG`), `sensIsoGR_of_itemInv`
  (`stIsoG`): the invariant at the row's clock gives P5 on the pair set with the explicit weights
  `J_b = 2 W ε^{u P_b}`, independent of the row and the volume.
* `stZF`: the filtered copy of any filter; `stZF_id` (= `stG`), `stZF_iso` (= `stIsoG`);
  `sens_of_itemInv_ZF` for every filter.

NOT here: the induction (pass, filter, step) that would PROVE the invariant along a run; see the log. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator BigOperators
open MBL ImbrieModel PX PX.PW I1RLDefs QUNear QUO2aRun QUO2a QPFRow I1WRun QPFRowGen

namespace QPS2

variable {L : ℕ}

/-! ## 1. The invariant -/

/-- The anchor of an atom (positive atoms only). -/
def aAnchor {n : ℕ} (d : PX.Atom L n) : Option (Fin L) :=
  match d.kind with | .pos _ x _ _ => some x | _ => none

/-- The position floor of an atom for column `b` (`0` off the positive atoms). -/
def aPhi {n : ℕ} (φ : Bix → Fin L → ℝ) (b : Bix) (d : PX.Atom L n) : ℝ :=
  match aAnchor d with | some x => φ b x | none => 0

/-- **The envelope**: `W |α| ε^{u · max(p, P_b, φ)}`. -/
def env (W ε u : ℝ) (α : ℝ) (p Pb : ℕ) (φ : ℝ) : ℝ :=
  W * |α| * ε ^ (u * max (max (p : ℝ) (Pb : ℝ)) φ)

theorem env_nonneg {W ε u : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (α : ℝ) (p Pb : ℕ) (φ : ℝ) :
    0 ≤ env W ε u α p Pb φ :=
  mul_nonneg (mul_nonneg hW (abs_nonneg _)) (Real.rpow_nonneg hε _)

/-- **The frozen per-item two-run invariant** (see the header). `Y` is the base-frame state, `Y′` the moved
one; `cols` the frozen births read so far, `d b` their frame distances, `Pf b` their floors `P_b`. -/
def ItemInv (W ε u : ℝ) (Pf : Bix → ℕ) (φ : Bix → Fin L → ℝ) (cols : Finset Bix) (d : Bix → ℝ)
    (Y Y' : GState L) : Prop :=
  ∃ (e : LocIso (UL L) Y Y') (ua : Bix → Y.st.aIdx → ℝ) (uo : Bix → Y.st.ord.idx → ℝ)
    (up : Bix → PSub (UL L) Y → ℝ),
    -- nonnegative coefficients
    (∀ b j, 0 ≤ ua b j) ∧ (∀ b i, 0 ≤ uo b i) ∧ (∀ b q, 0 ≤ up b q) ∧
    -- (I1) per item
    (∀ j, ‖(Y'.st.atom (eaU e j)).op - (Y.st.atom j).op‖ ≤ ∑ b ∈ cols, ua b j * d b) ∧
    (∀ i, ‖(Y'.st.ord.entry (eoU e i)).op - (Y.st.ord.entry i).op‖ ≤ ∑ b ∈ cols, uo b i * d b) ∧
    (∀ q, ‖(Y'.st.pend.entry (e.ep q).1).op - (Y.st.pend.entry q.1).op‖ ≤ ∑ b ∈ cols, up b q * d b) ∧
    -- (I2) envelopes
    (∀ b ∈ cols, ∀ j, ua b j ≤
      env W ε u (Y.st.atom j).weight (Y.st.atom j).grade (Pf b) (aPhi φ b (Y.st.atom j))) ∧
    (∀ b ∈ cols, ∀ i, uo b i ≤ env W ε u (Y.st.ord.entry i).weight (Y.st.ord.entry i).grade (Pf b)
      (φ b (Y.st.ord.entry i).anchor)) ∧
    (∀ b ∈ cols, ∀ q, up b q ≤ env W ε u (Y.st.pend.entry q.1).weight (Y.st.pend.entry q.1).grade (Pf b)
      (φ b (Y.st.pend.entry q.1).anchor)) ∧
    -- (I3) sector per column
    (∀ b ∈ cols, ∑ j, ua b j ≤ W * ε ^ (u * (Pf b : ℝ))) ∧
    (∀ b ∈ cols, ∀ s : Finset Y.st.ord.idx, ∑ i ∈ s, uo b i ≤ W * ε ^ (u * (Pf b : ℝ))) ∧
    (∀ b ∈ cols, ∀ s : Finset (PSub (UL L) Y), ∑ q ∈ s, up b q ≤ W * ε ^ (u * (Pf b : ℝ)))

/-! ## 2. Base case, and what the invariant forbids -/

/-- **Equal states satisfy the invariant** with zero coefficients (`W, ε ≥ 0`). -/
theorem itemInv_refl {W ε u : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (Pf : Bix → ℕ) (φ : Bix → Fin L → ℝ)
    (cols : Finset Bix) (d : Bix → ℝ) (Y : GState L) : ItemInv W ε u Pf φ cols d Y Y := by
  have hs : ∀ b, 0 ≤ W * ε ^ (u * (Pf b : ℝ)) := fun b => mul_nonneg hW (Real.rpow_nonneg hε _)
  refine ⟨LocIso.refl (UL L) Y, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl,
    fun _ _ => le_rfl, fun _ _ => le_rfl, fun j => ?_, fun i => ?_, fun q => ?_,
    fun b _ j => env_nonneg hW hε _ _ _ _, fun b _ i => env_nonneg hW hε _ _ _ _,
    fun b _ q => env_nonneg hW hε _ _ _ _, fun b _ => ?_, fun b _ s => ?_, fun b _ s => ?_⟩
  · show ‖(Y.st.atom j).op - (Y.st.atom j).op‖ ≤ _
    simp
  · show ‖(Y.st.ord.entry i).op - (Y.st.ord.entry i).op‖ ≤ _
    simp
  · show ‖(Y.st.pend.entry q.1).op - (Y.st.pend.entry q.1).op‖ ≤ _
    simp
  · simpa using hs b
  · simpa using hs b
  · simpa using hs b

/-- **The base case along any family whose start does not read the frames**: at clock `0` the two runs of
every pair satisfy the invariant. -/
theorem itemInv_start {ρ : FormalRow} (st : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℕ → WSt ρ.L)
    (h0 : ∀ y p p', st y p 0 = st y p' 0) {W ε u : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (Pf : Bix → ℕ)
    (φ : Bix → Fin ρ.L → ℝ) (cols : Finset Bix) (d : Bix → ℝ) (y : ρ.κ → ℝ) (p p' : Bix → Frm ρ.L) :
    ItemInv W ε u Pf φ cols d (st y p 0).Y (st y p' 0).Y := by
  rw [h0 y p' p]
  exact itemInv_refl hW hε Pf φ cols d _

/-- **At distance zero the invariant forces equal operators** (atoms; records and pending alike). -/
theorem itemInv_d_zero {W ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {cols : Finset Bix}
    {Y Y' : GState L} (h : ItemInv W ε u Pf φ cols (fun _ => 0) Y Y') :
    ∃ e : LocIso (UL L) Y Y', ∀ j, (Y'.st.atom (eaU e j)).op = (Y.st.atom j).op := by
  obtain ⟨e, ua, -, -, -, -, -, hA, -⟩ := h
  refine ⟨e, fun j => ?_⟩
  have := hA j
  simp only [mul_zero, Finset.sum_const_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- **A moved atom at distance zero refutes the invariant**, for every choice of the parameters: no
constant `W` lets a motion with no frame distance pass. -/
theorem not_itemInv_of_ne {W ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {cols : Finset Bix}
    {Y Y' : GState L} (hne : ∀ e : LocIso (UL L) Y Y', ∃ j, (Y'.st.atom (eaU e j)).op ≠ (Y.st.atom j).op) :
    ¬ ItemInv W ε u Pf φ cols (fun _ => 0) Y Y' := by
  intro h
  obtain ⟨e, he⟩ := itemInv_d_zero h
  obtain ⟨j, hj⟩ := hne e
  exact hj (he j)

/-! ## 3. The readout: P5 with explicit, volume-free weights -/

/-- The reference of two states under the invariant moves by at most `Σ_b W ε^{u P_b} d_b`. -/
theorem D_sub_le_of_itemInv {W ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {cols : Finset Bix}
    {d : Bix → ℝ} (hd : ∀ b ∈ cols, 0 ≤ d b) {Y Y' : GState L} (h : ItemInv W ε u Pf φ cols d Y Y') :
    ‖Y'.st.D - Y.st.D‖ ≤ ∑ b ∈ cols, W * ε ^ (u * (Pf b : ℝ)) * d b ∧ Y'.st.plus = Y.st.plus := by
  obtain ⟨e, ua, -, -, -, -, -, hA, -, -, -, -, -, hsec, -, -⟩ := h
  refine ⟨?_, funext fun i => e.plus i (Finset.mem_univ i)⟩
  have h1 := QUNv.D_near_total e (sa := fun _ => (0 : Op L)) (ηa := fun j => ∑ b ∈ cols, ua b j * d b)
    (fun j => by rw [sub_zero]; exact hA j)
  simp only [Finset.sum_const_zero, sub_zero] at h1
  refine h1.trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hsec b hb) (hd b hb)

/-- **P5 from the invariant, any state family** whose value is the readout at the clock: if every pair of
`Pr` satisfies the invariant at the row's clock over the frozen births `IxG rt`, then
`|Φ(y, π x y) − Φ(y, π x x)| ≤ Σ_b 2 W ε^{u P_b} d_b`. -/
theorem sens_of_itemInv {ρ : FormalRow} {rt : RouteG ρ}
    (st : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℕ → WSt ρ.L) {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {W ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin ρ.L → ℝ}
    (h : ∀ x y, Pr x y → ItemInv W ε u Pf φ (IxG rt) (fun b => dist (piR rt x y b) (piR rt x x b))
      (st y (piR rt x x) ρ.clock).Y (st y (piR rt x y) ρ.clock).Y) (x y : ρ.κ → ℝ) (hxy : Pr x y) :
    |readG ρ (st y (piR rt x y) ρ.clock) - readG ρ (st y (piR rt x x) ρ.clock)| ≤
      ∑ b ∈ IxG rt, 2 * W * ε ^ (u * (Pf b : ℝ)) * dist (piR rt x y b) (piR rt x x b) := by
  obtain ⟨hD, hplus⟩ := D_sub_le_of_itemInv (fun b _ => dist_nonneg) (h x y hxy)
  refine (readG_sub_le ρ _ _ hplus).trans ?_
  calc 2 * ‖(st y (piR rt x y) ρ.clock).Y.st.D - (st y (piR rt x x) ρ.clock).Y.st.D‖
      ≤ 2 * ∑ b ∈ IxG rt, W * ε ^ (u * (Pf b : ℝ)) * dist (piR rt x y b) (piR rt x x b) :=
        mul_le_mul_of_nonneg_left hD zero_le_two
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring

/-- The explicit weights `J_b = 2 W ε^{u P_b}`. -/
def Jinv (W ε u : ℝ) (Pf : Bix → ℕ) {κ : Type} : Bix → (κ → ℝ) → ℝ :=
  fun b _ => 2 * W * ε ^ (u * (Pf b : ℝ))

/-- **P5 of the real frozen run from the invariant** (`QPFRowRad.SensGR`, weights `Jinv`). -/
theorem sensGR_of_itemInv {ρ : FormalRow} {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {W ε u : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) {Pf : Bix → ℕ}
    {φ : Bix → Fin ρ.L → ℝ}
    (h : ∀ x y, Pr x y → ItemInv W ε u Pf φ (IxG rt) (fun b => dist (piR rt x y b) (piR rt x x b))
      (stG ρ rt.T rt.cn y (piR rt x x) ρ.clock).Y (stG ρ rt.T rt.cn y (piR rt x y) ρ.clock).Y) :
    QPFRowRad.SensGR rt D Pr (Jinv W ε u Pf) := by
  refine ⟨fun b _ y _ => ?_, fun x y hxy => ?_⟩
  · have := Real.rpow_nonneg hε (u * (Pf b : ℝ))
    simp only [Jinv]; positivity
  · rw [phiR_eq, phiR_eq]
    exact sens_of_itemInv (stG ρ rt.T rt.cn) h x y hxy

/-- **P5 of the ghost-free copy from the invariant.** -/
theorem sensIsoGR_of_itemInv {ρ : FormalRow} {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {W ε u : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) {Pf : Bix → ℕ}
    {φ : Bix → Fin ρ.L → ℝ}
    (h : ∀ x y, Pr x y → ItemInv W ε u Pf φ (IxG rt) (fun b => dist (piR rt x y b) (piR rt x x b))
      (stIsoG ρ rt.T rt.cn y (piR rt x x) ρ.clock).Y (stIsoG ρ rt.T rt.cn y (piR rt x y) ρ.clock).Y) :
    QPFRowRing.SensIsoGR rt D Pr (Jinv W ε u Pf) := by
  refine ⟨fun b _ y _ => ?_, fun x y hxy => ?_⟩
  · have := Real.rpow_nonneg hε (u * (Pf b : ℝ))
    simp only [Jinv]; positivity
  · rw [phiIsoR_eq, phiIsoR_eq]
    exact sens_of_itemInv (stIsoG ρ rt.T rt.cn) h x y hxy

/-! ## 4. The filtered copies -/

/-- **The frozen filtered copy** of any filter `fl` (`QPFRowRing.wRunF` with the route's providers). -/
abbrev stZF (ρ : FormalRow) (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L) (T : Bix → Prop)
    (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (k : ℕ) : WSt ρ.L :=
  QPFRowRing.wRunF ρ.par' (W ρ y) (mixProv T (frzProv p) (ownG ρ y)) cn (ρ.emb y) 0 (fl y) (start ρ y)
    I1Geom.reg0 ρ.hist k

/-- The identity filter gives the real frozen run. -/
theorem stZF_id (ρ : FormalRow) (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L)
    (k : ℕ) : stZF ρ (fun _ _ => id) T cn y p k = stG ρ T cn y p k :=
  QPFRowRing.wRunF_id _ _ _ _ _ _ _ _ _ _

/-- The isolation filter `zeroBad` gives the ghost-free copy. -/
theorem stZF_iso (ρ : FormalRow) (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L)
    (k : ℕ) : stZF ρ (QPFRowRing.isoFl ρ) T cn y p k = stIsoG ρ T cn y p k := rfl

/-- Both are skeleton zero-filters (`QPS6eRun.ZeroFilter`). -/
theorem zeroFilter_inst (ρ : FormalRow) (y : ρ.κ → ℝ) :
    QPS6eRun.ZeroFilter (fun _ => (id : GState ρ.L → GState ρ.L)) ∧
      QPS6eRun.ZeroFilter (QPFRowRing.isoFl ρ y) :=
  ⟨QPS6eRun.zeroFilter_id, QPS6eRun.zeroFilter_zeroBad _ _⟩

/-- **P5 of any filtered copy from the invariant** (the start does not read the frames, so this is
`sens_of_itemInv` at `stZF fl`). -/
theorem sens_of_itemInv_ZF {ρ : FormalRow} {rt : RouteG ρ}
    (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L) {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {W ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin ρ.L → ℝ}
    (h : ∀ x y, Pr x y → ItemInv W ε u Pf φ (IxG rt) (fun b => dist (piR rt x y b) (piR rt x x b))
      (stZF ρ fl rt.T rt.cn y (piR rt x x) ρ.clock).Y (stZF ρ fl rt.T rt.cn y (piR rt x y) ρ.clock).Y)
    (x y : ρ.κ → ℝ) (hxy : Pr x y) :
    |readG ρ (stZF ρ fl rt.T rt.cn y (piR rt x y) ρ.clock) -
        readG ρ (stZF ρ fl rt.T rt.cn y (piR rt x x) ρ.clock)| ≤
      ∑ b ∈ IxG rt, 2 * W * ε ^ (u * (Pf b : ℝ)) * dist (piR rt x y b) (piR rt x x b) :=
  sens_of_itemInv (stZF ρ fl rt.T rt.cn) h x y hxy

/-- The start of every filtered copy is frame-free: the base case holds on all of them. -/
theorem itemInv_start_ZF (ρ : FormalRow) (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L)
    (T : Bix → Prop) (cn : TabMode) {W ε u : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (Pf : Bix → ℕ)
    (φ : Bix → Fin ρ.L → ℝ) (cols : Finset Bix) (d : Bix → ℝ) (y : ρ.κ → ℝ) (p p' : Bix → Frm ρ.L) :
    ItemInv W ε u Pf φ cols d (stZF ρ fl T cn y p 0).Y (stZF ρ fl T cn y p' 0).Y :=
  itemInv_start (stZF ρ fl T cn) (fun _ _ _ => rfl) hW hε Pf φ cols d y p p'

end QPS2
