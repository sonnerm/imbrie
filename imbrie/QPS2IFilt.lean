import imbrie.QPS2Inv
import imbrie.I1RLDefs
import imbrie.QUNearDef
import imbrie.QUO2aRun
import imbrie.QPFRowRing
import imbrie.QPFRowPend

/-! # QPS2IFilt · the filter step of the per-item invariant (S2 induction, milestone 2)

`QA_ROADMAP.md` item S2; log `QP_S2I_log.md` §2. Between the completed pass and the births of a clock, the
filtered copy `stZF fl` applies `fl y k`, a skeleton zero-filter (`QPS6eRun.ZeroFilter`): `setPend Z A` with
each `A q ∈ {0, op q}`. Both runs of a pair use the SAME filter (same `y`, only the frames differ).

* `isoSP e A A'`: a correspondence of two states carries over to the two filtered states, unchanged
  (`setPend` touches no name and no metadata).
* **`itemInv_setPend`**: if the two filters MATCH along the correspondence (a record is zeroed on one side iff
  its partner is zeroed on the other), `ItemInv` survives with the SAME coefficients (no loss of constants).
  More generally `itemInv_setPend_le`: any replacement that does not increase the per-record move.
* **`bad_iff_locIso`**: `QPFRowPend.Bad` reads only metadata (grade, clock, base, origin and its liveness),
  so it agrees along every `LocIso univ`; hence **`itemInv_zeroBad`**: the isolation filter `zeroBad` (the
  ghost-free copy, `stIsoG`) keeps `ItemInv` with no loss. The "record zeroed on one side only" case does not
  occur for `zeroBad`.
* **False as typed for a general `ZeroFilter`**: `ZeroFilter` lets the choice `A q ∈ {0, op q}` read the
  operator. `thrZF t` (zero every pending record of norm `≤ t`) is a `ZeroFilter` (`zeroFilter_thr`), and on
  one record it turns an input move `η t` into an output move `(1+η) t` (`thr_jump`): no constant `W` makes
  the filter step preserve (I1) for it. What fits: the filters whose zero set is a metadata predicate
  (`MetaZF`), of which `zeroBad` and the identity are instances (`metaZF_zeroBad`, `metaZF_id`); for them
  the step is `itemInv_metaZF`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator BigOperators
open MBL ImbrieModel PX PX.PW I1RLDefs QUNear QUO2aRun QPFRowRing QPFRowPend

namespace QPS2

variable {L : ℕ}

/-! ## 1. The correspondence through `setPend` -/

/-- **The correspondence of two states carried to the two filtered states** (no name, no metadata changes). -/
def isoSP {K : Finset (Fin L)} {Y Y' : GState L} (e : LocIso K Y Y') (A : Y.st.pend.idx → Op L)
    (A' : Y'.st.pend.idx → Op L) : LocIso K (setPend Y A) (setPend Y' A') where
  k_eq := e.k_eq
  cells := e.cells
  plus := e.plus
  ea := e.ea
  ea_kind := e.ea_kind
  ea_book := e.ea_book
  eo := e.eo
  eo_grade := e.eo_grade
  eo_anchor := e.eo_anchor
  eo_weight := e.eo_weight
  eo_book := e.eo_book
  ep := e.ep
  ep_grade := e.ep_grade
  ep_anchor := e.ep_anchor
  ep_weight := e.ep_weight
  ep_book := e.ep_book
  ep_base := e.ep_base
  eg := e.eg
  eg_I := e.eg_I
  eg_n := e.eg_n
  eg_live := e.eg_live
  ep_orig := e.ep_orig

/-- **The filter step, general form**: if the replaced operators move by at most what the old ones moved
(per tracked pending record), `ItemInv` survives with the same coefficients. -/
theorem itemInv_setPend_le {W ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {cols : Finset Bix}
    {d : Bix → ℝ} {Y Y' : GState L} (A : Y.st.pend.idx → Op L) (A' : Y'.st.pend.idx → Op L)
    (h : ItemInv W ε u Pf φ cols d Y Y')
    (hA : ∀ e : LocIso (UL L) Y Y', ∀ q : PSub (UL L) Y,
      ‖A' (e.ep q).1 - A q.1‖ ≤ ‖(Y'.st.pend.entry (e.ep q).1).op - (Y.st.pend.entry q.1).op‖) :
    ItemInv W ε u Pf φ cols d (setPend Y A) (setPend Y' A') := by
  obtain ⟨e, ua, uo, up, h1, h2, h3, hA1, hO1, hP1, hA2, hO2, hP2, hA3, hO3, hP3⟩ := h
  exact ⟨isoSP e A A', ua, uo, up, h1, h2, h3, hA1, hO1,
    fun q => (hA e q).trans (hP1 q), hA2, hO2, hP2, hA3, hO3, hP3⟩

/-- **Matched filters**: along the correspondence, every tracked record is either kept on both sides or
zeroed on both sides. -/
def Matched {Y Y' : GState L} (e : LocIso (UL L) Y Y') (A : Y.st.pend.idx → Op L)
    (A' : Y'.st.pend.idx → Op L) : Prop :=
  ∀ q : PSub (UL L) Y, (A q.1 = (Y.st.pend.entry q.1).op ∧
      A' (e.ep q).1 = (Y'.st.pend.entry (e.ep q).1).op) ∨ (A q.1 = 0 ∧ A' (e.ep q).1 = 0)

/-- **The filter step with matched filters** (the correspondence of the invariant itself): same
coefficients, so no loss of constants. -/
theorem itemInv_setPend {W ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {cols : Finset Bix}
    {d : Bix → ℝ} {Y Y' : GState L} (A : Y.st.pend.idx → Op L) (A' : Y'.st.pend.idx → Op L)
    (h : ItemInv W ε u Pf φ cols d Y Y')
    (hM : ∀ e : LocIso (UL L) Y Y', Matched e A A') :
    ItemInv W ε u Pf φ cols d (setPend Y A) (setPend Y' A') := by
  refine itemInv_setPend_le A A' h fun e q => ?_
  rcases hM e q with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, sub_zero, norm_zero]; exact norm_nonneg _

/-! ## 2. `Bad` reads only metadata: `zeroBad` is matched along every correspondence -/

/-- **`Bad` agrees along a correspondence** (same parameters, same tested list). -/
theorem bad_iff_locIso (P : Params) (bs : List Trip) {Y Y' : GState L} (e : LocIso (UL L) Y Y')
    (q : PSub (UL L) Y) : Bad P Y' bs (e.ep q).1 ↔ Bad P Y bs q.1 := by
  have h2 := e.ep_grade q
  have h3 := e.ep_base q
  have h4 := e.eg_I (PSub.orig q)
  have h5 := e.eg_live (PSub.orig q)
  have ho := e.ep_orig q
  rw [ho] at h4 h5
  have hk := e.k_eq
  have h4' : (Y'.ori (e.ep q).1).I = (Y.ori q.1).I := h4
  have h5' : Y'.geo.live (Y'.orig (e.ep q).1) = Y.geo.live (Y.orig q.1) := h5
  unfold Bad
  rw [h2, h3, h4', h5', hk]

/-- The operator assignment of `zeroBad`. -/
def zbA (P : Params) (bs : List Trip) (Z : GState L) : Z.st.pend.idx → Op L :=
  fun q => if Bad P Z bs q then 0 else (Z.st.pend.entry q).op

/-- `zeroBad` is matched along every correspondence. -/
theorem matched_zeroBad (P : Params) (bs : List Trip) {Y Y' : GState L} (e : LocIso (UL L) Y Y') :
    Matched e (zbA P bs Y) (zbA P bs Y') := by
  intro q
  by_cases hq : Bad P Y bs q.1
  · have hq' : Bad P Y' bs (e.ep q).1 := (bad_iff_locIso P bs e q).2 hq
    right
    exact ⟨by simp only [zbA, hq, ↓reduceIte], by simp only [zbA, hq', ↓reduceIte]⟩
  · have hq' : ¬ Bad P Y' bs (e.ep q).1 := fun h => hq ((bad_iff_locIso P bs e q).1 h)
    left
    exact ⟨by simp only [zbA, hq, ↓reduceIte], by simp only [zbA, hq', ↓reduceIte]⟩

/-- **The isolation filter keeps the invariant, with no loss.** -/
theorem itemInv_zeroBad {W ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {cols : Finset Bix}
    {d : Bix → ℝ} (P : Params) (bs : List Trip) {Y Y' : GState L}
    (h : ItemInv W ε u Pf φ cols d Y Y') :
    ItemInv W ε u Pf φ cols d (zeroBad P bs Y) (zeroBad P bs Y') :=
  itemInv_setPend _ _ h fun e => matched_zeroBad P bs e

/-! ## 3. Metadata filters: the class for which the filter step holds -/

/-- **A metadata zero-filter**: at every clock the filter is `setPend Z A` with `A q = 0` exactly on a set
of records described by a predicate `Zr k Z q` that agrees along every correspondence, and `A q = op q`
elsewhere. -/
def MetaZF (fl : ℕ → GState L → GState L) : Prop :=
  ∃ Zr : ∀ (_ : ℕ) (Z : GState L), Z.st.pend.idx → Prop,
    (∀ k Z, fl k Z = setPend Z fun q => if Zr k Z q then 0 else (Z.st.pend.entry q).op) ∧
    (∀ k (Y Y' : GState L) (e : LocIso (UL L) Y Y') (q : PSub (UL L) Y),
      Zr k Y' (e.ep q).1 ↔ Zr k Y q.1)

theorem metaZF_id : MetaZF (L := L) (fun _ => id) :=
  ⟨fun _ _ _ => False, fun _ Z => by simp only [↓reduceIte]; exact (setPend_self Z).symm,
    fun _ _ _ _ _ => Iff.rfl⟩

theorem metaZF_zeroBad (P : Params) (tst : ℕ → List Trip) :
    MetaZF (L := L) (fun k => zeroBad P (tst k)) :=
  ⟨fun k Z q => Bad P Z (tst k) q, fun _ _ => rfl, fun k _ _ e q => bad_iff_locIso P (tst k) e q⟩

/-- The isolation filter of every row at every `y` is a metadata filter. -/
theorem metaZF_isoFl (ρ : QPFRow.FormalRow) (y : ρ.κ → ℝ) : MetaZF (isoFl ρ y) :=
  metaZF_zeroBad _ _

/-- **The filter step for every metadata filter**: `ItemInv` before the filter gives `ItemInv` after it,
same coefficients, same constants. -/
theorem itemInv_metaZF {W ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {cols : Finset Bix}
    {d : Bix → ℝ} {fl : ℕ → GState L → GState L} (hfl : MetaZF fl) (k : ℕ) {Y Y' : GState L}
    (h : ItemInv W ε u Pf φ cols d Y Y') : ItemInv W ε u Pf φ cols d (fl k Y) (fl k Y') := by
  obtain ⟨Zr, hf, hZ⟩ := hfl
  rw [hf k Y, hf k Y']
  refine itemInv_setPend _ _ h fun e q => ?_
  by_cases hq : Zr k Y q.1
  · have hq' : Zr k Y' (e.ep q).1 := (hZ k Y Y' e q).2 hq
    right
    exact ⟨by simp only [hq, ↓reduceIte], by simp only [hq', ↓reduceIte]⟩
  · have hq' : ¬ Zr k Y' (e.ep q).1 := fun h => hq ((hZ k Y Y' e q).1 h)
    left
    exact ⟨by simp only [hq, ↓reduceIte], by simp only [hq', ↓reduceIte]⟩

/-! ## 4. False as typed: an operator-reading `ZeroFilter` -/

/-- **The threshold filter**: zero every pending record of norm `≤ t`. -/
def thrZF (t : ℝ) : ℕ → GState L → GState L :=
  fun _ Z => setPend Z fun q => if ‖(Z.st.pend.entry q).op‖ ≤ t then 0 else (Z.st.pend.entry q).op

/-- It is a skeleton zero-filter in the sense of `QPS6eRun.ZeroFilter`. -/
theorem zeroFilter_thr (t : ℝ) : QPS6eRun.ZeroFilter (L := L) (thrZF t) := by
  intro k Z
  refine ⟨fun q => if ‖(Z.st.pend.entry q).op‖ ≤ t then 0 else (Z.st.pend.entry q).op, fun q => ?_, rfl⟩
  by_cases hq : ‖(Z.st.pend.entry q).op‖ ≤ t
  · exact Or.inl (by simp only [hq, ↓reduceIte])
  · exact Or.inr (by simp only [hq, ↓reduceIte])

/-- The record-level action of the threshold filter. -/
def thrOp (t : ℝ) (A : Op L) : Op L := if ‖A‖ ≤ t then 0 else A

/-- **The jump**: a record `A` with `‖A‖ = t > 0` and its partner `(1+η) A` (`η > 0`) move by `η t` before
the filter and by `(1+η) t` after it. So no inequality `‖Δ after‖ ≤ C ‖Δ before‖` holds uniformly
(`η → 0`), and the filter step fails for `thrZF` for every choice of the constants. -/
theorem thr_jump {t η : ℝ} (ht : 0 < t) (hη : 0 < η) (A : Op L) (hA : ‖A‖ = t) :
    ‖((1 + η : ℝ) : ℂ) • A - A‖ = η * t ∧
      ‖thrOp t (((1 + η : ℝ) : ℂ) • A) - thrOp t A‖ = (1 + η) * t := by
  have hn : ‖((1 + η : ℝ) : ℂ) • A‖ = (1 + η) * t := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hA]
  refine ⟨?_, ?_⟩
  · have : ((1 + η : ℝ) : ℂ) • A - A = ((η : ℝ) : ℂ) • A := by
      rw [show ((1 + η : ℝ) : ℂ) = 1 + (η : ℂ) by push_cast; ring, add_smul, one_smul]; abel
    rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, hA]
  · have h1 : ¬ ‖((1 + η : ℝ) : ℂ) • A‖ ≤ t := by rw [hn]; nlinarith
    have h2 : ‖A‖ ≤ t := hA.le
    simp only [thrOp, h1, h2, ↓reduceIte, sub_zero]
    exact hn

/-- **No constant rescues it**: for every `C`, some pair of operators moves by less than `1/C`-fraction of
its filtered move (non-vacuity: `Op 1` has a nonzero element, `thr_witness`). -/
theorem thr_not_lipschitz {t : ℝ} (ht : 0 < t) (A : Op L) (hA : ‖A‖ = t) (C : ℝ) :
    ∃ A' : Op L, C * ‖A' - A‖ < ‖thrOp t A' - thrOp t A‖ := by
  set η : ℝ := 1 / (2 * (|C| + 1)) with hηdef
  have hC : 0 < |C| + 1 := by positivity
  have hη : 0 < η := by positivity
  obtain ⟨h1, h2⟩ := thr_jump ht hη A hA
  refine ⟨((1 + η : ℝ) : ℂ) • A, ?_⟩
  rw [h1, h2]
  have hCη : C * η ≤ 1 / 2 := by
    have : C * η ≤ |C| * η := mul_le_mul_of_nonneg_right (le_abs_self C) hη.le
    refine this.trans ?_
    rw [hηdef, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  nlinarith

/-- A one-site operator of norm `1` exists (the witness of the hypothesis `‖A‖ = t` at `t = 1`). -/
theorem thr_witness : ∃ A : Op 1, ‖A‖ = 1 :=
  ⟨1, by
    have : Nonempty (Config 1) := ⟨fun _ => 0⟩
    exact CStarRing.norm_one⟩

end QPS2
