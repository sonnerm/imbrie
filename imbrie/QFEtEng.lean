import imbrie.QFEcFrzChk
import imbrie.QFEcFrzAsg
import imbrie.QRS4CUniq
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QUCoreStep
import imbrie.QUNearDef
import imbrie.QUO2aRun

/-! # QFEtEng · round four, Type I end of the two-sample engine, FROM the frozen statement `QFEcFrz.Eng`

QA workflow, lead `engtyi` (Fable), plan call of round four. Scoping memo: `imbrie/QF_ET_scope_r4.md`; the plan itself is the lead's result of the plan call (no memo file). New file; nothing
existing is edited. The frozen engine statement (`imbrie/QFEcFrz.lean`, lead `engcore`) is used as a hypothesis.

**§1. The leaves of the engine at a Type I row.** `EngTy` is `QFEcFrz.Eng` at `QPFRow.rowI`, the radial pairs
of `D`, the frames `π x x`. `LeafTy` is what is left open per pair at the canonical ledger: a plan, `Start` and
`Pass`. `stepBase_frzTwo` (`rot`, `herm`, `herm'` at every clock, any frames, any table modes),
**`engLeaves_F3g`** / **`eng_F3g_of_leaves`**: at an `F3g` row `LeafTy` at every pair gives `QFEcFrz.Eng`
(`OK` from `QFTyIFacts.frzTwo_ok_F3g`, the budget leaf from `QFEcFrzAsg.asgFin_frzTwo`).

**§2. The table half in defect form.** `SampTR` asks that the core table READS `lamD` exactly at both points.
`NeedTRd` asks only that the difference `read(core table) − lamD` moves by at most `Σ β0 c |x c||u − 1|`
(`β0 = 0` is `QFEtNeed.NeedTR`: `needTRd_of_need`). **`frozenTR_of_needD`**: `NeedTRd ⇒ QRRR.FrozenTR` at the
constant floor (the consumer of `SampTR` reads `FrozenTR` only).

**§3. The table half from the frozen engine.** `CoreAtS` (a table atom of the core at the row's clock),
`CoreDefect` (the defect bound), `TRSecL` (the reader sector at the frozen bound `QFEcFrz.aBd` and the
canonical ledger of the pair at the row's clock), **`needTRd_of_eng`**. `LowBlind`, `ReaderLedg`,
**`trSecL_of_reader`**: the sector from blindness of the low non-table atoms and the ledger entries of the
reader tables.

**§4. Consumer checks.** **`coreDisjunct_R3_eng`**: the core-row disjunct of `QFTyITop.RadDLeaf` (tables off,
own provider, `D*`) with `hHP` and `hTR` of `QFTyIAudit3.coreDisjunct_R3` replaced by the frozen engine and the
sector interfaces. (The composition with the leaves of §1 and with the workers' results is in
`imbrie/QFEtAuditR4.lean`.)
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX.RS QPRun

namespace QFEtEng
open QPT1Price QPRLT1 QUO2aRun I1OpStep I1OpRun QUCore
open I1RLDefs QUNear QRD8 ImbrieModel.SLPolar QRS4C QPRLK

/-! ## 1. The leaves of the engine at a Type I row -/

section Leaves
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- The radial pairs of `D` along the dilation of `S`. -/
abbrev PrD (D : Set (coords e → ℝ)) (S : Finset (coords e)) :
    (coords e → ℝ) → (coords e → ℝ) → Prop :=
  fun x y => x ∈ D ∧ ∃ u : ℝ, 0 < u ∧ y = dil S u x ∧ y ∈ D

variable (F par' γ L e) in
/-- **The frozen engine statement at a Type I row**: `QFEcFrz.Eng` at `QPFRow.rowI`, on the radial pairs of
`D`, at the frames `π x x` (canonical ledger). -/
abbrev EngTy (n : ℕ) (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (W ε us : ℝ) (φ : coords e → Fin L → ℝ) : Prop :=
  QFEcFrz.Eng (QPFRow.rowI F par' γ L e n r) cn (PrD D S) S
    (fun x => piM F par' γ L e r.1 T Rx cn x x) W ε us φ

variable (F par' γ L e) in
/-- **The open leaves of one pair at the canonical ledger**: a sector plan with its step arithmetic, the
start leaf and the pass leaf of `QFEcFrz` at the all-frozen pair `QRS4C.frzTwo` (frames `p`, samples `x`,
`y`), column distances `|x k − y k|`. -/
def LeafTy (r : RowKey) (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (W ε us : ℝ)
    (S : Finset (coords e)) (φ : coords e → Fin L → ℝ) (x y : coords e → ℝ) : Prop :=
  ∃ pl : SPlan, pl.Step (jOf F.par e) ∧
    QFEcFrz.Start (frzTwo F par' γ L e r cn p x y) W ε us S φ (fun k => |x k - y k|) (pl.σ 0)
      (QFEcFrz.ledC (frzTwo F par' γ L e r cn p x y) W ε us φ) ∧
    ∀ ok : (frzTwo F par' γ L e r cn p x y).OK (jOf F.par e),
      QFEcFrz.Pass (frzTwo F par' γ L e r cn p x y) ok W ε us S φ (fun k => |x k - y k|) pl
        (QFEcFrz.ledC (frzTwo F par' γ L e r cn p x y) W ε us φ)

/-- **The base step facts of the all-frozen pair at every clock** (any frames, any table modes): equal
rotations, Hermitian slices of the canonical tables at both samples. -/
theorem stepBase_frzTwo (n : ℕ) (r : RowKey'') (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ)
    (x y : coords e → ℝ) (j : ℕ) : QFEcFrz.StepBase (frzTwo F par' γ L e r.1 cn p x y) j := by
  refine ⟨frzTwo_rot F par' γ L e r.1 cn p x y j, ?_, ?_⟩
  · intro τ _ c
    exact QRRA.atab_slice_herm _ _ _ _ _
      (QRRA.hermSt_wRunR_any (QPS3.herm_start (QPFRow.rowI F par' γ L e n r) x) j).2 τ c
  · intro τ _ c
    -- `atab_slice_herm` would unify the core of `zA` with that of `zB` (~1-2 s); slice `atab_herm` at `zB`
    have h : I1WHerm.HermSt ((frzTwo F par' γ L e r.1 cn p x y).zB j).st :=
      (QRRA.hermSt_wRunR_any (QPS3.herm_start (QPFRow.rowI F par' γ L e n r) y) j).2
    exact (QRRA.atab_herm _ _ _ _ _ h τ).submatrix _

end Leaves

section LeavesF3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The row-level leaves of record of the frozen engine at an `F3g` row from `LeafTy` at every pair.**
`OK` is `QFTyIFacts.frzTwo_ok_F3g`, the base step facts are `stepBase_frzTwo`, the assignment-budget leaf
`AsgFin` is `QFEcFrzAsg.asgFin_frzTwo`. -/
theorem engLeaves_F3g {P : DisorderLaw} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)}
    (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (T : Bix → Prop) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode)
    {W ε us : ℝ} (φ : coords e → Fin L → ℝ)
    (hleaf : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      LeafTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 cn
        (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T Rx cn x x)
        W ε us S φ x (dil S u x)) :
    QFEcFrz.EngLeaves (QPFRow.rowI (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) cn
      (PrD D S) S
      (fun x => piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T Rx cn x x)
      W ε us φ := by
  rintro x y ⟨hx, u, hu, rfl, hux⟩
  obtain ⟨pl, har, hst, hp⟩ := hleaf x hx u hu hux
  exact ⟨pl, QFTyIFacts.frzTwo_ok_F3g hγ hne (hD hx) (hD hux) cn _, har, hst, hp _, fun j _ =>
    ⟨stepBase_frzTwo n r cn _ x _ j,
      QFEcFrzAsg.asgFin_frzTwo (QUDRFin.legal_F3g P QUConst.qStar hγ) cn _ x _ j⟩⟩

/-- **The frozen engine statement at an `F3g` row from `LeafTy` at every pair.** -/
theorem eng_F3g_of_leaves {P : DisorderLaw} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)}
    (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (T : Bix → Prop) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode)
    {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) (φ : coords e → Fin L → ℝ)
    (hleaf : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      LeafTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 cn
        (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T Rx cn x x)
        W ε us S φ x (dil S u x)) :
    EngTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r T D S Rx cn W ε us φ :=
  QFEcFrz.eng_of_leaves _ hW hε hε1 hus (engLeaves_F3g hγ hne hD T S Rx cn φ hleaf)

end LeavesF3g

/-! ## 2. The table half in defect form -/

section Defect
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

variable (F par' γ L e r) in
/-- **NEED (table half, defect form).** At every radial pair of `D`: a correspondence `E` of the two
all-frozen row states (frames `π x x`), an atom `j₀` that is not high positive, rates `β0`, `βT` with
`β0 + βT ≤ βFT` on `S`, the DEFECT bound: `read(j₀) − lamD` moves from `x` to `y` by at most
`Σ_{c∈S} β0 c |x c| |u − 1|`, and `QFEtNeed.TRAt` at the rates `βT`. `QFEtNeed.NeedTR` is the case
`β0 = 0` with both reads equal to `lamD`. -/
def NeedTRd (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (βFT : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∃ (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y)
      (j₀ : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx)
      (β0 βT : coords e → ℝ),
      ¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j₀ ∧
      |(dd ((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom (eaU E j₀)).op
            (labL r.2.2.1) (labL r.2.2.2) -
          QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) k τ₀) -
        (dd ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j₀).op
            (labL r.2.2.1) (labL r.2.2.2) -
          QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x k τ₀)| ≤
        ∑ c ∈ S, β0 c * (|x c| * |u - 1|) ∧
      QFEtNeed.TRAt m S (fun c => |x c| * |u - 1|) (labL r.2.2.1) (labL r.2.2.2) βT E j₀ ∧
      ∀ c ∈ S, β0 c + βT c ≤ βFT c

/-- **The exact form is the defect form at `β0 = 0`.** -/
theorem needTRd_of_need (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (βFT : coords e → ℝ) (h : QFEtNeed.NeedTR F par' γ L e r T D S Rx cn τ₀ m βFT) :
    NeedTRd F par' γ L e r T D S Rx cn τ₀ m βFT := by
  intro x hx u hu hux
  obtain ⟨E, j₀, hnh, hdx, hdy, htr⟩ := h x hx u hu hux
  refine ⟨E, j₀, fun _ => 0, βFT, hnh, ?_, htr, fun c _ => by simp⟩
  rw [hdx, hdy]
  simp

/-- **ROOT: `FrozenTR` at a constant floor from the defect form of the table need.** -/
theorem frozenTR_of_needD (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (βFT : coords e → ℝ) (h : NeedTRd F par' γ L e r T D S Rx cn τ₀ m βFT) :
    QRRR.FrozenTR F par' γ L e r T D S Rx cn τ₀ (fun _ => m) βFT := by
  intro x hx u hu hux
  obtain ⟨E, j₀, β0, βT, hj₀, hdef, ⟨wa, hwa, hI1, hsec⟩, hsum⟩ := h x hx u hu hux
  have hpos := fun j => highPos_eaU E m j
  have hY₀ : ¬ QUCore.HighPos
      (stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)) m (eaU E j₀) :=
    fun h' => hj₀ ((hpos j₀).1 h')
  rw [psiTR_eq, psiTR_eq, sum_filter_split _ _ j₀ hj₀, sum_filter_split _ _ (eaU E j₀) hY₀]
  -- the readers
  have hmove : ∀ j, (¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j ∧
        j ≠ j₀) →
      |dd ((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom (eaU E j)).op
          (labL r.2.2.1) (labL r.2.2.2) -
        dd ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).op
          (labL r.2.2.1) (labL r.2.2.2)| ≤
        ∑ c ∈ S, (if Blind2 E (labL r.2.2.1) (labL r.2.2.2) j then 0 else 2 * wa c j) *
          (|x c| * |u - 1|) := by
    intro j hj
    by_cases hb : Blind2 E (labL r.2.2.1) (labL r.2.2.2) j
    · refine (readMove_blind E _ _ j hb.1 hb.2).trans (le_of_eq ?_)
      simp [hb]
    · calc _ ≤ 2 * ‖((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom
              (eaU E j)).op -
            ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).op‖ := dd_sub_le _ _ _ _
        _ ≤ 2 * ∑ c ∈ S, wa c j * (|x c| * |u - 1|) :=
            mul_le_mul_of_nonneg_left (hI1 j hj.1 hj.2 hb) (by norm_num)
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp [hb, mul_assoc]
  have hb := sum_sel_sub_le (eaU E)
    (fun j => ¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j ∧ j ≠ j₀)
    (fun j => ¬ QUCore.HighPos
      (stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)) m j ∧ j ≠ eaU E j₀)
    (fun j => by rw [hpos j, (eaU E).injective.ne_iff])
    (labL r.2.2.1) (labL r.2.2.2) _ hmove
  have hsec' : ∀ c ∈ S, ∑ j ∈ Finset.univ.filter
      (fun j => ¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j ∧
        j ≠ j₀), (if Blind2 E (labL r.2.2.1) (labL r.2.2.2) j then 0 else 2 * wa c j) ≤ βT c := by
    intro c hc
    refine le_of_eq_of_le ?_ (hsec c hc)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h2 : Blind2 E (labL r.2.2.1) (labL r.2.2.2) j
    · simp only [h2, ↓reduceIte, not_true_eq_false, and_false, ite_self]
    · simp only [h2, ↓reduceIte, not_false_eq_true, and_true]
  have hr := rad_swap _ S (fun c j => if Blind2 E (labL r.2.2.1) (labL r.2.2.2) j then 0 else 2 * wa c j)
    βT x |u - 1| (abs_nonneg _) hsec'
  have hrd := le_trans hb (le_of_eq_of_le (by congr 1; ext; simp only [Finset.mem_filter]) hr)
  -- the defect
  have hd0 : ∑ c ∈ S, β0 c * (|x c| * |u - 1|) = (∑ c ∈ S, β0 c * |x c|) * |u - 1| := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  have htot : (∑ c ∈ S, β0 c * |x c|) * |u - 1| + (∑ c ∈ S, βT c * |x c|) * |u - 1| ≤
      (∑ c ∈ S, βFT c * |x c|) * |u - 1| := by
    rw [← add_mul, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun c hc => ?_) (abs_nonneg _)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hsum c hc) (abs_nonneg _)
  rw [hd0] at hdef
  have hsplit : ∀ a b c a' b' c' : ℝ, (a' + b' - c') - (a + b - c) = ((a' - c') - (a - c)) + (b' - b) := by
    intros
    ring
  rw [hsplit]
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add hdef ?_) htot)
  refine le_of_eq_of_le ?_ hrd
  congr 2 <;> congr 1 <;> ext <;> simp only [Finset.mem_filter]

end Defect

/-! ## 3. The table half from the frozen engine -/

section TR
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

variable (F par' γ L e) in
/-- **The core table exists at the row's clock** (base sample of every pair; any table mode): an atom whose
kind is a table of core `clip L (tB τ₀)`. -/
def CoreAtS (r : RowKey) (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∃ j₀ : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx,
      TabOf ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j₀) (clip L (tB τ₀))

variable (F par' γ L e) in
/-- **LEAF (the core defect).** For every pair, every correspondence and every table atom `j₀` of the core:
`read(j₀) − lamD` moves by at most `Σ_{c∈S} β0 c |x c| |u − 1|`. At a mode that writes the core's birth
canonically it holds with `β0 = 0` (`QRS4C.coreTab_two`); at tables off it is the difference between the
diagonal of the birth matrix at `y` in the frame frozen at `x` and its eigenvalues. -/
def CoreDefect (r : RowKey) (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (β0 : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∀ (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y)
      (j₀ : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx),
      TabOf ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j₀) (clip L (tB τ₀)) →
      |(dd ((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom (eaU E j₀)).op
            (labL r.2.2.1) (labL r.2.2.2) -
          QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) k τ₀) -
        (dd ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j₀).op
            (labL r.2.2.1) (labL r.2.2.2) -
          QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x k τ₀)| ≤
        ∑ c ∈ S, β0 c * (|x c| * |u - 1|)

variable (F par' γ L e) in
/-- **LEAF (the reader sector at the frozen bound).** For every pair, every correspondence, every table atom
`j₀` of the core and every coefficient family under the frozen bound `QFEcFrz.aBd` at the canonical ledger of
the pair at the row's clock (tables: their additive ledger entries; other atoms: their own envelopes), twice
the coefficients of the atoms that are not high positive, not `j₀` and not blind at both points sum, per
column, to at most `βT c`. -/
def TRSecL (r : RowKey) (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (W ε us : ℝ) (φ : coords e → Fin L → ℝ) (βT : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∀ (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y)
      (j₀ : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx)
      (ua : coords e → (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx → ℝ),
      TabOf ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j₀) (clip L (tB τ₀)) →
      (∀ c j, 0 ≤ ua c j) →
      (∀ c ∈ S, ∀ j, ua c j ≤ QFEcFrz.aBd W ε us φ
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        ((QFEcFrz.ledC (frzTwo F par' γ L e r cn (piM F par' γ L e r T Rx cn x x) x (dil S u x))
          W ε us φ).a (jOf F.par e)) c j) →
      ∀ c ∈ S, ∑ j ∈ Finset.univ.filter (fun j =>
          (¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j ∧ j ≠ j₀) ∧
            ¬ Blind2 E (labL r.2.2.1) (labL r.2.2.2) j), 2 * ua c j ≤ βT c

/-- **The table need (defect form) from the frozen engine**, the core table, the core defect and the reader
sector. -/
theorem needTRd_of_eng (n : ℕ) (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m : ℕ) {W ε us : ℝ} {φ : coords e → Fin L → ℝ}
    {β0 βT βFT : coords e → ℝ}
    (heng : EngTy F par' γ L e n r T D S Rx cn W ε us φ)
    (hcore : CoreAtS F par' γ L e r.1 T D S Rx cn τ₀)
    (hdef : CoreDefect F par' γ L e r.1 T D S Rx cn τ₀ β0)
    (hsec : TRSecL F par' γ L e r.1 T D S Rx cn τ₀ m W ε us φ βT)
    (hsum : ∀ c ∈ S, β0 c + βT c ≤ βFT c) :
    NeedTRd F par' γ L e r.1 T D S Rx cn τ₀ m βFT := by
  intro x hx u hu hux
  obtain ⟨pl, hout⟩ := heng x (dil S u x) ⟨hx, u, hu, rfl, hux⟩
  obtain ⟨E, hE⟩ := hout.1 _ le_rfl
  have hE' := QFEcFrz.inv_congr_dv (dv' := fun c => |x c| * |u - 1|)
    (fun c hc => QFEcFrzChk.abs_sub_dil S u x hc) hE
  obtain ⟨ua, -, -, hua, -, -, hI1, -, -, hI2, -, -, -, -, -⟩ := hE'
  obtain ⟨j₀, hj₀⟩ := hcore x hx u hu hux
  obtain ⟨ρ, hkind⟩ := tabOf_kind hj₀
  refine ⟨E, j₀, β0, βT, fun hp => QPD8c.not_table_of_highPos hp ⟨_, ρ, hkind⟩,
    hdef x hx u hu hux E j₀ hj₀, ⟨ua, hua, fun j _ _ _ => hI1 j, ?_⟩, hsum⟩
  exact hsec x hx u hu hux E j₀ ua hj₀ hua hI2

variable (F par' γ L e) in
/-- **LEAF (blindness of the low non-table atoms; W2 + `Tri`).** At every pair and every correspondence,
an atom that is neither a table nor high positive is blind at both points. -/
def LowBlind (r : RowKey) (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∀ (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y)
      (j : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx),
      ¬ ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).IsTable →
      ¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j →
      Blind2 E (labL r.2.2.1) (labL r.2.2.2) j

variable (F par' γ L e) in
/-- **LEAF (the reader tables' ledger; W5 at the additive ledger).** At every pair, every correspondence and
every table atom `j₀` of the core: twice the canonical ledger entries (at the row's clock) of the tables other
than `j₀` that are not blind at both points sum, per column, to at most `βT c`. -/
def ReaderLedg (r : RowKey) (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (W ε us : ℝ) (φ : coords e → Fin L → ℝ) (βT : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∀ (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y)
      (j₀ : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx),
      TabOf ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j₀) (clip L (tB τ₀)) →
      ∀ c ∈ S, ∑ j ∈ Finset.univ.filter (fun j =>
          (((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).IsTable ∧ j ≠ j₀) ∧
            ¬ Blind2 E (labL r.2.2.1) (labL r.2.2.2) j),
          2 * (QFEcFrz.ledC (frzTwo F par' γ L e r cn (piM F par' γ L e r T Rx cn x x) x (dil S u x))
            W ε us φ).a (jOf F.par e) c j ≤ βT c

/-- **The reader sector from blindness of the low non-table atoms and the reader tables' ledger.** -/
theorem trSecL_of_reader (r : RowKey) (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ) {W ε us : ℝ}
    {φ : coords e → Fin L → ℝ} {βT : coords e → ℝ}
    (hlow : LowBlind F par' γ L e r T D S Rx cn m)
    (hread : ReaderLedg F par' γ L e r T D S Rx cn τ₀ W ε us φ βT) :
    TRSecL F par' γ L e r T D S Rx cn τ₀ m W ε us φ βT := by
  intro x hx u hu hux E j₀ ua hj₀ hua henv c hc
  refine le_trans ?_ (hread x hx u hu hux E j₀ hj₀ c hc)
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hb : Blind2 E (labL r.2.2.1) (labL r.2.2.2) j
  · simp only [hb, not_true_eq_false, and_false, ↓reduceIte, le_refl]
  · by_cases h0 : j = j₀
    · simp only [h0, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, le_refl]
    · by_cases ht : ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).IsTable
      · have h1 : ¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j :=
          fun hp => QPD8c.not_table_of_highPos hp ht
        have h2 : ua c j ≤ (QFEcFrz.ledC
            (frzTwo F par' γ L e r cn (piM F par' γ L e r T Rx cn x x) x (dil S u x))
            W ε us φ).a (jOf F.par e) c j :=
          (henv c hc j).trans (le_of_eq (QFEcFrz.aBd_tab ht))
        have e1 : (¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j ∧
            j ≠ j₀) ∧ ¬ Blind2 E (labL r.2.2.1) (labL r.2.2.2) j := ⟨⟨h1, h0⟩, hb⟩
        have e2 : (((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).IsTable ∧
            j ≠ j₀) ∧ ¬ Blind2 E (labL r.2.2.1) (labL r.2.2.2) j := ⟨⟨ht, h0⟩, hb⟩
        split_ifs
        linarith
      · by_cases h1 : QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j
        · simp only [h1, ht, not_true_eq_false, false_and, ↓reduceIte, le_refl]
        · exact absurd (hlow x hx u hu hux E j ht h1) hb

end TR

/-! ## 4. Consumer checks -/

section Core
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **Consumer check (tables off, own provider, `D*`: the core-row disjunct of `QFTyITop.RadDLeaf`).**
`QFTyIAudit3.coreDisjunct_R3` with `hHP` replaced by the frozen engine `EngTy` and W3's interface `HPSecEnv`,
and `hTR` replaced by the frozen engine, the core table `CoreAtS`, the core defect `CoreDefect` and the
reader sector `TRSecL` (through `needTRd_of_eng`, `frozenTR_of_needD` and `QFTyICore.coreRowRad_F3''g`).
The two halves may use different envelope parameters. Every other input is `coreDisjunct_R3`'s, verbatim. -/
theorem coreDisjunct_R3_eng {P : DisorderLaw} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hneC : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hs : QFTyIR3.StripNeedC Crec P)
    (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))
    (T : Bix → Prop) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m : ℕ) (βF β₁ β0 βT βFT β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hTT : ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ j q', QUGCbStmt.Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q'))
    (hlam : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k τ₀)
    -- the high positive half from the frozen engine
    {We εe ue Cte : ℝ} {φe : coords e → Fin L → ℝ} (hWe : 0 ≤ We) (hεe : 0 ≤ εe)
    (hengHP : EngTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) We εe ue φe)
    (hsecHP : HPSecEnv (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) m We εe ue Cte φe βF)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    -- the table half from the frozen engine
    {Wt εt ut : ℝ} {φt : coords e → Fin L → ℝ}
    (hengTR : EngTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) Wt εt ut φt)
    (hcore : CoreAtS (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀)
    (hdef : CoreDefect (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ β0)
    (hsecTR : TRSecL (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ m Wt εt ut φt βT)
    (hsum : ∀ c ∈ M.S, β0 c + βT c ≤ βFT c)
    (hlamS : QRRR.LamSensHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ I d wL)
    (hwL : ∀ b ∈ I, 0 ≤ wL b)
    (hprod₂ : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c)
    (hclos₂ : ∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^
        ((QXFinal3.F3g Crec P QUConst.qStar).bp.κB * M.m)) :
    Nonempty (QCPair.CoreRowRad (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) :=
  ⟨QFTyICore.coreRowRad_F3''g M (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) T
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ (fun _ => m) βF β₁ βFT β₂
    hW hε hγ (hneC.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)) (QCDom.dStar_sub _ _ _ _ _ _ _) hk huv hBS huv'
    hTT (fun _ _ => ⟨_, QRS5.ownProv_local _ _, fun _ _ _ _ => rfl⟩)
    (QFTyIAudit1S5.hres_D8_F3g_closed P hγ (hneC.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _))
      (QCDom.dStar_sub _ _ _ _ _ _ _) M.S T hTT)
    (QFTyIR3b.hF_of_extC (QFTyIDr.extC_of_strip P hs) hγ hneC (QCDom.dStar_sub _ _ _ _ _ _ _))
    hlam
    (frozenHP_of_samp T _ M.S _ _ m βF
      (QFEcFrzChk.sampHP_of_eng n r T _ M.S _ _ m βF hWe hεe hengHP hsecHP))
    hinv hd hend hprod hclos
    (frozenTR_of_needD T _ M.S _ _ τ₀ m βFT
      (needTRd_of_eng n r T _ M.S _ _ τ₀ m hengTR hcore hdef hsecTR hsum))
    hlamS hwL hprod₂ hclos₂ β_nonneg budget⟩

end Core

end QFEtEng
