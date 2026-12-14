import imbrie.QRS4CStep
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.QRS4CInv
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvNF
import imbrie.QUNvRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QUP4Mat

/-! # QFEcFrz · the FROZEN statement of the two-sample engine (round four, track `engcore`)

QA workflow, round four, freeze call. Memo: `imbrie/QF_EC_freeze_r4.md`. New file; no existing file edited.
Consumer checks (Type I, geo) are in `imbrie/QFEcFrzChk.lean`.

**What is frozen.**
1. `Inv W ε us S φ dv σ tb e`: the two-sample per-item invariant of a correspondence `e : LocIso (UL L) Y Y'`.
   It is `QRS4C.SampInvE` with ONE change: clause (I2) of a TABLE atom reads a *table ledger*
   `tb : κ → Y.st.aIdx → ℝ` (a per-column bound carried with the state) instead of the closed form
   `W · Ct|core| · ε^{us · floor}`; non-table atoms and both kinds of records are verbatim (`aBd`).
   `inv_tbE_iff`: at the ledger `tbE W ε us Ct φ Y` (the closed form) it IS `SampInvE` (so the old statement is
   an instance).
2. D2 (where the items assigned to a new table are charged): they are charged to the new table's LEDGER
   ENTRY, additively: `ledgNext` (a carried table keeps its entry; a new table's entry is the sum of the bounds
   of the atoms assigned to it and of the envelopes of the pending records assigned to it). With it the
   assignment budget `Budget` holds with equality (`budget_ledgNext`, `carry_ledgNext`): no table constant,
   no core/cell alternative, no tiling case. The closed form `W · M · ε^{us · max(0, floor over the support)}`
   with the additive MASS `M` is a derived bound (`ledgNext_le_mass`, under the support inclusions `FloorIn`).
3. The canonical ledger of a two-run `ledC T W ε us φ` (zero at the start, `ledgPass` through a pass,
   `ledgNext` through a step with the exact stock `stockC`), and the leaves at it:
   `StepStmt` (generic step, equal rotations: PROVED, `step`), `Start`, `Pass`, `StepBase` (`rot`, `herm`,
   `herm'`), `AsgFin` (the assignment budget at the canonical ledger is finiteness of the assigned fibres:
   `stepFacts_ledC`).
4. The engine: `EngineStmt` (`EngIn → EngOut` for every two-run and every ledger: PROVED, `engine`),
   `engineC` (at the canonical ledger from `EngInC`), and the row-level conclusion both ends consume:
   `EngL ρ cn Pr S fr W ε us φ Λ` (any ledger selector) and `Eng ρ cn Pr S fr W ε us φ` (canonical ledger), on
   the all-frozen two-run `two ρ cn p x y` of a generic `QPFRow.FormalRow`.

**Not proved here (open leaves):** `Start`, `Pass` (the analytic core; NOT verified, see the memo for the
condition on `φ` under which it can hold), `rot` / `herm` / `herm'` at a given row, `AsgFin`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace QFEcFrz

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1RLDefs I1OpStep QUNear QUNv QUO2aRun QUO2a QUP4Mat QRS4C

variable {L : ℕ}

/-! ## 1. The invariant -/

/-- **The bound of an atom in clause (I2)**: a table reads its ledger entry `tb c j`; any other atom has the
envelope of `QRS4C.SampInvE` (its own weight and grade, the least value of the profile `φ c` on its support). -/
def aBd (W ε us : ℝ) {κ : Type} (φ : κ → Fin L → ℝ) (Y : GState L) (tb : κ → Y.st.aIdx → ℝ) (c : κ)
    (j : Y.st.aIdx) : ℝ :=
  if (Y.st.atom j).IsTable then tb c j
  else QPS2.env W ε us (Y.st.atom j).weight (Y.st.atom j).grade 0 (sFloor (φ c) (aSupp Y j))

theorem aBd_tab {W ε us : ℝ} {κ : Type} {φ : κ → Fin L → ℝ} {Y : GState L} {tb : κ → Y.st.aIdx → ℝ}
    {c : κ} {j : Y.st.aIdx} (h : (Y.st.atom j).IsTable) : aBd W ε us φ Y tb c j = tb c j := by
  simp only [aBd, h, ↓reduceIte]

theorem aBd_ntab {W ε us : ℝ} {κ : Type} {φ : κ → Fin L → ℝ} {Y : GState L} {tb : κ → Y.st.aIdx → ℝ}
    {c : κ} {j : Y.st.aIdx} (h : ¬ (Y.st.atom j).IsTable) :
    aBd W ε us φ Y tb c j =
      QPS2.env W ε us (Y.st.atom j).weight (Y.st.atom j).grade 0 (sFloor (φ c) (aSupp Y j)) := by
  simp only [aBd, h, ↓reduceIte]

/-- **FROZEN. The two-sample per-item invariant with a table ledger.** `QRS4C.SampInvE` verbatim, except
that (I2) of the atoms reads `aBd` (tables: the ledger `tb`). Columns `c ∈ S` of an arbitrary type `κ`, column
distances `dv`, profiles `φ`, envelope constants `W ε us`, sectors `σ`. -/
def Inv (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ : Sec)
    {Y Y' : GState L} (tb : κ → Y.st.aIdx → ℝ) (e : LocIso (UL L) Y Y') : Prop :=
  ∃ (ua : κ → Y.st.aIdx → ℝ) (uo : κ → Y.st.ord.idx → ℝ) (up : κ → PSub (UL L) Y → ℝ),
    (∀ c j, 0 ≤ ua c j) ∧ (∀ c i, 0 ≤ uo c i) ∧ (∀ c q, 0 ≤ up c q) ∧
    -- (I1)
    (∀ j, ‖(Y'.st.atom (eaU e j)).op - (Y.st.atom j).op‖ ≤ ∑ c ∈ S, ua c j * dv c) ∧
    (∀ i, ‖(Y'.st.ord.entry (eoU e i)).op - (Y.st.ord.entry i).op‖ ≤ ∑ c ∈ S, uo c i * dv c) ∧
    (∀ q, ‖(Y'.st.pend.entry (e.ep q).1).op - (Y.st.pend.entry q.1).op‖ ≤ ∑ c ∈ S, up c q * dv c) ∧
    -- (I2)
    (∀ c ∈ S, ∀ j, ua c j ≤ aBd W ε us φ Y tb c j) ∧
    (∀ c ∈ S, ∀ i, uo c i ≤ QPS2.env W ε us (Y.st.ord.entry i).weight (Y.st.ord.entry i).grade 0
      (φ c (Y.st.ord.entry i).anchor)) ∧
    (∀ c ∈ S, ∀ q, up c q ≤ QPS2.env W ε us (Y.st.pend.entry q.1).weight (Y.st.pend.entry q.1).grade 0
      (φ c (Y.st.pend.entry q.1).anchor)) ∧
    -- (I3)
    (∀ c ∈ S, ∑ j, ua c j ≤ σ.a) ∧
    (∀ c ∈ S, ∀ s : Finset Y.st.ord.idx, ∑ i ∈ s, uo c i ≤ σ.o) ∧
    (∀ c ∈ S, ∀ s : Finset (PSub (UL L) Y), ∑ q ∈ s, up c q ≤ σ.p)

/-- **The closed-form ledger of `QRS4C.SampInvE`**: every atom at the envelope with the weight `tW Ct`
(tables `Ct · |core|`). -/
def tbE (W ε us Ct : ℝ) {κ : Type} (φ : κ → Fin L → ℝ) (Y : GState L) : κ → Y.st.aIdx → ℝ := fun c j =>
  QPS2.env W ε us (tW Ct (Y.st.atom j)) (Y.st.atom j).grade 0 (sFloor (φ c) (aSupp Y j))

theorem tW_of_not_table {n : ℕ} (Ct : ℝ) {d : PX.Atom L n} (h : ¬ d.IsTable) : tW Ct d = d.weight := by
  cases hk : d.kind with
  | table K ρ => exact absurd ⟨K, ρ, hk⟩ h
  | _ => simp only [tW, hk]

theorem aBd_tbE (W ε us Ct : ℝ) {κ : Type} (φ : κ → Fin L → ℝ) (Y : GState L) (c : κ) (j : Y.st.aIdx) :
    aBd W ε us φ Y (tbE W ε us Ct φ Y) c j =
      QPS2.env W ε us (tW Ct (Y.st.atom j)) (Y.st.atom j).grade 0 (sFloor (φ c) (aSupp Y j)) := by
  by_cases ht : (Y.st.atom j).IsTable
  · rw [aBd_tab ht]
    rfl
  · rw [aBd_ntab ht, tW_of_not_table Ct ht]

/-- **The relation to `QRS4C.SampInvE`: it is the instance at the closed-form ledger `tbE`.** -/
theorem inv_tbE_iff {W ε us Ct : ℝ} {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ : Sec)
    {Y Y' : GState L} (e : LocIso (UL L) Y Y') :
    Inv W ε us S φ dv σ (tbE W ε us Ct φ Y) e ↔ SampInvE W ε us Ct S φ dv σ e := by
  constructor
  · rintro ⟨ua, uo, up, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨ua, uo, up, h1, h2, h3, h4, h5, h6,
      fun c hc j => (h7 c hc j).trans (le_of_eq (aBd_tbE W ε us Ct φ Y c j)), h8, h9, h10, h11, h12⟩
  · rintro ⟨ua, uo, up, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨ua, uo, up, h1, h2, h3, h4, h5, h6,
      fun c hc j => (h7 c hc j).trans (le_of_eq (aBd_tbE W ε us Ct φ Y c j).symm), h8, h9, h10, h11, h12⟩

/-- The invariant reads the column distances on `S` only. -/
theorem inv_congr_dv {W ε us : ℝ} {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv dv' : κ → ℝ}
    {σ : Sec} {Y Y' : GState L} {tb : κ → Y.st.aIdx → ℝ} {e : LocIso (UL L) Y Y'}
    (h : ∀ c ∈ S, dv c = dv' c) (hi : Inv W ε us S φ dv σ tb e) : Inv W ε us S φ dv' σ tb e := by
  obtain ⟨ua, uo, up, h1, h2, h3, h4, h5, h6, hrest⟩ := hi
  refine ⟨ua, uo, up, h1, h2, h3, fun j => (h4 j).trans (le_of_eq ?_),
    fun i => (h5 i).trans (le_of_eq ?_), fun q => (h6 q).trans (le_of_eq ?_), hrest⟩
  all_goals exact Finset.sum_congr rfl fun c hc => by rw [h c hc]

theorem aBd_nonneg {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) {κ : Type} (φ : κ → Fin L → ℝ) (Y : GState L)
    {tb : κ → Y.st.aIdx → ℝ} {c : κ} {j : Y.st.aIdx} (htb : (Y.st.atom j).IsTable → 0 ≤ tb c j) :
    0 ≤ aBd W ε us φ Y tb c j := by
  by_cases ht : (Y.st.atom j).IsTable
  · rw [aBd_tab ht]
    exact htb ht
  · rw [aBd_ntab ht]
    exact QPS2.env_nonneg hW hε _ _ _ _

/-- **Truth probe (equal samples): the invariant holds at the identity correspondence**, with zero
coefficients, for every ledger that is nonnegative on tables. -/
theorem inv_refl {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) {σ : Sec} (ha : 0 ≤ σ.a) (ho : 0 ≤ σ.o) (hp : 0 ≤ σ.p) (Y : GState L)
    (tb : κ → Y.st.aIdx → ℝ) (htb : ∀ c j, (Y.st.atom j).IsTable → 0 ≤ tb c j) :
    Inv W ε us S φ dv σ tb (LocIso.refl (UL L) Y) := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => le_rfl,
    fun _ _ => le_rfl, fun j => ?_, fun i => ?_, fun q => ?_,
    fun c _ j => aBd_nonneg hW hε φ Y (htb c j), fun _ _ _ => QPS2.env_nonneg hW hε _ _ _ _,
    fun _ _ _ => QPS2.env_nonneg hW hε _ _ _ _, fun _ _ => by simpa using ha,
    fun _ _ _ => by simpa using ho, fun _ _ _ => by simpa using hp⟩
  · show ‖(Y.st.atom j).op - (Y.st.atom j).op‖ ≤ _
    simp
  · show ‖(Y.st.ord.entry i).op - (Y.st.ord.entry i).op‖ ≤ _
    simp
  · show ‖(Y.st.pend.entry q.1).op - (Y.st.pend.entry q.1).op‖ ≤ _
    simp

/-! ## 2. One strong step: carried tables, the assignment budget, the additive ledger (D2) -/

section Step
variable (P : Params) (Z : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
  (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)

/-- **Carried tables keep their ledger entry** (an unassigned table of the state before the step, at the
state after it). -/
def Carry {κ : Type} (S : Finset κ) (tb : κ → Z.st.aIdx → ℝ)
    (tb' : κ → (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.aIdx → ℝ) : Prop :=
  ∀ c ∈ S, ∀ j : {j // (QUO2aRun.stepDataT P Z R' bs tr).asgA j = none},
    (Z.st.atom j.1).IsTable → tb c j.1 ≤ tb' c (Sum.inl j)

/-- **FROZEN LEAF (the assignment budget; D2).** Per new table `τ` and column `c ∈ S`: the bounds `aBd` of
the atoms assigned to `τ` (tables: their ledger entries) and the envelopes of a finite cover of the pending
records assigned to `τ` sum to at most the ledger entry of the new table. At the closed-form ledger `tbE`
this is the field `asg` of `QRS4C.SStepFacts`; at the additive ledger `ledgNext` it holds with equality. -/
def Budget (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (tb : κ → Z.st.aIdx → ℝ)
    (tb' : κ → (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.aIdx → ℝ) : Prop :=
  ∃ Sq : (QUO2aRun.stepDataT P Z R' bs tr).tIdx → Finset Z.st.pend.idx,
    (∀ τ q, (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ → q ∈ Sq τ) ∧
    ∀ τ : (QUO2aRun.stepDataT P Z R' bs tr).tIdx, ∀ c ∈ S,
      ∑ j ∈ Finset.univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ),
          aBd W ε us φ Z tb c j +
        ∑ q ∈ Sq τ, QPS2.env W ε us (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade 0
          (φ c (Z.st.pend.entry q).anchor) ≤
      tb' c (Sum.inr τ)

/-- **The additive ledger after a step (D2 settled).** A carried atom keeps its entry; the entry of a new
table is the sum of the bounds of the atoms assigned to it and of the envelopes of the pending records of
the cover `Sq`. -/
def ledgNext (W ε us : ℝ) {κ : Type} (φ : κ → Fin L → ℝ)
    (Sq : (QUO2aRun.stepDataT P Z R' bs tr).tIdx → Finset Z.st.pend.idx) (tb : κ → Z.st.aIdx → ℝ) :
    κ → (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.aIdx → ℝ := fun c x =>
  Sum.elim (fun j : {j // (QUO2aRun.stepDataT P Z R' bs tr).asgA j = none} => tb c j.1)
    (fun τ : (QUO2aRun.stepDataT P Z R' bs tr).tIdx =>
      ∑ j ∈ Finset.univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ),
          aBd W ε us φ Z tb c j +
        ∑ q ∈ Sq τ, QPS2.env W ε us (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade 0
          (φ c (Z.st.pend.entry q).anchor)) x

theorem carry_ledgNext (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (Sq : (QUO2aRun.stepDataT P Z R' bs tr).tIdx → Finset Z.st.pend.idx) (tb : κ → Z.st.aIdx → ℝ) :
    Carry P Z R' bs tr cn S tb (ledgNext P Z R' bs tr cn W ε us φ Sq tb) := fun _ _ _ _ => le_rfl

/-- **D2, one birth: at the additive ledger the assignment budget holds (with equality)**, for every state,
every birth list, every profile, as soon as `Sq` covers the assigned pending records. -/
theorem budget_ledgNext (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (Sq : (QUO2aRun.stepDataT P Z R' bs tr).tIdx → Finset Z.st.pend.idx)
    (hcov : ∀ τ q, (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ → q ∈ Sq τ)
    (tb : κ → Z.st.aIdx → ℝ) :
    Budget P Z R' bs tr cn W ε us S φ tb (ledgNext P Z R' bs tr cn W ε us φ Sq tb) :=
  ⟨Sq, hcov, fun _ _ _ => le_rfl⟩

theorem ledgNext_nonneg {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) {κ : Type} (φ : κ → Fin L → ℝ)
    (Sq : (QUO2aRun.stepDataT P Z R' bs tr).tIdx → Finset Z.st.pend.idx) (tb : κ → Z.st.aIdx → ℝ)
    (htb : ∀ c j, 0 ≤ tb c j) (c : κ)
    (x : (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.aIdx) :
    0 ≤ ledgNext P Z R' bs tr cn W ε us φ Sq tb c x := by
  rcases x with j | τ
  · exact htb c j.1
  · exact add_nonneg (Finset.sum_nonneg fun j _ => aBd_nonneg hW hε φ Z (fun _ => htb c j))
      (Finset.sum_nonneg fun q _ => QPS2.env_nonneg hW hε _ _ _ _)

/-- The pending records assigned to a new table form a finite set (true under `I1QPass.PendGF`:
`ImbrieClosure.LowGradePending.fibre_finite`). -/
def AsgFin : Prop :=
  ∀ τ : (QUO2aRun.stepDataT P Z R' bs tr).tIdx,
    {q : Z.st.pend.idx | (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ}.Finite

/-- **The exact stock**: the pending records assigned to `τ` (the empty set if there are infinitely many). -/
def stockC : (QUO2aRun.stepDataT P Z R' bs tr).tIdx → Finset Z.st.pend.idx := fun τ =>
  if h : {q : Z.st.pend.idx | (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ}.Finite then h.toFinset
  else ∅

theorem cover_stockC (h : AsgFin P Z R' bs tr) :
    ∀ τ q, (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ → q ∈ stockC P Z R' bs tr τ := by
  intro τ q hq
  unfold stockC
  rw [dite_eq_left_of_eq_true (eq_true (h τ))]
  exact (Set.Finite.mem_toFinset _).2 hq

theorem aBd_carry {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) {κ : Type}
    {S : Finset κ} (φ : κ → Fin L → ℝ) {tb : κ → Z.st.aIdx → ℝ}
    {tb' : κ → (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.aIdx → ℝ}
    (hC : Carry P Z R' bs tr cn S tb tb') {c : κ} (hc : c ∈ S)
    (j : {j // (QUO2aRun.stepDataT P Z R' bs tr).asgA j = none}) :
    aBd W ε us φ Z tb c j.1 ≤
      aBd W ε us φ (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) tb' c (Sum.inl j) := by
  have hs := aSupp_out_inl (P := P) (R' := R') (tr := tr) (cn := cn) j
  have hfl := sFloor_anti (φ c) hs.1 hs.2
  by_cases ht : (Z.st.atom j.1).IsTable
  · have ht' : ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.atom (Sum.inl j)).IsTable := ht
    rw [aBd_tab ht, aBd_tab ht']
    exact hC c hc j ht
  · have ht' : ¬ ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.atom (Sum.inl j)).IsTable := ht
    rw [aBd_ntab ht, aBd_ntab ht']
    exact env_anti hW hε hε1 hus _ _ hfl

/-! ### The closed form of an additive entry: mass times the floor factor -/

/-- The floor of a set is at most the profile at each of its sites. -/
theorem sFloor_le (ψ : Fin L → ℝ) {K : Finset (Fin L)} {x : Fin L} (hx : x ∈ K) : sFloor ψ K ≤ ψ x := by
  have hK : K.Nonempty := ⟨x, hx⟩
  unfold sFloor
  rw [dite_eq_left_of_eq_true (eq_true hK)]
  exact Finset.inf'_le ψ hx

/-- An item of any grade at a floor `f ≥ F` is under the grade-`0` envelope at the floor `F`, same weight,
same rate (no rate is lost). -/
theorem env_le_flat {W ε us α : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) (g : ℕ)
    {f F : ℝ} (hF : F ≤ f) : QPS2.env W ε us α g 0 f ≤ QPS2.env W ε us α 0 0 F := by
  unfold QPS2.env
  have h0 : (0 : ℝ) ≤ max (max (((0 : ℕ) : ℝ)) (((0 : ℕ) : ℝ))) F :=
    le_trans (by simp) (le_max_left _ _)
  have hmono : max (max (((0 : ℕ) : ℝ)) (((0 : ℕ) : ℝ))) F ≤ max (max ((g : ℕ) : ℝ) (((0 : ℕ) : ℝ))) f :=
    max_le_max (max_le_max (Nat.cast_le.2 (Nat.zero_le g)) le_rfl) hF
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' hε hε1 (mul_nonneg hus h0)
    (mul_le_mul_of_nonneg_left hmono hus)) (mul_nonneg hW (abs_nonneg _))

theorem env_lin (W ε us m F : ℝ) : QPS2.env W ε us m 0 0 F = |m| * QPS2.env W ε us 1 0 0 F := by
  unfold QPS2.env
  rw [abs_one]
  ring

/-- **The support inclusions of one step** (geometry of the assignment): every atom assigned to `τ` has a
nonempty support inside the new table's support, every pending record of the cover has its anchor there.
(Tables: `ImbrieClosure.WeightedTableCapacity.assigned_table_inside`; bare and positive atoms:
`I1TStep.StepH.A2`; pending anchors: NOT known.) -/
def FloorIn (Sq : (QUO2aRun.stepDataT P Z R' bs tr).tIdx → Finset Z.st.pend.idx) : Prop :=
  ∀ τ : (QUO2aRun.stepDataT P Z R' bs tr).tIdx,
    (∀ j, (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ →
      (aSupp Z j).Nonempty ∧
        aSupp Z j ⊆ aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inr τ)) ∧
    ∀ q ∈ Sq τ, (Z.st.pend.entry q).anchor ∈
      aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inr τ)

/-- **D2, closed form: an additive entry is at most `W · M · ε^{us · max(0, floor over the new support)}`
with the additive mass `M`** (the masses `m` of the assigned tables, the weights of the assigned bare and
positive atoms and of the cover's pending records), at the SAME rate `us`, under the support inclusions. -/
theorem ledgNext_le_mass {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) {κ : Type}
    (φ : κ → Fin L → ℝ) (Sq : (QUO2aRun.stepDataT P Z R' bs tr).tIdx → Finset Z.st.pend.idx)
    (tb : κ → Z.st.aIdx → ℝ) (m : Z.st.aIdx → ℝ) (c : κ)
    (hm : ∀ j, (Z.st.atom j).IsTable →
      tb c j ≤ QPS2.env W ε us (m j) 0 0 (sFloor (φ c) (aSupp Z j)))
    (hfl : FloorIn P Z R' bs tr cn Sq) (τ : (QUO2aRun.stepDataT P Z R' bs tr).tIdx) :
    ledgNext P Z R' bs tr cn W ε us φ Sq tb c (Sum.inr τ) ≤
      QPS2.env W ε us
        (∑ j ∈ Finset.univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ),
            (if (Z.st.atom j).IsTable then |m j| else |(Z.st.atom j).weight|) +
          ∑ q ∈ Sq τ, |(Z.st.pend.entry q).weight|) 0 0
        (sFloor (φ c) (aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inr τ))) := by
  obtain ⟨hfa, hfq⟩ := hfl τ
  have hE : 0 ≤ QPS2.env W ε us 1 0 0
      (sFloor (φ c) (aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inr τ))) :=
    QPS2.env_nonneg hW hε _ _ _ _
  have hatom : ∀ j, (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ →
      aBd W ε us φ Z tb c j ≤
        (if (Z.st.atom j).IsTable then |m j| else |(Z.st.atom j).weight|) *
          QPS2.env W ε us 1 0 0
            (sFloor (φ c) (aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inr τ))) := by
    intro j hj
    obtain ⟨hne, hsub⟩ := hfa j hj
    have hfloor := sFloor_anti (φ c) hsub (fun h0 => absurd h0 hne.ne_empty)
    by_cases ht : (Z.st.atom j).IsTable
    · rw [aBd_tab ht, ite_eq_left_of_eq_true _ _ (eq_true ht), ← env_lin]
      exact (hm j ht).trans (env_anti hW hε hε1 hus 0 0 hfloor)
    · rw [aBd_ntab ht, ite_eq_right_of_eq_false _ _ (eq_false ht), ← env_lin]
      exact env_le_flat hW hε hε1 hus _ hfloor
  have hpend : ∀ q ∈ Sq τ,
      QPS2.env W ε us (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade 0
          (φ c (Z.st.pend.entry q).anchor) ≤
        |(Z.st.pend.entry q).weight| * QPS2.env W ε us 1 0 0
          (sFloor (φ c) (aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) (Sum.inr τ))) := by
    intro q hq
    rw [← env_lin]
    exact env_le_flat hW hε hε1 hus _ (sFloor_le (φ c) (hfq q hq))
  have hM : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ),
        (if (Z.st.atom j).IsTable then |m j| else |(Z.st.atom j).weight|) +
      ∑ q ∈ Sq τ, |(Z.st.pend.entry q).weight| :=
    add_nonneg (Finset.sum_nonneg fun j _ => by split_ifs <;> exact abs_nonneg _)
      (Finset.sum_nonneg fun q _ => abs_nonneg _)
  rw [env_lin, abs_of_nonneg hM, add_mul, Finset.sum_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun j hj => hatom j (Finset.mem_filter.1 hj).2)
    (Finset.sum_le_sum hpend)

end Step

/-! ## 3. The generic step leaf (PROVED) -/

/-- **FROZEN LEAF (generic step; proved below, `step`).** The strong step with EQUAL rotations carries
`Inv` from a ledger `tb` to a ledger `tb'` under `Carry` and `Budget` (Hermitian canonical slices at both
states; sectors `σ' ≥ (σ.a + σ.p, σ.o + σ.p, σ.p)`; `0 ≤ W`, `0 ≤ ε ≤ 1`, `0 ≤ us`). -/
def StepStmt (L : ℕ) : Prop :=
  ∀ {Z Z' : GState L} {P P' : Params} (hm : I1QNat.SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
    (bs : List QUO2aRun.Trip) (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    (W ε us : ℝ) (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ σ' : Sec) (tb : κ → Z.st.aIdx → ℝ)
    (tb' : κ → (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.aIdx → ℝ),
    (∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ)
      ((QUO2aRun.stepDataT P Z R' bs tr).Atab τ) c).IsHermitian) →
    (∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ)
      ((QUO2aRun.stepDataT P' Z' R' bs tr).Atab τ) c).IsHermitian) →
    Carry P Z R' bs tr cn S tb tb' → Budget P Z R' bs tr cn W ε us S φ tb tb' →
    σ.a + σ.p ≤ σ'.a → σ.o + σ.p ≤ σ'.o → σ.p ≤ σ'.p →
    Inv W ε us S φ dv σ tb e → Inv W ε us S φ dv σ' tb' (stepIsoU hm e hne hne' R' bs tr tr cn)

/-- **The generic step leaf holds** (port of `QRS4C.sampStepLemmaW` / `QFEcScopeChk.engStep` to a table
ledger: the new table's coefficient is the sum of the assigned coefficients, bounded by `Budget`; carried
tables by `Carry`; carried bare and positive atoms by the monotonicity of the envelope in the floor). -/
theorem step : StepStmt L := by
  intro Z Z' P P' hm e hne hne' R' bs tr cn W ε us hW hε hε1 hus κ S φ dv σ σ' tb tb' hH hH' hCarry hAsg
    h1 h2 h3 hinv
  obtain ⟨ua, uo, up, hua, huo, hup, hI1a, hI1o, hI1p, hI2a, hI2o, hI2p, hI3a, hI3o, hI3p⟩ := hinv
  obtain ⟨Sq, hSa, hSb⟩ := hAsg
  classical
  let pq : Z.st.pend.idx → PSub (UL L) Z := fun q => ⟨q, Finset.subset_univ _, hne q⟩
  obtain ⟨A, hAm⟩ : ∃ A : (QUO2aRun.stepDataT P Z R' bs tr).tIdx → Finset Z.st.pend.idx,
      ∀ τ q, q ∈ A τ ↔ q ∈ Sq τ ∧ (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ :=
    ⟨fun τ => @Finset.filter _ (fun q => (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ)
      (fun _ => Classical.propDecidable _) (Sq τ), fun τ q => by simp⟩
  have hA : ∀ (τ : (QUO2aRun.stepDataT P Z R' bs tr).tIdx) q,
      (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ → q ∈ A τ :=
    fun τ q h => (hAm τ q).2 ⟨hSa τ q h, h⟩
  have hT0 := QUNv.tall_common (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs tr
  have hT : ((QUO2aRun.stepDataT P' Z' R' bs tr).Tall : Op L) =
      ((QUO2aRun.stepDataT P Z R' bs tr).Tall : Op L) :=
    sub_eq_zero.1 (norm_le_zero_iff.1 hT0)
  have key := QUNv.step_item hm e hne hne' R' bs tr tr cn
    (ηa := fun j => ∑ c ∈ S, ua c j * dv c) hI1a
    (ηp := fun q => ∑ c ∈ S, up c (pq q) * dv c) (fun q => hI1p (pq q)) hH hH' A hA
    (δT := 0) (QUNv.tall_common (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs tr)
    (κo := fun i => ∑ c ∈ S, uo c i * dv c)
    (fun i => by
      rw [hT]
      exact (conj_sub_le (Subtype.prop _) _ _).trans (hI1o i))
    (κp := fun q => ∑ c ∈ S, up c (pq q) * dv c)
    (fun q => by
      rw [hT]
      exact (conj_sub_le (Subtype.prop _) _ _).trans (hI1p (pq q)))
  have hAsub : ∀ τ, A τ ⊆ Sq τ := fun τ q hq => ((hAm τ q).1 hq).1
  have hAasg : ∀ τ q, q ∈ A τ → (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ :=
    fun τ q hq => ((hAm τ q).1 hq).2
  refine ⟨fun c x => Sum.elim (fun j => ua c j.1)
      (fun τ => (∑ j, if (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ then ua c j else 0) +
        ∑ q ∈ A τ, up c (pq q)) x,
    fun c x => Sum.elim (fun i => uo c i) (fun q => up c (pq q.1)) x,
    fun c s => up c (pq s.1.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ua' ≥ 0
    intro c x
    rcases x with j | τ
    · exact hua c j.1
    · exact add_nonneg (Finset.sum_nonneg fun j _ => by split_ifs; exacts [hua c j, le_rfl])
        (Finset.sum_nonneg fun q _ => hup c _)
  · intro c x
    rcases x with i | q
    · exact huo c i
    · exact hup c _
  · intro c s
    exact hup c _
  · -- (I1) atoms
    rintro (j | τ)
    · have h := key.atom ⟨Sum.inl j, Finset.subset_univ _⟩
      simp only [sub_zero] at h
      exact h
    · have h := key.atom ⟨Sum.inr τ, Finset.subset_univ _⟩
      simp only [sub_zero] at h
      refine h.trans (le_of_eq ?_)
      show QUNv.tabB P Z R' bs tr cn _ _ A 0 τ = _
      unfold QUNv.tabB QUNv.asgB
      simp only [mul_zero, ite_self, add_zero]
      show _ = ∑ c ∈ S, ((∑ j, if (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ then ua c j else 0) +
        ∑ q ∈ A τ, up c (pq q)) * dv c
      rw [Finset.sum_congr rfl fun c _ => add_mul _ _ _, Finset.sum_add_distrib]
      congr 1
      · exact ite_sum_comm S _ _ _ (fun c j => ua c j) dv
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
  · -- (I1) ord
    rintro (i | q)
    · have h := key.ord ⟨Sum.inl i, Finset.subset_univ _⟩
      exact h
    · have h := key.ord ⟨Sum.inr q, Finset.subset_univ _⟩
      exact h
  · -- (I1) pend
    intro s
    exact key.pend s
  · -- (I2) atoms
    intro c hc x
    rcases x with j | τ
    · exact (hI2a c hc j.1).trans (aBd_carry P Z R' bs tr cn hW hε hε1 hus φ hCarry hc j)
    · have hSb' := hSb τ c hc
      have htab : ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.atom (Sum.inr τ)).IsTable :=
        ⟨_, _, (out_inr_kind (P := P) (Z := Z) (R' := R') (bs := bs) (tr := tr) cn τ).1⟩
      show (∑ j, if (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ then ua c j else 0) +
        ∑ q ∈ A τ, up c (pq q) ≤
          aBd W ε us φ (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn) tb' c (Sum.inr τ)
      rw [aBd_tab htab]
      refine le_trans ?_ hSb'
      refine add_le_add ?_ ?_
      · have e1 : (∑ j, if (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ then ua c j else 0) =
            ∑ j ∈ Finset.univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ),
              ua c j := (Finset.sum_filter _ _).symm
        exact (le_of_eq e1).trans (Finset.sum_le_sum fun j _ => hI2a c hc j)
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (hAsub τ) fun q _ _ => hup c (pq q)) ?_
        exact Finset.sum_le_sum fun q _ => hI2p c hc (pq q)
  · -- (I2) ord
    intro c hc x
    rcases x with i | q
    · exact hI2o c hc i
    · exact hI2p c hc (pq q.1)
  · -- (I2) pend
    intro c hc s
    exact hI2p c hc (pq s.1.1)
  · -- (I3) atoms
    intro c hc
    have hApend : ∑ τ, ∑ q ∈ A τ, up c (pq q) ≤ σ.p := by
      have hdisj : ((Finset.univ : Finset (QUO2aRun.stepDataT P Z R' bs tr).tIdx) : Set _).PairwiseDisjoint A := by
        intro τ1 _ τ2 _ hne
        refine Finset.disjoint_left.2 fun q h1 h2 => hne ?_
        exact Option.some_injective _ ((hAasg τ1 q h1).symm.trans (hAasg τ2 q h2))
      rw [← Finset.sum_biUnion hdisj]
      have hinj : Function.Injective pq := fun a b hab => congrArg Subtype.val hab
      rw [← Finset.sum_image (f := up c) (g := pq) (fun a _ b _ hab => hinj hab)]
      exact hI3p c hc _
    refine le_trans ((Fintype.sum_sum_type _).trans_le ?_)
      (le_trans (add_le_add (hI3a c hc) hApend) h1)
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine le_of_eq ?_
    rw [Finset.sum_add_distrib, ← add_assoc, QUNv.sum_asg (QUO2aRun.stepDataT P Z R' bs tr).asgA (ua c)]
    rfl
  · -- (I3) ord
    intro c hc s
    have hinj : Function.Injective pq := fun a b hab => congrArg Subtype.val hab
    exact le_trans (sum_sumElim_le (uo c) (fun q => up c (pq q.1)) s _ _ (hI3o c hc)
      (fun t => sum_le_of_inj (up c) (fun q => pq q.1) (fun a b hab => Subtype.ext (hinj hab)) t _
        (hI3p c hc))) h2
  · -- (I3) pend
    intro c hc s
    have hinj : Function.Injective pq := fun a b hab => congrArg Subtype.val hab
    exact le_trans (sum_le_of_inj (up c) (fun q => pq q.1.1)
      (fun a b hab => Subtype.ext (Subtype.ext (hinj hab))) s _ (hI3p c hc)) h3

/-! ## 4. The engine on a two-run -/

/-- **A table ledger of a two-run**: a per-column bound for the atoms of the first run's state before the
pass of every clock (`a j`) and after it (`z j`). Only the entries of tables are read. -/
structure TLedg (T : TwoRun L) (κ : Type) where
  a : ∀ j : ℕ, κ → (T.rA j).Y.st.aIdx → ℝ
  z : ∀ j : ℕ, κ → (T.zA j).st.aIdx → ℝ

/-- The ledger given by a book on states (for instance the closed form `tbE W ε us Ct φ`). -/
def TLedg.ofBook (T : TwoRun L) {κ : Type} (b : ∀ Y : GState L, κ → Y.st.aIdx → ℝ) : TLedg T κ :=
  ⟨fun j => b (T.rA j).Y, fun j => b (T.zA j)⟩

/-- **The ledger after a completed pass**: an old atom keeps its entry (tables are carried by the pass), a
promoted atom (never a table) gets `0`. -/
def ledgPass {P : Params} {Y : GState L} (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop) {κ : Type}
    (tb : κ → Y.st.aIdx → ℝ) : κ → (PX.FC.cpassC P Y π lng).st.aIdx → ℝ := fun c x =>
  Sum.elim (tb c) (fun _ => (0 : ℝ)) (x : Y.st.aIdx ⊕ {i // i ∈ PX.FC.short P Y.st π lng})

theorem ledgPass_nonneg {P : Params} {Y : GState L} (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    {κ : Type} (tb : κ → Y.st.aIdx → ℝ) (htb : ∀ c j, 0 ≤ tb c j) (c : κ)
    (x : (PX.FC.cpassC P Y π lng).st.aIdx) : 0 ≤ ledgPass (P := P) π lng tb c x := by
  rcases x with j | i
  · exact htb c j
  · exact le_rfl

section Run
variable (T : TwoRun L)

/-- **FROZEN LEAF (the base step facts of one clock)**: equal rotations in the two runs, Hermitian slices
of the canonical tables at both states (`QRS4C.SStepFacts` without `asg`). -/
structure StepBase (j : ℕ) : Prop where
  rot : T.tB j = T.tA j
  herm : ∀ τ : TIx L (T.bs j), T.cnj j τ = true → ∀ c, (BHFibers.slice
    ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCore τ)
    ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).Atab τ) c).IsHermitian
  herm' : ∀ τ : TIx L (T.bs j), T.cnj j τ = true → ∀ c, (BHFibers.slice
    ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCore τ)
    ((QUO2aRun.stepDataT T.W'.P (T.zB j) (T.reg j) (T.bs j) (T.tA j)).Atab τ) c).IsHermitian

/-- **The step facts of one clock at a ledger**: the base facts, carried tables, the assignment budget. -/
structure StepFacts {κ : Type} (W ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (Λ : TLedg T κ) (j : ℕ) :
    Prop where
  base : StepBase T j
  carry : Carry T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) S (Λ.z j) (Λ.a (j + 1))
  budget : Budget T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) W ε us S φ (Λ.z j) (Λ.a (j + 1))

/-- **FROZEN LEAF (start)**: the two starts correspond within the invariant. -/
def Start (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ0 : Sec)
    (Λ : TLedg T κ) : Prop :=
  ∃ e0 : LocIso (UL L) (T.rA 0).Y (T.rB 0).Y, Inv W ε us S φ dv σ0 (Λ.a 0) e0

/-- **FROZEN LEAF (the pass; the analytic core; any providers, the pass does not read the rotations of its
own clock)**: at every clock `< N` the completed pass carries the invariant from the plan's budget before
the pass to its budget after it, from the ledger `Λ.a j` to the ledger `Λ.z j`. -/
def Pass {N : ℕ} (ok : T.OK N) (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (pl : SPlan) (Λ : TLedg T κ) : Prop :=
  ∀ j (hj : j < N) (e1 : LocIso (UL L) (T.rA j).Y (T.rB j).Y),
    Inv W ε us S φ dv (pl.σ j) (Λ.a j) e1 →
    Inv W ε us S φ dv (pl.σP j) (Λ.z j) (passIsoN (TwoRun.ctx ok j hj e1) (T.πA j) (T.πB j))

/-- **FROZEN (the run-level conclusion both ends consume)**: the invariant BEFORE the pass of every clock
`≤ N` and AFTER the pass of every clock `< N` (the states the birth matrices are read at). -/
def EngOut (N : ℕ) (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan)
    (Λ : TLedg T κ) : Prop :=
  (∀ j, j ≤ N → ∃ e : LocIso (UL L) (T.rA j).Y (T.rB j).Y, Inv W ε us S φ dv (pl.σ j) (Λ.a j) e) ∧
  ∀ j, j < N → ∃ e1 : LocIso (UL L) (T.zA j) (T.zB j), Inv W ε us S φ dv (pl.σP j) (Λ.z j) e1

/-- **The leaves of a two-run at a ledger**: `OK`, the plan arithmetic, start, pass, step facts. -/
def EngIn (N : ℕ) (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan)
    (Λ : TLedg T κ) : Prop :=
  ∃ ok : T.OK N, pl.Step N ∧ Start T W ε us S φ dv (pl.σ 0) Λ ∧ Pass T ok W ε us S φ dv pl Λ ∧
    ∀ j, j < N → StepFacts T W ε us S φ Λ j

end Run

/-- **FROZEN (the engine statement; proved below, `engine`)**: for every two-run, horizon, constants with
`0 ≤ W`, `0 ≤ ε ≤ 1`, `0 ≤ us`, columns, profiles, distances, plan and ledger, the leaves give the invariant
at every clock, before and after the pass. -/
def EngineStmt (L : ℕ) : Prop :=
  ∀ (T : TwoRun L) (N : ℕ) (W ε us : ℝ), 0 ≤ W → 0 ≤ ε → ε ≤ 1 → 0 ≤ us → ∀ {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) (Λ : TLedg T κ),
    EngIn T N W ε us S φ dv pl Λ → EngOut T N W ε us S φ dv pl Λ

/-- **The engine statement holds** (the clock induction of `QUNv.TwoRun.run_inv`, redone with the ledger of
each clock; the step is `step`). -/
theorem engine : EngineStmt L := by
  intro T N W ε us hW hε hε1 hus κ S φ dv pl Λ hin
  obtain ⟨ok, har, ⟨e0, h0⟩, hp, hf⟩ := hin
  have hrun : ∀ j, j ≤ N → ∃ e : LocIso (UL L) (T.rA j).Y (T.rB j).Y,
      Inv W ε us S φ dv (pl.σ j) (Λ.a j) e ∧ (T.rB j).F = (T.rA j).F := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨e0, h0, rfl⟩
    | succ j ih =>
      intro hjN
      have hj : j < N := Nat.lt_of_succ_le hjN
      obtain ⟨e, he, hF⟩ := ih hj.le
      have hk : (T.rB j).Y.st.k = (T.rA j).Y.st.k := e.k_eq
      have hR : cc (commitBs (cfg T.W'.par (T.rB j).Y.st.k) (T.rB j).F (T.bs j)) = T.reg j := by
        rw [T.hpar, hk, hF]
      have hfj := hf j hj
      obtain ⟨g1, g2, g3⟩ := har j hj
      have h2 : ∀ tb : Fin (T.bs j).length → unitaryGroup (Config L) ℂ, tb = T.tA j →
          Inv W ε us S φ dv (pl.σ (j + 1)) (Λ.a (j + 1))
            (stepIsoU T.hm (passIsoN (TwoRun.ctx ok j hj e) (T.πA j) (T.πB j)) (ok.nePA j hj)
              (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) tb (T.cnj j)) := by
        rintro _ rfl
        exact step T.hm _ (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) W ε us
          hW hε hε1 hus S φ dv (pl.σP j) (pl.σ (j + 1)) (Λ.z j) (Λ.a (j + 1)) hfj.base.herm
          hfj.base.herm' hfj.carry hfj.budget g1 g2 g3 (hp j hj e he)
      have key : ∀ RB : PP.Reg, RB = T.reg j →
          ∃ e' : LocIso (UL L) (T.rA (j + 1)).Y
            (QUO2aRun.outR (QUO2aRun.stepDataT T.W'.P (T.zB j) RB (T.bs j) (T.tB j)) (T.cnj j)),
            Inv W ε us S φ dv (pl.σ (j + 1)) (Λ.a (j + 1)) e' := by
        rintro _ rfl
        exact ⟨_, h2 _ hfj.base.rot⟩
      obtain ⟨e', he'⟩ := key _ hR
      exact ⟨e', he', hR⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨e, he, -⟩ := hrun j hj
    exact ⟨e, he⟩
  · obtain ⟨e, he, -⟩ := hrun j hj.le
    exact ⟨passIsoN (TwoRun.ctx ok j hj e) (T.πA j) (T.πB j), hp j hj e he⟩

/-! ## 5. The canonical (additive) ledger of a two-run -/

/-- **The canonical ledger before the pass of each clock**: `0` at the start; through a clock, `ledgPass`
then `ledgNext` with the exact stock. -/
def ledA (T : TwoRun L) {κ : Type} (W ε us : ℝ) (φ : κ → Fin L → ℝ) :
    ∀ j : ℕ, κ → (T.rA j).Y.st.aIdx → ℝ
  | 0 => fun _ _ => 0
  | j + 1 => ledgNext T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) W ε us φ
      (stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j))
      (ledgPass (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st) (ledA T W ε us φ j))

/-- **FROZEN. The canonical table ledger of a two-run** (determined by the first run and `W ε us φ`). -/
def ledC (T : TwoRun L) {κ : Type} (W ε us : ℝ) (φ : κ → Fin L → ℝ) : TLedg T κ :=
  ⟨ledA T W ε us φ, fun j =>
    ledgPass (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st) (ledA T W ε us φ j)⟩

theorem ledA_nonneg (T : TwoRun L) {κ : Type} {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (φ : κ → Fin L → ℝ) : ∀ (j : ℕ) (c : κ) (x : (T.rA j).Y.st.aIdx), 0 ≤ ledA T W ε us φ j c x
  | 0 => fun _ _ => le_rfl
  | j + 1 => fun c x =>
      ledgNext_nonneg T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) hW hε φ _ _
        (ledgPass_nonneg (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st) _
          (ledA_nonneg T hW hε φ j)) c x

/-- **D2 settled on a run: at the canonical ledger the step facts of a clock are the base facts and the
finiteness of the assigned fibres** (the budget holds with equality). -/
theorem stepFacts_ledC (T : TwoRun L) {κ : Type} (W ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (j : ℕ)
    (hb : StepBase T j) (hfin : AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)) :
    StepFacts T W ε us S φ (ledC T W ε us φ) j :=
  ⟨hb, carry_ledgNext T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) W ε us S φ _ _,
    budget_ledgNext T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) W ε us S φ _
      (cover_stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) hfin) _⟩

/-- **FROZEN (the leaves at the canonical ledger)**: `OK`, the plan arithmetic, `Start`, `Pass`, and per
clock `StepBase` and `AsgFin`. -/
def EngInC (T : TwoRun L) (N : ℕ) (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (pl : SPlan) : Prop :=
  ∃ ok : T.OK N, pl.Step N ∧ Start T W ε us S φ dv (pl.σ 0) (ledC T W ε us φ) ∧
    Pass T ok W ε us S φ dv pl (ledC T W ε us φ) ∧
    ∀ j, j < N → StepBase T j ∧ AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)

/-- **The engine at the canonical ledger**: no assignment budget is left among the leaves. -/
theorem engineC (T : TwoRun L) (N : ℕ) {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan)
    (h : EngInC T N W ε us S φ dv pl) : EngOut T N W ε us S φ dv pl (ledC T W ε us φ) := by
  obtain ⟨ok, har, hst, hp, hf⟩ := h
  exact engine T N W ε us hW hε hε1 hus S φ dv pl _
    ⟨ok, har, hst, hp, fun j hj => stepFacts_ledC T W ε us S φ j (hf j hj).1 (hf j hj).2⟩

/-! ## 6. The row level: the all-frozen pair of a generic formal row -/

section Row
variable (ρ : QPFRow.FormalRow)

/-- **The two all-frozen runs of a pair at a generic formal row** (every birth frozen at `p`, table modes
`cn`, samples `x`, `y`). At a Type I row it is `QRS4C.frzTwo`, and it is `QFEgNeed.frzTwoG`
(`QFEcFrzChk.two_rowI`, `two_eq_frzTwoG`, both `rfl`). -/
def two (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) : TwoRun ρ.L where
  par := ρ.par'
  par' := ρ.par'
  W := QPFRow.W ρ x
  W' := QPFRow.W ρ y
  R := frzProv p
  R1 := frzProv p
  cn := cn
  ω := ρ.emb x
  ω' := ρ.emb y
  o := 0
  o' := 0
  Y0 := QPFRow.start ρ x
  Y0' := QPFRow.start ρ y
  F0 := I1Geom.reg0
  H := ρ.hist
  hm := I1QLegal.sameMeta_withRq _ _ _ _ _
  hpar := rfl

/-- Equal rotation tuples at every clock (the frozen frames do not read the state). -/
theorem two_rot (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) (j : ℕ) :
    (two ρ cn p x y).tB j = (two ρ cn p x y).tA j := by
  funext i
  show p (j, _) = p (j, _)
  rfl

/-- **FROZEN (row level, any ledger selector).** On a pair set `Pr`, at frames `fr x` that depend on the
base point only, with `W ε us` and `φ` fixed before the pair: the engine's output for the all-frozen pair up
to the row's clock, at column distances `|x k − y k|`, at the ledger `Λ x y`. -/
def EngL (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (W ε us : ℝ) (φ : ρ.κ → Fin ρ.L → ℝ)
    (Λ : ∀ x y, TLedg (two ρ cn (fr x) x y) ρ.κ) : Prop :=
  ∀ x y, Pr x y → ∃ pl : SPlan,
    EngOut (two ρ cn (fr x) x y) ρ.clock W ε us S φ (fun k => |x k - y k|) pl (Λ x y)

/-- **FROZEN (row level, the statement of record): the engine at the canonical ledger.** -/
def Eng (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (W ε us : ℝ) (φ : ρ.κ → Fin ρ.L → ℝ) : Prop :=
  EngL ρ cn Pr S fr W ε us φ (fun x y => ledC (two ρ cn (fr x) x y) W ε us φ)

/-- **FROZEN (row level, the leaves of record)**: at every pair a plan with the leaves of the canonical
ledger. (`rot` of `StepBase` holds by `two_rot`.) -/
def EngLeaves (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (W ε us : ℝ) (φ : ρ.κ → Fin ρ.L → ℝ) : Prop :=
  ∀ x y, Pr x y → ∃ pl : SPlan,
    EngInC (two ρ cn (fr x) x y) ρ.clock W ε us S φ (fun k => |x k - y k|) pl

/-- **The row-level engine from its leaves.** -/
theorem eng_of_leaves {cn : TabMode} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}
    {fr : (ρ.κ → ℝ) → Bix → Frm ρ.L} {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    {φ : ρ.κ → Fin ρ.L → ℝ} (h : EngLeaves ρ cn Pr S fr W ε us φ) : Eng ρ cn Pr S fr W ε us φ := by
  intro x y hxy
  obtain ⟨pl, hpl⟩ := h x y hxy
  exact ⟨pl, engineC _ _ hW hε hε1 hus S φ _ pl hpl⟩

/-- **Truth probe (the diagonal `y = x`, every clock, every birth): the frozen conclusion holds at the
canonical ledger**, with the identity correspondences and zero coefficients, for every plan with nonnegative
budgets. (Non-vacuity of `EngOut`; it does not test the pass leaf.) -/
theorem engOut_diag (cn : TabMode) (p : Bix → Frm ρ.L) (x : ρ.κ → ℝ) {W ε us : ℝ} (hW : 0 ≤ W)
    (hε : 0 ≤ ε) (S : Finset ρ.κ) (φ : ρ.κ → Fin ρ.L → ℝ) (dv : ρ.κ → ℝ) (pl : SPlan) (N : ℕ)
    (hσ : ∀ j, 0 ≤ (pl.σ j).a ∧ 0 ≤ (pl.σ j).o ∧ 0 ≤ (pl.σ j).p)
    (hσP : ∀ j, 0 ≤ (pl.σP j).a ∧ 0 ≤ (pl.σP j).o ∧ 0 ≤ (pl.σP j).p) :
    EngOut (two ρ cn p x x) N W ε us S φ dv pl (ledC (two ρ cn p x x) W ε us φ) := by
  refine ⟨fun j _ => ⟨LocIso.refl (UL ρ.L) ((two ρ cn p x x).rA j).Y, ?_⟩,
    fun j _ => ⟨LocIso.refl (UL ρ.L) ((two ρ cn p x x).zA j), ?_⟩⟩
  · exact inv_refl hW hε S φ dv (hσ j).1 (hσ j).2.1 (hσ j).2.2 _ _
      (fun c i _ => ledA_nonneg (two ρ cn p x x) hW hε φ j c i)
  · exact inv_refl hW hε S φ dv (hσP j).1 (hσP j).2.1 (hσP j).2.2 _ _
      (fun c i _ => ledgPass_nonneg (P := (two ρ cn p x x).W.P) ((two ρ cn p x x).πA j)
        (I1JPass.IsLongF (two ρ cn p x x).W.P ((two ρ cn p x x).rA j).Y.st) _
        (ledA_nonneg (two ρ cn p x x) hW hε φ j) c i)

end Row

end QFEcFrz
