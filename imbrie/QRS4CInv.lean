import imbrie.QRS4C
import imbrie.QUZxRost
import imbrie.QUNvRun
import imbrie.QRS4CRead
import imbrie.I1OpStep
import imbrie.I1QRel
import imbrie.I1RLDefs
import imbrie.I1ZDefs
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QUCoreStep
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvNF
import imbrie.QUO2aRun

/-! # QRS4CInv · W1: the skeleton of the all-frozen run is sample-free; the two-sample item invariant

Work order `imbrie/QRS4C_workorder.md` W1, log `imbrie/QR_S4C_log.md` (section W1). New file.

**§1. H2 (skeleton).** For ANY frames `p`, table modes `cn` and inputs `x, x'`, the all-frozen row states
`stF … cn x p` and `stF … cn x' p` are renamings of each other (`I1QRel.RIso`: all four index types, kinds
with the table budget erased, bookings, grades, anchors, weights, `N⁺`, `N^R`, origins) — **`rIso_stF`**.
Route: a provider run is a renaming of its formal run (`QRS5Z.sameRoster_runR`), the formal runs at two
samples are renamings (`QUZx.sameRoster_fZ`, Lemma R (i) with (f3) from the sample-free start). The only
value-dependent branch of the pass (`FC.seeds`, `R ≠ 0`: `RWord` vs `ZWord`) changes index types, not the
roster. Hypothesis `FC.LegalRunHyp`, available at `F3 P q` (`QXFinal.legal_X`): **`rIso_stF_F3`**.

**§2. The atom bijection of the leaves.** `eaF := (rIso_stF …).ea : aIdx ≃ aIdx` preserves `HighPos m`
(**`highPos_ea`**) and table-ness with the core (**`tab_ea`**); it maps the core table to the core table when
the core table is the unique table atom of its core (**`ea_coreTab`**, hypothesis `TabUniq`).

**§3. `SampInvE`** (frozen statement of W1: per-column coefficients, (I1) norm moves, (I2) envelope with a
spatial floor, (I3) sectors). **§4. `sampInv_run`**: the clock induction (proved; `QUNv.TwoRun.run_inv`) from
the start, the pass leaf and the generic step leaf `SampStepLemma`. **§5.** the all-frozen pair as a two-run
(`frzTwo`), its leaves `SampStart`, `SampPass`, `SampIn`, **`sampInv_row`**, and the bridge
**`sampHP_of_inv`**: `SampHP` from W1 + W2 (`readMove_of_inv`, `readMove_blind`) + W3's interface
`HPSecEnv`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW QPRun QPT1Def

namespace QRS4C
open QPT1Price QPRLT1 QUO2aRun I1OpStep QUCore I1QRel I1ZDefs

/-! ## 1. H2: the skeleton of the all-frozen run does not depend on the sample -/

section Skel
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

/-- **A provider run at the input `x` is a renaming of the formal run at `x`** (any provider, any modes,
every clock). -/
theorem sameRoster_runR_fZ {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (R : Prov L) (cn : TabMode)
    (x : coords e → ℝ) (t : ℕ) :
    SameRoster (runR F par' γ L e r R cn x t).Y
      (QPLR.fZ (WT F par' γ (ofBox e x)) (F.D L)
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) t) :=
  (QRS5Z.sameRoster_runR (par := par') (W := WT F par' γ (ofBox e x)) (D := F.D L) (ω := ofBox e x)
    (o := 0) (Y0 := FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := decH r.1) (R := R) (cn := cn) rfl (decH_sorted r.1)
    (PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x) 0 hL.valid)
    (QULh.minv_start hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L)).pendGF t).1

/-- **H2. Two provider runs at two inputs are renamings of each other** (any providers, any modes, every
clock). -/
theorem sameRoster_runR2 {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (R R' : Prov L) (cn cn' : TabMode)
    (x x' : coords e → ℝ) (t : ℕ) :
    SameRoster (runR F par' γ L e r R cn x t).Y (runR F par' γ L e r R' cn' x' t).Y := by
  obtain ⟨a⟩ := sameRoster_runR_fZ (par' := par') (r := r) hL R cn x t
  obtain ⟨b⟩ := sameRoster_runR_fZ (par' := par') (r := r) hL R' cn' x' t
  obtain ⟨c⟩ := QUZx.sameRoster_fZ (par' := par') (r := r) hL (F.D L) (F.D L) x x' t
  exact ⟨(a.trans c).trans b.symm⟩

/-- **H2 for the all-frozen row states** (frames `p`, modes `cn`, inputs `x`, `x'`). -/
theorem rIso_stF {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (cn : TabMode)
    (p : Bix → unitaryGroup (Config L) ℂ) (x x' : coords e → ℝ) :
    SameRoster (runR F par' γ L e r (frzProv p) cn x (jOf F.par e)).Y
      (runR F par' γ L e r (frzProv p) cn x' (jOf F.par e)).Y :=
  sameRoster_runR2 hL _ _ _ _ x x' _

/-- **H2 at `F3 P q`** (on the coupling range). -/
theorem rIso_stF_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (x x' : coords e → ℝ) :
    SameRoster (runR (QXFinal3.F3 P q) par' γ L e r (frzProv p) cn x (jOf (QXFinal3.F3 P q).par e)).Y
      (runR (QXFinal3.F3 P q) par' γ L e r (frzProv p) cn x' (jOf (QXFinal3.F3 P q).par e)).Y :=
  rIso_stF (QXFinal.legal_X P.densityBound hγ) cn p x x'

end Skel

/-! ## 2. The atom bijection -/

section Ea
variable {L : ℕ}

theorem eraseρ_eq_pos (k : AtomKind L) (p : ℕ) (x : Fin L) (α : ℝ) (I0 : Finset (Fin L)) :
    eraseρ k = .pos p x α I0 ↔ k = .pos p x α I0 := by
  cases k <;> simp [eraseρ]

/-- **A renaming preserves `HighPos m`** (the kind `.pos` is untouched by `eraseρ`). -/
theorem highPos_ea {Y Y' : GState L} (e : RIso Y Y') (m : ℕ) (j : Y.st.aIdx) :
    QUCore.HighPos Y'.st m (e.ea j) ↔ QUCore.HighPos Y.st m j := by
  have hk := (I1RLDefs.rAtomMeta e j).1
  constructor
  · rintro ⟨p, x, α, I0, h, hm⟩
    refine ⟨p, x, α, I0, ?_, hm⟩
    rw [← eraseρ_eq_pos, ← hk, h]; rfl
  · rintro ⟨p, x, α, I0, h, hm⟩
    refine ⟨p, x, α, I0, ?_, hm⟩
    rw [← eraseρ_eq_pos, hk, h]; rfl

/-- The core of a table, with the budget erased. -/
def TabOf {n : ℕ} (d : Atom L n) (K : Finset (Fin L)) : Prop := eraseρ d.kind = .table K 0

/-- **A renaming carries tables to tables of the same core.** -/
theorem tab_ea {Y Y' : GState L} (e : RIso Y Y') (K : Finset (Fin L)) (j : Y.st.aIdx) :
    TabOf (Y'.st.atom (e.ea j)) K ↔ TabOf (Y.st.atom j) K := by
  unfold TabOf
  rw [(I1RLDefs.rAtomMeta e j).1]

theorem tabOf_of_kind {n : ℕ} {d : Atom L n} {K : Finset (Fin L)} {ρ : ℝ} (h : d.kind = .table K ρ) :
    TabOf d K := by
  unfold TabOf; rw [h]; rfl

/-- **The core table is unique at a state**: every table atom of core `K` is `j₀`. -/
def TabUniq (X : State L) (K : Finset (Fin L)) (j₀ : X.aIdx) : Prop :=
  ∀ j, TabOf (X.atom j) K → j = j₀

/-- **The renaming maps the core table to the core table** when the latter is unique at the image. -/
theorem ea_coreTab {Y Y' : GState L} (e : RIso Y Y') (K : Finset (Fin L)) {j₀ : Y.st.aIdx}
    {j₀' : Y'.st.aIdx} (h₀ : TabOf (Y.st.atom j₀) K) (hu : TabUniq Y'.st K j₀') : e.ea j₀ = j₀' :=
  hu _ ((tab_ea e K j₀).2 h₀)

/-- Uniqueness is carried back along a renaming (it is roster data). -/
theorem tabUniq_ea {Y Y' : GState L} (e : RIso Y Y') (K : Finset (Fin L)) (j₀ : Y.st.aIdx)
    (hu : TabUniq Y'.st K (e.ea j₀)) : TabUniq Y.st K j₀ := fun j hj =>
  e.ea.injective (hu _ ((tab_ea e K j).2 hj))

end Ea

/-! ## 3. The two-sample item invariant `SampInvE` (frozen statement of W1) -/

section Inv
variable {L : ℕ}
open I1RLDefs QUNear

/-- The floor of a set of sites: the least value of `ψ` on it (`0` on the empty set). -/
def sFloor (ψ : Fin L → ℝ) (K : Finset (Fin L)) : ℝ := if h : K.Nonempty then K.inf' h ψ else 0

/-- **The envelope weight of an atom**: its weight, except a table of core `K`, which gets `Ct |K|` (a table
sums the items assigned to its block: `O(|K|)` bare atoms and the positive inventory of the block). -/
def tW {n : ℕ} (Ct : ℝ) (d : PX.Atom L n) : ℝ :=
  match d.kind with
  | .table K _ => Ct * K.card
  | _ => d.weight

/-- **The sector budgets** of the three kinds of items (atoms, ordinary records, pending records). -/
structure Sec where
  a : ℝ
  o : ℝ
  p : ℝ

/-- **W1, frozen: the two-sample per-item invariant** of a correspondence `e : LocIso (UL L) Y Y'`
(`Y` at the base sample, `Y'` at the dilated one, the SAME frozen frames). Columns are coordinates `c ∈ S`
with column distances `dv c` (`= |x c| |u − 1|` for the pair `x`, `dil S u x`); nonnegative coefficients
`ua c j`, `uo c i`, `up c q` per item with
* (I1) `‖Δ op‖ ≤ Σ_{c ∈ S} u_c · dv c` for every atom, ordinary and pending record;
* (I2) the envelope `u_c ≤ QPS2.env W ε us (weight) (grade) 0 (floor)` with the SPATIAL floor `φ c`: for an
  atom the least `φ c` over its support `aSupp` (booking sites and kind sites) and the weight `tW Ct` (tables:
  `Ct |core|`); for a record `φ c` at its anchor (no birth floor: `P_b = 0`);
* (I3) sectors per column: `Σ_j ua c j ≤ σ.a`, and `≤ σ.o`, `≤ σ.p` over every finite set of records.
`W, ε, us, φ` are fixed before the row; `σ` is the clock's budget (a plan, as `QRS4F.Plan`). -/
def SampInvE (W ε us Ct : ℝ) {κ : Type*} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ : Sec)
    {Y Y' : GState L} (e : LocIso (UL L) Y Y') : Prop :=
  ∃ (ua : κ → Y.st.aIdx → ℝ) (uo : κ → Y.st.ord.idx → ℝ) (up : κ → PSub (UL L) Y → ℝ),
    (∀ c j, 0 ≤ ua c j) ∧ (∀ c i, 0 ≤ uo c i) ∧ (∀ c q, 0 ≤ up c q) ∧
    -- (I1)
    (∀ j, ‖(Y'.st.atom (eaU e j)).op - (Y.st.atom j).op‖ ≤ ∑ c ∈ S, ua c j * dv c) ∧
    (∀ i, ‖(Y'.st.ord.entry (eoU e i)).op - (Y.st.ord.entry i).op‖ ≤ ∑ c ∈ S, uo c i * dv c) ∧
    (∀ q, ‖(Y'.st.pend.entry (e.ep q).1).op - (Y.st.pend.entry q.1).op‖ ≤ ∑ c ∈ S, up c q * dv c) ∧
    -- (I2)
    (∀ c ∈ S, ∀ j, ua c j ≤ QPS2.env W ε us (tW Ct (Y.st.atom j)) (Y.st.atom j).grade 0
      (sFloor (φ c) (aSupp Y j))) ∧
    (∀ c ∈ S, ∀ i, uo c i ≤ QPS2.env W ε us (Y.st.ord.entry i).weight (Y.st.ord.entry i).grade 0
      (φ c (Y.st.ord.entry i).anchor)) ∧
    (∀ c ∈ S, ∀ q, up c q ≤ QPS2.env W ε us (Y.st.pend.entry q.1).weight (Y.st.pend.entry q.1).grade 0
      (φ c (Y.st.pend.entry q.1).anchor)) ∧
    -- (I3)
    (∀ c ∈ S, ∑ j, ua c j ≤ σ.a) ∧
    (∀ c ∈ S, ∀ s : Finset Y.st.ord.idx, ∑ i ∈ s, uo c i ≤ σ.o) ∧
    (∀ c ∈ S, ∀ s : Finset (PSub (UL L) Y), ∑ q ∈ s, up c q ≤ σ.p)

/-- **Base case at equal states** (zero coefficients; e.g. coordinates the start does not read). -/
theorem sampInvE_refl {W ε us Ct : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) {κ : Type*} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) {σ : Sec} (ha : 0 ≤ σ.a) (ho : 0 ≤ σ.o) (hp : 0 ≤ σ.p)
    (Y : GState L) : SampInvE W ε us Ct S φ dv σ (LocIso.refl (UL L) Y) := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => le_rfl,
    fun _ _ => le_rfl, fun j => ?_, fun i => ?_, fun q => ?_,
    fun _ _ _ => QPS2.env_nonneg hW hε _ _ _ _, fun _ _ _ => QPS2.env_nonneg hW hε _ _ _ _,
    fun _ _ _ => QPS2.env_nonneg hW hε _ _ _ _, fun _ _ => by simpa using ha,
    fun _ _ _ => by simpa using ho, fun _ _ _ => by simpa using hp⟩
  · show ‖(Y.st.atom j).op - (Y.st.atom j).op‖ ≤ _
    simp
  · show ‖(Y.st.ord.entry i).op - (Y.st.ord.entry i).op‖ ≤ _
    simp
  · show ‖(Y.st.pend.entry q.1).op - (Y.st.pend.entry q.1).op‖ ≤ _
    simp

/-- **`eaU` of a correspondence preserves `HighPos m`.** -/
theorem highPos_eaU {Y Y' : GState L} (e : LocIso (UL L) Y Y') (m : ℕ) (j : Y.st.aIdx) :
    QUCore.HighPos Y'.st m (eaU e j) ↔ QUCore.HighPos Y.st m j := by
  have hk := e.ea_kind ⟨j, Finset.subset_univ _⟩
  rw [eaU_apply]
  constructor
  · rintro ⟨p, x, α, I0, h, hm⟩
    refine ⟨p, x, α, I0, ?_, hm⟩
    rw [← eraseρ_eq_pos, ← hk, h]; rfl
  · rintro ⟨p, x, α, I0, h, hm⟩
    refine ⟨p, x, α, I0, ?_, hm⟩
    rw [← eraseρ_eq_pos, hk, h]; rfl

/-- **`eaU` maps the core table to the core table** when the latter is unique at the image. -/
theorem eaU_coreTab {Y Y' : GState L} (e : LocIso (UL L) Y Y') (K : Finset (Fin L)) {j₀ : Y.st.aIdx}
    {j₀' : Y'.st.aIdx} (h₀ : TabOf (Y.st.atom j₀) K) (hu : TabUniq Y'.st K j₀') : eaU e j₀ = j₀' := by
  refine hu _ ?_
  unfold TabOf at h₀ ⊢
  rw [eaU_apply, e.ea_kind ⟨j₀, Finset.subset_univ _⟩, h₀]

end Inv

/-! ## 4. The clock induction (proved from the leaves) -/

section Clock
variable {L : ℕ}
open I1RLDefs QUNear QUNv

/-- **LEAF (generic; Sonnet). The strong step with EQUAL rotations carries `SampInvE`** (lossless up to the
sectors: assigned atoms and pending records are summed into the new tables; `canonTab` is 1-Lipschitz on
slice-Hermitian inputs, `QUP4Mat.canonTab_excess` at `t = 0`; conjugation by the common `Tall` is an isometry;
released pending records become ordinary records with the same metadata). Hypotheses: Hermitian slices of the
canonical tables at both states; per new table `τ` and column `c ∈ S`, the envelopes of the items assigned to
`τ` (atoms; pending records through a finite cover) sum to at most the table's envelope
`W ε^{us · max 0 (sFloor (φ c) core)}`; the sectors grow as `σ' ≥ (σ.a + σ.p, σ.o + σ.p, σ.p)`.

Not `QRS4F.ExcStepLemma`: that lemma carries ONE affine-shifted budget (`c_j t Zop d`, `Σ c_j = 1`, total
`A|t|`), which cannot hold here (no shift; per-column coefficients are needed for the radial read). Its proof
template (`QUNv.step_item`, `canonTab_excess`) is the one to reuse. -/
def SampStepLemma : Prop :=
  ∀ {L : ℕ} {Z Z' : GState L} {P P' : Params} (hm : I1QNat.SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
    (bs : List QUO2aRun.Trip) (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    (W ε us Ct : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ σ' : Sec),
    (∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ)
      ((QUO2aRun.stepDataT P Z R' bs tr).Atab τ) c).IsHermitian) →
    (∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ)
      ((QUO2aRun.stepDataT P' Z' R' bs tr).Atab τ) c).IsHermitian) →
    (∃ Sq : TIx L bs → Finset Z.st.pend.idx,
      (∀ τ q, (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ → q ∈ Sq τ) ∧
      ∀ τ, ∀ c ∈ S,
        ∑ j ∈ Finset.univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ),
            QPS2.env W ε us (tW Ct (Z.st.atom j)) (Z.st.atom j).grade 0 (sFloor (φ c) (aSupp Z j)) +
          ∑ q ∈ Sq τ, QPS2.env W ε us (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade 0
            (φ c (Z.st.pend.entry q).anchor) ≤
        QPS2.env W ε us (Ct * ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ).card) 0 0
          (sFloor (φ c) ((QUO2aRun.stepDataT P Z R' bs tr).part.phys {(QUO2aRun.stepDataT P Z R' bs tr).tCell τ} ∪
            (QUO2aRun.stepDataT P Z R' bs tr).tCore τ))) →
    σ.a + σ.p ≤ σ'.a → σ.o + σ.p ≤ σ'.o → σ.p ≤ σ'.p →
    SampInvE W ε us Ct S φ dv σ e → SampInvE W ε us Ct S φ dv σ' (stepIsoU hm e hne hne' R' bs tr tr cn)

/-- **The step hypotheses of one clock** of a two-run (equal rotations, Hermitian canonical slices, the
assigned envelopes under the tables' envelopes). -/
structure SStepFacts {κ : Type} (T : TwoRun L) (W ε us Ct : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (j : ℕ) : Prop where
  rot : T.tB j = T.tA j
  herm : ∀ τ : TIx L (T.bs j), T.cnj j τ = true → ∀ c, (BHFibers.slice
    ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCore τ)
    ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).Atab τ) c).IsHermitian
  herm' : ∀ τ : TIx L (T.bs j), T.cnj j τ = true → ∀ c, (BHFibers.slice
    ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCore τ)
    ((QUO2aRun.stepDataT T.W'.P (T.zB j) (T.reg j) (T.bs j) (T.tA j)).Atab τ) c).IsHermitian
  asg : ∃ Sq : TIx L (T.bs j) → Finset (T.zA j).st.pend.idx,
    (∀ τ q, (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).asgQ q = some τ → q ∈ Sq τ) ∧
    ∀ τ, ∀ c ∈ S,
      ∑ i ∈ Finset.univ.filter
          (fun i => (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).asgA i = some τ),
          QPS2.env W ε us (tW Ct ((T.zA j).st.atom i)) ((T.zA j).st.atom i).grade 0
            (sFloor (φ c) (aSupp (T.zA j) i)) +
        ∑ q ∈ Sq τ, QPS2.env W ε us ((T.zA j).st.pend.entry q).weight ((T.zA j).st.pend.entry q).grade 0
          (φ c ((T.zA j).st.pend.entry q).anchor) ≤
      QPS2.env W ε us (Ct * ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCore τ).card) 0 0
        (sFloor (φ c) ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).part.phys
          {(QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCell τ} ∪
          (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCore τ))

/-- **The sector plan** of a two-run: budgets before (`σ j`) and after (`σP j`) the pass of each clock. -/
structure SPlan where
  σ : ℕ → Sec
  σP : ℕ → Sec

/-- The plan's step arithmetic up to clock `N`. -/
def SPlan.Step (pl : SPlan) (N : ℕ) : Prop :=
  ∀ j, j < N → (pl.σP j).a + (pl.σP j).p ≤ (pl.σ (j + 1)).a ∧ (pl.σP j).o + (pl.σP j).p ≤ (pl.σ (j + 1)).o ∧
    (pl.σP j).p ≤ (pl.σ (j + 1)).p

/-- **W1 clock induction (proved from the leaves).** From the start, the pass transfer at every clock (the
analytic core: `SampPass`), the step facts and the generic step leaf, the two runs correspond within
`SampInvE` at every clock `j ≤ N`. -/
theorem sampInv_run (hS : SampStepLemma) {T : TwoRun L} {N : ℕ} (ok : T.OK N) (W ε us Ct : ℝ)
    {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) (har : pl.Step N)
    (e0 : LocIso (UL L) (T.rA 0).Y (T.rB 0).Y) (h0 : SampInvE W ε us Ct S φ dv (pl.σ 0) e0)
    (hpass : ∀ j (hj : j < N) (e : LocIso (UL L) (T.rA j).Y (T.rB j).Y),
      SampInvE W ε us Ct S φ dv (pl.σ j) e →
      SampInvE W ε us Ct S φ dv (pl.σP j) (passIsoN (TwoRun.ctx ok j hj e) (T.πA j) (T.πB j)))
    (hfacts : ∀ j, j < N → SStepFacts T W ε us Ct S φ j) :
    ∀ j, j ≤ N → ∃ e : LocIso (UL L) (T.rA j).Y (T.rB j).Y, SampInvE W ε us Ct S φ dv (pl.σ j) e := by
  intro j hj
  obtain ⟨e, he, -⟩ := TwoRun.run_inv ok (fun j _ _ e => SampInvE W ε us Ct S φ dv (pl.σ j) e)
    (fun j _ _ e => SampInvE W ε us Ct S φ dv (pl.σP j) e) e0 h0 hpass
    (fun j hj e1 he1 => by
      have hf := hfacts j hj
      have key : ∀ tb : Fin (T.bs j).length → unitaryGroup (Config L) ℂ, tb = T.tA j →
          SampInvE W ε us Ct S φ dv (pl.σ (j + 1))
            (stepIsoU T.hm e1 (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) tb (T.cnj j)) := by
        rintro _ rfl
        obtain ⟨h1, h2, h3⟩ := har j hj
        exact hS T.hm e1 (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) W ε us Ct S φ dv
          (pl.σP j) (pl.σ (j + 1)) hf.herm hf.herm' hf.asg h1 h2 h3 he1
      exact key _ hf.rot) j hj
  exact ⟨e, he⟩

end Clock

/-! ## 5. The all-frozen pair as a two-run, and the bridge to the leaves -/

section Pair
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
open I1RLDefs QUNear QUNv

/-- **The two all-frozen runs of a pair** `x`, `y` (every birth frozen at `p`, modes `cn`) as a
`QUNv.TwoRun`. Its runs are `runR … (frzProv p) cn x` and `runR … (frzProv p) cn y` (`frzTwo_rA`, `rfl`). -/
def frzTwo (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (x y : coords e → ℝ) : TwoRun L where
  par := par'
  par' := par'
  W := WT F par' γ (ofBox e x)
  W' := WT F par' γ (ofBox e y)
  R := frzProv p
  R1 := frzProv p
  cn := cn
  ω := ofBox e x
  ω' := ofBox e y
  o := 0
  o' := 0
  Y0 := FC.fstartY (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)
  Y0' := FC.fstartY (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r) (ofBox e y) 0 L (F.plus L)
  F0 := I1Geom.reg0
  H := decH r.1
  hm := I1QLegal.sameMeta_withRq _ _ _ _ _
  hpar := rfl

theorem frzTwo_rA (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (x y : coords e → ℝ) (j : ℕ) :
    (frzTwo F par' γ L e r cn p x y).rA j = runR F par' γ L e r (frzProv p) cn x j := rfl

theorem frzTwo_rB (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (x y : coords e → ℝ) (j : ℕ) :
    (frzTwo F par' γ L e r cn p x y).rB j = runR F par' γ L e r (frzProv p) cn y j := rfl

/-- Equal rotation tuples (frozen frames). -/
theorem frzTwo_rot (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (x y : coords e → ℝ) (j : ℕ) :
    (frzTwo F par' γ L e r cn p x y).tB j = (frzTwo F par' γ L e r cn p x y).tA j :=
  -- through the unfolded value `p (j, _)`: a bare `rfl` makes the kernel compare the two states first (38 s)
  funext fun i => (rfl : _ = p (j, ((frzTwo F par' γ L e r cn p x y).bs j).get i)).trans rfl

/-- **The two starts correspond** (LR1: the canonical start is sample-free on names). -/
theorem frzTwo_start (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (x y : coords e → ℝ) :
    Nonempty (LocIso (UL L) ((frzTwo F par' γ L e r cn p x y).rA 0).Y
      ((frzTwo F par' γ L e r cn p x y).rB 0).Y) :=
  PX.LR.locRel_fstartY (P := F.Pr γ (ofBox e x)) (P' := F.Pr γ (ofBox e y)) rfl (fun _ => rfl) (UL L)

/-- **LEAF (start; Opus/Sonnet: the first-clock jet in two-point form).** The two canonical starts of the
pair `x`, `y = dil S u x` correspond within `SampInvE` at the start budget (bare atoms linear in the
coordinates; prefix records by `QPDerClock0` / `QUJetF3.prefDer_F3` as global-Lipschitz compositions). -/
def SampStart (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (W ε us Ct : ℝ) (S : Finset (coords e))
    (φ : coords e → Fin L → ℝ) (x y : coords e → ℝ) (dv : coords e → ℝ) (σ0 : Sec) : Prop :=
  ∃ e0 : LocIso (UL L) ((frzTwo F par' γ L e r cn p x y).rA 0).Y ((frzTwo F par' γ L e r cn p x y).rB 0).Y,
    SampInvE W ε us Ct S φ dv σ0 e0

/-- **LEAF (the pass at frozen frames, two-point; Opus: the analytic core of W1).** At every clock before
the row's, the completed pass carries `SampInvE` at the plan's budget before the pass to its budget after it
(split `pass_y(Y) − pass_x(X) = [pass_y(Y) − pass_y(X)] + [pass_y(X) − pass_x(X)]`: S2's fixed-parameter
residual plus the one-pass sample sensitivity; windows `δ = r_Q ε^{κp}`, `fd` with letter pairing, gates
Lipschitz in the slice gap, the cap a radial clip). -/
def SampPass (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (W ε us Ct : ℝ) (S : Finset (coords e))
    (φ : coords e → Fin L → ℝ) (x y : coords e → ℝ) (dv : coords e → ℝ) (pl : SPlan)
    (ok : (frzTwo F par' γ L e r cn p x y).OK (jOf F.par e)) : Prop :=
  ∀ j (hj : j < jOf F.par e)
    (e1 : LocIso (UL L) ((frzTwo F par' γ L e r cn p x y).rA j).Y ((frzTwo F par' γ L e r cn p x y).rB j).Y),
    SampInvE W ε us Ct S φ dv (pl.σ j) e1 →
    SampInvE W ε us Ct S φ dv (pl.σP j)
      (passIsoN (TwoRun.ctx ok j hj e1) ((frzTwo F par' γ L e r cn p x y).πA j)
        ((frzTwo F par' γ L e r cn p x y).πB j))

/-- **The leaves of one pair** (`OK` of the two runs, a plan with its step arithmetic, start, pass, step
facts). -/
def SampIn (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (W ε us Ct : ℝ) (S : Finset (coords e))
    (φ : coords e → Fin L → ℝ) (x y : coords e → ℝ) (dv : coords e → ℝ) : Prop :=
  ∃ (ok : (frzTwo F par' γ L e r cn p x y).OK (jOf F.par e)) (pl : SPlan),
    pl.Step (jOf F.par e) ∧ SampStart F par' γ L e r cn p W ε us Ct S φ x y dv (pl.σ 0) ∧
    SampPass F par' γ L e r cn p W ε us Ct S φ x y dv pl ok ∧
    ∀ j, j < jOf F.par e → SStepFacts (frzTwo F par' γ L e r cn p x y) W ε us Ct S φ j

/-- **W1 at the row's clock (proved from the leaves of the pair).** -/
theorem sampInv_row (hS : SampStepLemma) {cn : TabMode} {p : Bix → unitaryGroup (Config L) ℂ}
    {W ε us Ct : ℝ} {S : Finset (coords e)} {φ : coords e → Fin L → ℝ} {x y : coords e → ℝ}
    {dv : coords e → ℝ} (h : SampIn F par' γ L e r cn p W ε us Ct S φ x y dv) :
    ∃ (σ : Sec) (E : LocIso (UL L) (runR F par' γ L e r (frzProv p) cn x (jOf F.par e)).Y
      (runR F par' γ L e r (frzProv p) cn y (jOf F.par e)).Y), SampInvE W ε us Ct S φ dv σ E := by
  obtain ⟨ok, pl, har, ⟨e0, h0⟩, hp, hf⟩ := h
  obtain ⟨E, hE⟩ := sampInv_run hS ok W ε us Ct S φ dv pl har e0 h0 hp hf (jOf F.par e) le_rfl
  exact ⟨pl.σ (jOf F.par e), E, hE⟩

end Pair

section Bridge
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
open I1RLDefs QUNear QRD8 ImbrieModel.SLPolar

/-- Blind at both points (W2): the atom and its image read `0` at the row's labels. -/
def Blind2 {Y Y' : GState L} (E : LocIso (UL L) Y Y') (u v : Config L) (j : Y.st.aIdx) : Prop :=
  dd (Y.st.atom j).op u v = 0 ∧ dd (Y'.st.atom (eaU E j)).op u v = 0

variable (F par' γ L e r) in
/-- **The high-positive sector from the envelope (W3's output, frozen here as an interface).** For every
pair of `D`, every correspondence of the two all-frozen states and every coefficient family under the
envelope of `SampInvE`, twice the coefficients of the high positive atoms that are not blind at both points
sum, per column, to at most `βF c`. -/
def HPSecEnv (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L)
    (cn : TabMode) (m : ℕ) (W ε us Ct : ℝ) (φ : coords e → Fin L → ℝ) (βF : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∀ (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y)
      (ua : coords e → (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx → ℝ),
      (∀ c j, 0 ≤ ua c j) →
      (∀ c ∈ S, ∀ j, ua c j ≤ QPS2.env W ε us
        (tW Ct ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j))
        ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).grade 0
        (sFloor (φ c) (aSupp
          (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y j))) →
      ∀ c ∈ S, ∑ j ∈ Finset.univ.filter (fun j =>
          QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j ∧
            ¬ Blind2 E (labL r.2.2.1) (labL r.2.2.2) j), 2 * ua c j ≤ βF c

/-- **`SampHP` from W1 + W2 + W3 (proved).** `hinv`: at every pair of `D`, the two all-frozen states (frames
`π x x`) correspond within `SampInvE` at column distances `|x c| |u − 1|` (W1, `sampInv_row`); `hsec`: the
high-positive sector from the envelope (W3). The bijection is `eaU E` (`highPos_eaU`); the read moves are
W2's (`readMove_of_inv`, `readMove_blind`). -/
theorem sampHP_of_inv (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (βF : coords e → ℝ) {W ε us Ct : ℝ}
    {φ : coords e → Fin L → ℝ}
    (hinv : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ∃ (σ : Sec) (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y),
        SampInvE W ε us Ct S φ (fun c => |x c| * |u - 1|) σ E)
    (hsec : HPSecEnv F par' γ L e r T D S Rx cn m W ε us Ct φ βF) :
    SampHP F par' γ L e r T D S Rx cn m βF := by
  intro x hx u hu hux
  obtain ⟨σ, E, ua, -, -, hua, -, -, hI1, -, -, hI2, -, -, -, -, -⟩ := hinv x hx u hu hux
  have hs := hsec x hx u hu hux E ua hua hI2
  classical
  refine ⟨eaU E, fun c j => if Blind2 E (labL r.2.2.1) (labL r.2.2.2) j then 0 else 2 * ua c j,
    fun j => highPos_eaU E m j, fun c j => ?_, fun j _ => ?_, fun c hc => ?_⟩
  · dsimp only
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hua c j)
  · by_cases hb : Blind2 E (labL r.2.2.1) (labL r.2.2.2) j
    · refine (readMove_blind E _ _ j hb.1 hb.2).trans (le_of_eq ?_)
      simp [hb]
    · refine (readMove_of_inv E S ua _ _ _ hI1 j).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [hb, mul_assoc]
  · refine le_of_eq_of_le ?_ (hs c hc)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j <;>
      by_cases h2 : Blind2 E (labL r.2.2.1) (labL r.2.2.2) j <;> simp [h1, h2]

end Bridge

end QRS4C
