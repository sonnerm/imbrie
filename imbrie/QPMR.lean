import imbrie.QPDFullMeas
import imbrie.I1JNat
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGaugeBorel

/-!
# QPMR · package MEASRUN: the framework and the frozen statements of `RunMeasT` (Phase 1)

Goal: `QPDFullMeas.RunMeasT (F3 P q) q.par1 γ` (fields `tests`, `prin`): measurability in the local
input `x : coords e → ℝ` of the readouts of the local completed formal run
`runL … x = FC.wRunPC …` (`QP_MEAS_log.md` §3). Work order: `MEAS_workorder.md`.

## The framework ("skeleton fibres")

The index types of the states of the run are built from earlier index types by sums, sigmas and
subtypes; exactly one family of tests reads values (the seeds `R_i ≠ 0` of the pass, which decide
`Seed`/`ZSeed`, hence `Word`/`RWord`/`ZWord`). So the index types vary with the sample and cannot be
compared by equality. Instead:

* **`Pres T Y`** (a *presentation* of a family of states `Y : Ω → GState L` on a set `T`): a fixed
  reference state `Y₀` with countable record types, for every `x ∈ T` a renaming
  `I1QRel.RIso Y₀ (Y x)` (the four index types renamed, the whole roster — clock, cells, flags,
  `plus`, atom kinds without `ρ`, bookings, grades, anchors, weights, extents, `N⁺`, `N^R`, origins
  — carried to itself), and the **values** read through the renaming measurable on `T`
  (entrywise, `QUGaugeBorel.EMeas` on the subtype `T`): atom operators, table budgets `ρ`,
  ordinary and pending operators, cell gates, the frame `U`. No `cast` of index types is needed:
  the renaming is a per-sample equivalence, and only the values read through it are required to be
  measurable. Index types of a state at `x` are never compared with those at `x'` directly.
* **`Piecewise Q S`**: `S` is covered by countably many measurable pieces `T ⊆ S` with `Q T`.
  `PMOn S Y := Piecewise (Pres · Y) S` (the skeleton fibres: on each piece the discrete data of the
  run are fixed up to renaming), `WPMOn` the same for states of the run (`WSt`: the formal register
  constant on the piece, the gate values `gt` measurable).
* Closure (proved here): `Pres.congr`, `Pres.strip`, `Pres.empty`,
  `Piecewise.of`, `.mono`, `.bind`, `.measurableSet`, `measurableSet_inter_of_subtype`.

## The frozen statements (`…Stmt : Prop`), see `MEAS_workorder.md`

`TsumStmt`, `PVStmt`, `BirthOpStmt`, `GateStmt`, `GapOKStmt`, `PrinStmt`, `StartStmt`, `PrimDStmt`,
`PrimAStmt`, `CPassStmt`, `StepStmt`. Two named hypotheses on the free data: `ParBorel par'`
(`ψ`, `ϑ` Borel: free fields of `I1FRun.Params`; `QXFinal3.Par.par1` is free) and `DBorel D`
(the rule is Borel on every block; proved for FIN3's `Dfull`: `dBorel_F3`).

## Assembly (proved here)

`runMeasT_of_pieces`: all statements + `ParBorel par'` + `DBorel (F.D L)` ⇒ `RunMeasT F par' γ`;
`meas_field_of_pieces`: the field `meas` of `QXFinal3.Remaining3` from the statements and
`ParBorel q.par1`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MeasureTheory MBL ImbrieModel PX PX.PW PX.RS QPRun QPT1Def QPT1Price QPRLT1 QUGaugeBorel

namespace QPMR

/-! ## §1 Presentations -/

section Pres
variable {L : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The budget `ρ` of a table atom (`0` for the other kinds; the roster keeps the kind without
`ρ`, `I1ZDefs.eraseρ`). -/
def kρ : AtomKind L → ℝ
  | .table _ ρ => ρ
  | _ => 0

/-- A cell of `Y` as a cell of `Y'` along a renaming (the partitions are equal). -/
def cellE {Y Y' : GState L} (e : I1QRel.RIso Y Y') (c : Fin Y.st.part.n) : Fin Y'.st.part.n :=
  Fin.cast (by rw [e.part_eq]) c

/-- **A presentation of a family of states on `T`**: a reference `Y₀` (countable record types), a
renaming `Y₀ ≅ Y x` for every `x ∈ T`, and the values read through the renamings measurable on
`T` (entrywise). -/
structure Pres (T : Set Ω) (Y : Ω → GState L) where
  Y₀ : GState L
  cO : Countable Y₀.st.ord.idx
  cP : Countable Y₀.st.pend.idx
  e : ∀ x : T, I1QRel.RIso Y₀ (Y x)
  atom : ∀ j, EMeas fun x : T => ((Y x).st.atom ((e x).ea j)).op
  rho : ∀ j, Measurable fun x : T => kρ ((Y x).st.atom ((e x).ea j)).kind
  ord : ∀ i, EMeas fun x : T => ((Y x).st.ord.entry ((e x).eo i)).op
  pend : ∀ q, EMeas fun x : T => ((Y x).st.pend.entry ((e x).ep q)).op
  gate : ∀ c, EMeas fun x : T => ((Y x).st.gate (cellE (e x) c) : Op L)
  U : EMeas fun x : T => ((Y x).st.U : Op L)

/-- **A presentation of a family of states of the run on `T`**: the operator states presented, the
formal register constant on `T`, the gate values measurable on `T`. -/
structure WPres (T : Set Ω) (w : Ω → I1WRun.WSt L) where
  pres : Pres T fun x => (w x).Y
  F₀ : PP.Reg
  hF : ∀ x : T, (w x).F = F₀
  gt : ∀ C, Measurable fun x : T => (w x).gt C

theorem emeas_comp {T T' : Set Ω} {ι κ : Type*} {K : T → Matrix ι κ ℂ} (hK : EMeas K)
    {g : T' → T} (hg : Measurable g) : EMeas (K ∘ g) := fun a b => (hK a b).comp hg

theorem measurable_inclusion' {T T' : Set Ω} (h : T' ⊆ T) :
    Measurable (Set.inclusion h : T' → T) :=
  measurable_subtype_coe.subtype_mk

/-- The renaming along an equality of states. -/
def isoOfEq {A B : GState L} (h : A = B) : I1QRel.RIso A B := h ▸ I1QRel.RIso.refl A

theorem atom_isoOfEq {A B : GState L} (h : A = B) (j : A.st.aIdx) :
    (B.st.atom ((isoOfEq h).ea j)).op = (A.st.atom j).op := by subst h; rfl

theorem kind_isoOfEq {A B : GState L} (h : A = B) (j : A.st.aIdx) :
    (B.st.atom ((isoOfEq h).ea j)).kind = (A.st.atom j).kind := by subst h; rfl

theorem ord_isoOfEq {A B : GState L} (h : A = B) (i : A.st.ord.idx) :
    (B.st.ord.entry ((isoOfEq h).eo i)).op = (A.st.ord.entry i).op := by subst h; rfl

theorem pend_isoOfEq {A B : GState L} (h : A = B) (q : A.st.pend.idx) :
    (B.st.pend.entry ((isoOfEq h).ep q)).op = (A.st.pend.entry q).op := by subst h; rfl

theorem gate_isoOfEq {A B : GState L} (h : A = B) (c : Fin A.st.part.n) :
    B.st.gate (cellE (isoOfEq h) c) = A.st.gate c := by subst h; rfl

theorem U_isoOfEq {A B : GState L} (h : A = B) : B.st.U = A.st.U := by subst h; rfl

theorem cellE_trans {A B C : GState L} (e : I1QRel.RIso A B) (e' : I1QRel.RIso B C)
    (c : Fin A.st.part.n) : cellE (e.trans e') c = cellE e' (cellE e c) := rfl

/-- **Pointwise equal families** have the same presentations. -/
def Pres.congr {T : Set Ω} {Y Y' : Ω → GState L} (p : Pres T Y) (h : ∀ x : T, Y x = Y' x) :
    Pres T Y' where
  Y₀ := p.Y₀
  cO := p.cO
  cP := p.cP
  e x := (p.e x).trans (isoOfEq (h x))
  atom j := by
    have : (fun x : T => ((Y' x).st.atom (((p.e x).trans (isoOfEq (h x))).ea j)).op) =
        fun x : T => ((Y x).st.atom ((p.e x).ea j)).op := by
      funext x; exact atom_isoOfEq (h x) _
    rw [this]; exact p.atom j
  rho j := by
    have : (fun x : T => kρ ((Y' x).st.atom (((p.e x).trans (isoOfEq (h x))).ea j)).kind) =
        fun x : T => kρ ((Y x).st.atom ((p.e x).ea j)).kind := by
      funext x; exact congrArg kρ (kind_isoOfEq (h x) _)
    rw [this]; exact p.rho j
  ord i := by
    have : (fun x : T => ((Y' x).st.ord.entry (((p.e x).trans (isoOfEq (h x))).eo i)).op) =
        fun x : T => ((Y x).st.ord.entry ((p.e x).eo i)).op := by
      funext x; exact ord_isoOfEq (h x) _
    rw [this]; exact p.ord i
  pend q := by
    have : (fun x : T => ((Y' x).st.pend.entry (((p.e x).trans (isoOfEq (h x))).ep q)).op) =
        fun x : T => ((Y x).st.pend.entry ((p.e x).ep q)).op := by
      funext x; exact pend_isoOfEq (h x) _
    rw [this]; exact p.pend q
  gate c := by
    have : (fun x : T => ((Y' x).st.gate (cellE ((p.e x).trans (isoOfEq (h x))) c) : Op L)) =
        fun x : T => ((Y x).st.gate (cellE (p.e x) c) : Op L) := by
      funext x; rw [cellE_trans, gate_isoOfEq]
    rw [this]; exact p.gate c
  U := by
    have : (fun x : T => ((Y' x).st.U : Op L)) = fun x : T => ((Y x).st.U : Op L) := by
      funext x; rw [U_isoOfEq (h x)]
    rw [this]; exact p.U

/-- The renaming into the operator part (`strip` keeps the roster). -/
def isoStrip {A B : GState L} (e : I1QRel.RIso A B) : I1QRel.RIso A (I1OpStep.strip B) :=
  ⟨e.ea, e.eo, e.ep, e.eg, e.view⟩

/-- **The operator part** (`I1OpStep.strip`, the start of the run) keeps the presentation. -/
def Pres.strip {T : Set Ω} {Y : Ω → GState L} (p : Pres T Y) :
    Pres T fun x => I1OpStep.strip (Y x) where
  Y₀ := p.Y₀
  cO := p.cO
  cP := p.cP
  e x := isoStrip (p.e x)
  atom := p.atom
  rho := p.rho
  ord := p.ord
  pend := p.pend
  gate := p.gate
  U := p.U

/-- Every family has a presentation on `∅`, given any reference with countable record types. -/
def Pres.empty (Y₀ : GState L) [Countable Y₀.st.ord.idx] [Countable Y₀.st.pend.idx]
    (Y : Ω → GState L) : Pres (∅ : Set Ω) Y where
  Y₀ := Y₀
  cO := inferInstance
  cP := inferInstance
  e x := absurd x.2 (Set.notMem_empty x.1)
  atom _ _ _ := measurable_of_empty _
  rho _ := measurable_of_empty _
  ord _ _ _ := measurable_of_empty _
  pend _ _ _ := measurable_of_empty _
  gate _ _ _ := measurable_of_empty _
  U _ _ := measurable_of_empty _

end Pres

/-! ## §2 Pieces -/

section Pieces
variable {Ω : Type} [MeasurableSpace Ω]

/-- **`S` is covered by countably many measurable pieces `T ⊆ S` with `Q T`.** -/
def Piecewise (Q : Set Ω → Prop) (S : Set Ω) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (T : ι → Set Ω), (∀ d, MeasurableSet (T d)) ∧ (∀ d, T d ⊆ S) ∧
    S ⊆ ⋃ d, T d ∧ ∀ d, Q (T d)

theorem Piecewise.of {Q : Set Ω → Prop} {S : Set Ω} (hS : MeasurableSet S) (h : Q S) :
    Piecewise Q S :=
  ⟨Unit, inferInstance, fun _ => S, fun _ => hS, fun _ => le_rfl,
    fun _ hx => Set.mem_iUnion.2 ⟨(), hx⟩, fun _ => h⟩

theorem Piecewise.mono {Q Q' : Set Ω → Prop} {S : Set Ω} (h : Piecewise Q S)
    (hQ : ∀ T, MeasurableSet T → T ⊆ S → Q T → Q' T) : Piecewise Q' S := by
  obtain ⟨ι, hι, T, hm, hs, hc, hq⟩ := h
  exact ⟨ι, hι, T, hm, hs, hc, fun d => hQ _ (hm d) (hs d) (hq d)⟩

/-- **Refining every piece.** -/
theorem Piecewise.bind {Q Q' : Set Ω → Prop} {S : Set Ω} (h : Piecewise Q S)
    (hQ : ∀ T, MeasurableSet T → T ⊆ S → Q T → Piecewise Q' T) : Piecewise Q' S := by
  obtain ⟨ι, hι, T, hm, hs, hc, hq⟩ := h
  choose κ hκ T' hm' hs' hc' hq' using fun d => hQ (T d) (hm d) (hs d) (hq d)
  refine ⟨Σ d, κ d, inferInstance, fun p => T' p.1 p.2, fun p => hm' p.1 p.2,
    fun p => (hs' p.1 p.2).trans (hs p.1), ?_, fun p => hq' p.1 p.2⟩
  intro x hx
  obtain ⟨d, hd⟩ := Set.mem_iUnion.1 (hc hx)
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hc' d hd)
  exact Set.mem_iUnion.2 ⟨⟨d, k⟩, hk⟩

/-- **A set read piecewise is measurable.** -/
theorem Piecewise.measurableSet {Q : Set Ω → Prop} {S A : Set Ω} (h : Piecewise Q S)
    (hA : ∀ T, MeasurableSet T → T ⊆ S → Q T → MeasurableSet (T ∩ A)) :
    MeasurableSet (S ∩ A) := by
  obtain ⟨ι, hι, T, hm, hs, hc, hq⟩ := h
  have : S ∩ A = ⋃ d, T d ∩ A := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hx, ha⟩
      obtain ⟨d, hd⟩ := Set.mem_iUnion.1 (hc hx)
      exact ⟨d, hd, ha⟩
    · rintro ⟨d, hd, ha⟩
      exact ⟨hs d hd, ha⟩
  rw [this]
  exact MeasurableSet.iUnion fun d => hA _ (hm d) (hs d) (hq d)

/-- A predicate measurable on the subtype `T` is measurable on `T`. -/
theorem measurableSet_inter_of_subtype {T : Set Ω} (hT : MeasurableSet T) {p : Ω → Prop}
    (h : MeasurableSet {x : T | p x}) : MeasurableSet (T ∩ {x | p x}) := by
  have := hT.subtype_image h
  convert this using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

end Pieces

/-- **Piecewise presented** on `S` (the skeleton fibres). -/
def PMOn {L : ℕ} {Ω : Type} [MeasurableSpace Ω] (S : Set Ω) (Y : Ω → GState L) : Prop :=
  Piecewise (fun T => Nonempty (Pres T Y)) S

/-- **Piecewise presented states of the run** on `S`. -/
def WPMOn {L : ℕ} {Ω : Type} [MeasurableSpace Ω] (S : Set Ω) (w : Ω → I1WRun.WSt L) : Prop :=
  Piecewise (fun T => Nonempty (WPres T w)) S

/-! ## §3 Hypotheses on the free data -/

/-- **The free real functions read by the completed formal run are Borel**: `ψ` (the split
`Ψ_B = ψ(ad K/g)`, `I1FRun.Tcore`) and `ϑ` (the gate `χ_B = ϑ(𝖲_B)`). (`cut` is not read by
`FC.wRunPC`.) A named hypothesis: `QXFinal3.Par.par1` is a free field (at `QPConstEx.fpT` it
holds: `QUGaugeMeas.fpT_borel`). -/
def ParBorel (par : I1FRun.Params) : Prop :=
  Measurable par.ψ ∧ Measurable par.ϑ

/-- **The rule is Borel on every block** (in the form the birth rotation `I1OpStep.sRot` reads). -/
def DBorel {L : ℕ} (D : Diag L) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Finset (Fin L)) (K : Ω → Op L), EMeas K →
    EMeas fun ω => (BHFibers.controlled Q (fun c => D.U Q (BHFibers.slice Q (K ω) c)) : Op L)

/-- **FIN3's rule `Dfull` is Borel** (`QPDFull.emeas_rotF`). -/
theorem dBorel_F3 (P : DisorderLaw) (q : QXFinal3.Par) (L : ℕ) : DBorel ((QXFinal3.F3 P q).D L) :=
  fun Q _ hK => QPDFull.emeas_rotF Q hK

/-- The parameters `P x` agree with `P₀` except possibly in the window factor `rq`
(`RuleFam.Pr γ ω = RT.withRq …`). -/
def RqVar {Ω : Type} (P₀ : PX.Params) (P : Ω → PX.Params) : Prop :=
  ∀ x, { P x with rq := P₀.rq } = P₀

theorem rqVar_Pr (F : RuleFam) (γ : ℝ) {Ω : Type} (ω : Ω → Disorder) :
    RqVar (F.P γ) fun x => F.Pr γ (ω x) := fun _ => rfl

/-- The shell indices renamed along a map of atom indices. -/
def smap {ι ι' : Type} (f : ι → ι') : PX.ShellIx ι → PX.ShellIx ι'
  | .base => .base
  | .oneL l j => .oneL l (f j)
  | .oneR r j => .oneR r (f j)
  | .mixD l r j => .mixD l r (f j)
  | .mixBC l r j k => .mixBC l r (f j) (f k)
  | .mixBE l r j k => .mixBE l r (f j) (f k)

/-- **Measurable primitives** along a presentation: the split values `gd` and the shells `A`,
read through the renamings. -/
def PrimMeas {L : ℕ} {Ω : Type} [MeasurableSpace Ω] {T : Set Ω} {Y : Ω → GState L}
    (p : Pres T Y) (π : ∀ x, I1WPass.Prim (Y x).st) : Prop :=
  (∀ i, EMeas fun x : T => (π x).gd ((p.e x).eo i)) ∧
    ∀ i t, EMeas fun x : T => (π x).A ((p.e x).eo i) (smap (p.e x).ea t)

/-! ## §4 The frozen statements -/

/-- **TSUM.** Countable sums of measurable functions are measurable (complex matrices entrywise,
and reals). -/
def TsumStmt : Prop :=
  (∀ {Ω : Type} [MeasurableSpace Ω] {ι : Type} [Countable ι] {n m : Type} [Fintype n]
    [Fintype m] (f : ι → Ω → Matrix n m ℂ), (∀ i, EMeas (f i)) → EMeas fun ω => ∑' i, f i ω) ∧
  (∀ {Ω : Type} [MeasurableSpace Ω] {ι : Type} [Countable ι] (f : ι → Ω → ℝ),
    (∀ i, Measurable (f i)) → Measurable fun ω => ∑' i, f i ω)

/-- **PV.** The window function `fW χ δ` and its first two derivatives are jointly Borel in
`(δ, y)` (the PV shells read `deriv`/`deriv²` of `fd = fW χ (win)` at a sample-dependent window,
`RecordStage.first`/`second`). -/
def PVStmt : Prop :=
  ∀ χ : Birth.Stage.Cutoff,
    Measurable (fun p : ℝ × ℝ => PX.fW χ p.1 p.2) ∧
    Measurable (fun p : ℝ × ℝ => deriv (PX.fW χ p.1) p.2) ∧
    Measurable (fun p : ℝ × ℝ => deriv (deriv (PX.fW χ p.1)) p.2)

/-- **BIRTHOP.** The birth matrix is measurable along a presentation. -/
def BirthOpStmt (L : ℕ) : Prop :=
  TsumStmt → ∀ {Ω : Type} [MeasurableSpace Ω] (T : Set Ω) (Z : Ω → GState L) (P₀ : PX.Params)
    (P : Ω → PX.Params), RqVar P₀ P → Pres T Z → ∀ C B : PP.Iv,
      EMeas fun x : T => birthOp (P x) (Z x) C B

/-- **STEP.** The strong step (`I1OpStep.opStep`: rotation, tables, carries, release) keeps a
presentation (no new piece: it reads no value test). -/
def StepStmt (L : ℕ) : Prop :=
  TsumStmt → BirthOpStmt L → ∀ {Ω : Type} [MeasurableSpace Ω] (T : Set Ω) (Z : Ω → GState L)
    (P₀ : PX.Params) (P : Ω → PX.Params) (D : Diag L), RqVar P₀ P → DBorel D →
    ∀ (c : PP.StepCfg) (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv)), MeasurableSet T →
      Pres T Z → Nonempty (Pres T fun x => (I1OpStep.opStep (P x) D c (Z x) F bs).1)

/-- **CPASS.** The completed weak pass `FC.cpassC` with measurable primitives and a refusal
predicate constant along the renamings is piecewise presented (pieces: the seed pattern
`{i ∈ sel | R_i ≠ 0}`). -/
def CPassStmt (L : ℕ) : Prop :=
  TsumStmt → ∀ {Ω : Type} [MeasurableSpace Ω] (T : Set Ω) (Y : Ω → GState L) (p : Pres T Y)
    (P₀ : PX.Params) (P : Ω → PX.Params) (π : ∀ x, I1WPass.Prim (Y x).st)
    (lng₀ : p.Y₀.st.ord.idx → Prop) (lng : ∀ x, (Y x).st.ord.idx → Prop),
    RqVar P₀ P → MeasurableSet T → PrimMeas p π →
    (∀ x : T, I1JNat.LngAgree P₀ (p.e x).eo lng₀ (lng x)) →
    PMOn T fun x => FC.cpassC (P x) (Y x) (π x) (lng x)

/-- **PRIM-D.** The completed split values `gd = splitT …` (`TmapL`, `Tlist`, `adFun`) are
measurable along a presentation of the run. -/
def PrimDStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  ParBorel par' → ∀ (T : Set (coords e → ℝ)) (w : (coords e → ℝ) → I1WRun.WSt L)
    (p : WPres T w), MeasurableSet T → ∀ i,
    EMeas fun x : T => (I1WTRun.compPrimT par' (F.Pr γ (ofBox e x)) (w x).F (w x).gt
      (w x).Y.st).gd ((p.pres.e x).eo i)

/-- **PRIM-A.** The shells of Definition S (`shellS`, PV shells of `fd` at the sample's window)
are measurable along a presentation of the run. -/
def PrimAStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  PVStmt → ParBorel par' → ∀ (T : Set (coords e → ℝ)) (w : (coords e → ℝ) → I1WRun.WSt L)
    (p : WPres T w), MeasurableSet T → ∀ i t,
    EMeas fun x : T => (I1WTRun.compPrimT par' (F.Pr γ (ofBox e x)) (w x).F (w x).gt
      (w x).Y.st).A ((p.pres.e x).eo i) (smap (p.pres.e x).ea t)

/-- **GATE.** The gate values after the births are measurable. -/
def GateStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  TsumStmt → BirthOpStmt L → ParBorel par' → ∀ (T : Set (coords e → ℝ))
    (Z : (coords e → ℝ) → GState L) (gt : (coords e → ℝ) → PP.Iv → ℝ × ℝ)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)), MeasurableSet T → Pres T Z →
    (∀ C, Measurable fun x : T => gt x C) →
    ∀ C, Measurable fun x : T =>
      I1WRun.setGates (WT F par' γ (ofBox e x)) (ofBox e x) 0 (Z x) (gt x) bs C

/-- **GAPOK.** The gated condition of one birth (behind the box clause of `BirthTestsIn`) is
measurable. -/
def GapOKStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  TsumStmt → BirthOpStmt L → ∀ (T : Set (coords e → ℝ)) (Z : (coords e → ℝ) → GState L),
    MeasurableSet T → Pres T Z → ∀ q : PP.Iv × PP.Iv × PP.Iv,
    MeasurableSet {x : T | (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (Z x).st.k q.2.2).sites ⊆
        resBox e →
      I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0 (Z x) q}

/-- **PRIN.** The principal clause with the bound on the near-energy difference is measurable. -/
def PrinStmt (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) : Prop :=
  ∀ (T : Set (coords e → ℝ)) (w : (coords e → ℝ) → I1WRun.WSt L), MeasurableSet T → WPres T w →
    ∀ (B uQ vQ : Finset ℤ) (t : ℝ),
    MeasurableSet {x : T | ∃ i, QPRLK.IsPrin'' F γ (ofBox e x) e n (w x).Y.st (w x).F B i ∧
      |PN.enear (w x).Y.st i (labL uQ) - PN.enear (w x).Y.st i (labL vQ)| ≤ t}

/-- **START.** The canonical formal start at the local sample and the local mask is piecewise
presented. -/
def StartStmt (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) : Prop :=
  TsumStmt → PMOn (Set.univ : Set (coords e → ℝ)) fun x =>
    FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)

/-! ## §5 Assembly -/

section Assembly
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) {L : ℕ} (e : CD.Key)

/-- **The pass of the run is piecewise presented** (PRIM-D, PRIM-A, CPASS; refusal by
`I1JNat.lngAgree_F`). -/
theorem pass_pm (hT : TsumStmt) (hPV : PVStmt) (hPar : ParBorel par') (hC : CPassStmt L)
    (hPD : PrimDStmt F par' γ L e) (hPA : PrimAStmt F par' γ L e) (T : Set (coords e → ℝ))
    (w : (coords e → ℝ) → I1WRun.WSt L) (hTm : MeasurableSet T) (p : WPres T w) :
    PMOn T fun x => FC.wPassC par' (WT F par' γ (ofBox e x)) (w x) :=
  hC hT T (fun x => (w x).Y) p.pres (F.P γ) (fun x => F.Pr γ (ofBox e x))
    (fun x => I1WTRun.compPrimT par' (F.Pr γ (ofBox e x)) (w x).F (w x).gt (w x).Y.st)
    (I1JPass.IsLongF (F.P γ) p.pres.Y₀.st) (fun x => I1JPass.IsLongF (F.Pr γ (ofBox e x)) (w x).Y.st)
    (rqVar_Pr F γ _) hTm ⟨hPD hPar T w p hTm, hPA hPV hPar T w p hTm⟩
    (fun x => I1JNat.lngAgree_F (p.pres.e x) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- **One clock of the run keeps a presentation** on a piece of the pass. -/
theorem step_wpres (hT : TsumStmt) (hPar : ParBorel par') (hDB : DBorel (F.D L))
    (hB : BirthOpStmt L) (hS : StepStmt L) (hG : GateStmt F par' γ L e)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (T : Set (coords e → ℝ))
    (w : (coords e → ℝ) → I1WRun.WSt L) (p : WPres T w) (T' : Set (coords e → ℝ))
    (hT' : MeasurableSet T') (hsub : T' ⊆ T)
    (q : Pres T' fun x => FC.wPassC par' (WT F par' γ (ofBox e x)) (w x)) :
    Nonempty (WPres T' fun x =>
      FC.wStepC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0 bs (w x)) := by
  have hk : ∀ x : T', (w x).Y.st.k = p.pres.Y₀.st.k := fun x =>
    (p.pres.e (Set.inclusion hsub x)).k_eq
  have hF : ∀ x : T', (w x).F = p.F₀ := fun x => p.hF (Set.inclusion hsub x)
  obtain ⟨qs⟩ := hS hT hB T' (fun x => FC.wPassC par' (WT F par' γ (ofBox e x)) (w x)) (F.P γ)
    (fun x => F.Pr γ (ofBox e x)) (F.D L) (rqVar_Pr F γ _) hDB (cfg F.par p.pres.Y₀.st.k) p.F₀ bs
    hT' q
  refine ⟨⟨qs.congr fun x => ?_, I1OpStep.cc (I1OpStep.commitBs (cfg F.par p.pres.Y₀.st.k) p.F₀ bs),
    fun x => ?_, fun C => ?_⟩⟩
  · show _ = (I1OpStep.opStep (F.Pr γ (ofBox e x)) (F.D L) (cfg F.par (w x).Y.st.k)
      (FC.wPassC par' (WT F par' γ (ofBox e x)) (w x)) (w x).F bs).1
    rw [hk x, hF x]
  · show (I1OpStep.opStep (F.Pr γ (ofBox e x)) (F.D L) (cfg F.par (w x).Y.st.k)
      (FC.wPassC par' (WT F par' γ (ofBox e x)) (w x)) (w x).F bs).2 = _
    rw [hk x, hF x]; rfl
  · exact hG hT hB hPar T' _ (fun x => (w x).gt) bs hT' q
      (fun C => (p.gt C).comp (measurable_inclusion' hsub)) C

variable (r : RowKey)

/-- **The run is piecewise presented at every clock.** -/
theorem run_wpm (hT : TsumStmt) (hPV : PVStmt) (hPar : ParBorel par') (hDB : DBorel (F.D L))
    (hB : BirthOpStmt L) (hS : StepStmt L) (hC : CPassStmt L) (hPD : PrimDStmt F par' γ L e)
    (hPA : PrimAStmt F par' γ L e) (hG : GateStmt F par' γ L e) (hSt : StartStmt F γ L e r) :
    ∀ j, WPMOn (Set.univ : Set (coords e → ℝ)) fun x => runL F par' γ L e r x j
  | 0 => by
    refine (hSt hT).mono fun T _ _ ⟨p⟩ => ⟨⟨p.strip, I1OpStep.cc I1Geom.reg0, fun _ => rfl,
      fun _ => measurable_const⟩⟩
  | j + 1 => by
    refine (run_wpm hT hPV hPar hDB hB hS hC hPD hPA hG hSt j).bind fun T hTm _ ⟨p⟩ => ?_
    refine (pass_pm F par' γ e hT hPV hPar hC hPD hPA T _ hTm p).bind fun T' hT' hsub ⟨q⟩ => ?_
    exact Piecewise.of hT' (step_wpres F par' γ e hT hPar hDB hB hS hG _ T _ p T' hT' hsub q)

/-- **The states after the pass are piecewise presented at every clock.** -/
theorem passL_pm (hT : TsumStmt) (hPV : PVStmt) (hPar : ParBorel par') (hDB : DBorel (F.D L))
    (hB : BirthOpStmt L) (hS : StepStmt L) (hC : CPassStmt L) (hPD : PrimDStmt F par' γ L e)
    (hPA : PrimAStmt F par' γ L e) (hG : GateStmt F par' γ L e) (hSt : StartStmt F γ L e r)
    (j : ℕ) :
    PMOn (Set.univ : Set (coords e → ℝ)) fun x =>
      FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x j) :=
  (run_wpm F par' γ e r hT hPV hPar hDB hB hS hC hPD hPA hG hSt j).bind fun T hTm _ ⟨p⟩ =>
    pass_pm F par' γ e hT hPV hPar hC hPD hPA T _ hTm p

end Assembly

/-- **The statements of package MEASRUN** at a family (all `L`, keys, rows). -/
structure Pieces (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  tsum : TsumStmt
  pv : PVStmt
  birthOp : ∀ L, BirthOpStmt L
  step : ∀ L, StepStmt L
  cpass : ∀ L, CPassStmt L
  primD : ∀ L e, PrimDStmt F par' γ L e
  primA : ∀ L e, PrimAStmt F par' γ L e
  gate : ∀ L e, GateStmt F par' γ L e
  gapOK : ∀ L e, GapOKStmt F par' γ L e
  prin : ∀ L e n, PrinStmt F γ L e n
  start : ∀ L e r, StartStmt F γ L e r

/-- **`RunMeasT` from the pieces**, the two named hypotheses `ParBorel par'` and `DBorel`. -/
theorem runMeasT_of_pieces {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} (h : Pieces F par' γ)
    (hPar : ParBorel par') (hDB : ∀ L, DBorel (F.D L)) : QPDFullMeas.RunMeasT F par' γ := by
  constructor
  · intro L e r
    have hrun := fun j => passL_pm F par' γ e r h.tsum h.pv hPar (hDB L) (h.birthOp L) (h.step L)
      (h.cpass L) (h.primD L e) (h.primA L e) (h.gate L e) (h.start L e r) j
    have : QPMeasRun.testsSet F par' γ L e r = ⋂ j, Set.univ ∩ {x | ∀ q ∈ I1OpRun.birthsAt (decH r.1) j,
        (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L
          (FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x j)).st.k q.2.2).sites ⊆
          resBox e →
        I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0
          (FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x j)) q} := by
      ext x; simp only [Set.mem_iInter, Set.univ_inter]; rfl
    rw [this]
    refine MeasurableSet.iInter fun j => (hrun j).measurableSet fun T hTm _ ⟨p⟩ => ?_
    have : T ∩ {x | ∀ q ∈ I1OpRun.birthsAt (decH r.1) j,
        (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L
          (FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x j)).st.k q.2.2).sites ⊆
          resBox e →
        I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0
          (FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x j)) q} =
        T ∩ ⋂ q ∈ I1OpRun.birthsAt (decH r.1) j, T ∩ {x |
        (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L
          (FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x j)).st.k q.2.2).sites ⊆
          resBox e →
        I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0
          (FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x j)) q} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun q hq => ⟨h1, h2 q hq⟩⟩, fun ⟨h1, h2⟩ =>
        ⟨h1, fun q hq => (h2 q hq).2⟩⟩
    rw [this]
    refine hTm.inter (MeasurableSet.biInter (List.finite_toSet _).countable fun q _ => ?_)
    exact measurableSet_inter_of_subtype hTm (h.gapOK L e h.tsum (h.birthOp L) T _ hTm p q)
  · intro L e n r t
    have hrun := run_wpm F par' γ e r.1 h.tsum h.pv hPar (hDB L) (h.birthOp L) (h.step L)
      (h.cpass L) (h.primD L e) (h.primA L e) (h.gate L e) (h.start L e r.1) (jOf F.par e)
    have := hrun.measurableSet (A := QPMeasRun.prinSet F par' γ L e n r t) fun T hTm _ ⟨p⟩ =>
      measurableSet_inter_of_subtype hTm (h.prin L e n T _ hTm p r.2 r.1.2.2.1 r.1.2.2.2 t)
    rwa [Set.univ_inter] at this

/-- **The field `meas` of `QXFinal3.Remaining3` from the pieces** and `ParBorel q.par1` (FIN3's
rule is Borel: `dBorel_F3`). -/
theorem meas_field_of_pieces (P : DisorderLaw) (q : QXFinal3.Par)
    (h : ∀ γ, (QXFinal3.F3 P q).InRange γ → Pieces (QXFinal3.F3 P q) q.par1 γ)
    (hPar : ParBorel q.par1) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ :=
  QPDFullMeas.meas_field P q fun γ hγ => runMeasT_of_pieces (h γ hγ) hPar (dBorel_F3 P q)

end QPMR

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPMR
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem dBorel_F3g (P : DisorderLaw) (q : QXFinal3.Par) (L : ℕ) : DBorel ((QXFinal3.F3g Crec P q).D L) :=
  fun Q _ hK => QPDFull.emeas_rotF Q hK

theorem meas_field_of_piecesg (P : DisorderLaw) (q : QXFinal3.Par)
    (h : ∀ γ, (QXFinal3.F3g Crec P q).InRange γ → Pieces (QXFinal3.F3g Crec P q) q.par1 γ)
    (hPar : ParBorel q.par1) :
    ∀ γ, (QXFinal3.F3g Crec P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3g Crec P q) q.par1 γ :=
  QPDFullMeas.meas_fieldg P q fun γ hγ => runMeasT_of_pieces (h γ hγ) hPar (dBorel_F3g (Crec := Crec) P q)

end QPMR
