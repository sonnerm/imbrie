import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.I1RLRun
import imbrie.I1RLStep
import imbrie.I1RLStepAux
import imbrie.I1RLStepIso
import imbrie.I1RPVal
import imbrie.QLPass
import imbrie.QLRun
import imbrie.QPRLCov
import imbrie.QPRLV2
import imbrie.QUO2aRun
import imbrie.QULbSep

/-! # QUGCfStep · one strong step of two PROVIDER runs (rotations from providers, any unitaries)

Round of 2026-12-07 21:00, extra worker `QUGCf` (ring-birth inertness in provider form). Log:
`imbrie/QU_GCF_log.md`.

The provider run copy `QUO2aRun.wRunR` executes the births of a clock with the step datum
`QUO2aRun.stepDataT P Z R bs t` (the rotation of the birth `bs.get i` is the unitary `t i`, any unitary)
and writes the new tables by mode (`QUO2aRun.outR`: canonically or as `T A T*`). QULb's and QUGCe's step
lemmas are written for `FH.opData P D Z bs x R`, whose rotations are the rule's. Here the step of two
provider runs is redone, reusing what does not see the rotations:

* `reval` (a state with its operator values and gates replaced) and `isoReval` (a correspondence of
  names is blind to operator values: every field is the old one); `valAgree_reval`;
* **`outT_eq`**: the stripped provider output IS the FH output of any rule `D` with its operator values
  replaced (`reval`), so the names of the provider output are those of `I1RLStepIso.stepIso`. Proved through
  `revalG` (the output's names written without the rotations): `outR_withT`, `reval_eq_revalG`, one anchor
  lemma per field (`rG_*`, `rv_*`, `oW_*`). (Lean note: proving the GState equation by `rfl` per field makes
  the kernel compare the two outputs as whole states, hence the gates `T' c · S c` against `g.T c · S c`;
  that comparison unfolds the matrix products and times out. The anchors avoid it: 8 s for the file.)
* the factors of `T` for a provider (`facsT_eq`, `T_casesT`, `T_sCellT`), `RotSupp` (every birth's
  rotation lives on `clip S ∪ Vᶜ`, a birth whose guard lies in `V` on its guard: QUGCe's wording,
  F4 of `QU_GCE_log.md`), `rotSupp_own` (the run's own rotations satisfy it under `GuardSepR`),
  `facs_commT`, `perm_facsT`, **`nearFactorsT`** (the near factors of the two provider steps agree when
  the rotations agree at the births whose guard meets the filter box);
* **`stepLocT`**: one strong step of two provider runs (same births, same register, same table modes):
  `LocEq Kv` before the step gives `LocEq K` after it, from QULb's `StepSt2R`, the supports `RotSupp` of
  both providers and the agreement of the two providers at the births whose guard meets `Kv`. The tables
  of the near births (assigned sums, `QULb.nearStep_ofR`) do not see the rotations; the far rotations,
  whatever unitaries they are, cancel in `T = N · M` (`QPRLCov.NearSplit`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW PX.RS

namespace QUGCfStep

open I1RLDefs I1RPVal QLRun I1OpStep QUO2aRun
open PX.FH I1RLStepAux I1RLStepIso QLPass QPRLCov QPRLV2 QULb

variable {L : ℕ}

/-! ## 1. Names do not see operator values -/

/-- **A state with the operators of its atoms, ordinary and pending records and its gates replaced**
(everything else, names and metadata included, is the state's). -/
def reval (Y : GState L) (fa : Y.st.aIdx → Op L) (fo : Y.st.ord.idx → Op L)
    (fp : Y.st.pend.idx → Op L) (fg : Fin Y.st.part.n → unitaryGroup (Config L) ℂ) : GState L :=
  ⟨{ Y.st with
      gate := fg
      atom := fun a => { Y.st.atom a with op := fa a }
      ord := ⟨Y.st.ord.idx, fun i => { Y.st.ord.entry i with op := fo i }⟩
      pend := ⟨Y.st.pend.idx, fun q => { Y.st.pend.entry q with op := fp q }⟩ }, Y.geo, Y.orig⟩

/-- **A correspondence of names is blind to the operator values** (every field is the old one). -/
def isoReval {K : Finset (Fin L)} {Y Y' : GState L} (e : LocIso K Y Y')
    (fa : Y.st.aIdx → Op L) (fo : Y.st.ord.idx → Op L) (fp : Y.st.pend.idx → Op L)
    (fg : Fin Y.st.part.n → unitaryGroup (Config L) ℂ)
    (fa' : Y'.st.aIdx → Op L) (fo' : Y'.st.ord.idx → Op L) (fp' : Y'.st.pend.idx → Op L)
    (fg' : Fin Y'.st.part.n → unitaryGroup (Config L) ℂ) :
    LocIso K (reval Y fa fo fp fg) (reval Y' fa' fo' fp' fg') where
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

/-- **The values agree along `isoReval`** as soon as the new operator values agree along `e`. -/
theorem valAgree_reval {K : Finset (Fin L)} {Y Y' : GState L} (e : LocIso K Y Y')
    (fa : Y.st.aIdx → Op L) (fo : Y.st.ord.idx → Op L) (fp : Y.st.pend.idx → Op L)
    (fg : Fin Y.st.part.n → unitaryGroup (Config L) ℂ)
    (fa' : Y'.st.aIdx → Op L) (fo' : Y'.st.ord.idx → Op L) (fp' : Y'.st.pend.idx → Op L)
    (fg' : Fin Y'.st.part.n → unitaryGroup (Config L) ℂ)
    (ha : ∀ x : ASub K Y, fa' (e.ea x).1 = fa x.1) (ho : ∀ i : OSub K Y, fo' (e.eo i).1 = fo i.1)
    (hp : ∀ q : PSub K Y, fp' (e.ep q).1 = fp q.1) :
    ValAgree (isoReval e fa fo fp fg fa' fo' fp' fg') :=
  ⟨ha, ho, hp⟩

theorem pledger_ext {n : ℕ} {A A' : PX.PLedger L n} (h1 : A.idx = A'.idx)
    (h2 : HEq A.entry A'.entry) : A = A' := by
  cases A
  cases A'
  cases h1; cases h2
  rfl

/-- A new table of the provider output: its operator is canonical or `T A T*` by its mode; its kind and
booking are the run's. -/
theorem outAtom_inr {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx) :
    outAtom g cn (.inr τ) =
      ⟨cond (cn τ) (canonTab (g.tCore τ) (g.Atab τ)) (g.Ftab τ), .table (g.tCore τ) (g.rho τ),
        {g.tCell τ}⟩ := by
  show cond (cn τ)
      (⟨canonTab (g.tCore τ) (g.Atab τ), .table (g.tCore τ) (g.rho τ), {g.tCell τ}⟩ : Atom L g.part.n)
      (g.toStrongData.out.atom (.inr τ)) = _
  cases cn τ <;> rfl

/-! ## 2. Re-rotated step data (generic), and the provider output -/

section WithT
variable {Z : GState L}

/-- **A step datum with its rotations replaced** (everything else is `g`'s). -/
def withT (g : GData Z) (T' : Fin g.part.n → unitaryGroup (Config L) ℂ) : GData Z :=
  { g with T := T' }

theorem Ftab_withT (g : GData Z) (T' : Fin g.part.n → unitaryGroup (Config L) ℂ) (τ : g.tIdx) :
    (withT g T').Ftab τ =
      ((withT g T').Tall : Op L) * g.Atab τ * star ((withT g T').Tall : Op L) := rfl

/-- The atom operators of the re-rotated output, on `g`'s atom names. -/
def opsAg (g : GData Z) (T' : Fin g.part.n → unitaryGroup (Config L) ℂ) (cn : g.tIdx → Bool) :
    ({j // g.asgA j = none} ⊕ g.tIdx) → Op L
  | .inl j => (Z.st.atom j.1).op
  | .inr τ => cond (cn τ) (canonTab (g.tCore τ) (g.Atab τ)) ((withT g T').Ftab τ)

/-- The operators of the ordinary records of the re-rotated output. -/
def opsOg (g : GData Z) (T' : Fin g.part.n → unitaryGroup (Config L) ℂ) :
    (Z.st.ord.idx ⊕ g.Rel) → Op L
  | .inl i => ((withT g T').Tall : Op L) * (Z.st.ord.entry i).op * star ((withT g T').Tall : Op L)
  | .inr q => ((withT g T').Tall : Op L) * (Z.st.pend.entry q.1).op * star ((withT g T').Tall : Op L)

/-- The operators of the pending records of the re-rotated output that stay. -/
def opsPg (g : GData Z) (T' : Fin g.part.n → unitaryGroup (Config L) ℂ) : g.Stay → Op L :=
  fun q => ((withT g T').Tall : Op L) * (Z.st.pend.entry q.1).op * star ((withT g T').Tall : Op L)

/-- The gates of the re-rotated output: `T'_{c'} · S_{c'}` (the old gates do not read `T`). -/
def gW (g : GData Z) (T' : Fin g.part.n → unitaryGroup (Config L) ℂ) :
    Fin g.part.n → unitaryGroup (Config L) ℂ :=
  fun c' => T' c' * (withT g T').oldGates c'

end WithT

/-! ### The names of a step output, written without the rotations

The kernel must never compare the output of `withT g T'` with the output of `g` as whole states: their
gates `T' c · S c` and `g.T c · S c` differ, and the comparison unfolds the matrix products. Every
field is therefore compared with an anchor that does not mention `T` (`revalG`). -/

section RevalG
variable {Z : GState L}

/-- The kind of an atom of the output of `g` (it does not read the rotations). -/
def kindG (g : GData Z) : ({j // g.asgA j = none} ⊕ g.tIdx) → AtomKind L
  | .inl j => (Z.inter.st.atom j.1).kind
  | .inr τ => .table (g.tCore τ) (g.rho τ)

/-- The booking of an atom of the output of `g`. -/
def bookG (g : GData Z) : ({j // g.asgA j = none} ⊕ g.tIdx) → Finset (Fin g.part.n)
  | .inl j => Z.inter.st.part.rebook g.part (Z.inter.st.atom j.1).book
  | .inr τ => {g.tCell τ}

/-- The atoms of the output of `g` with the operators `fa`. -/
def atomG (g : GData Z) (fa : ({j // g.asgA j = none} ⊕ g.tIdx) → Op L) :
    ({j // g.asgA j = none} ⊕ g.tIdx) → Atom L g.part.n :=
  fun a => ⟨fa a, kindG g a, bookG g a⟩

/-- The ordinary records of the output of `g` with the operators `fo`. -/
def ordG (g : GData Z) (fo : (Z.st.ord.idx ⊕ g.Rel) → Op L) :
    (Z.st.ord.idx ⊕ g.Rel) → Record L g.part.n
  | .inl i => ⟨fo (.inl i), (Z.st.ord.entry i).grade, (Z.st.ord.entry i).anchor,
      (Z.st.ord.entry i).weight, Z.st.part.rebook g.part (Z.st.ord.entry i).book⟩
  | .inr q => ⟨fo (.inr q), (Z.st.pend.entry q.1).grade, (Z.st.pend.entry q.1).anchor,
      (Z.st.pend.entry q.1).weight, Z.st.part.rebook g.part (Z.st.pend.entry q.1).base⟩

/-- The pending records of the output of `g` with the operators `fp`. -/
def pendG (g : GData Z) (fp : g.Stay → Op L) : g.Stay → PRecord L g.part.n :=
  fun q => ⟨⟨fp q, (Z.st.pend.entry q.1).grade, (Z.st.pend.entry q.1).anchor,
    (Z.st.pend.entry q.1).weight, Z.st.part.rebook g.part (Z.st.pend.entry q.1).book⟩,
    Z.st.part.rebook g.part (Z.st.pend.entry q.1).base⟩

/-- **The output of `g` with given operator values and gates**: names, metadata and register view are
those of `g`'s output, written without the rotations. -/
def revalG (g : GData Z) (fa : ({j // g.asgA j = none} ⊕ g.tIdx) → Op L)
    (fo : (Z.st.ord.idx ⊕ g.Rel) → Op L) (fp : g.Stay → Op L)
    (fg : Fin g.part.n → unitaryGroup (Config L) ℂ) : GState L :=
  ⟨{ k := Z.st.k + 1
     part := g.part
     isPart := g.isPart
     gate := fg
     U := Z.st.U
     plus := g.plus
     aIdx := {j // g.asgA j = none} ⊕ g.tIdx
     aFin := inferInstance
     atom := atomG g fa
     ord := ⟨Z.st.ord.idx ⊕ g.Rel, ordG g fo⟩
     pend := ⟨g.Stay, pendG g fp⟩
     Npos := Z.st.Npos
     Nres := Z.st.Nres }, FH.stripGeo g.geo', fun q => g.omap (Z.orig q.1)⟩

section Fields
variable (g : GData Z) (fa : ({j // g.asgA j = none} ⊕ g.tIdx) → Op L)
  (fo : (Z.st.ord.idx ⊕ g.Rel) → Op L) (fp : g.Stay → Op L)
  (fg : Fin g.part.n → unitaryGroup (Config L) ℂ)

theorem rG_k : (revalG g fa fo fp fg).st.k = Z.st.k + 1 := rfl
theorem rG_part : (revalG g fa fo fp fg).st.part = g.part := rfl
theorem rG_isPart : HEq (revalG g fa fo fp fg).st.isPart g.isPart := HEq.rfl
theorem rG_gate : HEq (revalG g fa fo fp fg).st.gate fg := HEq.rfl
theorem rG_U : (revalG g fa fo fp fg).st.U = Z.st.U := rfl
theorem rG_plus : (revalG g fa fo fp fg).st.plus = g.plus := rfl
theorem rG_aIdx : (revalG g fa fo fp fg).st.aIdx = ({j // g.asgA j = none} ⊕ g.tIdx) := rfl
theorem rG_atom : HEq (revalG g fa fo fp fg).st.atom (atomG g fa) := HEq.rfl
theorem rG_ord :
    HEq (revalG g fa fo fp fg).st.ord (⟨Z.st.ord.idx ⊕ g.Rel, ordG g fo⟩ : Ledger L g.part.n) :=
  HEq.rfl
theorem rG_pend :
    HEq (revalG g fa fo fp fg).st.pend (⟨g.Stay, pendG g fp⟩ : PLedger L g.part.n) := HEq.rfl
theorem rG_Npos : (revalG g fa fo fp fg).st.Npos = Z.st.Npos := rfl
theorem rG_Nres : (revalG g fa fo fp fg).st.Nres = Z.st.Nres := rfl
theorem rG_geo : (revalG g fa fo fp fg).geo = FH.stripGeo g.geo' := rfl
theorem rG_orig : HEq (revalG g fa fo fp fg).orig (fun q : g.Stay => g.omap (Z.orig q.1)) := HEq.rfl

theorem rv_k : (reval (stripW g.out) fa fo fp fg).st.k = Z.st.k + 1 := rfl
theorem rv_part : (reval (stripW g.out) fa fo fp fg).st.part = g.part := rfl
theorem rv_isPart : HEq (reval (stripW g.out) fa fo fp fg).st.isPart g.isPart := HEq.rfl
theorem rv_gate : HEq (reval (stripW g.out) fa fo fp fg).st.gate fg := HEq.rfl
theorem rv_U : (reval (stripW g.out) fa fo fp fg).st.U = Z.st.U := rfl
theorem rv_plus : (reval (stripW g.out) fa fo fp fg).st.plus = g.plus := rfl
theorem rv_aIdx :
    (reval (stripW g.out) fa fo fp fg).st.aIdx = ({j // g.asgA j = none} ⊕ g.tIdx) := rfl
theorem rv_atom : HEq (reval (stripW g.out) fa fo fp fg).st.atom (atomG g fa) := by
  refine heq_of_eq (funext fun a => ?_)
  rcases a with j | τ <;> rfl
theorem rv_ord : HEq (reval (stripW g.out) fa fo fp fg).st.ord
    (⟨Z.st.ord.idx ⊕ g.Rel, ordG g fo⟩ : Ledger L g.part.n) := by
  refine heq_of_eq (I1OpStep.ledger_ext rfl (heq_of_eq (funext fun i => ?_)))
  rcases i with i | q <;> rfl
theorem rv_pend : HEq (reval (stripW g.out) fa fo fp fg).st.pend
    (⟨g.Stay, pendG g fp⟩ : PLedger L g.part.n) :=
  heq_of_eq (pledger_ext rfl (heq_of_eq (funext fun _ => rfl)))
theorem rv_Npos : (reval (stripW g.out) fa fo fp fg).st.Npos = Z.st.Npos := rfl
theorem rv_Nres : (reval (stripW g.out) fa fo fp fg).st.Nres = Z.st.Nres := rfl
theorem rv_geo : (reval (stripW g.out) fa fo fp fg).geo = FH.stripGeo g.geo' := rfl
theorem rv_orig :
    HEq (reval (stripW g.out) fa fo fp fg).orig (fun q : g.Stay => g.omap (Z.orig q.1)) := HEq.rfl

end Fields

/-- **The output of `g` with other operator values is `revalG`** (generic: the operator values and gates
are variables). -/
theorem reval_eq_revalG (g : GData Z) (fa : ({j // g.asgA j = none} ⊕ g.tIdx) → Op L)
    (fo : (Z.st.ord.idx ⊕ g.Rel) → Op L) (fp : g.Stay → Op L)
    (fg : Fin g.part.n → unitaryGroup (Config L) ℂ) :
    reval (stripW g.out) fa fo fp fg = revalG g fa fo fp fg :=
  I1OpStep.gstate_ext
    (I1OpStep.state_ext ((rv_k g fa fo fp fg).trans (rG_k g fa fo fp fg).symm)
      ((rv_part g fa fo fp fg).trans (rG_part g fa fo fp fg).symm)
      ((rv_isPart g fa fo fp fg).trans (rG_isPart g fa fo fp fg).symm)
      ((rv_gate g fa fo fp fg).trans (rG_gate g fa fo fp fg).symm)
      ((rv_U g fa fo fp fg).trans (rG_U g fa fo fp fg).symm)
      ((rv_plus g fa fo fp fg).trans (rG_plus g fa fo fp fg).symm)
      ((rv_aIdx g fa fo fp fg).trans (rG_aIdx g fa fo fp fg).symm)
      (Subsingleton.helim (congrArg Fintype
        ((rv_aIdx g fa fo fp fg).trans (rG_aIdx g fa fo fp fg).symm)) _ _)
      ((rv_atom g fa fo fp fg).trans (rG_atom g fa fo fp fg).symm)
      ((rv_ord g fa fo fp fg).trans (rG_ord g fa fo fp fg).symm)
      ((rv_pend g fa fo fp fg).trans (rG_pend g fa fo fp fg).symm)
      ((rv_Npos g fa fo fp fg).trans (rG_Npos g fa fo fp fg).symm)
      ((rv_Nres g fa fo fp fg).trans (rG_Nres g fa fo fp fg).symm))
    ((rv_geo g fa fo fp fg).trans (rG_geo g fa fo fp fg).symm)
    ((rv_orig g fa fo fp fg).trans (rG_orig g fa fo fp fg).symm)

section FieldsW
variable (g : GData Z) (T' : Fin g.part.n → unitaryGroup (Config L) ℂ) (cn : g.tIdx → Bool)

theorem oW_k : (stripW (outR (withT g T') cn)).st.k = Z.st.k + 1 := rfl
theorem oW_part : (stripW (outR (withT g T') cn)).st.part = g.part := rfl
theorem oW_isPart : HEq (stripW (outR (withT g T') cn)).st.isPart g.isPart := HEq.rfl
theorem oW_gate : HEq (stripW (outR (withT g T') cn)).st.gate (gW g T') := HEq.rfl
theorem oW_U : (stripW (outR (withT g T') cn)).st.U = Z.st.U := rfl
theorem oW_plus : (stripW (outR (withT g T') cn)).st.plus = g.plus := rfl
theorem oW_aIdx :
    (stripW (outR (withT g T') cn)).st.aIdx = ({j // g.asgA j = none} ⊕ g.tIdx) := rfl
theorem oW_atom : HEq (stripW (outR (withT g T') cn)).st.atom (atomG g (opsAg g T' cn)) := by
  refine heq_of_eq (funext fun a => ?_)
  rcases a with j | τ
  · rfl
  · exact (outAtom_inr (withT g T') cn τ).trans rfl
theorem oW_ord : HEq (stripW (outR (withT g T') cn)).st.ord
    (⟨Z.st.ord.idx ⊕ g.Rel, ordG g (opsOg g T')⟩ : Ledger L g.part.n) := by
  refine heq_of_eq (I1OpStep.ledger_ext rfl (heq_of_eq (funext fun i => ?_)))
  rcases i with i | q <;> rfl
theorem oW_pend : HEq (stripW (outR (withT g T') cn)).st.pend
    (⟨g.Stay, pendG g (opsPg g T')⟩ : PLedger L g.part.n) :=
  heq_of_eq (pledger_ext rfl (heq_of_eq (funext fun _ => rfl)))
theorem oW_Npos : (stripW (outR (withT g T') cn)).st.Npos = Z.st.Npos := rfl
theorem oW_Nres : (stripW (outR (withT g T') cn)).st.Nres = Z.st.Nres := rfl
theorem oW_geo : (stripW (outR (withT g T') cn)).geo = FH.stripGeo g.geo' := rfl
theorem oW_orig :
    HEq (stripW (outR (withT g T') cn)).orig (fun q : g.Stay => g.omap (Z.orig q.1)) := HEq.rfl

end FieldsW

/-- **The stripped re-rotated output (table modes `cn`) is `revalG`** with the re-rotated operator values
and gates (generic in the step datum). -/
theorem outR_withT (g : GData Z) (T' : Fin g.part.n → unitaryGroup (Config L) ℂ) (cn : g.tIdx → Bool) :
    stripW (outR (withT g T') cn) =
      revalG g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T') :=
  I1OpStep.gstate_ext
    (I1OpStep.state_ext
      ((oW_k g T' cn).trans (rG_k g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)
      ((oW_part g T' cn).trans
        (rG_part g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)
      ((oW_isPart g T' cn).trans
        (rG_isPart g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)
      ((oW_gate g T' cn).trans
        (rG_gate g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)
      ((oW_U g T' cn).trans (rG_U g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)
      ((oW_plus g T' cn).trans
        (rG_plus g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)
      ((oW_aIdx g T' cn).trans
        (rG_aIdx g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)
      (Subsingleton.helim (congrArg Fintype ((oW_aIdx g T' cn).trans
        (rG_aIdx g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)) _ _)
      ((oW_atom g T' cn).trans
        (rG_atom g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)
      ((oW_ord g T' cn).trans
        (rG_ord g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)
      ((oW_pend g T' cn).trans
        (rG_pend g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)
      ((oW_Npos g T' cn).trans
        (rG_Npos g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)
      ((oW_Nres g T' cn).trans
        (rG_Nres g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm))
    ((oW_geo g T' cn).trans (rG_geo g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)
    ((oW_orig g T' cn).trans
      (rG_orig g (opsAg g T' cn) (opsOg g T') (opsPg g T') (gW g T')).symm)

end RevalG

section Out
variable (P : Params) (D : RS.Diag L) (Z : GState L) (R : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))
  (rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ) (cm : (PP.Iv × PP.Iv × PP.Iv) → Bool)

/-- **The step datum of a provider** at the state `Z`: the birth `c` is rotated by `rot c`. -/
abbrev gT : GData Z := stepDataT P Z R bs (fun i => rot (bs.get i))

/-- **The stripped output of a provider step**, the new table of the birth `c` written by the mode
`cm c` (as `QUO2aRun.wStepR` passes them). -/
abbrev OutT : GState L := stripW (outR (gT P Z R bs rot) (fun τ => cm (bs.get τ.1)))

/-- **The stripped provider output is the FH output of the rule `D` with other operator values**
(and gates): the names, the metadata, the register view do not read the rotations. -/
theorem outT_eq :
    OutT P Z R bs rot cm =
      reval (Out P D Z bs (FH.Reg.cc R) R)
        (opsAg (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T (fun τ => cm (bs.get τ.1)))
        (opsOg (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T)
        (opsPg (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T)
        (gW (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T) :=
  (outR_withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T
      (fun τ => cm (bs.get τ.1))).trans
    (reval_eq_revalG (FH.opData P D Z bs (FH.Reg.cc R) R) _ _ _ _).symm

end Out

/-! ## 3. The factors of `T` for a provider -/

section Fac
variable {P : Params} {Z : GState L} {R : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
  {rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ}

theorem facsT_eq :
    facs (gT P Z R bs rot).toStrongData = List.ofFn (gT P Z R bs rot).T := by
  show List.map Prod.snd (List.ofFn _) = _
  rw [List.map_ofFn]
  rfl

theorem T_casesT (c' : Fin (sPart L R).n) :
    (gT P Z R bs rot).T c' = 1 ∨
      ∃ τ : TIx L bs, sCell R bs τ = c' ∧ (gT P Z R bs rot).T c' = rot (bs.get τ.1) := by
  by_cases hex : ∃ τ : TIx L bs, sCell R bs τ = c'
  · refine Or.inr ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
    show (if h : ∃ τ : TIx L bs, sCell R bs τ = c' then rot (bs.get (Classical.choose h).1) else 1) = _
    simp only [hex, ↓reduceDIte]
  · left
    show (if h : ∃ τ : TIx L bs, sCell R bs τ = c' then rot (bs.get (Classical.choose h).1) else 1) = _
    simp only [hex, ↓reduceDIte]

theorem T_sCellT (hinj : Function.Injective (sCell (L := L) R bs)) (τ : TIx L bs) :
    (gT P Z R bs rot).T (sCell R bs τ) = rot (bs.get τ.1) := by
  have hex : ∃ τ' : TIx L bs, sCell R bs τ' = sCell R bs τ := ⟨τ, rfl⟩
  show (if h : ∃ τ' : TIx L bs, sCell R bs τ' = sCell R bs τ then
    rot (bs.get (Classical.choose h).1) else 1) = _
  simp only [hex, ↓reduceDIte]
  rw [hinj (Classical.choose_spec hex)]

end Fac

/-- **The supports of the rotations of a step**, relative to the value box `V` (QUGCe's wording, F4 of
`QU_GCE_log.md`): the rotation of every birth (with `B` meeting the volume) lives on `clip S ∪ Vᶜ`; the
rotation of a birth whose guard lies in `V` lives on its guard. Any unitary with these supports is
allowed: nothing asks it to diagonalise anything. -/
structure RotSupp (rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (V : Finset (Fin L)) : Prop where
  out : ∀ c ∈ bs, (clip L c.2.1).Nonempty → MFI.SupportedOn (clip L c.2.2 ∪ Vᶜ) (rot c : Op L)
  near : ∀ c ∈ bs, (clip L c.2.1).Nonempty → clip L c.2.2 ⊆ V →
    MFI.SupportedOn (clip L c.2.2) (rot c : Op L)

/-- **The run's own rotations satisfy `RotSupp`** under QULb's `GuardSepR` (`rot_supp_out`,
`rot_supp_near`). -/
theorem rotSupp_own {P : Params} (D : RS.Diag L) {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {x : CC} {V : Finset (Fin L)} (gs : GuardSepR P Z bs x V)
    (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2) :
    RotSupp (fun c => sRot P D Z c.1 c.2.1) bs V :=
  ⟨fun c hc hB => rot_supp_out (D := D) gs hc hB (ha0 c hc).2,
    fun c hc hB hS => rot_supp_near (D := D) gs hc hB (ha0 c hc).2 hS⟩

section Comm
variable {P : Params} {Z : GState L} {R : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
  {rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ} {V W : Finset (Fin L)}

/-- **A birth whose guard misses `W ⊆ V` gives a factor supported off `W`.** -/
theorem nearP_farT (hs : RotSupp rot bs V) (hWV : W ⊆ V) {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ bs)
    (hB : (clip L c.2.1).Nonempty) (hn : ¬ NearK W c) : nearP W (rot c) = false := by
  refine nearP_of_supp (hs.out c hc hB) ?_
  rw [Finset.disjoint_left]
  intro s hs' hsW
  rcases Finset.mem_union.1 hs' with h | h
  · exact hn ⟨s, Finset.mem_inter.2 ⟨h, hsW⟩⟩
  · exact (Finset.mem_compl.1 h) (hWV hsW)

/-- **Near and far: two rotations of distinct births commute when the first is near.** -/
theorem rot_commT (hs : RotSupp rot bs V) (hWV : W ⊆ V)
    (hin : ∀ c ∈ bs, NearK W c → clip L c.2.2 ⊆ V)
    (disj : ∀ τ τ' : TIx L bs, τ ≠ τ' →
      Disjoint (clip L (bs.get τ.1).2.2) (clip L (bs.get τ'.1).2.2))
    {τ τ' : TIx L bs} (hne : τ ≠ τ') (hn : nearP W (rot (bs.get τ.1)) = true) :
    Commute (rot (bs.get τ.1)) (rot (bs.get τ'.1)) := by
  have m := List.get_mem bs τ.1
  have m' := List.get_mem bs τ'.1
  have hN : NearK W (bs.get τ.1) := by
    by_contra h
    rw [nearP_farT hs hWV m τ.2 h] at hn
    exact absurd hn (by simp)
  have hSV := hin _ m hN
  refine commute_of_coe (BoundedMBL.commute_supported_disjoint (hs.near _ m τ.2 hSV)
    (hs.out _ m' τ'.2) ?_)
  rw [Finset.disjoint_left]
  intro s h1 h2
  rcases Finset.mem_union.1 h2 with h | h
  · exact Finset.disjoint_left.1 (disj τ τ' hne) h1 h
  · exact (Finset.mem_compl.1 h) (hSV h1)

/-- **A near factor of `T` commutes with every factor of `T`** (provider form of QULb's
`facs_commR`). -/
theorem facs_commT (hs : RotSupp rot bs V) (hWV : W ⊆ V)
    (hin : ∀ c ∈ bs, NearK W c → clip L c.2.2 ⊆ V)
    (disj : ∀ τ τ' : TIx L bs, τ ≠ τ' →
      Disjoint (clip L (bs.get τ.1).2.2) (clip L (bs.get τ'.1).2.2)) :
    (facs (gT P Z R bs rot).toStrongData).Pairwise
      (fun u v => nearP W u = true ∨ nearP W v = true → Commute u v) := by
  rw [facsT_eq, List.pairwise_ofFn]
  intro i j hij hnear
  rcases T_casesT (P := P) (Z := Z) (rot := rot) i with hi | ⟨τi, hτi, hi⟩
  · rw [hi]; exact Commute.one_left _
  rcases T_casesT (P := P) (Z := Z) (rot := rot) j with hj | ⟨τj, hτj, hj⟩
  · rw [hj]; exact Commute.one_right _
  rw [hi, hj] at hnear ⊢
  have hne : τi ≠ τj := by
    rintro rfl
    exact (ne_of_lt hij) (hτi.symm.trans hτj)
  rcases hnear with h | h
  · exact rot_commT hs hWV hin disj hne h
  · exact (rot_commT hs hWV hin disj (Ne.symm hne) h).symm

/-- **The near factors of `T`, as a multiset, are the near rotations of the births.** -/
theorem mfilter_facsT (hinj : Function.Injective (sCell (L := L) R bs)) (W : Finset (Fin L)) :
    Multiset.filter (fun u => nearP W u = true) (↑(facs (gT P Z R bs rot).toStrongData)) =
      Multiset.filter (fun u => nearP W u = true)
        ((Finset.univ : Finset (TIx L bs)).val.map fun τ => rot (bs.get τ.1)) := by
  have hfin : (Finset.univ.filter fun c' => nearP W ((gT P Z R bs rot).T c') = true) =
      (Finset.univ.filter fun τ : TIx L bs => nearP W (rot (bs.get τ.1)) = true).map
        ⟨sCell R bs, hinj⟩ := by
    ext c'
    constructor
    · intro h
      have h' := (Finset.mem_filter.1 h).2
      rcases T_casesT (P := P) (Z := Z) (rot := rot) c' with h1 | ⟨τ, h2, h3⟩
      · rw [h1, nearP_one] at h'; exact absurd h' (by simp)
      · exact Finset.mem_map.2 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3 ▸ h'⟩, h2⟩
    · intro h
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_map.1 h
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show nearP W ((gT P Z R bs rot).T (sCell R bs τ)) = true
      rw [T_sCellT hinj]; exact (Finset.mem_filter.1 hτ).2
  rw [facsT_eq, ← Fin.univ_val_map, Multiset.filter_map, Multiset.filter_map]
  have e1 : Multiset.filter ((fun u => nearP W u = true) ∘ (gT P Z R bs rot).T) Finset.univ.val =
      (Finset.univ.filter fun c' => nearP W ((gT P Z R bs rot).T c') = true).val := by
    rw [Finset.filter_val]; rfl
  have e2 : Multiset.filter ((fun u => nearP W u = true) ∘ fun τ : TIx L bs => rot (bs.get τ.1))
      Finset.univ.val =
      (Finset.univ.filter fun τ : TIx L bs => nearP W (rot (bs.get τ.1)) = true).val := by
    rw [Finset.filter_val]; rfl
  rw [e1, e2, hfin, Finset.map_val]
  exact (Multiset.map_map (gT P Z R bs rot).T (sCell R bs) _).trans
    (Multiset.map_congr rfl fun τ _ => T_sCellT hinj τ)

/-- **The near factors of `T` are the near rotations of the near births** (list order of `bs`). -/
theorem perm_facsT (hs : RotSupp rot bs V) (hWV : W ⊆ V)
    (hinj : Function.Injective (sCell (L := L) R bs)) :
    ((facs (gT P Z R bs rot).toStrongData).filter (nearP W)).Perm
      (((bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map rot).filter
        (nearP W)) := by
  rw [← Multiset.coe_eq_coe]
  have h1 := mfilter_facsT (P := P) (Z := Z) (rot := rot) hinj W
  rw [Multiset.filter_coe] at h1
  simp only [Bool.decide_eq_true] at h1
  have h2 := map_sub_univ bs (fun c => (clip L c.2.1).Nonempty) rot
  have h2' : ((Finset.univ : Finset (TIx L bs)).val.map fun τ => rot (bs.get τ.1)) =
      ↑((bs.filter fun c => decide ((clip L c.2.1).Nonempty)).map rot) := by
    convert h2
  rw [h1, h2']
  rw [Multiset.filter_coe]
  simp only [Bool.decide_eq_true]
  rw [Multiset.coe_eq_coe, List.filter_map, List.filter_map, List.filter_filter, List.filter_filter]
  apply List.Perm.of_eq
  congr 1
  apply List.filter_congr
  intro c hc
  by_cases hn : NearK W c
  · simp [hn]
  · by_cases hB : (clip L c.2.1).Nonempty
    · have := nearP_farT hs hWV hc hB hn
      simp [Function.comp, this]
    · simp [hB]

end Comm

/-- **The near factors of two provider steps agree** (same births, same register): the rotations agree
at the births whose guard meets the filter box `W`; every rotation has the supports `RotSupp` at `V`. -/
theorem nearFactorsT {P : Params} {Z Z' : GState L} {R : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {rot rot' : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ} {V W : Finset (Fin L)}
    (hWV : W ⊆ V) (hin : ∀ c ∈ bs, NearK W c → clip L c.2.2 ⊆ V) (hs : RotSupp rot bs V)
    (hs' : RotSupp rot' bs V)
    (disj : ∀ τ τ' : TIx L bs, τ ≠ τ' →
      Disjoint (clip L (bs.get τ.1).2.2) (clip L (bs.get τ'.1).2.2))
    (hinj : Function.Injective (sCell (L := L) R bs))
    (heq : ∀ c ∈ bs, (clip L c.2.1).Nonempty → NearK W c → rot c = rot' c) :
    NearFactorsR W (gT P Z R bs rot).toStrongData (gT P Z' R bs rot').toStrongData := by
  have hrot : (bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map rot =
      (bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map rot' := by
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨hcm, hcq⟩ := List.mem_filter.1 hc
    have hcq' : (clip L c.2.1).Nonempty ∧ NearK W c := by simpa using hcq
    exact heq c hcm hcq'.1 hcq'.2
  refine ⟨facs_commT hs hWV hin disj, facs_commT hs' hWV hin disj, ?_⟩
  refine (perm_facsT (P := P) (Z := Z) hs hWV hinj).trans ?_
  rw [hrot]
  exact (perm_facsT (P := P) (Z := Z') hs' hWV hinj).symm

/-! ## 4. One strong step of two provider runs -/

open I1RLStep I1RLRun in
/-- **One strong step of two provider runs** (same births `bs`, same register `R`, same table modes
`cm`; the rotations `rot`, `rot'` any unitaries): `LocEq Kv` before the step gives `LocEq K` after it,
from QULb's `StepSt2R` (record supports, `GuardSepR` at `Kv` on both sides, a filter box), `InterOK` of
both intermediate states, (A0) of the births, the supports `RotSupp` of both providers at `Kv`, and the
agreement of the two providers at the births whose guard meets `Kv`. `D` is any rule (only the names
of `I1RLStepIso.stepIso` and the assigned sums are taken from the FH step, neither reads it). -/
theorem stepLocT (D : RS.Diag L) {P : Params} {Z Z' : GState L} {R : PP.Reg}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} {rot rot' : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ}
    (cm : (PP.Iv × PP.Iv × PP.Iv) → Bool) {K Kv : Finset (Fin L)} (hK : K ⊆ Kv)
    (h : LocEq Kv Z Z') (i1 : InterOK Z) (i2 : InterOK Z')
    (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (hst : StepSt2R P P Z Z' bs bs (FH.Reg.cc R) (FH.Reg.cc R) K Kv)
    (hs : RotSupp rot bs Kv) (hs' : RotSupp rot' bs Kv)
    (heq : ∀ c ∈ bs, (clip L c.2.1).Nonempty → NearK Kv c → rot c = rot' c) :
    LocEq K (OutT P Z R bs rot cm) (OutT P Z' R bs rot' cm) := by
  obtain ⟨e, hv⟩ := h
  have hy : Hyp P P Z Z' bs bs (FH.Reg.cc R) (FH.Reg.cc R) K :=
    { ha := rfl, p2 := i1.1, p2' := i2.1, bb := i1.2, bb' := i2.2, near := rfl, a0 := ha0,
      a0' := ha0, cells := fun _ _ _ => Iff.rfl }
  obtain ⟨W, hW⟩ := hst.box
  -- the assigned sums of the near tables (they do not see the rotations)
  have hns := nearStep_ofR (D := D) R R hy rfl e hv hst.gs hst.gs' hW
  -- the near factors of the two provider steps
  have hfac : NearFactorsR W (gT P Z R bs rot).toStrongData (gT P Z' R bs rot').toStrongData :=
    nearFactorsT hW.wv hW.inV hs hs' hst.gs.disj hst.gs.cellInj
      (fun c hc hB hn => heq c hc hB (nearK_mono hW.wv hn))
  have hsplit := nearSplit_of_factorsR hfac
  -- the same split, read on the re-rotated FH data (definitionally the provider data)
  have hsplit' : NearSplit W (withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall
      (withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall := hsplit
  have hconj : ∀ F : Op L, MFI.SupportedOn K F →
      ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) * F *
          star ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) =
        ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) * F *
          star ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) :=
    fun F hF => conj_of_nearSplit hsplit' (supp_mono hF hW.kw)
  refine (congrArg₂ (LocEq K) (outT_eq P D Z R bs rot cm) (outT_eq P D Z' R bs rot' cm)).mpr
    ⟨isoReval (stepIso (D := D) (D' := D) R R hy (e.mono hK)) _ _ _ _ _ _ _ _,
      valAgree_reval _ _ _ _ _ _ _ _ _ ?_ ?_ ?_⟩
  · -- atoms: unassigned atoms keep their operators; new tables inside `K`
    rintro ⟨j | τ, hj⟩
    · exact hv.atom ⟨j.1, (aSupp_sub_newA (FH.Reg.cc R) Z j.1).trans (hj.trans hK)⟩
    · have hg := tabE_get hy ⟨τ, hj⟩
      have ha : (FH.opData P D Z' bs (FH.Reg.cc R) R).Atab (tabE hy ⟨τ, hj⟩).1 =
          (FH.opData P D Z bs (FH.Reg.cc R) R).Atab τ := hns.atab τ hj
      have hsupp : MFI.SupportedOn W ((FH.opData P D Z bs (FH.Reg.cc R) R).Atab τ) :=
        hns.atab_supp τ hj
      have hT : (FH.opData P D Z' bs (FH.Reg.cc R) R).tCore (tabE hy ⟨τ, hj⟩).1 =
          (FH.opData P D Z bs (FH.Reg.cc R) R).tCore τ := by
        show clip L (bs.get (tabE hy ⟨τ, hj⟩).1.1).2.1 = clip L (bs.get τ.1).2.1
        rw [hg]
      have hF : (withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Ftab
            (tabE hy ⟨τ, hj⟩).1 =
          (withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Ftab τ := by
        refine (Ftab_withT _ _ _).trans (Eq.trans ?_ (Ftab_withT _ _ _).symm)
        refine (congrArg (fun A : Op L =>
          ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) * A *
            star ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L))
          ha).trans ?_
        exact conj_of_nearSplit hsplit' hsupp
      show cond (cm (bs.get (tabE hy ⟨τ, hj⟩).1.1))
          (canonTab ((FH.opData P D Z' bs (FH.Reg.cc R) R).tCore (tabE hy ⟨τ, hj⟩).1)
            ((FH.opData P D Z' bs (FH.Reg.cc R) R).Atab (tabE hy ⟨τ, hj⟩).1))
          ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Ftab (tabE hy ⟨τ, hj⟩).1) =
        cond (cm (bs.get τ.1))
          (canonTab ((FH.opData P D Z bs (FH.Reg.cc R) R).tCore τ)
            ((FH.opData P D Z bs (FH.Reg.cc R) R).Atab τ))
          ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Ftab τ)
      rw [hg, hT, ha, hF]
  · -- ordinary records: carried ones and released ones
    rintro ⟨i | r, hi⟩
    · have hi1 : oSupp Z i ⊆ Kv := (oSupp_sub_newO (FH.Reg.cc R) Z i).trans (hi.trans hK)
      have hi2 : oSupp Z i ⊆ K := (oSupp_sub_newO (FH.Reg.cc R) Z i).trans hi
      show ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) *
          (Z'.st.ord.entry (e.eo ⟨i, hi1⟩).1).op *
          star ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) =
        ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) *
          (Z.st.ord.entry i).op *
          star ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L)
      rw [hv.ord ⟨i, hi1⟩]
      exact hconj _ (supp_mono (hst.osup i) ((Finset.subset_insert _ _).trans hi2))
    · have hr := pSub_of_newR hy.p2 hy.bb r.1 hi
      have hr1 : pSupp Z r.1 ⊆ Kv ∧ (Z.ori r.1).I.Nonempty := ⟨hr.1.trans hK, hr.2⟩
      show ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) *
          (Z'.st.pend.entry (e.ep ⟨r.1, hr1⟩).1).op *
          star ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) =
        ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) *
          (Z.st.pend.entry r.1).op *
          star ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L)
      rw [hv.pend ⟨r.1, hr1⟩]
      exact hconj _ (supp_mono (hst.psup r.1) ((base_sub_pSupp Z r.1).trans hr.1))
  · -- pending records that stay
    intro s
    have hs1 : pSupp Z s.1.1 ⊆ K := (pSupp_sub_newP (FH.Reg.cc R) Z s.1.1).trans s.2.1
    have hs2 : pSupp Z s.1.1 ⊆ Kv ∧ (Z.ori s.1.1).I.Nonempty := ⟨hs1.trans hK, s.2.2⟩
    show ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) *
        (Z'.st.pend.entry (e.ep ⟨s.1.1, hs2⟩).1).op *
        star ((withT (FH.opData P D Z' bs (FH.Reg.cc R) R) (gT P Z' R bs rot').T).Tall : Op L) =
      ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L) *
        (Z.st.pend.entry s.1.1).op *
        star ((withT (FH.opData P D Z bs (FH.Reg.cc R) R) (gT P Z R bs rot).T).Tall : Op L)
    rw [hv.pend ⟨s.1.1, hs2⟩]
    exact hconj _ (supp_mono (hst.psup s.1.1) ((base_sub_pSupp Z s.1.1).trans hs1))

end QUGCfStep
