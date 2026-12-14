import imbrie.RPStep
import imbrie.FHDefs

/-! # FH · tier 2: the action of commits on the operator state, the factorisation, Lemma R

`formal_run.md` §3.2 ((f2), Lemma R), §11 L2. Definitions and the factorisation; the frozen
statements are in `FHTier2.lean`.

* `stripW`: a `GState` with the **register part of its `Geo`** (waiting objects and cores)
  removed. The rule's step stores the register's waiting objects in the state (`RS.geoView`);
  they are not a function of the history (they depend on `nz` of the seeds and on the raises), so
  Lemma R cannot be an equality of `GState`s. The cores are removed too: they are the cores of the
  formal register `fReg` (tier 1), carried beside the state. Kept: the PX state, the origins with
  `I_o, n_o, nz`, liveness, the origin map.
* `opData Z bs x R'`: **the action (f2) of a list of commits** `bs = [(C, B, S)]` on the
  intermediate state `Z`, with the `(cells, cores)` `x` after the step: `RP.ruleDataG` with the
  births and the register supplied from outside (a verbatim copy, `pass Y ↦ Z`, `bsG ↦ bs`,
  `regG.cells ↦ x.cells`; `R'` is only stored in `geo'`, which `stripW` forgets).
* `opStep P D bs x Y := stripW (opData P D (gpassZ P Y) bs x x.toReg).out`.
* `opRun`: **the formal run**: the recursion `opStep` driven by a history from outside, from a
  stripped start `Z0` and a start `x0` of the formal register.
* `factor` (proved): the rule's step, stripped, **is** `opStep` at the births of its own log and
  the `(cells, cores)` of its register (`ruleDataG_eq` is `rfl`; `strip_opData`: the register
  stored in `geo'` is forgotten). That `opStep` does not read the register part of its *input*
  (`FHTier2.opStep_strip`) is not `rfl` (the matchers of `passGeo` see the `Geo`); it is in the
  work order.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.FH

open MBL Matrix ImbrieModel PX.PW PX.RS PX.RP

/-! ## Stripping the register's waiting objects -/

/-- The `Geo` without waiting objects and cores (origins and liveness kept). -/
def stripGeo {L : ℕ} (G : Geo L) : Geo L where
  oIdx := G.oIdx
  origin := G.origin
  live := G.live
  wIdx := Empty
  wInt := fun e => e.elim
  wReq := fun e => e.elim
  cIdx := Empty
  core := fun e => e.elim
  tag := fun e => e.elim
  guard := fun e => e.elim

/-- **A state without the register's waiting objects.** -/
def stripW {L : ℕ} (Y : GState L) : GState L := ⟨Y.st, stripGeo Y.geo, Y.orig⟩

/-! ## The action of commits on the operator state -/

section Op
variable {L : ℕ} (P : Params) (D : Diag L) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
  (x : CC)

/-- The new tables: the commits whose quantum interval meets `Λ`. -/
abbrev OTIdx := {τ : Fin bs.length // (clip L (bs.get τ).2.1).Nonempty}

variable {bs}

def oC (τ : OTIdx (L := L) bs) : PP.Iv := (bs.get τ.1).1
def oB (τ : OTIdx (L := L) bs) : PP.Iv := (bs.get τ.1).2.1

variable (bs)

def oPart : Partition L := partOf L x.cells

def oCell (τ : OTIdx (L := L) bs) : Fin (oPart (L := L) x).n :=
  (oPart (L := L) x).cellOf ((clip L (oB τ)).min' τ.2)

def oRot (C B : PP.Iv) : unitaryGroup (Config L) ℂ :=
  BHFibers.controlled (clip L B) fun e =>
    D.U (clip L B) (BHFibers.slice (clip L B) (birthOp P Z C B) e)

/-- **(f2) on the operator side**: the `StrongData` of the commits `bs` on `Z`, cells `x.cells`. -/
def opStrong : StrongData Z.inter where
  part := oPart x
  isPart := flagOf L x.cells (oPart (L := L) x)
  T := fun c' =>
    if h : ∃ τ : OTIdx (L := L) bs, oCell bs x τ = c' then
      oRot P D Z (oC (Classical.choose h)) (oB (Classical.choose h))
    else 1
  plus := Z.st.plus
  tIdx := OTIdx bs
  tFin := inferInstance
  tCell := oCell bs x
  tCore := fun τ => clip L (oB τ)
  asgA := fun j =>
    if h : ∃ τ : OTIdx (L := L) bs, AsgAtom Z (oB τ) j then some (Classical.choose h) else none
  asgQ := fun q =>
    if h : ∃ τ : OTIdx (L := L) bs, AsgPend P Z (oC τ) q then some (Classical.choose h) else none

/-- Retirement: a live origin with `I_o ⊆ C` for a committed `C` (zero or not). -/
def oRet (o : Z.geo.oIdx) : Bool :=
  decide (Z.geo.live o = true ∧ ∃ τ : OTIdx (L := L) bs, (Z.geo.origin o).I ⊆ clip L (oC τ))

/-- **The action (f2) of the commits `bs` on `Z`**, with the cells `x.cells` after the step; the
register `R'` is only stored in `geo'` (forgotten by `stripW`). -/
def opData (R' : PP.Reg) : GData Z :=
  { opStrong P D Z bs x with
    rel := fun q => decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) && oRet Z bs (Z.orig q)
    ret := oRet Z bs
    geo' := geoView Z.geo (oRet Z bs) R'
    omap := id }

/-- **One formal step**: the (ZN) pass, then the commits `bs`; register part stripped. -/
def opStep (Y : GState L) : GState L := stripW (opData P D (gpassZ P Y) bs x x.toReg).out

end Op

/-! ## The formal run -/

/-- The commits of clock `j` of a history, as triples, in order. -/
def Hist.trips (H : Hist) (j : ℕ) : List (PP.Iv × PP.Iv × PP.Iv) := (H.clock j).map BirthRec.trip

/-- **The formal run** (`formal_run.md` §3.2 `Op^{ex}` in the Lean design; §11 L2 `OpRun`):
from the stripped start `Z0` and the formal register's start `x0`, step `j` is the (ZN) pass and
the commits of clock `j` of `H`, with the formal register at clock `j + 1`; `a j` is the tag. -/
def opRun {L : ℕ} (P : Params) (D : Diag L) (a : ℕ → ℕ) (Z0 : GState L) (x0 : CC) (H : Hist) :
    ℕ → GState L
  | 0 => Z0
  | j + 1 => opStep P D (H.trips j) (fRegFrom a x0 H (j + 1)) (opRun P D a Z0 x0 H j)

/-! ## The factorisation -/

section Facts
variable {L : ℕ} (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
  (Y : GState L) (R : PP.Reg)

/-- **The factorisation of the rule's step** (`formal_run.md` §11 L2: `Strong_k X R =
(opStep X (births log), R′)`): the rule's gated datum on the (ZN) pass, its output stripped, is
`opStep` at the births of the register's log and the `(cells, cores)` of the register after it. -/
theorem ruleDataG_eq (pass : Pass L) :
    ruleDataG P par D gate pass Y R =
      opData P D (pass Y) (bsG P par gate pass Y R) (Reg.cc (regG P par gate pass Y R))
        (regG P par gate pass Y R) :=
  rfl

/-- The output PX state of a gated datum reads only its `StrongData` and its releases. -/
theorem outSt_congr {Z : GState L} (g g' : GData Z) (h1 : g.toStrongData = g'.toStrongData)
    (h2 : g.rel = g'.rel) : g.outSt = g'.outSt := by
  obtain ⟨s, rel, ret, geo', omap⟩ := g
  obtain ⟨s', rel', ret', geo'', omap'⟩ := g'
  cases h1
  cases h2
  unfold GData.outSt
  congr 1
  congr 1
  funext q
  cases q <;> rfl

/-- Stripping forgets the register stored in `geo'`. -/
theorem strip_opData (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC)
    (R' R'' : PP.Reg) :
    stripW (opData P D Z bs x R').out = stripW (opData P D Z bs x R'').out := by
  unfold stripW GData.out
  congr 1
  exact outSt_congr _ _ rfl rfl

theorem factor :
    stripW (ruleDataG P par D gate (gpassZ P) Y R).out =
      opStep P D (bsG P par gate (gpassZ P) Y R) (Reg.cc (regG P par gate (gpassZ P) Y R)) Y := by
  rw [ruleDataG_eq]; exact strip_opData P D _ _ _ _ _

end Facts

end PX.FH
