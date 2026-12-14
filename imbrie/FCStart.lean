import imbrie.I1ZSkel
import imbrie.I1ZDefs
import imbrie.I1YDefs
import imbrie.I1OpStart

/-!
# FCStart · the canonical start with a free mask: `startYm` (FC round, decision 1)

Design: `FC_design.md` §1. The canonical start of the run is the (ZN) start with syntactic weights and
the paper's roster, `I1YDefs.startY` (maintainer's decision 1). `startY P n ω o L par plus` reads the
mask of the sample (`SB.mask n ω`) and carries the prefix register `SB.startReg`. The formal and the
completed runs need it **with a free mask** `μ` (FR §5: `𝔚_{H,μ}`; as `I1OpStart.fstart` is
`SB.start` with a free mask) and with the empty formal register (FR: no core, no waiting object
before clock 0). This file writes `I1YDefs`' section `Values` once more with `SB.mask n ω` replaced by
`μ` and `SB.out`, `SB.origs`, `SB.ordFam` by the prefix run at `μ`, and nothing else changed:

* `outYm`, `origsYm`, `ordFamYm`: the prefix run, its pending origins and its ordinary family at `μ`;
* `startStYm`: the PX state (clock 1, singleton cells, the prefix frame, the live names of the paper's
  roster with their syntactic weights, operators the prefix sectors at `μ`);
* `fstartY P n μ ω o L plus`: **the canonical formal start** (live origins; formal register `reg0`).

Bridges (frozen, `FC_workorder.md` item S1): `startStYm P n (mask n ω) ω o L plus = startStY …`
(`startStYm_mask`) and `strip (startY P n ω o L par plus) = fstartY P n (mask n ω) ω o L plus`
(`strip_startY`, the analogue of `I1OpStart.strip_start`).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace PX.FC

open MBL ImbrieModel PX.PW PX.RS PX.SB I1ZSkel I1ZDefs I1YDefs
open Birth.Stage (Numerics)

variable {L : ℕ}

section Values
variable (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ)

/-- The prefix run at the mask `μ` (as `SB.out` at `SB.mask n ω`). -/
def outYm : Prefix.State L (K P) := Prefix.run P.χ n (K P) μ P.γ ω o L (K P)

/-- The pending origins of the prefix at `μ` (as `SB.origs`). -/
def origsYm : List (POrig L) := prun P.χ n (K P) μ P.γ ω o L (K P)

/-- The regular records of degree `≥ a_0` at `μ` (as `SB.ordFam`). -/
def ordFamYm : SFam L :=
  (SFam.ofList (outYm P n μ ω o L).regular).add (tailFam (outYm P n μ ω o L).tail)

/-- The paper's roster at `μ`. -/
abbrev sOutYm : I1ZRoster.RState L := yOut P μ o L
abbrev sOrigsYm : List (I1ZRoster.ROrig L) := yOrigs P μ o L

theorem outRelYm : RunRel (outYm P n μ ω o L) (sOutYm P μ o L) :=
  I1YSkel.run_relY P.χ n (K P) μ P.γ ω o L (K P)

def ordIsoYm : FIso (ordFamYm P n μ ω o L) (ordFamR (sOutYm P μ o L)) :=
  FIso.add (FIso.ofList (outRelYm P n μ ω o L).reg) (tailIso _ _ (outRelYm P n μ ω o L).tail)

def origOLYm : OL (origsYm P n μ ω o L) (sOrigsYm P μ o L) :=
  I1YSkel.prunOLY P.χ n (K P) μ P.γ ω o L (K P)

def origIdxYm (r : Fin (sOrigsYm P μ o L).length) : Fin (origsYm P n μ ω o L).length :=
  Fin.cast (origOLYm P n μ ω o L).length.symm r

def ordTermYm (i : OrdIdxR (sOutYm P μ o L)) : Prefix.Regular L :=
  (ordFamYm P n μ ω o L).term ((ordIsoYm P n μ ω o L).e.symm i.1)

def posTermYm (i : PosIdxR (sOutYm P μ o L)) : Prefix.Regular L :=
  (outYm P n μ ω o L).diagonal.get (Fin.cast (outRelYm P n μ ω o L).diag.length.symm i.1)

def pendTermYm (q : PendIdxR (sOrigsYm P μ o L)) : Prefix.Regular L :=
  ((origsYm P n μ ω o L).get (origIdxYm P n μ ω o L q.1)).fam.term
    (((origOLYm P n μ ω o L).get (origIdxYm P n μ ω o L q.1)).e.symm q.2.1)

abbrev seedYm (r : Fin (sOrigsYm P μ o L).length) : Prefix.Regular L :=
  ((origsYm P n μ ω o L).get (origIdxYm P n μ ω o L r)).seed

def atomOpYm : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY (sOutYm P μ o L) → Op L
  | .inl b => bareTerm ω o b
  | .inr i => (posTermYm P n μ ω o L i.1).value

def atomYm (j : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY (sOutYm P μ o L)) :
    Atom L (Partition.single L).n :=
  ⟨atomOpYm P n μ ω o L j, kindY _ j, bookY _ j⟩

def ordEntryYm (i : OrdIdxY (sOutYm P μ o L)) : Record L (Partition.single L).n :=
  recR (ordTermYm P n μ ω o L i.1).value (ordRT _ i.1) i.1.2

def pendEntryYm (q : PendIdxY (sOrigsYm P μ o L)) : PRecord L (Partition.single L).n :=
  precR _ (pendTermYm P n μ ω o L q.1).value q.1

/-- **The PX state of the canonical start at the mask `μ`** (`I1YDefs.startStY` with `μ`). -/
def startStYm (plus : Config L) : State L where
  k := 1
  part := Partition.single L
  isPart := fun _ => false
  gate := fun _ => 1
  U := (outYm P n μ ω o L).U
  plus := plus
  aIdx := (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY (sOutYm P μ o L)
  aFin := inferInstance
  atom := atomYm P n μ ω o L
  ord := ⟨OrdIdxY (sOutYm P μ o L), ordEntryYm P n μ ω o L⟩
  pend := ⟨PendIdxY (sOrigsYm P μ o L), pendEntryYm P n μ ω o L⟩
  Npos := fun y p => ∑ j, (kindY (sOutYm P μ o L) j).posW y p
  Nres := fun y p => ∑' q : PendIdxY (sOrigsYm P μ o L), (precR (sOrigsYm P μ o L) 0 q.1).resW y p

/-- The flag "nonzero at creation" of a live origin (read from the sample, as `I1YDefs.nzY`). -/
def nzYm (r : OrigIdxY (sOrigsYm P μ o L)) : Bool :=
  decide ((seedYm P n μ ω o L r.1).value ≠ 0)

/-- The live origins of the start; no waiting object, no core. -/
def geo0Ym : Geo L where
  oIdx := OrigIdxY (sOrigsYm P μ o L)
  origin := fun r => origR _ r.1 (nzYm P n μ ω o L r)
  live := fun _ => true
  wIdx := Empty
  wInt := fun e => e.elim
  wReq := fun e => e.elim
  cIdx := Empty
  core := fun e => e.elim
  tag := fun e => e.elim
  guard := fun e => e.elim

/-- **The canonical formal start** at the mask `μ`: `startStYm`, the live origins, the empty formal
register `reg0` (the analogue of `I1OpStart.fstart`). -/
def fstartY (plus : Config L) : GState L where
  st := startStYm P n μ ω o L plus
  geo := geoView (geo0Ym P n μ ω o L) (fun _ => false) I1Geom.reg0
  orig := fun q => ⟨q.1.1, live_orig P μ o q⟩

end Values

/-! ## Bridges to `I1YDefs.startY` (frozen; `FC_workorder.md` item S1) -/

section Bridge
variable (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)

/-- **At the sample's mask, the PX state is `startY`'s.** -/
theorem startStYm_mask (plus : Config L) :
    startStYm P n (mask n ω) ω o L plus = startStY P n ω o L plus := by
  refine I1OpStep.state_ext rfl rfl HEq.rfl HEq.rfl rfl rfl rfl HEq.rfl ?_ ?_ ?_ rfl rfl
  · exact heq_of_eq (funext fun j => by cases j <;> rfl)
  · exact HEq.rfl
  · exact HEq.rfl

/-- **The operator part of `startY` is the canonical formal start at the sample's mask.** -/
theorem strip_startY (par : PP.RegParams) (plus : Config L) :
    I1OpStep.strip (startY P n ω o L par plus) = fstartY P n (mask n ω) ω o L plus := by
  refine I1OpStep.gstate_ext (startStYm_mask P n ω o L plus).symm ?_ HEq.rfl
  show I1OpStep.stripGeo (geoView (geo0Y P n ω o L) (fun _ => false) (startReg P n ω o L par)) =
    geoView (geo0Ym P n (mask n ω) ω o L) (fun _ => false) I1Geom.reg0
  rw [I1OpStep.stripGeo_geoView, I1OpStart.cc_startReg]
  rfl

end Bridge

end PX.FC
