import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.SJRule

/-!
# I1OpStart: the prefix start with a free mask; the formal run from the prefix; agreement at the rule's window

Source: brief FR12 (`imbrie/fables_opinion.md` §293.3 item 3); `formal_run.md` §5 (the formal run
`𝔚_{H,μ}`: a function of the Hamiltonian, the mask and the history), §6.1 (Theorem A, step
"Prefix"). Log: `I1Op_log.md` §1 (D8, D9).

`SB.start P n ω o L par plus` reads the sample `ω` through three things: the prefix output
`Prefix.run … (SB.mask n ω) … ω …`, its pending families `SB.prun … (SB.mask n ω) … ω …`, and the
bare terms `bareTerm ω o`. They are collected in a **start datum** `SData`; `fstartD` rebuilds the
formal start (with the formal register `reg0`) from a datum.

* `sdata P n μ ω o L`: the datum of a sample with a **free mask** `μ`; `fstart`: the formal start;
  **`strip_start`**: `strip (SB.start …) = fstart P n (SB.mask n ω) ω o L plus`.
* **`formalRunP P par D n μ ω o plus H`**: the formal run from the prefix, a function of the
  parameters, the sample's box data, a free mask and an ARBITRARY history.
* **`agreement_rule`**: the rule's run from the prefix at the rule's window and gate
  (`RT.withRq`, `RP.ruleGate`), stripped, is `formalRunP` at the rule's mask and its own history,
  under the hypotheses of `SJ.rule_run_from_prefix` (nothing else).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace I1OpStart

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.SB I1OpStep I1OpRun
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## The start datum -/

/-- **The data the prefix start reads from the sample and the mask**: the prefix output, its
pending origins as families, the bare terms. -/
structure SData (L N : ℕ) where
  out : Prefix.State L N
  origs : List (POrig L)
  bare : Fin L ⊕ Fin (L + 1) → Op L

/-- The start datum of a sample `ω` with a mask `μ` (the rule's mask is `SB.mask n ω`). -/
def sdata (P : PX.Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ) :
    SData L (K P) :=
  ⟨Prefix.run P.χ n (K P) μ P.γ ω o L (K P), prun P.χ n (K P) μ P.γ ω o L (K P), bareTerm ω o⟩

section D
variable (P : PX.Params) {N : ℕ} (d : SData L N)

/-- The regular records of degree `≥ a_0` of a datum (as `SB.ordFam`). -/
def ordFamD : SFam L := (SFam.ofList d.out.regular).add (tailFam d.out.tail)

abbrev OrdIdxD : Type := {i : (ordFamD d).idx // Keep ((ordFamD d).term i)}

abbrev PosIdxD : Type := {i : Fin d.out.diagonal.length // Keep (d.out.diagonal.get i)}

abbrev PendIdxD : Type :=
  Σ r : Fin d.origs.length,
    {i : (d.origs.get r).fam.idx // KeepP (d.origs.get r) ((d.origs.get r).fam.term i)}

def posTermD (i : PosIdxD d) : Prefix.Regular L := d.out.diagonal.get i.1

def pendTermD (q : PendIdxD d) : Prefix.Regular L := (d.origs.get q.1).fam.term q.2.1

/-- The atoms of a datum (as `SB.atom`). -/
def atomD : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxD d → Atom L (Partition.single L).n
  | .inl b => ⟨d.bare b, .bare b, (Partition.single L).meeting (bareSites b)⟩
  | .inr i => ⟨(posTermD d i).value,
      .pos (posTermD d i).degree (lo _ i.2.2) (tw P (posTermD d i)) (buf (posTermD d i).visit),
      buf (posTermD d i).visit⟩

/-- The pending records of a datum (as `SB.pendEntry`). -/
def pendEntryD (q : PendIdxD d) : PRecord L (Partition.single L).n :=
  ⟨rec P (pendTermD d q) (lo (d.origs.get q.1).seed q.2.2.2), buf (pendTermD d q).visit⟩

/-- The PX state at clock 1 of a datum (as `SB.startSt`). -/
def startStD (plus : Config L) : PX.State L where
  k := 1
  part := Partition.single L
  isPart := fun _ => false
  gate := fun _ => 1
  U := d.out.U
  plus := plus
  aIdx := (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxD d
  aFin := inferInstance
  atom := atomD P d
  ord := ⟨OrdIdxD d, fun i => rec P ((ordFamD d).term i.1) (lo _ i.2.2)⟩
  pend := ⟨PendIdxD d, pendEntryD P d⟩
  Npos := fun y p => ∑ j, (atomD P d j).kind.posW y p
  Nres := fun y p => ∑' q, (pendEntryD P d q).resW y p

/-- The origins of a datum (as `SB.geo0`). -/
def geo0D : Geo L where
  oIdx := Fin d.origs.length
  origin := fun r => origOf L (d.origs.get r)
  live := fun _ => true
  wIdx := Empty
  wInt := fun e => e.elim
  wReq := fun e => e.elim
  cIdx := Empty
  core := fun e => e.elim
  tag := fun e => e.elim
  guard := fun e => e.elim

/-- **The formal start of a datum**: the start state with the formal register `reg0`. -/
def fstartD (plus : Config L) : GState L :=
  ⟨startStD P d plus, geoView (geo0D d) (fun _ => false) I1Geom.reg0, fun q => q.1⟩

end D

/-! ## The rule's start is the start of its datum -/

section Bridge
variable (P : PX.Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)

theorem atom_eq : atom P n ω o L = atomD P (sdata P n (mask n ω) ω o L) := by
  funext j
  rcases j with b | i <;> rfl

theorem startSt_eq (plus : Config L) :
    startSt P n ω o L plus = startStD P (sdata P n (mask n ω) ω o L) plus := by
  have hN : (fun y p => ∑ j, (atom P n ω o L j).kind.posW y p) =
      (fun y p => ∑ j, (atomD P (sdata P n (mask n ω) ω o L) j).kind.posW y p) := by
    rw [atom_eq]
    rfl
  exact state_ext rfl rfl HEq.rfl HEq.rfl rfl rfl rfl HEq.rfl (heq_of_eq (atom_eq P n ω o L))
    HEq.rfl HEq.rfl hN rfl

/-- The formal part of the register after the prefix is empty (`SB.startReg_shape`). -/
theorem cc_startReg (par : PP.RegParams) : cc (startReg P n ω o L par) = I1Geom.reg0 := by
  obtain ⟨h1, h2, -⟩ := startReg_shape P par n ω o L
  show (⟨[], (startReg P n ω o L par).cores, (startReg P n ω o L par).cells, []⟩ : PP.Reg) =
    ⟨[], [], [], []⟩
  rw [h1, h2]

/-- **The formal start of a sample with a free mask.** -/
def fstart (μ : ℤ → Bool) (plus : Config L) : GState L := fstartD P (sdata P n μ ω o L) plus

theorem strip_fstart (μ : ℤ → Bool) (plus : Config L) :
    strip (fstart P n ω o L μ plus) = fstart P n ω o L μ plus := rfl

/-- **The operator part of the rule's start is the formal start at the rule's mask.** -/
theorem strip_start (par : PP.RegParams) (plus : Config L) :
    strip (start P n ω o L par plus) = fstart P n ω o L (mask n ω) plus := by
  refine gstate_ext (startSt_eq P n ω o L plus) ?_ HEq.rfl
  change stripGeo (geoView (geo0 P n ω o L) (fun _ => false) (startReg P n ω o L par)) =
    geoView (geo0D (sdata P n (mask n ω) ω o L)) (fun _ => false) I1Geom.reg0
  rw [stripGeo_geoView, cc_startReg]
  rfl

end Bridge

/-! ## The formal run from the prefix; agreement at the rule's window -/

section Formal
variable (P : PX.Params) (par : PP.RegParams) (D : Diag L) (n : Numerics)

/-- **The formal run from the prefix** (`formal_run.md` §5 as far as tier 2 goes): a function of
the parameters `P` (its window `P.rq` included), the sample (through the start datum), a free
mask `μ` and an ARBITRARY history `H`; the pass is the (ZN) pass `gpassZ P`. -/
def formalRunP (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L) (H : I1Hist.Hist) :
    ℕ → GState L × PP.Reg :=
  formalRun P par D (gpassZ P) (fstart P n ω o L μ plus) I1Geom.reg0 H

/-- **Agreement from the prefix**: the rule's run from `SB.start`, gated at the steps `< N`, is
the formal run from the prefix at the rule's mask along its own history. -/
theorem agreement_prefix (gate : GateRule L) (ω : Disorder) (o : ℤ) (plus : Config L) (N : ℕ)
    (hg : ∀ j < N, IsGated P (ruleDataG P par D gate (gpassZ P)
      (runStW P par D gate (start P n ω o L par plus) (startReg P n ω o L par) j).1
      (runStW P par D gate (start P n ω o L par plus) (startReg P n ω o L par) j).2)) :
    ∀ j ≤ N, stripPair (runStW P par D gate (start P n ω o L par plus) (startReg P n ω o L par) j) =
      formalRunP P par D n (mask n ω) ω o plus
        (runHist P par (gpassZ P) gate
          (runStW P par D gate (start P n ω o L par plus) (startReg P n ω o L par)) N) j := by
  intro j hj
  rw [agreement_runStW P par D gate _ _ N hg j hj]
  unfold formalRunP
  rw [formalRun_congr_start P par D (gpassZ P) (Y0' := fstart P n ω o L (mask n ω) plus)
    (F0' := I1Geom.reg0)
    ((strip_start P n ω o L par plus).trans (strip_fstart P n ω o L (mask n ω) plus).symm)
    (cc_startReg P n ω o L par)]

end Formal

/-- **Agreement for the rule's run at the rule's window and gate** (headline): under the
hypotheses of `SJ.rule_run_from_prefix` (`SB.Hyp`, `Small`, `Compat` of `P`), the rule's run from
the prefix at `RT.withRq bp P ω o` with `RP.ruleGate`, stripped, is the formal run from the prefix
at the rule's mask along its own history, at every step `j ≤ N`. -/
theorem agreement_rule (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ}
    {ω : Disorder} {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts)
    (h : Hyp P par n C ω) (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) :
    ∀ j ≤ N, stripPair (runStW (RT.withRq bp P ω o) par D (ruleGate bp (RT.withRq bp P ω o) ω o)
        (start (RT.withRq bp P ω o) n ω o L par plus) (startReg (RT.withRq bp P ω o) n ω o L par) j) =
      formalRunP (RT.withRq bp P ω o) par D n (mask n ω) ω o plus
        (runHist (RT.withRq bp P ω o) par (gpassZ (RT.withRq bp P ω o))
          (ruleGate bp (RT.withRq bp P ω o) ω o)
          (runStW (RT.withRq bp P ω o) par D (ruleGate bp (RT.withRq bp P ω o) ω o)
            (start (RT.withRq bp P ω o) n ω o L par plus)
            (startReg (RT.withRq bp P ω o) n ω o L par)) N) j :=
  agreement_prefix (RT.withRq bp P ω o) par D n (ruleGate bp (RT.withRq bp P ω o) ω o) ω o plus N
    (fun j _ => (PX.SJ.rule_run_from_prefix bp plus D θ0 K h hSm hK j).2.2.2.2.1)

end I1OpStart
