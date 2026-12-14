import imbrie.I1ZRoster
import imbrie.I1ZSkel
import imbrie.I1YRoster
import imbrie.I1YSkel
import imbrie.I1ZDefs

/-! # I1YDefs · the start with the paper's roster: `startY` (stage Y-1)

Round `i1c`, worker Z2. Log `I1Y_log.md` §1. Sources: `formal_run.md` §2.3 (the roster), §4 ((ZN));
`rule_spec.md` 1.3.2 (origins `o_c` only for `c ∈ 𝒪_j`), 1.3.4 (output state); `I1ZDefs` (the
(ZN) start `startZ`, whose definitions are reused here wherever the index type allows).

**`startY`** is `I1ZDefs.startZ` with the roster `I1YRoster.yRun`/`yPrun` (the paper's roster: the
split's scalar on the roster) and **only the live names**: an ordinary name, a positive atom, a
pending name, an origin is kept iff its syntactic weight is nonzero (`OrdIdxY`, `PosIdxY`,
`PendIdxY`, `OrigIdxY`). The flag reads the roster only (no value). Everything else is `startZ`'s:
grade, anchor, weight (the syntactic one, BT §3.3 with `c_0 = c_1 = 1`), booking, the operator of a
name is the actual prefix sector behind it (through `I1ZSkel`'s isomorphisms), clock 1, singleton
cells, gate `1`, the prefix frame, bare atoms, the flag `nz` read from the sample, the register
`SB.startReg` (whose dropped seeds are zero, `nz = false`, so G1 ignores them).

Proved here: `startY_roster` (the roster of `startY` is a function of the mask alone, `rfl`),
`lemmaR_startY` (Lemma R (i) at the start), the data of every name are those of its sector
(`*_skY`), and **every dropped name is the zero sector at every sample** (`ordTermY_zero`,
`posTermY_zero`, `pendTermY_zero`), from `I1YSkel.run_zero`, `prun_zero`. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace I1YDefs

open MBL ImbrieModel PX PX.PW PX.RS PX.SB I1ZRoster I1ZSkel I1ZDefs I1YRoster I1YSkel
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## The paper's roster of the start, a function of the mask -/

section Roster
variable (P : Params) (μ : ℤ → Bool) (o : ℤ) (L : ℕ)

/-- The paper's roster of the prefix output (`a_0 − 1` stages and storage horizon, as `SB.out`). -/
def yOut : RState L := yRun (K P) μ o L (K P)

/-- The paper's roster of the pending origins of the prefix (as `SB.origs`). -/
def yOrigs : List (ROrig L) := yPrun (K P) μ o L (K P)

end Roster

/-- **Live ordinary names**: `I1ZDefs`' names (anchor in `Λ`) with nonzero syntactic weight. -/
abbrev OrdIdxY (s : RState L) : Type := {i : OrdIdxR s // (ordRT s i).wt ≠ 0}

/-- **Live positive atoms.** -/
abbrev PosIdxY (s : RState L) : Type := {i : PosIdxR s // (posRT s i).wt ≠ 0}

/-- **Live pending names.** -/
abbrev PendIdxY (os : List (ROrig L)) : Type := {q : PendIdxR os // (pendRT os q).wt ≠ 0}

/-- **Live origins**: the soft letters and the `o_c` of off-diagonal live `c`. -/
abbrev OrigIdxY (os : List (ROrig L)) : Type := {r : Fin os.length // (os.get r).seed.wt ≠ 0}

/-- The kinds of the atoms (bare terms; live positive atoms with the syntactic weight). -/
def kindY (s : RState L) : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY s → AtomKind L
  | .inl b => .bare b
  | .inr i => kindR s (.inr i.1)

/-- The bookings of the atoms. -/
def bookY (s : RState L) :
    (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY s → Finset (Fin (Partition.single L).n)
  | .inl b => bookR s (.inl b)
  | .inr i => bookR s (.inr i.1)

/-- A live pending name has a live origin (`I1YRoster.yPrun_dead`). -/
theorem live_orig (P : Params) (μ : ℤ → Bool) (o : ℤ) (q : PendIdxY (yOrigs P μ o L)) :
    ((yOrigs P μ o L).get q.1.1).seed.wt ≠ 0 := by
  intro h
  exact q.2 (yPrun_dead (K P) μ o (K P) _ (List.get_mem _ _) h q.1.2.1)

/-- **The roster of a start from the roster lists** (as `I1ZDefs.rosterR`, live names only). -/
def rosterRYof (s : RState L) (os : List (ROrig L))
    (hl : ∀ q : PendIdxY os, (os.get q.1.1).seed.wt ≠ 0) (plus : Config L) : Roster L where
  k := 1
  part := Partition.single L
  isPart := fun _ => false
  plus := plus
  aIdx := (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY s
  akind := fun j => eraseρ (kindY s j)
  abook := bookY s
  oIdx := OrdIdxY s
  ometa := fun i => ((ordRT s i.1).deg, rlo _ i.1.2, ((ordRT s i.1).wt : ℝ), buf (ordRT s i.1).visit)
  pIdx := PendIdxY os
  pmeta := fun q => ((pendRT os q.1).deg, rlo _ q.1.2.2, ((pendRT os q.1).wt : ℝ),
    buf (pendRT os q.1).visit, buf (pendRT os q.1).visit)
  Npos := fun y p => ∑ j, (kindY s j).posW y p
  Nres := fun y p => ∑' q : PendIdxY os, (precR os 0 q.1).resW y p
  gIdx := OrigIdxY os
  gmeta := fun r => (buf (os.get r.1).seed.visit, (os.get r.1).seed.deg, true)
  orig := fun q => ⟨q.1.1, hl q⟩

/-- **The paper's roster of the start**, from `a_0`, the mask, the offset, the volume and the plus
label alone. -/
def rosterRY (P : Params) (μ : ℤ → Bool) (o : ℤ) (L : ℕ) (plus : Config L) : Roster L :=
  rosterRYof (yOut P μ o L) (yOrigs P μ o L) (live_orig P μ o) plus

/-! ## The actual sectors behind the names -/

section Values
variable (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)

/-- The paper's roster at the sample's mask. -/
abbrev sOutY : RState L := yOut P (mask n ω) o L
abbrev sOrigsY : List (ROrig L) := yOrigs P (mask n ω) o L

/-- The prefix output has the shape of the paper's roster (`I1YSkel.run_relY`). -/
theorem outRelY : RunRel (out P n ω o L) (sOutY P n ω o L) :=
  run_relY P.χ n (K P) (mask n ω) P.γ ω o L (K P)

/-- The ordinary family of `SB` against the paper's roster. -/
def ordIsoY : FIso (ordFam P n ω o L) (ordFamR (sOutY P n ω o L)) :=
  FIso.add (FIso.ofList (outRelY P n ω o L).reg) (tailIso _ _ (outRelY P n ω o L).tail)

/-- The pending origins of `SB` against the paper's roster. -/
def origOLY : OL (origs P n ω o L) (sOrigsY P n ω o L) :=
  prunOLY P.χ n (K P) (mask n ω) P.γ ω o L (K P)

/-- The prefix origin behind a roster origin. -/
def origIdxY (r : Fin (sOrigsY P n ω o L).length) : Fin (origs P n ω o L).length :=
  Fin.cast (origOLY P n ω o L).length.symm r

/-- The sector behind an ordinary name. -/
def ordTermY (i : OrdIdxR (sOutY P n ω o L)) : Prefix.Regular L :=
  (ordFam P n ω o L).term ((ordIsoY P n ω o L).e.symm i.1)

/-- The sector behind a positive atom. -/
def posTermY (i : PosIdxR (sOutY P n ω o L)) : Prefix.Regular L :=
  (out P n ω o L).diagonal.get (Fin.cast (outRelY P n ω o L).diag.length.symm i.1)

/-- The sector behind a pending name. -/
def pendTermY (q : PendIdxR (sOrigsY P n ω o L)) : Prefix.Regular L :=
  ((origs P n ω o L).get (origIdxY P n ω o L q.1)).fam.term
    (((origOLY P n ω o L).get (origIdxY P n ω o L q.1)).e.symm q.2.1)

/-- The origin record behind a roster origin. -/
abbrev seedY (r : Fin (sOrigsY P n ω o L).length) : Prefix.Regular L :=
  ((origs P n ω o L).get (origIdxY P n ω o L r)).seed

/-- The operators of the atoms. -/
def atomOpY : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY (sOutY P n ω o L) → Op L
  | .inl b => bareTerm ω o b
  | .inr i => (posTermY P n ω o L i.1).value

/-- The atoms: the bare terms of `boxHam` and the live positive atoms. -/
def atomY (j : (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY (sOutY P n ω o L)) :
    Atom L (Partition.single L).n :=
  ⟨atomOpY P n ω o L j, kindY _ j, bookY _ j⟩

def ordEntryY (i : OrdIdxY (sOutY P n ω o L)) : Record L (Partition.single L).n :=
  recR (ordTermY P n ω o L i.1).value (ordRT _ i.1) i.1.2

def pendEntryY (q : PendIdxY (sOrigsY P n ω o L)) : PRecord L (Partition.single L).n :=
  precR _ (pendTermY P n ω o L q.1).value q.1

/-- **The start with the paper's roster, PX state at clock 1.** Registers: `N⁺(y,p)` = the
syntactic weight of the live positive atoms at `(y,p)`, `N^R(y,p)` = that of the live pending stock. -/
def startStY (plus : Config L) : State L where
  k := 1
  part := Partition.single L
  isPart := fun _ => false
  gate := fun _ => 1
  U := (out P n ω o L).U
  plus := plus
  aIdx := (Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY (sOutY P n ω o L)
  aFin := inferInstance
  atom := atomY P n ω o L
  ord := ⟨OrdIdxY (sOutY P n ω o L), ordEntryY P n ω o L⟩
  pend := ⟨PendIdxY (sOrigsY P n ω o L), pendEntryY P n ω o L⟩
  Npos := fun y p => ∑ j, (kindY (sOutY P n ω o L) j).posW y p
  Nres := fun y p => ∑' q : PendIdxY (sOrigsY P n ω o L), (precR (sOrigsY P n ω o L) 0 q.1).resW y p

/-- The flag "nonzero at creation" of a live origin, read from the sample (as `I1ZDefs.nzZ`). -/
def nzY (r : OrigIdxY (sOrigsY P n ω o L)) : Bool :=
  decide ((seedY P n ω o L r.1).value ≠ 0)

/-- The live origins of the start, all live in the register's sense, no waiting object or core. -/
def geo0Y : Geo L where
  oIdx := OrigIdxY (sOrigsY P n ω o L)
  origin := fun r => origR _ r.1 (nzY P n ω o L r)
  live := fun _ => true
  wIdx := Empty
  wInt := fun e => e.elim
  wReq := fun e => e.elim
  cIdx := Empty
  core := fun e => e.elim
  tag := fun e => e.elim
  guard := fun e => e.elim

/-- **The start of the rule's run with the paper's roster**: `startStY`, the live origins, the
waiting objects and cores of `SB.startReg`. -/
def startY (par : PP.RegParams) (plus : Config L) : GState L where
  st := startStY P n ω o L plus
  geo := geoView (geo0Y P n ω o L) (fun _ => false) (startReg P n ω o L par)
  orig := fun q => ⟨q.1.1, live_orig P (mask n ω) o q⟩

end Values

/-! ## Lemma R (i) at the start -/

section Thms
variable (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)

/-- **The roster of `startY` is the image of the sample-free paper's roster.** -/
theorem startY_roster (par : PP.RegParams) (plus : Config L) :
    rosterView (startY P n ω o L par plus) = rosterRY P (mask n ω) o L plus := rfl

theorem rosterRYof_congr {s s' : RState L} {os os' : List (ROrig L)} (hs : s = s') (hos : os = os')
    (hl : ∀ q : PendIdxY os, (os.get q.1.1).seed.wt ≠ 0)
    (hl' : ∀ q : PendIdxY os', (os'.get q.1.1).seed.wt ≠ 0) (plus : Config L) :
    rosterRYof s os hl plus = rosterRYof s' os' hl' plus := by
  subst hs; subst hos; rfl

theorem yOut_congr {P P' : Params} (hK : K P = K P') {μ μ' : ℤ → Bool} {o : ℤ}
    (h : ∀ i : Fin L, μ (o + i) = μ' (o + i)) : yOut P μ o L = yOut P' μ' o L := by
  unfold yOut; rw [hK]; exact yRun_congr _ h _

theorem yOrigs_congr {P P' : Params} (hK : K P = K P') {μ μ' : ℤ → Bool} {o : ℤ}
    (h : ∀ i : Fin L, μ (o + i) = μ' (o + i)) : yOrigs P μ o L = yOrigs P' μ' o L := by
  unfold yOrigs; rw [hK]; exact yPrun_congr _ h _

/-- **Lemma R (i) at the start, paper's roster**: two samples (any parameters with the same `a_0`,
any numerics, any registers) whose masks agree on `Λ` give starts with the same roster. -/
theorem lemmaR_startY {P P' : Params} {n n' : Numerics} {ω ω' : Disorder} {o : ℤ}
    {par par' : PP.RegParams} {plus : Config L} (hK : K P = K P')
    (h : ∀ i : Fin L, mask n ω (o + i) = mask n' ω' (o + i)) :
    rosterView (startY P n ω o L par plus) = rosterView (startY P' n' ω' o L par' plus) := by
  rw [startY_roster, startY_roster]
  exact rosterRYof_congr L (yOut_congr L hK h) (yOrigs_congr L hK h) _ _ plus

/-- **The roster's data are the data of the actual sectors.** -/
theorem ordTermY_sk (i : OrdIdxR (sOutY P n ω o L)) :
    skOf (ordTermY P n ω o L i) = (ordRT _ i).sk :=
  (ordIsoY P n ω o L).sk_symm i.1

theorem posTermY_sk (i : PosIdxR (sOutY P n ω o L)) :
    skOf (posTermY P n ω o L i) = (posRT _ i).sk :=
  (outRelY P n ω o L).diag.get _

theorem pendTermY_sk (q : PendIdxR (sOrigsY P n ω o L)) :
    skOf (pendTermY P n ω o L q) = (pendRT _ q).sk :=
  ((origOLY P n ω o L).get (origIdxY P n ω o L q.1)).sk_symm q.2.1

theorem seedY_sk (r : Fin (sOrigsY P n ω o L).length) :
    skOf (seedY P n ω o L r) = ((sOrigsY P n ω o L).get r).seed.sk :=
  (origOLY P n ω o L).seed (origIdxY P n ω o L r)

/-! ## A dropped name is the zero sector -/

theorem ordIsoY_zero : HoldsF Qz (ordIsoY P n ω o L) :=
  holds_add (holds_ofList (run_zero P.χ n (K P) (mask n ω) P.γ ω o L (K P)).reg)
    (tailIso_holds (closed_zero P.χ n (mask n ω) P.γ ω o).br
      (closed_zero P.χ n (mask n ω) P.γ ω o).sc _ _
      (run_zero P.χ n (K P) (mask n ω) P.γ ω o L (K P)).tail)

/-- **A dead ordinary name carries the zero sector**, at every sample. -/
theorem ordTermY_zero (i : OrdIdxR (sOutY P n ω o L)) (h : (ordRT _ i).wt = 0) :
    (ordTermY P n ω o L i).value = 0 :=
  value_of_row_zero ((ordIsoY_zero P n ω o L).symm i.1 h)

/-- **A dead diagonal record is the zero sector**, at every sample. -/
theorem posTermY_zero (i : PosIdxR (sOutY P n ω o L)) (h : (posRT _ i).wt = 0) :
    (posTermY P n ω o L i).value = 0 := by
  have hz := lq_get (run_zero P.χ n (K P) (mask n ω) P.γ ω o L (K P)).diag
    (Fin.cast (outRelY P n ω o L).diag.length.symm i.1)
  exact value_of_row_zero (hz.2 h)

/-- **Every origin record and every family member satisfies `Qz`.** -/
theorem origY_zero (r : Fin (sOrigsY P n ω o L).length) :
    Qz (seedY P n ω o L r) ((sOrigsY P n ω o L).get r).seed ∧
      HoldsF Qz ((origOLY P n ω o L).get (origIdxY P n ω o L r)) :=
  (prun_zero P.χ n (K P) (mask n ω) P.γ ω o L (K P)).get _ (origIdxY P n ω o L r)

/-- **A dead pending name carries the zero sector**, at every sample. -/
theorem pendTermY_zero (q : PendIdxR (sOrigsY P n ω o L)) (h : (pendRT _ q).wt = 0) :
    (pendTermY P n ω o L q).value = 0 :=
  value_of_row_zero ((origY_zero P n ω o L q.1).2.symm q.2.1 h)

end Thms

end I1YDefs
