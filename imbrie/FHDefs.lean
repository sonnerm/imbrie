import imbrie.PPDefs

/-! # FH · the formal run in Lean, tier 1: histories, the formal register, admissibility

Brief FR12 (`fables_opinion.md` §293), work order `FH_workorder.md`, log `FH_log.md`.
`formal_run.md` §2 (Definitions 2.1, 2.3, 2.4), §7.1 (Definitions 7.1, 7.2), §11 L1.

Everything here is a definition on the register's integers (`PP.Iv` on `ℤ`, no `Λ`): the overhang
convention of `formal_run.md` 2.1 (lengths, cell counts, gaps in `ℤ`) is the register's own.

* `BirthRec`, `Hist`: a birth record `(k, C, B, S)` and a history (a list of them).
* `birthsOf`: the births `(C, B, S)` of a log (the same function as `RS.births`); `histOf`: the
  history of a sequence of logs, clock `j` = the `j`-th log.
* `CC`, `commitCC`: the `(cells, cores)` part of the register and the action of one commit on it
  (`PP.Reg.commitOne` on those two fields); `fRegFrom`, `fReg`: the formal register of a history
  (Definition 2.3) from a start, resp. from the empty register (singleton cells of `ℤ`, no core).
* `FPar`: the integer constants the clauses read (tag `a_k`, `⌊A t^p⌋`, `⌈K_0 a_k⌉`, `⌊D_0 a_k⌋`,
  `⌊G t⌋`); `FPar.ofReg` from `PP.RegParams` at the rule's clocks (`a k = par.a (k+1)`).
* `Clos`: the closure loop of G4 with the closure step alone (Lemma 2.2), `none` if the fuel
  (the number of cores, as in `PP.Reg.cand`) runs out.
* `RecOK`, `Adm`: Definition 2.4 with the guard clause and the mask clause **relative to oracles**
  `guard : ℕ → Iv → Iv`, `hard : ℕ → Iv → Bool` (tier 2 supplies them from the operator state).
* `FK`: (K1)–(K3), (K5) of the formal register (integer form), cells disjoint.
* `Hist.restrict`, `LAdm`: Definitions 7.1, 7.2.
-/

set_option autoImplicit false

namespace PX.FH

open PP

/-! ## Histories -/

/-- **A birth record** `(k, C, B, S)` (Definition 2.1): clock `k` (the rule's regular clock; PX
clock `k + 1`), waiting interval `C`, quantum interval `B`, guard `S`, intervals of `ℤ`. -/
structure BirthRec where
  k : ℕ
  C : Iv
  B : Iv
  S : Iv
  deriving DecidableEq

/-- **A history**: a list of birth records. -/
abbrev Hist := List BirthRec

/-- The triple `(C, B, S)` of a record. -/
def BirthRec.trip (r : BirthRec) : Iv × Iv × Iv := (r.C, r.B, r.S)

/-- **The births of a log** (`formal_run.md` §11 L1 `births`; the same function as `RS.births`). -/
def birthsOf (log : List Event) : List (Iv × Iv × Iv) :=
  log.filterMap fun e => match e with
    | .birth C B S => some (C, B, S)
    | _ => none

/-- The records of one clock from a list of triples. -/
def atClock (k : ℕ) (bs : List (Iv × Iv × Iv)) : Hist :=
  bs.map fun b => ⟨k, b.1, b.2.1, b.2.2⟩

/-- **The history of a sequence of logs**: clocks `0, …, n − 1`, the births of log `j` at clock `j`. -/
def histOf (logs : ℕ → List Event) : ℕ → Hist
  | 0 => []
  | n + 1 => histOf logs n ++ atClock n (birthsOf (logs n))

/-- The records of clock `k`. -/
def Hist.clock (H : Hist) (k : ℕ) : Hist := H.filter fun r => decide (r.k = k)

/-- The records of clock `< t` (`H_{<t}`). -/
def Hist.before (H : Hist) (t : ℕ) : Hist := H.filter fun r => decide (r.k < t)

/-- **Order of a history** (Definition 2.1): clocks nondecreasing, the records of one clock in
strict endpoint order of `C` (the order of `PP.Reg.eligible`, in which G6 commits). -/
def Hist.Ordered (H : Hist) : Prop :=
  H.Pairwise fun r r' => r.k < r'.k ∨ (r.k = r'.k ∧ r.C.lexLT r'.C = true)

/-! ## The formal register (Definition 2.3) -/

/-- The `(cells, cores)` part of a register. -/
structure CC where
  cells : List Iv
  cores : List Core
  deriving DecidableEq

/-- The `(cells, cores)` part of a `PP.Reg`. -/
def Reg.cc (R : Reg) : CC := ⟨R.cells, R.cores⟩

/-- The empty register's part: every site of `ℤ` a singleton cell, no core. -/
def CC.empty : CC := ⟨[], []⟩

/-- A `PP.Reg` with these cells and cores and nothing else (for `Reg.K2` etc.). -/
def CC.toReg (x : CC) : Reg := ⟨[], x.cores, x.cells, []⟩

/-- **One commit on `(cells, cores)`**, tag `a`: cores inside `B` leave, `(B, a, S)` enters; stored
cells inside `S` are replaced by `S` (`PP.Reg.commitOne` on these two fields; it does not read `C`). -/
def commitCC (a : ℕ) (x : CC) (B S : Iv) : CC :=
  ⟨x.cells.filter (fun d => !decide (d.Sub S)) ++ [S],
   x.cores.filter (fun P => !decide (P.iv.Sub B)) ++ [⟨B, a, S⟩]⟩

/-- A list of records acting in order, record `r` with tag `a r.k`. -/
def applyRecs (a : ℕ → ℕ) (x : CC) (H : Hist) : CC :=
  H.foldl (fun x r => commitCC (a r.k) x r.B r.S) x

/-- **The formal register at the start of clock `t`** from the start `x0`: the records of clock
`< t` act in order. -/
def fRegFrom (a : ℕ → ℕ) (x0 : CC) (H : Hist) (t : ℕ) : CC := applyRecs a x0 (H.before t)

/-- **The formal register** `fReg : Hist → ℕ → (cells, cores)` (Definition 2.3; `formal_run.md`
§11 L1), from the empty register; `a k` is the tag of clock `k`. -/
def fReg (a : ℕ → ℕ) (H : Hist) (t : ℕ) : CC := fRegFrom a CC.empty H t

/-! ## Constants -/

/-- The integer constants that the clauses of `Adm` read. `a k`: the tag `a_k` of clock `k`;
`sep t = ⌊A t^p⌋`; `collar k = ⌈K_0 a_k⌉`; `span k = ⌊D_0 a_k⌋`; `gl t = ⌊G t⌋` (guard length
bound for a core of tag `t`). -/
structure FPar where
  a : ℕ → ℕ
  sep : ℕ → ℕ
  collar : ℕ → ℕ
  span : ℕ → ℕ
  gl : ℕ → ℕ

/-- The step configuration of clock `k`. -/
def FPar.cfg (F : FPar) (k : ℕ) : StepCfg := ⟨F.a k, F.a (k + 1), F.sep, F.collar k, F.span k⟩

/-- **The constants of a `PP.RegParams` at the rule's clocks** (`a k = par.a (k+1) = a_k`; the
step of rule clock `k` is `par.cfg k`, i.e. `RS.cfg par (k+1)`, PX clock `k + 1`). -/
noncomputable def FPar.ofReg (par : RegParams) : FPar where
  a := fun k => par.a (k + 1)
  sep := fun t => ⌊par.A * (t : ℝ) ^ par.p⌋₊
  collar := fun k => ⌈par.K0 * (par.a (k + 1) : ℝ)⌉₊
  span := fun k => ⌊par.D0 * (par.a (k + 1) : ℝ)⌋₊
  gl := fun t => ⌊par.G * (t : ℝ)⌋₊

/-! ## The closure (Lemma 2.2) -/

/-- The closure step alone, with fuel: absorb the first core (endpoint order) not inside `B` at
`gap ≤ sep t_P` as `hull(B ∪ K_P)`; stop when there is none (`some B`); `none` if the fuel runs out
(the same fuel discipline as `PP.Reg.closureLoop`). -/
def closLoop (sep : ℕ → ℕ) (cores : List Core) : ℕ → Iv → Option Iv
  | f, B =>
    match Reg.firstCore (cores.filter (fun P => !decide (P.iv.Sub B) &&
        decide (B.gap P.iv ≤ sep P.tag))) with
    | none => some B
    | some P =>
      match f with
      | 0 => none
      | f' + 1 => closLoop sep cores f' (B.hull P.iv)

/-- **`Clos_k(C)`** (Lemma 2.2): the full preimage of the quotient collar `(πC)^{(⌈K_0 a_k⌉)}` in
`ℤ`, then the closure step alone; fuel the number of cores. -/
def Clos (c : StepCfg) (x : CC) (C : Iv) : Option Iv :=
  closLoop c.sep x.cores x.cores.length (preimage x.cells C c.collar)

/-! ## Admissibility (Definition 2.4) -/

/-- **The clauses of one record** `r` against the formal register `x` at the start of its clock,
with the oracles `guard` (G5's `S_B`) and `hard` (the mask clause, read at `S`):
* (A0) `C ⊆ B ⊆ S` (Definition 2.1);
* (A1) `C` cuts no core; `B = Clos_k(C)`; `B` meets at most `⌊D_0 a_k⌋` cells;
* (A2) `S = guard k B`, and `S` is a union of cells containing every cell meeting `B` (the
  content of `PP.Oracle.Admissible` that the derived properties use);
* (A3) `hard k S` (the mask clause of G5: `Q_B ∩ Λ` has a hard site; `Q_B` is a function of `S`, `k`);
* (A5) `|S| ≤ ⌊G a_k⌋`. -/
structure RecOK (F : FPar) (guard : ℕ → Iv → Iv) (hard : ℕ → Iv → Bool) (x : CC)
    (r : BirthRec) : Prop where
  CB : r.C.Sub r.B
  BS : r.B.Sub r.S
  noCut : ∀ P ∈ x.cores, P.iv.Meets r.C → P.iv.Sub r.C
  clos : Clos (F.cfg r.k) x r.C = some r.B
  span : qcount x.cells r.B ≤ F.span r.k
  guard : r.S = guard r.k r.B
  cells : UnionOfCells x.cells r.S
  contains : (snap x.cells r.B).Sub r.S
  hard : hard r.k r.S = true
  glen : r.S.len ≤ F.gl (F.a r.k)

/-- (A4): two records of one clock have quantum intervals at `gap > ⌊A a_k^p⌋`. -/
def SameClockSep (F : FPar) (H : Hist) : Prop :=
  H.Pairwise fun r r' => r.k = r'.k → F.sep (F.a r.k) < r.B.gap r'.B

/-- **Admissibility** `Adm(H, μ)` (Definition 2.4, (A1)–(A5), with (A2), (A3) relative to the
oracles) of a history from the start `x0` (`CC.empty` for the rule's run from the prefix). -/
structure Adm (F : FPar) (guard : ℕ → Iv → Iv) (hard : ℕ → Iv → Bool) (x0 : CC) (H : Hist) :
    Prop where
  ordered : H.Ordered
  recs : ∀ r ∈ H, RecOK F guard hard (fRegFrom F.a x0 H r.k) r
  sep : SameClockSep F H

/-! ## The derived properties (K1)–(K5) -/

/-- **(K1)–(K3), (K5) of a formal register** at clock `t`, integer form, and disjoint cells:
(K1) cores pairwise at `gap > ⌊A min(t, t')^p⌋`; (K2) `PP.Reg.K2` (every core in a stored cell,
every stored cell the guard of exactly one core, of the largest tag inside); (K3) `K ⊆ S`,
`|S| ≤ ⌊G t⌋`; (K5) every tag is `a_j` for a clock `j < t`. ((K4) of the paper, "no `B` cuts a
core", is a clause on records: `Adm.noCutB`.) -/
structure FK (F : FPar) (t : ℕ) (x : CC) : Prop where
  k1 : x.cores.Pairwise fun P Q => F.sep (min P.tag Q.tag) < P.iv.gap Q.iv
  k2 : Reg.K2 x.toReg
  k3 : ∀ P ∈ x.cores, P.iv.Sub P.guard ∧ P.guard.len ≤ F.gl P.tag
  k5 : ∀ P ∈ x.cores, ∃ j < t, P.tag = F.a j
  cells_disjoint : x.cells.Pairwise fun c c' => ¬ c.Meets c'

/-! ## Local histories (Definitions 7.1, 7.2) -/

/-- **The local history in `Q`** (Definition 7.1): the records whose guard meets `Q`, in order
(the mask part `μ ∩ Q` is not a field of `Hist`; it enters through `hard`). -/
def Hist.restrict (Q : Iv) (H : Hist) : Hist := H.filter fun r => decide (r.S.Meets Q)

/-- **Local admissibility in `Q`** (Definition 7.2), in the formal register built from the records
of `h` alone: ordered; every guard meets `Q`; `C ⊆ B ⊆ S`; `S` a union of the cells then present
containing every cell meeting `B`; (A5); `B` contains or is at `gap > ⌊A t_P^p⌋` from every core
`P` current at its clock; (A3) through `hard`; (A4); (K1) between cores current together. -/
structure LAdm (F : FPar) (hard : ℕ → Iv → Bool) (Q : Iv) (h : Hist) : Prop where
  ordered : h.Ordered
  meets : ∀ r ∈ h, r.S.Meets Q
  CB : ∀ r ∈ h, r.C.Sub r.B
  BS : ∀ r ∈ h, r.B.Sub r.S
  cells : ∀ r ∈ h, UnionOfCells (fReg F.a h r.k).cells r.S
  contains : ∀ r ∈ h, (snap (fReg F.a h r.k).cells r.B).Sub r.S
  glen : ∀ r ∈ h, r.S.len ≤ F.gl (F.a r.k)
  far : ∀ r ∈ h, ∀ P ∈ (fReg F.a h r.k).cores, P.iv.Sub r.B ∨ F.sep P.tag < r.B.gap P.iv
  hard : ∀ r ∈ h, hard r.k r.S = true
  sep : SameClockSep F h
  k1 : ∀ t, (fReg F.a h t).cores.Pairwise fun P Q => F.sep (min P.tag Q.tag) < P.iv.gap Q.iv

end PX.FH
