import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# PP: the register step of `rule_spec.md` (§1.5, §5.4 tier A), definitions

Phase 1 of the register freeze.  Everything here is a definition (no `sorry`); the frozen
statements are in `PPA1.lean` ... `PPA9.lean`.

Conventions (see `PP_log.md` for the reasons):
* sites are `ℤ`, the volume is all of `ℤ` (no boundary clipping);
* intervals are `Iv` (`lo ≤ hi` as a proof field);
* schedule index: `par.a n = a_{n-1}`, so `par.a 0 = a_pre`, `par.a (k+1) = a_k`
  (this is `CDMachine.Params.a`); `WFReg par k` is the register *before* `Strong_k`,
  tags `≤ a_{k-1} = par.a k`;
* the step itself (`Reg.coalesce`, `Reg.cand`, `Reg.round`, `runFuel`, ...) is computed from an
  integer configuration `StepCfg` (the integer parts `⌊A t^p⌋`, `⌈K_0 a⌉`, `⌊D_0 a⌋` of the real
  thresholds), so that it is executable by `decide +kernel`; `RegParams.cfg` builds it;
* the step is a total function by **fuel** (`runFuel`), with the explicit bound `fuelBound`;
  statement A1 says the fuel suffices, i.e. the result is never `outOfFuel` or `stuck`.
-/

namespace PP

/-! ## 1. Integer intervals -/

/-- A nonempty integer interval `[lo, hi]`. -/
structure Iv where
  lo : ℤ
  hi : ℤ
  le : lo ≤ hi
  deriving DecidableEq

namespace Iv

/-- Number of sites. -/
def len (I : Iv) : ℕ := (I.hi - I.lo + 1).toNat

/-- The set of sites. -/
def toSet (I : Iv) : Set ℤ := Set.Icc I.lo I.hi

/-- `I` and `J` share a site. -/
def Meets (I J : Iv) : Prop := I.lo ≤ J.hi ∧ J.lo ≤ I.hi

instance (I J : Iv) : Decidable (I.Meets J) := inferInstanceAs (Decidable (_ ∧ _))

/-- `I ⊆ J`. -/
def Sub (I J : Iv) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

instance (I J : Iv) : Decidable (I.Sub J) := inferInstanceAs (Decidable (_ ∧ _))

/-- The hull of two intervals. -/
def hull (I J : Iv) : Iv :=
  ⟨min I.lo J.lo, max I.hi J.hi, by have := I.le; have := J.le; omega⟩

/-- `gap I J`: the number of sites strictly between `I` and `J`; `0` if they meet (or abut). -/
def gap (I J : Iv) : ℕ := (max 0 (max I.lo J.lo - min I.hi J.hi - 1)).toNat

/-- Endpoint order, strict: lexicographic in (left end, right end). -/
def lexLT (I J : Iv) : Bool := decide (I.lo < J.lo ∨ (I.lo = J.lo ∧ I.hi < J.hi))

/-- Endpoint order, non-strict. -/
def lexLE (I J : Iv) : Bool := decide (I.lo < J.lo ∨ (I.lo = J.lo ∧ I.hi ≤ J.hi))

end Iv

/-- Insertion of an interval into a list sorted in endpoint order (stable: an element goes before
the first element that is `≥` it). -/
def insertIv (x : Iv) : List Iv → List Iv
  | [] => [x]
  | y :: ys => if x.lexLE y then x :: y :: ys else y :: insertIv x ys

/-- Sort intervals in endpoint order. -/
def sortIvs (l : List Iv) : List Iv := l.foldr insertIv []

/-! ## 2. Cells and the quotient (cells are stored; sites in no stored cell are singleton cells) -/

/-- Number of cells meeting the sites `[lo, hi]` (raw bounds; `0` if `hi < lo`), computed as
`#sites − Σ_{stored cells c} (|c ∩ [lo,hi]| − 1)`.  For pairwise disjoint stored cells this is
the number of cells of the partition that meet `[lo, hi]` (`PPA0.qcountZ_eq_card`). -/
def qcountZ (cells : List Iv) (lo hi : ℤ) : ℕ :=
  (((hi - lo + 1).toNat : ℤ) -
    (cells.map (fun c => if 0 < min c.hi hi - max c.lo lo + 1 then min c.hi hi - max c.lo lo else 0)).sum).toNat

/-- Number of cells meeting `I`. -/
def qcount (cells : List Iv) (I : Iv) : ℕ := qcountZ cells I.lo I.hi

/-- `I` is a union of cells: every stored cell meeting `I` lies in `I` (singletons trivially). -/
def UnionOfCells (cells : List Iv) (I : Iv) : Prop := ∀ c ∈ cells, c.Meets I → c.Sub I

instance (cells : List Iv) (I : Iv) : Decidable (UnionOfCells cells I) :=
  inferInstanceAs (Decidable (∀ c ∈ cells, c.Meets I → c.Sub I))

/-- One step to the right in the quotient: from the right end `h` of a union of cells, the right
end of the next cell. -/
def stepR (cells : List Iv) (h : ℤ) : ℤ :=
  match cells.find? (fun c => decide (c.lo ≤ h + 1 ∧ h + 1 ≤ c.hi)) with
  | some c => c.hi
  | none => h + 1

/-- One step to the left in the quotient. -/
def stepL (cells : List Iv) (l : ℤ) : ℤ :=
  match cells.find? (fun c => decide (c.lo ≤ l - 1 ∧ l - 1 ≤ c.hi)) with
  | some c => c.lo
  | none => l - 1

def iterR (cells : List Iv) : ℕ → ℤ → ℤ
  | 0, h => h
  | d + 1, h => iterR cells d (stepR cells h)

def iterL (cells : List Iv) : ℕ → ℤ → ℤ
  | 0, l => l
  | d + 1, l => iterL cells d (stepL cells l)

theorem stepR_gt (cells : List Iv) (h : ℤ) : h < stepR cells h := by
  unfold stepR
  split
  · rename_i c hc
    have := List.find?_some hc
    simp only [decide_eq_true_eq] at this
    omega
  · omega

theorem stepL_lt (cells : List Iv) (l : ℤ) : stepL cells l < l := by
  unfold stepL
  split
  · rename_i c hc
    have := List.find?_some hc
    simp only [decide_eq_true_eq] at this
    omega
  · omega

theorem le_iterR (cells : List Iv) (d : ℕ) : ∀ h, h ≤ iterR cells d h := by
  induction d with
  | zero => intro h; exact le_rfl
  | succ d ih => intro h; exact (stepR_gt cells h).le.trans (ih _)

theorem iterL_le (cells : List Iv) (d : ℕ) : ∀ l, iterL cells d l ≤ l := by
  induction d with
  | zero => intro l; exact le_rfl
  | succ d ih => intro l; exact (ih _).trans (stepL_lt cells l).le

/-- Left end after absorbing every cell that meets `I`. -/
def snapLo (cells : List Iv) (I : Iv) : ℤ :=
  (cells.filter (fun c => decide (c.Meets I))).foldl (fun m c => min m c.lo) I.lo

def snapHi (cells : List Iv) (I : Iv) : ℤ :=
  (cells.filter (fun c => decide (c.Meets I))).foldl (fun m c => max m c.hi) I.hi

theorem foldl_min_le (l : List Iv) (x : ℤ) : l.foldl (fun m c => min m c.lo) x ≤ x := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons c l ih => exact (ih _).trans (min_le_left _ _)

theorem le_foldl_max (l : List Iv) (x : ℤ) : x ≤ l.foldl (fun m c => max m c.hi) x := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons c l ih => exact (le_max_left _ _).trans (ih _)

/-- The union of the cells meeting `I`, together with `I` (for disjoint cells, the smallest union
of cells containing `I`). -/
def snap (cells : List Iv) (I : Iv) : Iv :=
  ⟨snapLo cells I, snapHi cells I, by
    have h1 := foldl_min_le (cells.filter (fun c => decide (c.Meets I))) I.lo
    have h2 := le_foldl_max (cells.filter (fun c => decide (c.Meets I))) I.hi
    have := I.le
    unfold snapLo snapHi
    omega⟩

/-- The full preimage of the quotient collar of radius `d` around the image of `I`: `snap`, then
`d` more cells on each side (a free site counts as one cell). -/
def preimage (cells : List Iv) (I : Iv) (d : ℕ) : Iv :=
  ⟨iterL cells d (snap cells I).lo, iterR cells d (snap cells I).hi, by
    have h1 := iterL_le cells d (snap cells I).lo
    have h2 := le_iterR cells d (snap cells I).hi
    have := (snap cells I).le
    omega⟩

/-! ## 3. The register -/

/-- A waiting object `(C, ν)`: interval and requirement.  Mass `max |C| ν`. -/
structure Wait where
  iv : Iv
  req : ℕ
  deriving DecidableEq

def Wait.mass (w : Wait) : ℕ := max w.iv.len w.req

/-- A core `(K, t, S)`: quantum interval, tag, frozen guard (`K ⊆ S` is a field of `WFReg`). -/
structure Core where
  iv : Iv
  tag : ℕ
  guard : Iv
  deriving DecidableEq

/-- Mass of a core: `max(|K|, t)` (the `y` of the excursion lemma). -/
def Core.mass (P : Core) : ℕ := max P.iv.len P.tag

/-- An origin `(I, n, live, nz)`. -/
structure Origin where
  iv : Iv
  n : ℕ
  live : Bool
  nz : Bool
  deriving DecidableEq

/-- The register `𝔊` with the cell partition stored: `cells` are the stored cells (the guards of
the cores whose guard has not been swallowed); every site in no stored cell is a singleton cell. -/
structure Reg where
  waiting : List Wait
  cores : List Core
  cells : List Iv
  origins : List Origin

/-- A seed of one clock: the interval of an origin created at this clock (a union of cells), its
grade `n_o`, and whether `R_g ≠ 0` (`nz`; zero origins get no waiting object). -/
structure Seed where
  iv : Iv
  n : ℕ
  nz : Bool

/-- An operational object: a waiting object or an exposed core. -/
inductive Obj
  | wait (w : Wait)
  | core (P : Core)
  deriving DecidableEq

namespace Obj
def iv : Obj → Iv
  | wait w => w.iv
  | core P => P.iv
/-- The number the separation tests use: mass of a waiting object, tag of a core. -/
def tag : Obj → ℕ
  | wait w => w.mass
  | core P => P.tag
/-- The mass in the sense of `CDTree.Object.mass`: `max |I| req`. -/
def mass : Obj → ℕ
  | wait w => w.mass
  | core P => P.mass
def isWait : Obj → Bool
  | wait _ => true
  | core _ => false
end Obj

namespace Reg

/-- A core is hidden if it lies in a waiting interval. -/
def hiddenB (R : Reg) (P : Core) : Bool := R.waiting.any (fun w => decide (P.iv.Sub w.iv))

def exposedCores (R : Reg) : List Core := R.cores.filter (fun P => !R.hiddenB P)

/-- The operational objects: the waiting objects and the exposed cores (unsorted). -/
def ops (R : Reg) : List Obj := R.waiting.map Obj.wait ++ R.exposedCores.map Obj.core

def opCount (R : Reg) : ℕ := R.ops.length

/-- The waiting object with interval `I` (default `req = 0` if there is none). -/
def waitOf (R : Reg) (I : Iv) : Wait :=
  (R.waiting.find? (fun w => decide (w.iv = I))).getD ⟨I, 0⟩

/-- No core cuts `I`: every core meeting `I` lies inside `I`. -/
def NoCut (R : Reg) (I : Iv) : Prop := ∀ P ∈ R.cores, P.iv.Meets I → P.iv.Sub I

instance (R : Reg) (I : Iv) : Decidable (R.NoCut I) :=
  inferInstanceAs (Decidable (∀ P ∈ R.cores, P.iv.Meets I → P.iv.Sub I))

/-- The units: the cores (hidden or exposed) and the free sites (sites in no core), as sets of
sites. -/
def unitSet (R : Reg) : Set (Set ℤ) :=
  {u | (∃ P ∈ R.cores, u = P.iv.toSet) ∨ ∃ x : ℤ, (∀ P ∈ R.cores, x ∉ P.iv.toSet) ∧ u = {x}}

/-- `I` is a union of units. -/
def UnionOfUnits (R : Reg) (I : Iv) : Prop :=
  ∀ u ∈ R.unitSet, (u ∩ I.toSet).Nonempty → u ⊆ I.toSet

end Reg

/-! ## 4. Constants -/

/-- The integer configuration of one step: scales `a = a_k`, `b = a_{k+1}` and the integer parts
of the three real thresholds. `sep t = ⌊A t^p⌋` (so `gap ≤ A t^p ↔ gap ≤ sep t`), `collar = ⌈K_0 a⌉`,
`span = ⌊D_0 a⌋` (so "more than `D_0 a` cells" is `span < #cells`). -/
structure StepCfg where
  a : ℕ
  b : ℕ
  sep : ℕ → ℕ
  collar : ℕ
  span : ℕ

/-- `s = 3`. -/
def sCells : ℕ := 3

/-- `C_p = 4 + 2/(1 − 2^{1−p})`. -/
noncomputable def Cp (p : ℝ) : ℝ := 4 + 2 / (1 - (2 : ℝ) ^ (1 - p))

/-- The parameters of the register step: exactly the hypotheses of `rule_spec.md` 5.4 A.1, with
the schedule indexed by `par.a n = a_{n-1}` (`par.a 0 = a_pre`); plus two fields not in that
list, `a_pos` and `K0_ge`, see `PP_log.md`. -/
structure RegParams where
  p : ℝ
  qm : ℝ
  qp : ℝ
  K0 : ℝ
  D0 : ℝ
  C0 : ℝ
  G : ℝ
  A : ℝ
  a : ℕ → ℕ
  p_gt : 1 < p
  p_lt : p < 2
  qm_gt : 1 < qm
  /-- schedule values are positive (they are scales) -/
  a_pos : ∀ n, 0 < a n
  lo_ratio : ∀ n, qm * (a n : ℝ) ≤ a (n + 1)
  hi_ratio : ∀ n, (a (n + 1) : ℝ) ≤ qp * a n
  /-- `K_0 ≥ s q_+ + 2` (1.1 step 2; not in the list of 5.4 A.1, see the log) -/
  K0_ge : (sCells : ℝ) * qp + 2 ≤ K0
  D0_gt : 1 + 2 * K0 + 2 * (qp + 3) < D0
  C0_eq : C0 = D0 + 2 * sCells * qp + 6
  G_ge : 2 * C0 / (1 - 1 / qm) ≤ G
  A_cond : G * Cp p / A ≤ (1 - 1 / qm) / 4
  A_gt : 2 * G + 2 < A

namespace RegParams

variable (par : RegParams)

/-- `δ_cut = (D_0 − 1 − 2K_0 − 4)/2`. -/
noncomputable def deltaCut : ℝ := (par.D0 - 1 - 2 * par.K0 - 4) / 2

/-- `H_exc = (A + G + 2)/(1 − q_-^{-p})`. -/
noncomputable def Hexc : ℝ := (par.A + par.G + 2) / (1 - par.qm ^ (-par.p))

/-- `A_geom = max (A, H_exc(1 + (G+2)/δ_cut), q_+^p (A + 2G + H_exc + 10))`
(the three entries of `A_geom` of the text, L2806–2812; as in `ck_register.py`). -/
noncomputable def Ageom : ℝ :=
  max (max par.A (par.Hexc * (1 + (par.G + 2) / par.deltaCut)))
    (par.qp ^ par.p * (par.A + 2 * par.G + par.Hexc + 10))

/-- The integer configuration of the step `Strong_k`: `a = a_k = par.a (k+1)`,
`b = a_{k+1} = par.a (k+2)`. -/
noncomputable def cfg (k : ℕ) : StepCfg where
  a := par.a (k + 1)
  b := par.a (k + 2)
  sep := fun t => ⌊par.A * (t : ℝ) ^ par.p⌋₊
  collar := ⌈par.K0 * (par.a (k + 1) : ℝ)⌉₊
  span := ⌊par.D0 * (par.a (k + 1) : ℝ)⌋₊

/-- `C_org = (4/3)(10 s + G/q_-) q_+` (1.1 step 3). -/
noncomputable def Corg : ℝ := 4 / 3 * (10 * sCells + par.G / par.qm) * par.qp

end RegParams

/-! ## 5. Events, oracles -/

/-- What one clock did.  Mergers carry the two merged objects as they were in the register. -/
inductive Event
  | stable (x y : Obj)      -- G2
  | stopA (x y : Obj)       -- stop (a)
  | stopB (x y : Obj)       -- stop (b): `y` is the endpoint core
  | stopC1 (x y : Obj)      -- stop (c1)
  | stopC2 (x y : Obj)      -- stop (c2)
  | raise (C : Iv)          -- gate failure: `ν := b`
  | birth (C B S : Iv)      -- commit of the waiting interval `C` with candidate `B`, guard `S_B`

namespace Event
def isMerger : Event → Bool
  | stable .. | stopA .. | stopB .. | stopC1 .. | stopC2 .. => true
  | _ => false
def isRaise : Event → Bool
  | raise _ => true
  | _ => false
def isBirth : Event → Bool
  | birth .. => true
  | _ => false
def isStop : Event → Bool
  | stopA .. | stopB .. | stopC1 .. | stopC2 .. => true
  | _ => false
end Event

def mergerCount (log : List Event) : ℕ := (log.filter Event.isMerger).length
def raiseCount (log : List Event) : ℕ := (log.filter Event.isRaise).length

/-- The oracles of one clock: the seeds, the guard map `B ↦ S_B`, the gate outcomes
`(C_U, B) ↦ Bool`.  Nothing is assumed here; the constraints are `Oracle.Admissible`. -/
structure Oracle where
  seeds : List Seed
  guard : Iv → Iv
  gate : Iv → Iv → Bool

/-- The constraints of 5.4 A.3 on the oracles of the clock of `c`, relative to the cells of the
register `R` before the step (cells change only at the commit): seeds are unions of cells; `S_B`
is a union of cells, contains every cell meeting `B`, and every cell of it is within `s b + 1`
cells of a cell meeting `B`. -/
structure Oracle.Admissible (c : StepCfg) (R : Reg) (o : Oracle) : Prop where
  seed_cells : ∀ s ∈ o.seeds, UnionOfCells R.cells s.iv
  guard_cells : ∀ B, UnionOfCells R.cells (o.guard B)
  guard_contains : ∀ B, (snap R.cells B).Sub (o.guard B)
  guard_reach : ∀ B, (o.guard B).Sub (preimage R.cells B (sCells * c.b + 1))

/-! ## 6. The step -/

namespace Reg

/-- Insert an object into a list sorted by endpoint order (stable). -/
def insertObj (x : Obj) : List Obj → List Obj
  | [] => [x]
  | y :: ys => if x.iv.lexLE y.iv then x :: y :: ys else y :: insertObj x ys

def sortObjs (l : List Obj) : List Obj := l.foldr insertObj []

/-- `(d, x, y)` for `x` before `y`, `d = ` index distance (`d − 1` objects strictly between). -/
def withDist (x : Obj) : ℕ → List Obj → List (ℕ × Obj × Obj)
  | _, [] => []
  | d, y :: ys => (d, x, y) :: withDist x (d + 1) ys

/-- All pairs of a list, in the scan order `i` then `j` (`i < j`). -/
def allPairs : List Obj → List (ℕ × Obj × Obj)
  | [] => []
  | x :: xs => withDist x 1 xs ++ allPairs xs

/-- Pair order of G2: first by the number of objects between, then lexicographic in
`(l_X, r_X, l_Y, r_Y)`. -/
def pairLT (p q : ℕ × Obj × Obj) : Bool :=
  decide (p.1 < q.1) ||
  (decide (p.1 = q.1) &&
    (p.2.1.iv.lexLT q.2.1.iv ||
      (decide (p.2.1.iv = q.2.1.iv) && p.2.2.iv.lexLT q.2.2.iv)))

/-- G2: the pair to merge next, if any: among the pairs of operational objects, at least one
waiting, with `gap ≤ ⌊A min(t_X,t_Y)^p⌋`, the one with the fewest objects strictly between, and of
these the first in pair order (ties of the full key: the first scanned). -/
def findPair (c : StepCfg) (R : Reg) : Option (Obj × Obj) :=
  let ps := (allPairs (sortObjs R.ops)).filter
    (fun q => (q.2.1.isWait || q.2.2.isWait) &&
      decide (q.2.1.iv.gap q.2.2.iv ≤ c.sep (min q.2.1.tag q.2.2.tag)))
  (ps.foldl (fun best q => match best with
      | none => some q
      | some r => if pairLT q r then some q else best) none).map (fun q => (q.2.1, q.2.2))

/-- The register is stable: no pair of G2 remains. -/
def Stable (c : StepCfg) (R : Reg) : Prop := R.findPair c = none

/-- `Merge(X, Y)`, given the hull `h = hull(X ∪ Y)`: every waiting object inside `h` is replaced
by the single waiting object `(h, ν)`, `ν` the maximum of their requirements and of the tags of
**every** core inside `h` (exposed or hidden).  Cores stay in `𝒦`. -/
def merge (R : Reg) (h : Iv) : Reg :=
  let reqW := ((R.waiting.filter (fun w => decide (w.iv.Sub h))).map Wait.req).foldr max 0
  let reqC := ((R.cores.filter (fun P => decide (P.iv.Sub h))).map Core.tag).foldr max 0
  { R with
    waiting := R.waiting.filter (fun w => !decide (w.iv.Sub h)) ++ [⟨h, max reqW reqC⟩] }

/-- A raise: `ν_U := b` for the waiting object with interval `C`; nothing else changes. -/
def raise (R : Reg) (C : Iv) (b : ℕ) : Reg :=
  { R with waiting := R.waiting.map (fun w => if w.iv = C then ⟨w.iv, b⟩ else w) }

/-- G2, as a loop of at most `f` mergers; `none` if the fuel is exhausted before stability. -/
def coalesce (c : StepCfg) : ℕ → Reg → Option (Reg × List Event)
  | 0, R => match R.findPair c with
    | none => some (R, [])
    | some _ => none
  | f + 1, R => match R.findPair c with
    | none => some (R, [])
    | some (x, y) =>
      ((R.merge (x.iv.hull y.iv)).coalesce c f).map (fun r => (r.1, Event.stable x y :: r.2))

/-- The outcome of phase C for one object. `stuck` = a span stop with no endpoint core on the
chosen side (not reachable under `WFReg`, statement A1c). -/
inductive CandOut
  | ok (B : Iv)
  | stopA (U' : Iv)
  | stopB (P : Core)
  | stopC1 (U' : Iv)
  | stuck

/-- First core (endpoint order) of a list. -/
def firstCore (l : List Core) : Option Core :=
  l.foldl (fun best P => match best with
    | none => some P
    | some Q => if P.iv.lexLT Q.iv then some P else best) none

/-- The closure loop of phase C for the object with interval `C`, started at the collar `B0`:
repeat (a) waiting collision, (b) span, (closure) absorb the first core `P ⊄ B` with
`gap(B,K_P) ≤ ⌊A t_P^p⌋` as `hull(B ∪ K_P)`, with `ll`/`lr` the last core that extended the left /
right end.  Fuel: one unit per absorbed core (`R.cores.length` suffices, A1c).
`others` = the other waiting intervals in endpoint order. -/
def closureLoop (c : StepCfg) (R : Reg) (others : List Iv) (B0 : Iv) :
    ℕ → Iv → Option Core → Option Core → CandOut
  | f, B, ll, lr =>
    match others.find? (fun u => decide (B.gap u = 0)) with
    | some u => .stopA u
    | none =>
      if c.span < qcount R.cells B then
        -- (b): the side that gained more cells beyond the initial collar (ties: left)
        let gl := qcountZ R.cells B.lo (B0.lo - 1)
        let gr := qcountZ R.cells (B0.hi + 1) B.hi
        match (if gr ≤ gl then ll else lr) with
        | some P => .stopB P
        | none => .stuck
      else
        match firstCore (R.cores.filter (fun P => !decide (P.iv.Sub B) &&
            decide (B.gap P.iv ≤ c.sep P.tag))) with
        | some P =>
          match f with
          | 0 => .stuck
          | f' + 1 =>
            let B' := B.hull P.iv
            closureLoop c R others B0 f' B'
              (if B'.lo < B.lo then some P else ll) (if B.hi < B'.hi then some P else lr)
        | none =>
          match others.find? (fun u => decide (B.gap u ≤ c.sep c.a)) with
          | some u => .stopC1 u
          | none => .ok B

/-- Phase C for the waiting object with interval `C`: `B := ` full preimage of the quotient collar
`(π C)^{(⌈K_0 a⌉)}`, then the closure loop. -/
def cand (c : StepCfg) (R : Reg) (C : Iv) : CandOut :=
  let B0 := preimage R.cells C c.collar
  closureLoop c R (sortIvs ((R.waiting.filter (fun w => decide (w.iv ≠ C))).map Wait.iv)) B0
    R.cores.length B0 none none

/-- G3: the eligible waiting objects (`m_U ≤ a`), in endpoint order. -/
def eligible (c : StepCfg) (R : Reg) : List Wait :=
  let ws := R.waiting.filter (fun w => decide (w.mass ≤ c.a))
  (sortIvs (ws.map Wait.iv)).map R.waitOf

/-- Phase P: the first pair `(U, U')` of `E`, in pair order, whose candidates are at
`gap ≤ ⌊A a^p⌋`.  Input: the list of `(C_U, Cand U)` in endpoint order. -/
def pairStop (c : StepCfg) : List (Iv × Iv) → Option (Iv × Iv)
  | [] => none
  | (C, B) :: rest =>
    match rest.find? (fun q => decide (B.gap q.2 ≤ c.sep c.a)) with
    | some q => some (C, q.1)
    | none => pairStop c rest

/-- The result of phase C over `E`. -/
inductive ScanOut
  | allOk (cands : List (Iv × Iv))
  | stop (R' : Reg) (ev : Event)
  | stuck

/-- Phase C for each `U ∈ E` in order; the first stop merges (`Merge(U, U')` / `Merge(U, P)`). -/
def scanC (c : StepCfg) (R : Reg) : List Wait → List (Iv × Iv) → ScanOut
  | [], acc => .allOk acc.reverse
  | U :: Us, acc =>
    match R.cand c U.iv with
    | .ok B => scanC c R Us ((U.iv, B) :: acc)
    | .stopA U' => .stop (R.merge (U.iv.hull U')) (.stopA (.wait U) (.wait (R.waitOf U')))
    | .stopB P => .stop (R.merge (U.iv.hull P.iv)) (.stopB (.wait U) (.core P))
    | .stopC1 U' => .stop (R.merge (U.iv.hull U')) (.stopC1 (.wait U) (.wait (R.waitOf U')))
    | .stuck => .stuck

/-- Commit of one candidate `B` of the object `C` with guard `S`: cores inside `B` leave `𝒦`,
`(B, a, S)` enters; stored cells inside `S` are replaced by the cell `S`; `U` leaves `𝒲`;
origins inside `C` are retired. -/
def commitOne (c : StepCfg) (R : Reg) (C B S : Iv) : Reg :=
  { waiting := R.waiting.filter (fun w => decide (w.iv ≠ C))
    cores := R.cores.filter (fun P => !decide (P.iv.Sub B)) ++ [⟨B, c.a, S⟩]
    cells := R.cells.filter (fun d => !decide (d.Sub S)) ++ [S]
    origins := R.origins.map (fun o => if o.iv.Sub C then { o with live := false } else o) }

/-- G6: commit all candidates (simultaneously: the guards are computed from the pre-commit
cells, then applied in endpoint order).  Each pair is `(C, B)`; the birth logs `(C, B, S_B)`. -/
def commitAll (c : StepCfg) (o : Oracle) (R : Reg) (cs : List (Iv × Iv)) : Reg × List Event :=
  (cs.foldl (fun R' q => commitOne c R' q.1 q.2 (o.guard q.2)) R,
   cs.map (fun q => Event.birth q.1 q.2 (o.guard q.2)))

/-- One round after G2 (the register is assumed stable): G3, then phase C, phase P, phase G, G6. -/
inductive RoundOut
  | next (R' : Reg) (ev : Event)        -- a stop or a raise: back to G2
  | done (R' : Reg) (evs : List Event)  -- commit (possibly of nothing): go to G7
  | stuck

def round (c : StepCfg) (o : Oracle) (R : Reg) : RoundOut :=
  let E := R.eligible c
  if E.isEmpty then .done R [] else
  match scanC c R E [] with
  | .stuck => .stuck
  | .stop R' ev => .next R' ev
  | .allOk cs =>
    match pairStop c cs with
    | some (C, C') => .next (R.merge (C.hull C')) (.stopC2 (.wait (R.waitOf C)) (.wait (R.waitOf C')))
    | none =>
      match cs.find? (fun q => !o.gate q.1 q.2) with
      | some q => .next (R.raise q.1 c.b) (.raise q.1)
      | none => let r := commitAll c o R cs; .done r.1 r.2

/-- G1: add an origin for every seed; a waiting object `(I, b)` for every seed with `R_g ≠ 0`,
identical intervals identified. -/
def g1 (c : StepCfg) (R : Reg) (seeds : List Seed) : Reg :=
  { R with
    origins := R.origins ++ seeds.map (fun s => ⟨s.iv, s.n, true, s.nz⟩)
    waiting := R.waiting ++
      (((seeds.filter (fun s => s.nz)).map Seed.iv).foldl
        (fun acc I => if I ∈ acc then acc else acc ++ [I]) []).map (fun I => ⟨I, c.b⟩) }

end Reg

/-- The result of the step. -/
inductive Result
  | done (R : Reg) (log : List Event)
  | outOfFuel
  | stuck

/-- The loop G2 → G3–G6 → (return to G2 | G7), with `f` rounds of fuel. -/
def runFuel (c : StepCfg) (o : Oracle) : ℕ → Reg → List Event → Result
  | 0, _, _ => .outOfFuel
  | f + 1, R, log =>
    match R.coalesce c R.opCount with
    | none => .outOfFuel
    | some (R1, evs) =>
      match R1.round c o with
      | .stuck => .stuck
      | .done R2 evs2 => .done R2 (log ++ evs ++ evs2)
      | .next R2 ev => runFuel c o f R2 (log ++ evs ++ [ev])

/-- The fuel: `n` = number of operational objects after G1.  At most `n − 1` mergers and
`2n − 1` raises, one round per merger-stop or raise, plus the last round. -/
def fuelBound (n : ℕ) : ℕ := 3 * n + 1

/-- `Strong_k` on the register with the oracles `o`, as a `Result`. -/
def strongRegResult (c : StepCfg) (o : Oracle) (R : Reg) : Result :=
  runFuel c o (fuelBound (R.g1 c o.seeds).opCount) (R.g1 c o.seeds) []

/-- `Strong_k` on the register part: the register after the step and the log.  The fallback
(register after G1, empty log) is used only if the result is not `done`; A1 says it never is. -/
def strongRegLog (c : StepCfg) (o : Oracle) (R : Reg) : Reg × List Event :=
  match strongRegResult c o R with
  | .done R' log => (R', log)
  | _ => (R.g1 c o.seeds, [])

/-- `Strong_k` (register part). -/
def strongReg (c : StepCfg) (o : Oracle) (R : Reg) : Reg := (strongRegLog c o R).1

/-! ## 7. Well-formedness -/

namespace Reg

/-- (K1): cores pairwise at gap `> A min(t, t')^p` (hence disjoint). -/
def K1 (par : RegParams) (R : Reg) : Prop :=
  R.cores.Pairwise (fun X Y => par.A * ((min X.tag Y.tag : ℕ) : ℝ) ^ par.p < (X.iv.gap Y.iv : ℝ))

/-- (K2): every core lies in a stored cell; every stored cell is the frozen guard `S_P` of exactly
one current core `P`, and `t_P` is the largest tag of the cores in it. -/
def K2 (R : Reg) : Prop :=
  (∀ P ∈ R.cores, ∃ c ∈ R.cells, P.iv.Sub c) ∧
  (∀ c ∈ R.cells, ∃ P ∈ R.cores, P.guard = c ∧ (∀ Q ∈ R.cores, Q.iv.Sub c → Q.tag ≤ P.tag) ∧
    ∀ Q ∈ R.cores, Q.guard = c → Q = P)

/-- (K3): `K_P ⊆ S_P` and `|S_P| ≤ G t_P`. -/
def K3 (par : RegParams) (R : Reg) : Prop :=
  ∀ P ∈ R.cores, P.iv.Sub P.guard ∧ (P.guard.len : ℝ) ≤ par.G * P.tag

/-- (K4): a waiting interval never cuts a core. -/
def K4 (R : Reg) : Prop := ∀ w ∈ R.waiting, R.NoCut w.iv

/-- (K5): tags `≤ a_{k-1}` (and are schedule values `a_j`, `0 ≤ j ≤ k−1`, used by 3.a.6). -/
def K5 (par : RegParams) (k : ℕ) (R : Reg) : Prop := ∀ P ∈ R.cores, P.tag ≤ par.a k

def TagSched (par : RegParams) (k : ℕ) (R : Reg) : Prop :=
  ∀ P ∈ R.cores, ∃ j, 1 ≤ j ∧ j ≤ k ∧ P.tag = par.a j

/-- (W): every waiting mass is `> a_{k-1}`. -/
def WFloor (par : RegParams) (k : ℕ) (R : Reg) : Prop := ∀ w ∈ R.waiting, par.a k < w.mass

/-- (O): every live origin that was nonzero at creation has `I_o` inside a waiting interval. -/
def OriginOK (R : Reg) : Prop :=
  ∀ o ∈ R.origins, o.live = true → o.nz = true → ∃ w ∈ R.waiting, o.iv.Sub w.iv

end Reg

/-- `WF_k` of the register part (clauses (K1)–(K5), (W), disjointness, partition, (O)), the
register before `Strong_k`. -/
structure WFReg (par : RegParams) (k : ℕ) (R : Reg) : Prop where
  k1 : R.K1 par
  k2 : R.K2
  k3 : R.K3 par
  k4 : R.K4
  k5 : R.K5 par k
  tag_sched : R.TagSched par k
  w : R.WFloor par k
  wait_disjoint : R.waiting.Pairwise (fun w w' => ¬ w.iv.Meets w'.iv)
  cells_disjoint : R.cells.Pairwise (fun c c' => ¬ c.Meets c')
  o : R.OriginOK

/-! ## 8. Merge legality (the `CDTree.Object.Legal` of the corollary of A5) -/

/-- `CDTree.Object.Legal` for registers: at least one waiting; `gap ≤ A_geom min(m,m')^p`; a
frozen (core) member has mass `≤ G ×` the other's. -/
def MergeLegal (par : RegParams) (x y : Obj) : Prop :=
  (x.isWait = true ∨ y.isWait = true) ∧
  ((x.iv.gap y.iv : ℝ) ≤ par.Ageom * (min (x.mass : ℝ) y.mass) ^ par.p) ∧
  (x.isWait = false → (x.mass : ℝ) ≤ par.G * y.mass) ∧
  (y.isWait = false → (y.mass : ℝ) ≤ par.G * x.mass)

/-- The mergers of a log. -/
def Event.mergedPair : Event → Option (Obj × Obj)
  | .stable x y | .stopA x y | .stopB x y | .stopC1 x y | .stopC2 x y => some (x, y)
  | _ => none

end PP
