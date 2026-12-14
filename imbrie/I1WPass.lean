import imbrie.RPDefs

/-!
# I1WPass: the weak pass of the completed formal run (tier 3 of `formal_run.md` §11)

Source: `imbrie/formal_run.md` (FR) 5.2, "The weak pass of clock `k`": W1–W12 of `rule_spec.md` 1.4
"through the table of Lemma F (iii) with `𝒫 ↦ 𝒯_k` and the pure plus states replaced by the
completed ones", the shells being Definition S of `i1_bounds.md` 2.2. Log: `I1W_log.md`.

The rule's pass on the actual Lean state is `PX.RP.gpassZ` (the (ZN) pass of `RPDefs`, built from
`PXWeak`, `PWWeak`). The completed run changes exactly two primitives of it: the diagonal part
`g^d` of a selected record (W3: the pinching `Weak.gd`) and the shell `A_t` of a principal (W5: the
PV shell at the plus label, `Weak.A`). Everything else (selection W1, the length and crowding
screens W2, W2ᶜ, W6ᶜ, the admission test W7ᶜ, caps W7, residuals W8, seeds W9, the words W10,
W10′, the (ZN) words, promotion W11, the frame `U ← e^{G}U`, the registers, the origins) is the
rule's formula applied to the changed primitives.

* `Prim X`: the two primitives (with the skewness of the shells, which `U ← e^{G}U` needs);
  `rulePrim`: the rule's.
* `cpassZ P Y π`: **the pass `gpassZ` with the primitives `π`**, written out from
  `PXWeak` l.170–541, `PWWeak` l.37–169, `RPDefs` l.125–198 with `Weak.gd`, `Weak.A` replaced by
  `π.gd`, `π.A` and nothing else changed.
* **`cpassZ_rule`**: `cpassZ P Y (rulePrim P Y.st) = gpassZ P Y` — the copy is faithful, checked
  by Lean field by field (the matchers of the original are not unfolded by `rfl`; each match is
  split by cases).

The completed primitives (the smeared split and the shells of Definition S) are in `I1WPrim`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset NormedSpace

namespace I1WPass

open MBL Matrix PX PX.PW

/-- The `ℚ`-algebra structure used for `exp` on `Op L`, as in `PXWeak` (same term). -/
local instance instQAlg {L : ℕ} : NormedAlgebra ℚ (Op L) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op L)

variable {L : ℕ}

/-- The two primitives of the weak pass that the completed run changes. -/
structure Prim (X : State L) where
  gd : X.ord.idx → Op L
  A : X.ord.idx → ShellIx X.aIdx → Op L
  A_skew : ∀ i t, star (A i t) = - A i t

/-- The rule's primitives. -/
def rulePrim (P : Params) (X : State L) : Prim X :=
  ⟨Weak.gd X, Weak.A P X, fun _ _ => antisym_skew _⟩

section Pass
variable (P : Params) (X : State L) (π : Prim X)

def goff (i : X.ord.idx) : Op L := (X.ord.entry i).op - π.gd i

def Admitted (i : X.ord.idx) : Prop :=
  ∀ t ∈ Weak.shells X i, Weak.Accepted P X i t ∧ ‖π.A i t‖ ≤ Weak.tS P X i t

def IsLong (i : X.ord.idx) : Prop :=
  Weak.IsLongPhys P X i ∨ (Weak.Crowded P X i ∧ ¬ Admitted P X π i)

def short : Finset X.ord.idx := (Weak.sel P X).filter fun i => ¬ IsLong P X π i
def long : Finset X.ord.idx := (Weak.sel P X).filter fun i => IsLong P X π i

def cap (i : X.ord.idx) (t : ShellIx X.aIdx) : ℝ :=
  if Weak.Crowded P X i then 1 else
  if ‖π.A i t‖ = 0 then 1 else min 1 (Weak.tM P X i t / ‖π.A i t‖)

def Ahat (i : X.ord.idx) (t : ShellIx X.aIdx) : Op L := ((cap P X π i t : ℝ) : ℂ) • π.A i t

def Aghat (i : X.ord.idx) : Op L := ∑ t ∈ Weak.acc P X i, Ahat P X π i t

def Ahat_tot : Op L := ∑ i ∈ short P X π, Aghat P X π i

def R (i : X.ord.idx) : Op L :=
  if IsLong P X π i then (X.ord.entry i).op else goff X π i + comm (Aghat P X π i) X.D

def Rweight (i : X.ord.idx) : ℝ :=
  if IsLong P X π i then (X.ord.entry i).weight
  else P.Cres * (1 + (X.ord.entry i).grade) ^ 5 * (X.ord.entry i).weight

def seeds : Finset X.ord.idx := (Weak.sel P X).filter fun i => R P X π i ≠ 0

def accSet : Finset (X.ord.idx × ShellIx X.aIdx) :=
  (short P X π).biUnion fun i => (Weak.acc P X i).image fun t => (i, t)

abbrev AccIx := {x // x ∈ accSet P X π}

def ValidSeed (s : X.ord.idx × Weak.SeedKind) : Prop :=
  match s.2 with
  | .unsel => s.1 ∉ Weak.sel P X
  | .diag => s.1 ∈ short P X π
  | .off => s.1 ∈ short P X π
  | .res => s.1 ∈ short P X π ∧ s.1 ∈ seeds P X π
  | .long => s.1 ∈ long P X π ∧ s.1 ∈ seeds P X π

abbrev Seed := {s : X.ord.idx × Weak.SeedKind // ValidSeed P X π s}

def sOp (s : Seed P X π) : Op L :=
  match s.1.2 with
  | .unsel => (X.ord.entry s.1.1).op
  | .diag => π.gd s.1.1
  | .off => goff X π s.1.1
  | .res => R P X π s.1.1
  | .long => (X.ord.entry s.1.1).op

def sWeight (s : Seed P X π) : ℝ :=
  match s.1.2 with
  | .off => 2 * (X.ord.entry s.1.1).weight
  | .res => Rweight P X π s.1.1
  | _ => (X.ord.entry s.1.1).weight

def sBook (s : Seed P X π) : Finset (Fin X.part.n) :=
  match s.1.2 with
  | .res => Weak.base X s.1.1
  | .long => Weak.base X s.1.1
  | _ => (X.ord.entry s.1.1).book

def coef (s : Seed P X π) (m : ℕ) : ℝ :=
  match s.1.2 with
  | .off => m / (m + 1).factorial
  | .res => 1 / (m + 1).factorial
  | _ => 1 / m.factorial

def Retained (s : Seed P X π) {m : ℕ} (w : Fin m → AccIx P X π) : Prop :=
  ∀ i : Fin m, (Weak.tBook X (w i).1.1 (w i).1.2 ∩
    (sBook P X π s ∪ (univ.filter fun j : Fin m => j < i).biUnion
      fun j => Weak.tBook X (w j).1.1 (w j).1.2)).Nonempty

abbrev Word := Σ m : ℕ, {w : Seed P X π × (Fin m → AccIx P X π) //
  1 ≤ m ∧ Retained P X π w.1 w.2}

def nest {m : ℕ} (F₀ : Op L) (w : Fin m → AccIx P X π) : Op L :=
  (List.ofFn w).foldl (fun Y t => comm (Ahat P X π t.1.1 t.1.2) Y) F₀

def wOp (w : Word P X π) : Op L :=
  ((coef P X π w.2.1.1 w.1 : ℝ) : ℂ) • nest P X π (sOp P X π w.2.1.1) w.2.1.2

def wGrade (w : Word P X π) : ℕ :=
  (X.ord.entry w.2.1.1.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def wWeight (w : Word P X π) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * sWeight P X π w.2.1.1 *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def wBook (w : Word P X π) : Finset (Fin X.part.n) :=
  sBook P X π w.2.1.1 ∪ univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def gen : Op L := star (X.S : Op L) * Ahat_tot P X π * (X.S : Op L)

theorem Ahat_tot_skew : star (Ahat_tot P X π) = - Ahat_tot P X π :=
  sum_skew _ _ fun i _ => sum_skew _ _ fun t _ => real_smul_skew _ (π.A_skew i t)

theorem gen_skew : star (gen P X π) = - gen P X π := conj_skew _ _ (Ahat_tot_skew P X π)

def newU : unitaryGroup (Config L) ℂ :=
  ⟨exp (gen P X π) * (X.U : Op L),
    Submonoid.mul_mem _ (exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (gen_skew P X π))) X.U.2⟩

def ordW : Ledger L X.part.n where
  idx := {i // i ∉ Weak.sel P X} ⊕ Word P X π
  entry
    | .inl i => X.ord.entry i.1
    | .inr w => ⟨wOp P X π w, wGrade P X π w, (X.ord.entry w.2.1.1.1.1).anchor, wWeight P X π w,
        wBook P X π w⟩

def promote (i : X.ord.idx) : Atom L X.part.n :=
  ⟨π.gd i, .pos (X.ord.entry i).grade (X.ord.entry i).anchor (X.ord.entry i).weight
    (X.part.phys (X.ord.entry i).book), (X.ord.entry i).book⟩

def Npos : Fin L → ℕ → ℝ := fun y p => X.Npos y p + ∑ i ∈ (short P X π).filter
    (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), (X.ord.entry i).weight

abbrev OWord := {w : Word P X π // OrdKind w.2.1.1.1.2 = true}
abbrev RWord := {w : Word P X π // ¬ OrdKind w.2.1.1.1.2 = true}

def RetK (K : Finset (Fin X.part.n)) {m : ℕ} (w : Fin m → AccIx P X π) : Prop :=
  ∀ i : Fin m, (Weak.tBook X (w i).1.1 (w i).1.2 ∩
    (K ∪ (univ.filter fun j : Fin m => j < i).biUnion
      fun j => Weak.tBook X (w j).1.1 (w j).1.2)).Nonempty

abbrev QWord := Σ m : ℕ, {w : X.pend.idx × (Fin m → AccIx P X π) //
  1 ≤ m ∧ RetK P X π (X.pend.entry w.1).base w.2}

theorem rword_sel (w : RWord P X π) : w.1.2.1.1.1.1 ∈ Weak.sel P X := by
  obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
  cases κ <;> simp [OrdKind] at hk <;> simp only [ValidSeed] at hv
  · exact (Finset.mem_filter.1 hv.2).1
  · exact (Finset.mem_filter.1 hv.2).1

def qOp (w : QWord P X π) : Op L :=
  (((1 : ℝ) / w.1.factorial : ℝ) : ℂ) • nest P X π (X.pend.entry w.2.1.1).op w.2.1.2
def qGrade (w : QWord P X π) : ℕ :=
  (X.pend.entry w.2.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def qWeight (w : QWord P X π) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * (X.pend.entry w.2.1.1).weight *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def qShellBook (w : QWord P X π) : Finset (Fin X.part.n) :=
  univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def qExt (w : QWord P X π) : Finset (Fin X.part.n) :=
  (X.pend.entry w.2.1.1).base ∪ qShellBook P X π w
def qRec (w : QWord P X π) : PRecord L X.part.n :=
  ⟨⟨qOp P X π w, qGrade P X π w, (X.pend.entry w.2.1.1).anchor, qWeight P X π w,
    qExt P X π w⟩, qExt P X π w⟩

def rRec (i : {i // i ∈ Weak.sel P X}) : PRecord L X.part.n :=
  ⟨⟨R P X π i.1, (X.ord.entry i.1).grade, (X.ord.entry i.1).anchor, Rweight P X π i.1,
    (X.ord.entry i.1).book⟩, Weak.base X i.1⟩

def rwRec (w : RWord P X π) : PRecord L X.part.n :=
  ⟨(ordW P X π).entry (.inr w.1), wBook P X π w.1⟩

abbrev NewIdx := {i // i ∈ Weak.sel P X} ⊕ RWord P X π ⊕ QWord P X π

def newEntry : NewIdx P X π → PRecord L X.part.n
  | .inl i => rRec P X π i
  | .inr (.inl w) => rwRec P X π w
  | .inr (.inr w) => qRec P X π w

def pendW' : PLedger L X.part.n where
  idx := X.pend.idx ⊕ NewIdx P X π
  entry
    | .inl q => X.pend.entry q
    | .inr n => newEntry P X π n

def ordW' : Ledger L X.part.n where
  idx := {i // i ∉ Weak.sel P X} ⊕ OWord P X π
  entry
    | .inl i => X.ord.entry i.1
    | .inr w => (ordW P X π).entry (.inr w.1)

def wstate : State L where
  k := X.k
  part := X.part
  isPart := X.isPart
  gate := X.gate
  U := newU P X π
  plus := X.plus
  aIdx := X.aIdx ⊕ {i // i ∈ short P X π}
  aFin := inferInstance
  atom
    | .inl j => X.atom j
    | .inr i => promote X π i.1
  ord := ordW' P X π
  pend := pendW' P X π
  Npos := Npos P X π
  Nres := fun y p => X.Nres y p + ∑' n : NewIdx P X π, (newEntry P X π n).resW y p

abbrev ZSeed := {i // i ∈ Weak.sel P X ∧ R P X π i = 0}

abbrev ZWord := Σ m : ℕ, {w : ZSeed P X π × (Fin m → AccIx P X π) //
  1 ≤ m ∧ RetK P X π (Weak.base X w.1.1) w.2}

def zCoef (w : ZWord P X π) : ℝ :=
  if IsLong P X π w.2.1.1.1 then 1 / w.1.factorial else 1 / (w.1 + 1).factorial
def zOp (w : ZWord P X π) : Op L :=
  ((zCoef P X π w : ℝ) : ℂ) • nest P X π (R P X π w.2.1.1.1) w.2.1.2
def zGrade (w : ZWord P X π) : ℕ :=
  (X.ord.entry w.2.1.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def zWeight (w : ZWord P X π) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * Rweight P X π w.2.1.1.1 *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def zExt (w : ZWord P X π) : Finset (Fin X.part.n) :=
  Weak.base X w.2.1.1.1 ∪ univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def zRec (w : ZWord P X π) : PRecord L X.part.n :=
  ⟨⟨zOp P X π w, zGrade P X π w, (X.ord.entry w.2.1.1.1).anchor, zWeight P X π w, zExt P X π w⟩,
    zExt P X π w⟩

def pendWZ : PLedger L X.part.n where
  idx := (pendW' P X π).idx ⊕ ZWord P X π
  entry
    | .inl q => (pendW' P X π).entry q
    | .inr z => zRec P X π z

def wstateZ : State L :=
  { wstate P X π with
    pend := pendWZ P X π
    Nres := fun y p => (wstate P X π).Nres y p + ∑' z : ZWord P X π, (zRec P X π z).resW y p }

end Pass

section GPass
variable (P : Params)

def passGeo (Y : GState L) (π : Prim Y.st) : Geo L :=
  { Y.geo with
    oIdx := Y.geo.oIdx ⊕ {i // i ∈ Weak.sel P Y.st}
    origin := fun
      | .inl o => Y.geo.origin o
      | .inr i => ⟨Y.st.part.phys (Weak.base Y.st i.1), (Y.st.ord.entry i.1).grade,
          decide (R P Y.st π i.1 ≠ 0)⟩
    live := fun
      | .inl o => Y.geo.live o
      | .inr _ => true }

def passOrig (Y : GState L) (π : Prim Y.st) : (pendW' P Y.st π).idx → (passGeo P Y π).oIdx
  | .inl q => .inl (Y.orig q)
  | .inr (.inl i) => .inr i
  | .inr (.inr (.inl w)) => .inr ⟨_, rword_sel P Y.st π w⟩
  | .inr (.inr (.inr w)) => .inl (Y.orig w.2.1.1)

def passOrigZ (Y : GState L) (π : Prim Y.st) : (pendWZ P Y.st π).idx → (passGeo P Y π).oIdx
  | .inl q => passOrig P Y π q
  | .inr z => .inr ⟨z.2.1.1.1, z.2.1.1.2.1⟩

/-- **The weak pass with given primitives**: `gpassZ` with `Weak.gd`, `Weak.A` replaced by `π.gd`,
`π.A`. -/
def cpassZ (Y : GState L) (π : Prim Y.st) : GState L where
  st := wstateZ P Y.st π
  geo := passGeo P Y π
  orig := passOrigZ P Y π

end GPass

end I1WPass

namespace I1WPass
open PX PX.PW PX.RP
variable {L : ℕ} (P : Params) (X : State L)

section Rule

theorem pledger_ext {n : ℕ} {A A' : PLedger L n} (h1 : A.idx = A'.idx)
    (h2 : HEq A.entry A'.entry) : A = A' := by
  cases A
  cases A'
  cases h1
  cases h2
  rfl

theorem ledger_ext' {n : ℕ} {A A' : Ledger L n} (h1 : A.idx = A'.idx)
    (h2 : HEq A.entry A'.entry) : A = A' := by
  cases A
  cases A'
  cases h1
  cases h2
  rfl

theorem state_ext' {X X' : PX.State L} (hk : X.k = X'.k) (hpart : X.part = X'.part)
    (hisPart : HEq X.isPart X'.isPart) (hgate : HEq X.gate X'.gate) (hU : X.U = X'.U)
    (hplus : X.plus = X'.plus) (haIdx : X.aIdx = X'.aIdx) (haFin : HEq X.aFin X'.aFin)
    (hatom : HEq X.atom X'.atom) (hord : HEq X.ord X'.ord) (hpend : HEq X.pend X'.pend)
    (hNpos : X.Npos = X'.Npos) (hNres : X.Nres = X'.Nres) : X = X' := by
  cases X
  cases X'
  cases hk; cases hpart; cases hisPart; cases hgate; cases hU; cases hplus; cases haIdx
  cases haFin; cases hatom; cases hord; cases hpend; cases hNpos; cases hNres
  rfl

theorem gstate_ext' {Y Y' : GState L} (h1 : Y.st = Y'.st) (h2 : Y.geo = Y'.geo)
    (h3 : HEq Y.orig Y'.orig) : Y = Y' := by
  cases Y
  cases Y'
  cases h1; cases h2; cases h3
  rfl

theorem sOp_rule (s : Seed P X (rulePrim P X)) : sOp P X (rulePrim P X) s = Weak.sOp P X s := by
  obtain ⟨⟨i, κ⟩, h⟩ := s
  cases κ <;> rfl

theorem sWeight_rule (s : Seed P X (rulePrim P X)) :
    sWeight P X (rulePrim P X) s = Weak.sWeight P X s := by
  obtain ⟨⟨i, κ⟩, h⟩ := s
  cases κ <;> rfl

theorem sBook_rule (s : Seed P X (rulePrim P X)) : sBook P X (rulePrim P X) s = Weak.sBook P X s := by
  obtain ⟨⟨i, κ⟩, h⟩ := s
  cases κ <;> rfl

theorem coef_rule (s : Seed P X (rulePrim P X)) (m : ℕ) :
    coef P X (rulePrim P X) s m = Weak.coef P X s m := by
  obtain ⟨⟨i, κ⟩, h⟩ := s
  cases κ <;> rfl

theorem wOp_rule (w : Word P X (rulePrim P X)) : wOp P X (rulePrim P X) w = Weak.wOp P X w :=
  congrArg₂ (fun (c : ℝ) (F : MBL.Op L) => ((c : ℝ) : ℂ) • nest P X (rulePrim P X) F w.2.1.2)
    (coef_rule P X w.2.1.1 w.1) (sOp_rule P X w.2.1.1)

theorem wWeight_rule (w : Word P X (rulePrim P X)) :
    wWeight P X (rulePrim P X) w = Weak.wWeight P X w :=
  congrArg (fun r => (2 ^ w.1 / w.1.factorial : ℝ) * r *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2) (sWeight_rule P X w.2.1.1)

theorem wBook_rule (w : Word P X (rulePrim P X)) :
    wBook P X (rulePrim P X) w = Weak.wBook P X w :=
  congrArg (· ∪ univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2)
    (sBook_rule P X w.2.1.1)

private theorem record_mk_congr {n : ℕ} {o₁ o₂ : MBL.Op L} {g : ℕ} {a : Fin L}
    {w₁ w₂ : ℝ} {b₁ b₂ : Finset (Fin n)} (ho : o₁ = o₂) (hw : w₁ = w₂) (hb : b₁ = b₂) :
    (⟨o₁, g, a, w₁, b₁⟩ : Record L n) = ⟨o₂, g, a, w₂, b₂⟩ := by
  cases ho; cases hw; cases hb; rfl

theorem ordW_entry_rule (w : Word P X (rulePrim P X)) :
    (ordW P X (rulePrim P X)).entry (.inr w) = (Weak.ordW P X).entry (.inr w) :=
  record_mk_congr (wOp_rule P X w) (wWeight_rule P X w) (wBook_rule P X w)

theorem newEntry_rule (n : NewIdx P X (rulePrim P X)) :
    newEntry P X (rulePrim P X) n = PW.newEntry P X n := by
  rcases n with i | w | w
  · rfl
  · exact congrArg₂ PRecord.mk (ordW_entry_rule P X w.1) (wBook_rule P X w.1)
  · rfl

theorem pendW'_entry_rule :
    (pendW' P X (rulePrim P X)).entry = (PW.pendW' P X).entry := by
  funext q
  rcases q with q | n
  · rfl
  · exact newEntry_rule P X n

theorem ordW'_entry_rule :
    (ordW' P X (rulePrim P X)).entry = (PW.ordW' P X).entry := by
  funext q
  rcases q with i | w
  · rfl
  · exact ordW_entry_rule P X w.1

theorem wstate_rule : wstate P X (rulePrim P X) = PW.wstate P X := by
  have hatom : (wstate P X (rulePrim P X)).atom = (PW.wstate P X).atom := by
    funext j
    rcases j with j | i <;> rfl
  have hord : (wstate P X (rulePrim P X)).ord = (PW.wstate P X).ord :=
    ledger_ext' rfl (heq_of_eq (ordW'_entry_rule P X))
  have hpend : (wstate P X (rulePrim P X)).pend = (PW.wstate P X).pend :=
    pledger_ext rfl (heq_of_eq (pendW'_entry_rule P X))
  have hNres : (wstate P X (rulePrim P X)).Nres = (PW.wstate P X).Nres :=
    funext fun y => funext fun p =>
      congrArg (X.Nres y p + ·)
        (tsum_congr fun n => congrArg (fun r => r.resW y p) (newEntry_rule P X n))
  exact state_ext' rfl rfl HEq.rfl HEq.rfl rfl rfl rfl HEq.rfl (heq_of_eq hatom) (heq_of_eq hord)
    (heq_of_eq hpend) rfl hNres

private theorem state_with_pend_congr {A B : State L} (h : A = B)
    {pA : PLedger L A.part.n} {pB : PLedger L B.part.n} (hp : HEq pA pB)
    {nA nB : Fin L → ℕ → ℝ} (hn : nA = nB) :
    ({ A with pend := pA, Nres := nA } : State L) = { B with pend := pB, Nres := nB } := by
  cases h; cases hp; cases hn; rfl

theorem wstateZ_rule : wstateZ P X (rulePrim P X) = RP.wstateZ P X := by
  have hpend : (wstateZ P X (rulePrim P X)).pend = (RP.wstateZ P X).pend := by
    refine pledger_ext rfl (heq_of_eq ?_)
    funext q
    rcases q with q | z
    · exact congrFun (pendW'_entry_rule P X) q
    · rfl
  have hw := wstate_rule P X
  have hNres : (wstateZ P X (rulePrim P X)).Nres = (RP.wstateZ P X).Nres :=
    funext fun y => funext fun p =>
      congrArg (· + ∑' z : ZWord P X (rulePrim P X), (zRec P X (rulePrim P X) z).resW y p)
        (congrFun (congrFun (congrArg State.Nres hw) y) p)
  exact state_with_pend_congr hw (heq_of_eq hpend) hNres

/-- **The copy is the rule's pass at the rule's primitives.** -/
theorem cpassZ_rule (Y : GState L) : cpassZ P Y (rulePrim P Y.st) = gpassZ P Y := by
  have ho : HEq (passOrigZ P Y (rulePrim P Y.st)) (RP.passOrigZ P Y) := by
    refine heq_of_eq ?_
    funext x
    rcases x with (q | i | w | w) | z <;> rfl
  exact gstate_ext' (wstateZ_rule P Y.st) rfl ho

end Rule

end I1WPass
