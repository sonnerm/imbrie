import imbrie.FHRun
import imbrie.I1WPass

/-!
# I1JPass · the formal run with (f3): the weak pass with the admission decision frozen (stage J-1)

Round `i1c`, worker Z4. Log `I1J_log.md` §J-1.

**Source.** `formal_run.md` (FR) §3.2 l.326–336: `Op^ex` is the rule's run with (f1)–(f4); clause (f3)
(l.335) "a crowded short principal is always admitted (no norm test in W7ᶜ)"; FR §4 row 15 (l.395):
the admission of a crowded principal, "`‖A_t‖ ≤ S_t` for all shells, else refused", is **frozen to
"admitted"**; row 7 (l.387): the length screens (W2, W6, W6ᶜ, "W4′ᶜ length half") are functions of
bookings and cells, "evaluated as written". `rule_spec.md` l.1482: the formal run has "the norm half
of W7ᶜ frozen to 'admitted'"; l.671: "W2, W6ᶜ, W4′ᶜ: the length tests stay in the definition".

**The Lean pass.** The rule's (ZN) pass is `RP.gpassZ` (`RPDefs.lean` l.190, built from `PXWeak.lean`
l.143–541 and `PWWeak.lean` l.37–169). It decides refusal by `Weak.IsLong P X i = IsLongPhys ∨
(Crowded ∧ ¬ Admitted)` (`PXWeak.lean` l.309), where `Weak.Admitted` (l.304) is "every shell of `𝒯(g)`
passes the length screen **and** `‖A_t‖ ≤ S_t`": the only test of the pass on a norm. Refusal enters
the pass at `short`, `long`, `R`, `Rweight`, the seed kinds, the accepted shells and the coefficient of
a (ZN) word, i.e. everywhere `Weak.IsLong` is read. No field of `Params` switches the norm half off
alone (`S_t = α_t ε^{B p_t}` also fixes `M_t`, the window, the caps), and `k_c = ⊤` switches crowding
off altogether (paid grade, caps), so it is a different rule at `k_c = 1`.

So this file writes the pass once more with **the refusal predicate as a parameter** `lng`
(`cpass P Y lng`; the pattern of `I1WPass.cpassZ`, which takes the two value primitives as a
parameter), every other definition being `PXWeak`'s, `PWWeak`'s and `RPDefs`'s with `Weak.IsLong`
replaced by `lng` and nothing else changed:

* **`cpass_rule`**: `cpass P Y (Weak.IsLong P Y.st) = RP.gpassZ P Y` (checked by Lean field by field).
* `AdmittedF` (the length half of W7ᶜ), **`IsLongF`** (= refused under (f3): physically long, or crowded
  with a shell that fails the length screen), **`gpassF P Y := cpass P Y (IsLongF P Y.st)`**: the
  (ZN) pass of the formal run with (f3). It reads no norm in deciding a name (see `I1JNat`).
* **`opStepF`, `opRunF`**: `FH.opStep`, `FH.opRun` with `gpassF` in place of `gpassZ` (the strong step
  is `FH.opData` unchanged).
* The identity: `gpassF = gpassZ` **wherever no record is refused by the rule** (`NoRef`: the form
  in which Lean has Theorem NR, `SL.legal_not_isLong`, `SK.norm_A_le_tS_ruleRun`;
  `gpassF_eq_of_noRef`).

Decision (log §J-1, D1): (f3) freezes the norm half only; the length half of W7ᶜ is kept, as FR §4
row 7 and RS l.671 say. Both halves read only metadata except the norm, so the alternative reading
("admitted, full stop") would serve J-2 equally; it is `cpass P Y (Weak.IsLongPhys P Y.st)`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset NormedSpace

namespace I1JPass

open MBL Matrix PX PX.FH

/-- The `ℚ`-algebra structure used for `exp` on `Op L`, as in `PXWeak` (same term). -/
local instance instQAlg {L : ℕ} : NormedAlgebra ℚ (Op L) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op L)

variable {L : ℕ}

/-! ## The pass with a refusal predicate -/

section Pass
variable (P : Params) (X : State L) (lng : X.ord.idx → Prop)

/-- Short (not refused) selected records. -/
def short : Finset X.ord.idx := (Weak.sel P X).filter fun i => ¬ lng i
/-- Refused selected records. -/
def long : Finset X.ord.idx := (Weak.sel P X).filter fun i => lng i

def Ahat_tot : Op L := ∑ i ∈ short P X lng, Weak.Aghat P X i

/-- W8 / W4′: the residual, `F_g` for a refused `g`. -/
def R (i : X.ord.idx) : Op L :=
  if lng i then (X.ord.entry i).op else Weak.goff X i + comm (Weak.Aghat P X i) X.D

def Rweight (i : X.ord.idx) : ℝ :=
  if lng i then (X.ord.entry i).weight
  else P.Cres * (1 + (X.ord.entry i).grade) ^ 5 * (X.ord.entry i).weight

def seeds : Finset X.ord.idx := (Weak.sel P X).filter fun i => R P X lng i ≠ 0

def accSet : Finset (X.ord.idx × ShellIx X.aIdx) :=
  (short P X lng).biUnion fun i => (Weak.acc P X i).image fun t => (i, t)

abbrev AccIx := {x // x ∈ accSet P X lng}

def ValidSeed (s : X.ord.idx × Weak.SeedKind) : Prop :=
  match s.2 with
  | .unsel => s.1 ∉ Weak.sel P X
  | .diag => s.1 ∈ short P X lng
  | .off => s.1 ∈ short P X lng
  | .res => s.1 ∈ short P X lng ∧ s.1 ∈ seeds P X lng
  | .long => s.1 ∈ long P X lng ∧ s.1 ∈ seeds P X lng

abbrev Seed := {s : X.ord.idx × Weak.SeedKind // ValidSeed P X lng s}

def sOp (s : Seed P X lng) : Op L :=
  match s.1.2 with
  | .unsel => (X.ord.entry s.1.1).op
  | .diag => Weak.gd X s.1.1
  | .off => Weak.goff X s.1.1
  | .res => R P X lng s.1.1
  | .long => (X.ord.entry s.1.1).op

def sWeight (s : Seed P X lng) : ℝ :=
  match s.1.2 with
  | .off => 2 * (X.ord.entry s.1.1).weight
  | .res => Rweight P X lng s.1.1
  | _ => (X.ord.entry s.1.1).weight

def sBook (s : Seed P X lng) : Finset (Fin X.part.n) :=
  match s.1.2 with
  | .res => Weak.base X s.1.1
  | .long => Weak.base X s.1.1
  | _ => (X.ord.entry s.1.1).book

def coef (s : Seed P X lng) (m : ℕ) : ℝ :=
  match s.1.2 with
  | .off => m / (m + 1).factorial
  | .res => 1 / (m + 1).factorial
  | _ => 1 / m.factorial

def Retained (s : Seed P X lng) {m : ℕ} (w : Fin m → AccIx P X lng) : Prop :=
  ∀ i : Fin m, (Weak.tBook X (w i).1.1 (w i).1.2 ∩
    (sBook P X lng s ∪ (univ.filter fun j : Fin m => j < i).biUnion
      fun j => Weak.tBook X (w j).1.1 (w j).1.2)).Nonempty

abbrev Word := Σ m : ℕ, {w : Seed P X lng × (Fin m → AccIx P X lng) //
  1 ≤ m ∧ Retained P X lng w.1 w.2}

def nest {m : ℕ} (F₀ : Op L) (w : Fin m → AccIx P X lng) : Op L :=
  (List.ofFn w).foldl (fun Y t => comm (Weak.Ahat P X t.1.1 t.1.2) Y) F₀

def wOp (w : Word P X lng) : Op L :=
  ((coef P X lng w.2.1.1 w.1 : ℝ) : ℂ) • nest P X lng (sOp P X lng w.2.1.1) w.2.1.2

def wGrade (w : Word P X lng) : ℕ :=
  (X.ord.entry w.2.1.1.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def wWeight (w : Word P X lng) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * sWeight P X lng w.2.1.1 *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def wBook (w : Word P X lng) : Finset (Fin X.part.n) :=
  sBook P X lng w.2.1.1 ∪ univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def gen : Op L := star (X.S : Op L) * Ahat_tot P X lng * (X.S : Op L)

theorem Ahat_tot_skew : star (Ahat_tot P X lng) = - Ahat_tot P X lng :=
  sum_skew _ _ fun i _ => sum_skew _ _ fun t _ => Weak.Ahat_skew P X i t

theorem gen_skew : star (gen P X lng) = - gen P X lng := conj_skew _ _ (Ahat_tot_skew P X lng)

def newU : unitaryGroup (Config L) ℂ :=
  ⟨exp (gen P X lng) * (X.U : Op L),
    Submonoid.mul_mem _ (exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (gen_skew P X lng))) X.U.2⟩

def ordW : Ledger L X.part.n where
  idx := {i // i ∉ Weak.sel P X} ⊕ Word P X lng
  entry
    | .inl i => X.ord.entry i.1
    | .inr w => ⟨wOp P X lng w, wGrade P X lng w, (X.ord.entry w.2.1.1.1.1).anchor,
        wWeight P X lng w, wBook P X lng w⟩

def Npos : Fin L → ℕ → ℝ := fun y p => X.Npos y p + ∑ i ∈ (short P X lng).filter
    (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), (X.ord.entry i).weight

abbrev OWord := {w : Word P X lng // PW.OrdKind w.2.1.1.1.2 = true}
abbrev RWord := {w : Word P X lng // ¬ PW.OrdKind w.2.1.1.1.2 = true}

def RetK (K : Finset (Fin X.part.n)) {m : ℕ} (w : Fin m → AccIx P X lng) : Prop :=
  ∀ i : Fin m, (Weak.tBook X (w i).1.1 (w i).1.2 ∩
    (K ∪ (univ.filter fun j : Fin m => j < i).biUnion
      fun j => Weak.tBook X (w j).1.1 (w j).1.2)).Nonempty

abbrev QWord := Σ m : ℕ, {w : X.pend.idx × (Fin m → AccIx P X lng) //
  1 ≤ m ∧ RetK P X lng (X.pend.entry w.1).base w.2}

theorem rword_sel (w : RWord P X lng) : w.1.2.1.1.1.1 ∈ Weak.sel P X := by
  obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
  cases κ <;> simp [PW.OrdKind] at hk <;> simp only [ValidSeed] at hv
  · exact (Finset.mem_filter.1 hv.2).1
  · exact (Finset.mem_filter.1 hv.2).1

def qOp (w : QWord P X lng) : Op L :=
  (((1 : ℝ) / w.1.factorial : ℝ) : ℂ) • nest P X lng (X.pend.entry w.2.1.1).op w.2.1.2
def qGrade (w : QWord P X lng) : ℕ :=
  (X.pend.entry w.2.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def qWeight (w : QWord P X lng) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * (X.pend.entry w.2.1.1).weight *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def qShellBook (w : QWord P X lng) : Finset (Fin X.part.n) :=
  univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def qExt (w : QWord P X lng) : Finset (Fin X.part.n) :=
  (X.pend.entry w.2.1.1).base ∪ qShellBook P X lng w
def qRec (w : QWord P X lng) : PRecord L X.part.n :=
  ⟨⟨qOp P X lng w, qGrade P X lng w, (X.pend.entry w.2.1.1).anchor, qWeight P X lng w,
    qExt P X lng w⟩, qExt P X lng w⟩

def rRec (i : {i // i ∈ Weak.sel P X}) : PRecord L X.part.n :=
  ⟨⟨R P X lng i.1, (X.ord.entry i.1).grade, (X.ord.entry i.1).anchor, Rweight P X lng i.1,
    (X.ord.entry i.1).book⟩, Weak.base X i.1⟩

def rwRec (w : RWord P X lng) : PRecord L X.part.n :=
  ⟨(ordW P X lng).entry (.inr w.1), wBook P X lng w.1⟩

abbrev NewIdx := {i // i ∈ Weak.sel P X} ⊕ RWord P X lng ⊕ QWord P X lng

def newEntry : NewIdx P X lng → PRecord L X.part.n
  | .inl i => rRec P X lng i
  | .inr (.inl w) => rwRec P X lng w
  | .inr (.inr w) => qRec P X lng w

def pendW' : PLedger L X.part.n where
  idx := X.pend.idx ⊕ NewIdx P X lng
  entry
    | .inl q => X.pend.entry q
    | .inr n => newEntry P X lng n

def ordW' : Ledger L X.part.n where
  idx := {i // i ∉ Weak.sel P X} ⊕ OWord P X lng
  entry
    | .inl i => X.ord.entry i.1
    | .inr w => (ordW P X lng).entry (.inr w.1)

def wstate : State L where
  k := X.k
  part := X.part
  isPart := X.isPart
  gate := X.gate
  U := newU P X lng
  plus := X.plus
  aIdx := X.aIdx ⊕ {i // i ∈ short P X lng}
  aFin := inferInstance
  atom
    | .inl j => X.atom j
    | .inr i => Weak.promote X i.1
  ord := ordW' P X lng
  pend := pendW' P X lng
  Npos := Npos P X lng
  Nres := fun y p => X.Nres y p + ∑' n : NewIdx P X lng, (newEntry P X lng n).resW y p

abbrev ZSeed := {i // i ∈ Weak.sel P X ∧ R P X lng i = 0}

abbrev ZWord := Σ m : ℕ, {w : ZSeed P X lng × (Fin m → AccIx P X lng) //
  1 ≤ m ∧ RetK P X lng (Weak.base X w.1.1) w.2}

def zCoef (w : ZWord P X lng) : ℝ :=
  if lng w.2.1.1.1 then 1 / w.1.factorial else 1 / (w.1 + 1).factorial
def zOp (w : ZWord P X lng) : Op L :=
  ((zCoef P X lng w : ℝ) : ℂ) • nest P X lng (R P X lng w.2.1.1.1) w.2.1.2
def zGrade (w : ZWord P X lng) : ℕ :=
  (X.ord.entry w.2.1.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def zWeight (w : ZWord P X lng) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * Rweight P X lng w.2.1.1.1 *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def zExt (w : ZWord P X lng) : Finset (Fin X.part.n) :=
  Weak.base X w.2.1.1.1 ∪ univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def zRec (w : ZWord P X lng) : PRecord L X.part.n :=
  ⟨⟨zOp P X lng w, zGrade P X lng w, (X.ord.entry w.2.1.1.1).anchor, zWeight P X lng w,
    zExt P X lng w⟩, zExt P X lng w⟩

def pendWZ : PLedger L X.part.n where
  idx := (pendW' P X lng).idx ⊕ ZWord P X lng
  entry
    | .inl q => (pendW' P X lng).entry q
    | .inr z => zRec P X lng z

def wstateZ : State L :=
  { wstate P X lng with
    pend := pendWZ P X lng
    Nres := fun y p => (wstate P X lng).Nres y p + ∑' z : ZWord P X lng, (zRec P X lng z).resW y p }

end Pass

section GPass
variable (P : Params)

def passGeo (Y : PW.GState L) (lng : Y.st.ord.idx → Prop) : PW.Geo L :=
  { Y.geo with
    oIdx := Y.geo.oIdx ⊕ {i // i ∈ Weak.sel P Y.st}
    origin := fun
      | .inl o => Y.geo.origin o
      | .inr i => ⟨Y.st.part.phys (Weak.base Y.st i.1), (Y.st.ord.entry i.1).grade,
          decide (R P Y.st lng i.1 ≠ 0)⟩
    live := fun
      | .inl o => Y.geo.live o
      | .inr _ => true }

def passOrig (Y : PW.GState L) (lng : Y.st.ord.idx → Prop) :
    (pendW' P Y.st lng).idx → (passGeo P Y lng).oIdx
  | .inl q => .inl (Y.orig q)
  | .inr (.inl i) => .inr i
  | .inr (.inr (.inl w)) => .inr ⟨_, rword_sel P Y.st lng w⟩
  | .inr (.inr (.inr w)) => .inl (Y.orig w.2.1.1)

def passOrigZ (Y : PW.GState L) (lng : Y.st.ord.idx → Prop) :
    (pendWZ P Y.st lng).idx → (passGeo P Y lng).oIdx
  | .inl q => passOrig P Y lng q
  | .inr z => .inr ⟨z.2.1.1.1, z.2.1.1.2.1⟩

/-- **The (ZN) weak pass with the refusal predicate `lng`**: `RP.gpassZ` with `Weak.IsLong`
replaced by `lng` and nothing else changed. -/
def cpass (Y : PW.GState L) (lng : Y.st.ord.idx → Prop) : PW.GState L where
  st := wstateZ P Y.st lng
  geo := passGeo P Y lng
  orig := passOrigZ P Y lng

end GPass

/-! ## The copy is the rule's pass at the rule's refusal predicate -/

section Rule
variable (P : Params) (X : State L)

theorem sOp_rule (s : Seed P X (Weak.IsLong P X)) :
    sOp P X (Weak.IsLong P X) s = Weak.sOp P X s := by
  obtain ⟨⟨i, κ⟩, h⟩ := s
  cases κ <;> rfl

theorem sWeight_rule (s : Seed P X (Weak.IsLong P X)) :
    sWeight P X (Weak.IsLong P X) s = Weak.sWeight P X s := by
  obtain ⟨⟨i, κ⟩, h⟩ := s
  cases κ <;> rfl

theorem sBook_rule (s : Seed P X (Weak.IsLong P X)) :
    sBook P X (Weak.IsLong P X) s = Weak.sBook P X s := by
  obtain ⟨⟨i, κ⟩, h⟩ := s
  cases κ <;> rfl

theorem coef_rule (s : Seed P X (Weak.IsLong P X)) (m : ℕ) :
    coef P X (Weak.IsLong P X) s m = Weak.coef P X s m := by
  obtain ⟨⟨i, κ⟩, h⟩ := s
  cases κ <;> rfl

theorem wOp_rule (w : Word P X (Weak.IsLong P X)) : wOp P X (Weak.IsLong P X) w = Weak.wOp P X w := by
  unfold wOp Weak.wOp
  rw [sOp_rule, coef_rule]
  rfl

theorem wWeight_rule (w : Word P X (Weak.IsLong P X)) :
    wWeight P X (Weak.IsLong P X) w = Weak.wWeight P X w := by
  unfold wWeight Weak.wWeight
  rw [sWeight_rule]

theorem wBook_rule (w : Word P X (Weak.IsLong P X)) :
    wBook P X (Weak.IsLong P X) w = Weak.wBook P X w := by
  unfold wBook Weak.wBook
  rw [sBook_rule]

theorem ordW_entry_rule (w : Word P X (Weak.IsLong P X)) :
    (ordW P X (Weak.IsLong P X)).entry (.inr w) = (Weak.ordW P X).entry (.inr w) := by
  show (⟨_, _, _, _, _⟩ : Record L X.part.n) = ⟨_, _, _, _, _⟩
  rw [wOp_rule, wWeight_rule, wBook_rule]
  rfl

theorem newEntry_rule (n : NewIdx P X (Weak.IsLong P X)) :
    newEntry P X (Weak.IsLong P X) n = PW.newEntry P X n := by
  rcases n with i | w | w
  · rfl
  · show (⟨(ordW P X (Weak.IsLong P X)).entry (.inr w.1), wBook P X (Weak.IsLong P X) w.1⟩ :
      PRecord L X.part.n) = ⟨(Weak.ordW P X).entry (.inr w.1), Weak.wBook P X w.1⟩
    rw [ordW_entry_rule, wBook_rule]
  · rfl

theorem pendW'_entry_rule :
    (pendW' P X (Weak.IsLong P X)).entry = (PW.pendW' P X).entry := by
  funext q
  rcases q with q | n
  · rfl
  · exact newEntry_rule P X n

theorem ordW'_entry_rule :
    (ordW' P X (Weak.IsLong P X)).entry = (PW.ordW' P X).entry := by
  funext q
  rcases q with i | w
  · rfl
  · exact ordW_entry_rule P X w.1

theorem wstate_rule : wstate P X (Weak.IsLong P X) = PW.wstate P X := by
  have hatom : (wstate P X (Weak.IsLong P X)).atom = (PW.wstate P X).atom := by
    funext j
    rcases j with j | i <;> rfl
  have hord : (wstate P X (Weak.IsLong P X)).ord = (PW.wstate P X).ord :=
    I1WPass.ledger_ext' rfl (heq_of_eq (ordW'_entry_rule P X))
  have hpend : (wstate P X (Weak.IsLong P X)).pend = (PW.wstate P X).pend :=
    I1WPass.pledger_ext rfl (heq_of_eq (pendW'_entry_rule P X))
  have hNres : (wstate P X (Weak.IsLong P X)).Nres = (PW.wstate P X).Nres := by
    funext y p
    show X.Nres y p + ∑' n : NewIdx P X (Weak.IsLong P X),
        (newEntry P X (Weak.IsLong P X) n).resW y p =
      X.Nres y p + ∑' n : PW.NewIdx P X, (PW.newEntry P X n).resW y p
    congr 1
    exact tsum_congr fun n => by rw [newEntry_rule]
  exact I1WPass.state_ext' rfl rfl HEq.rfl HEq.rfl rfl rfl rfl HEq.rfl (heq_of_eq hatom)
    (heq_of_eq hord) (heq_of_eq hpend) rfl hNres

theorem wstateZ_rule : wstateZ P X (Weak.IsLong P X) = RP.wstateZ P X := by
  have hpend : (wstateZ P X (Weak.IsLong P X)).pend = (RP.wstateZ P X).pend := by
    refine I1WPass.pledger_ext rfl (heq_of_eq ?_)
    funext q
    rcases q with q | z
    · show (pendW' P X (Weak.IsLong P X)).entry q = (PW.pendW' P X).entry q
      rw [pendW'_entry_rule]
    · rfl
  have hw := wstate_rule P X
  have hNres : (wstateZ P X (Weak.IsLong P X)).Nres = (RP.wstateZ P X).Nres := by
    funext y p
    show (wstate P X (Weak.IsLong P X)).Nres y p +
        ∑' z : ZWord P X (Weak.IsLong P X), (zRec P X (Weak.IsLong P X) z).resW y p =
      (PW.wstate P X).Nres y p + ∑' z : RP.ZWord P X, z.rec.resW y p
    rw [hw]
    rfl
  have hatom : HEq (wstateZ P X (Weak.IsLong P X)).atom (RP.wstateZ P X).atom := by
    show HEq (wstate P X (Weak.IsLong P X)).atom (PW.wstate P X).atom
    rw [hw]
  have hord : HEq (wstateZ P X (Weak.IsLong P X)).ord (RP.wstateZ P X).ord := by
    show HEq (wstate P X (Weak.IsLong P X)).ord (PW.wstate P X).ord
    rw [hw]
  exact I1WPass.state_ext' rfl rfl HEq.rfl HEq.rfl rfl rfl rfl HEq.rfl hatom hord
    (heq_of_eq hpend) rfl hNres

/-- **The copy is faithful**: at the rule's refusal predicate it is the rule's (ZN) pass. -/
theorem cpass_rule (Y : PW.GState L) : cpass P Y (Weak.IsLong P Y.st) = RP.gpassZ P Y := by
  have ho : HEq (passOrigZ P Y (Weak.IsLong P Y.st)) (RP.passOrigZ P Y) := by
    refine heq_of_eq ?_
    funext x
    rcases x with (q | i | w | w) | z <;> rfl
  exact I1WPass.gstate_ext' (wstateZ_rule P Y.st) rfl ho

end Rule

/-! ## (f3): the norm half of W7ᶜ frozen to "admitted" -/

section F3
variable (P : Params)

/-- **The length half of W7ᶜ**: every shell of `𝒯(g)` passes the length screen (W6ᶜ). -/
def AdmittedF (X : State L) (i : X.ord.idx) : Prop :=
  ∀ t ∈ Weak.shells X i, Weak.Accepted P X i t

/-- **Refusal under (f3)**: physically long (W2), or crowded (W2ᶜ) with a shell failing the length
screen. `Weak.IsLong` with `Weak.Admitted` replaced by its length half. -/
def IsLongF (X : State L) (i : X.ord.idx) : Prop :=
  Weak.IsLongPhys P X i ∨ (Weak.Crowded P X i ∧ ¬ AdmittedF P X i)

/-- **The (ZN) weak pass of the formal run with (f3).** -/
def gpassF (Y : PW.GState L) : PW.GState L := cpass P Y (IsLongF P Y.st)

theorem gpassF_k (Y : PW.GState L) : (gpassF P Y).st.k = Y.st.k := rfl

/-- The rule's admission implies its length half. -/
theorem admittedF_of_admitted {X : State L} {i : X.ord.idx} (h : Weak.Admitted P X i) :
    AdmittedF P X i :=
  fun t ht => (h t ht).1

/-- **No record refused (the form in which Lean has Theorem NR).** -/
def NoRef (X : State L) : Prop := ∀ i, ¬ Weak.IsLong P X i

/-- Where the rule refuses no record, (f3) refuses none either. -/
theorem not_isLongF_of_not_isLong {X : State L} {i : X.ord.idx} (h : ¬ Weak.IsLong P X i) :
    ¬ IsLongF P X i := by
  unfold Weak.IsLong at h
  rcases not_or.1 h with ⟨hp, hc⟩
  rintro (h1 | ⟨h2, h3⟩)
  · exact hp h1
  · exact h3 (admittedF_of_admitted P (by_contra fun hn => hc ⟨h2, hn⟩))

/-- **The two refusal predicates are one function where no record is refused.** -/
theorem isLongF_eq_of_noRef {X : State L} (h : NoRef P X) : IsLongF P X = Weak.IsLong P X := by
  funext i
  exact propext ⟨fun hi => absurd hi (not_isLongF_of_not_isLong P (h i)), fun hi => absurd hi (h i)⟩

/-- **The (f3) pass is the rule's pass wherever the two refusal predicates agree.** -/
theorem gpassF_eq_of {Y : PW.GState L} (h : IsLongF P Y.st = Weak.IsLong P Y.st) :
    gpassF P Y = RP.gpassZ P Y := by
  unfold gpassF
  rw [h]
  exact cpass_rule P Y

theorem gpassF_eq_of_noRef {Y : PW.GState L} (h : NoRef P Y.st) : gpassF P Y = RP.gpassZ P Y :=
  gpassF_eq_of P (isLongF_eq_of_noRef P h)

end F3

/-! ## The formal run with (f3) -/

/-- **One formal step with (f3)**: the (ZN) pass with (f3), then the commits `bs` with the cells
`x` (`FH.opData` unchanged; register stripped). -/
def opStepF (P : Params) (D : RS.Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC) (Y : PW.GState L) :
    PW.GState L :=
  stripW (opData P D (gpassF P Y) bs x x.toReg).out

/-- **The formal run with (f3)** (`formal_run.md` §3.2 `Op^ex`, (f1)–(f4)): `FH.opRun` with the
pass `gpassF`. -/
def opRunF {L : ℕ} (P : Params) (D : RS.Diag L) (a : ℕ → ℕ) (Z0 : PW.GState L) (x0 : CC) (H : Hist) :
    ℕ → PW.GState L
  | 0 => Z0
  | j + 1 => opStepF P D (H.trips j) (fRegFrom a x0 H (j + 1)) (opRunF P D a Z0 x0 H j)

theorem opRunF_zero (P : Params) (D : RS.Diag L) (a : ℕ → ℕ) (Z0 : PW.GState L) (x0 : CC) (H : Hist) :
    opRunF P D a Z0 x0 H 0 = Z0 := rfl

theorem opRunF_succ (P : Params) (D : RS.Diag L) (a : ℕ → ℕ) (Z0 : PW.GState L) (x0 : CC) (H : Hist)
    (j : ℕ) : opRunF P D a Z0 x0 H (j + 1) =
      opStepF P D (H.trips j) (fRegFrom a x0 H (j + 1)) (opRunF P D a Z0 x0 H j) := rfl

end I1JPass
