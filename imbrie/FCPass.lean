import imbrie.I1WPass
import imbrie.I1JPass

/-!
# FCPass · the weak pass with both parameters: primitives and refusal predicate (FC round, root)

Design: `FC_design.md` §2–§3. The rule's (ZN) pass `RP.gpassZ` has two independent copies with one
parameter each: `I1WPass.cpassZ P Y π` (the primitives `π`: split and shells; the refusal is the norm
test on `π.A`) and `I1JPass.cpass P Y lng` (the refusal predicate `lng`; the rule's primitives). This
file is `I1WPass`'s text with `I1WPass.IsLong P X π` replaced by a parameter `lng` and nothing else
changed (generated from `I1WPass.lean` l.67–318; `goff`, `cap`, `Ahat`, `Aghat`, `promote` do not read
the refusal and are `I1WPass`'s own). So

* `cpassC P Y (rulePrim P Y.st) lng = I1JPass.cpass P Y lng` (`cpassC_rulePrim`),
* hence `cpassC P Y (rulePrim P Y.st) (Weak.IsLong P Y.st) = RP.gpassZ P Y` and
  `cpassC P Y (rulePrim P Y.st) (I1JPass.IsLongF P Y.st) = I1JPass.gpassF P Y`.

The completed pass with (f3) (FR l.335) is `cpassC P Y π (I1JPass.IsLongF P Y.st)`: the refusal reads
only bookings, cells and grades, never a value (`FCRun.wPassC`).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset NormedSpace

namespace PX.FC

open MBL Matrix PX.PW
open I1WPass (Prim rulePrim)

/-- The `ℚ`-algebra structure used for `exp` on `Op L`, as in `PXWeak` (same term). -/
local instance instQAlg {L : ℕ} : NormedAlgebra ℚ (Op L) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op L)

variable {L : ℕ}

/-- Short (not refused) selected records (`π` is carried for the signature only). -/
def short (P : Params) (X : State L) (_π : Prim X) (lng : X.ord.idx → Prop) : Finset X.ord.idx :=
  (Weak.sel P X).filter fun i => ¬ lng i

/-- Refused selected records. -/
def long (P : Params) (X : State L) (_π : Prim X) (lng : X.ord.idx → Prop) : Finset X.ord.idx :=
  (Weak.sel P X).filter fun i => lng i

/-- W8 / W4′ weight of the residual (`π` is carried for the signature only). -/
def Rweight (P : Params) (X : State L) (_π : Prim X) (lng : X.ord.idx → Prop) (i : X.ord.idx) : ℝ :=
  if lng i then (X.ord.entry i).weight
  else P.Cres * (1 + (X.ord.entry i).grade) ^ 5 * (X.ord.entry i).weight

section Pass
variable (P : Params) (X : State L) (π : Prim X) (lng : X.ord.idx → Prop)




def Ahat_tot : Op L := ∑ i ∈ short P X π lng, I1WPass.Aghat P X π i

def R (i : X.ord.idx) : Op L :=
  if lng i then (X.ord.entry i).op else I1WPass.goff X π i + comm (I1WPass.Aghat P X π i) X.D


def seeds : Finset X.ord.idx := (Weak.sel P X).filter fun i => R P X π lng i ≠ 0

def accSet : Finset (X.ord.idx × ShellIx X.aIdx) :=
  (short P X π lng).biUnion fun i => (Weak.acc P X i).image fun t => (i, t)

abbrev AccIx := {x // x ∈ accSet P X π lng}

def ValidSeed (s : X.ord.idx × Weak.SeedKind) : Prop :=
  match s.2 with
  | .unsel => s.1 ∉ Weak.sel P X
  | .diag => s.1 ∈ short P X π lng
  | .off => s.1 ∈ short P X π lng
  | .res => s.1 ∈ short P X π lng ∧ s.1 ∈ seeds P X π lng
  | .long => s.1 ∈ long P X π lng ∧ s.1 ∈ seeds P X π lng

abbrev Seed := {s : X.ord.idx × Weak.SeedKind // ValidSeed P X π lng s}

def sOp (s : Seed P X π lng) : Op L :=
  match s.1.2 with
  | .unsel => (X.ord.entry s.1.1).op
  | .diag => π.gd s.1.1
  | .off => I1WPass.goff X π s.1.1
  | .res => R P X π lng s.1.1
  | .long => (X.ord.entry s.1.1).op

def sWeight (s : Seed P X π lng) : ℝ :=
  match s.1.2 with
  | .off => 2 * (X.ord.entry s.1.1).weight
  | .res => Rweight P X π lng s.1.1
  | _ => (X.ord.entry s.1.1).weight

def sBook (s : Seed P X π lng) : Finset (Fin X.part.n) :=
  match s.1.2 with
  | .res => Weak.base X s.1.1
  | .long => Weak.base X s.1.1
  | _ => (X.ord.entry s.1.1).book

def coef (s : Seed P X π lng) (m : ℕ) : ℝ :=
  match s.1.2 with
  | .off => m / (m + 1).factorial
  | .res => 1 / (m + 1).factorial
  | _ => 1 / m.factorial

def Retained (s : Seed P X π lng) {m : ℕ} (w : Fin m → AccIx P X π lng) : Prop :=
  ∀ i : Fin m, (Weak.tBook X (w i).1.1 (w i).1.2 ∩
    (sBook P X π lng s ∪ (univ.filter fun j : Fin m => j < i).biUnion
      fun j => Weak.tBook X (w j).1.1 (w j).1.2)).Nonempty

abbrev Word := Σ m : ℕ, {w : Seed P X π lng × (Fin m → AccIx P X π lng) //
  1 ≤ m ∧ Retained P X π lng w.1 w.2}

def nest {m : ℕ} (F₀ : Op L) (w : Fin m → AccIx P X π lng) : Op L :=
  (List.ofFn w).foldl (fun Y t => comm (I1WPass.Ahat P X π t.1.1 t.1.2) Y) F₀

def wOp (w : Word P X π lng) : Op L :=
  ((coef P X π lng w.2.1.1 w.1 : ℝ) : ℂ) • nest P X π lng (sOp P X π lng w.2.1.1) w.2.1.2

def wGrade (w : Word P X π lng) : ℕ :=
  (X.ord.entry w.2.1.1.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def wWeight (w : Word P X π lng) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * sWeight P X π lng w.2.1.1 *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def wBook (w : Word P X π lng) : Finset (Fin X.part.n) :=
  sBook P X π lng w.2.1.1 ∪ univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def gen : Op L := star (X.S : Op L) * Ahat_tot P X π lng * (X.S : Op L)

theorem Ahat_tot_skew : star (Ahat_tot P X π lng) = - Ahat_tot P X π lng :=
  sum_skew _ _ fun i _ => sum_skew _ _ fun t _ => real_smul_skew _ (π.A_skew i t)

theorem gen_skew : star (gen P X π lng) = - gen P X π lng := conj_skew _ _ (Ahat_tot_skew P X π lng)

def newU : unitaryGroup (Config L) ℂ :=
  ⟨exp (gen P X π lng) * (X.U : Op L),
    Submonoid.mul_mem _ (exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (gen_skew P X π lng))) X.U.2⟩

def ordW : Ledger L X.part.n where
  idx := {i // i ∉ Weak.sel P X} ⊕ Word P X π lng
  entry
    | .inl i => X.ord.entry i.1
    | .inr w => ⟨wOp P X π lng w, wGrade P X π lng w, (X.ord.entry w.2.1.1.1.1).anchor, wWeight P X π lng w,
        wBook P X π lng w⟩


def Npos : Fin L → ℕ → ℝ := fun y p => X.Npos y p + ∑ i ∈ (short P X π lng).filter
    (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), (X.ord.entry i).weight

abbrev OWord := {w : Word P X π lng // OrdKind w.2.1.1.1.2 = true}
abbrev RWord := {w : Word P X π lng // ¬ OrdKind w.2.1.1.1.2 = true}

def RetK (K : Finset (Fin X.part.n)) {m : ℕ} (w : Fin m → AccIx P X π lng) : Prop :=
  ∀ i : Fin m, (Weak.tBook X (w i).1.1 (w i).1.2 ∩
    (K ∪ (univ.filter fun j : Fin m => j < i).biUnion
      fun j => Weak.tBook X (w j).1.1 (w j).1.2)).Nonempty

abbrev QWord := Σ m : ℕ, {w : X.pend.idx × (Fin m → AccIx P X π lng) //
  1 ≤ m ∧ RetK P X π lng (X.pend.entry w.1).base w.2}

theorem rword_sel (w : RWord P X π lng) : w.1.2.1.1.1.1 ∈ Weak.sel P X := by
  obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
  cases κ <;> simp [OrdKind] at hk <;> simp only [ValidSeed] at hv
  · exact (Finset.mem_filter.1 hv.2).1
  · exact (Finset.mem_filter.1 hv.2).1

def qOp (w : QWord P X π lng) : Op L :=
  (((1 : ℝ) / w.1.factorial : ℝ) : ℂ) • nest P X π lng (X.pend.entry w.2.1.1).op w.2.1.2
def qGrade (w : QWord P X π lng) : ℕ :=
  (X.pend.entry w.2.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def qWeight (w : QWord P X π lng) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * (X.pend.entry w.2.1.1).weight *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def qShellBook (w : QWord P X π lng) : Finset (Fin X.part.n) :=
  univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def qExt (w : QWord P X π lng) : Finset (Fin X.part.n) :=
  (X.pend.entry w.2.1.1).base ∪ qShellBook P X π lng w
def qRec (w : QWord P X π lng) : PRecord L X.part.n :=
  ⟨⟨qOp P X π lng w, qGrade P X π lng w, (X.pend.entry w.2.1.1).anchor, qWeight P X π lng w,
    qExt P X π lng w⟩, qExt P X π lng w⟩

def rRec (i : {i // i ∈ Weak.sel P X}) : PRecord L X.part.n :=
  ⟨⟨R P X π lng i.1, (X.ord.entry i.1).grade, (X.ord.entry i.1).anchor, Rweight P X π lng i.1,
    (X.ord.entry i.1).book⟩, Weak.base X i.1⟩

def rwRec (w : RWord P X π lng) : PRecord L X.part.n :=
  ⟨(ordW P X π lng).entry (.inr w.1), wBook P X π lng w.1⟩

abbrev NewIdx := {i // i ∈ Weak.sel P X} ⊕ RWord P X π lng ⊕ QWord P X π lng

def newEntry : NewIdx P X π lng → PRecord L X.part.n
  | .inl i => rRec P X π lng i
  | .inr (.inl w) => rwRec P X π lng w
  | .inr (.inr w) => qRec P X π lng w

def pendW' : PLedger L X.part.n where
  idx := X.pend.idx ⊕ NewIdx P X π lng
  entry
    | .inl q => X.pend.entry q
    | .inr n => newEntry P X π lng n

def ordW' : Ledger L X.part.n where
  idx := {i // i ∉ Weak.sel P X} ⊕ OWord P X π lng
  entry
    | .inl i => X.ord.entry i.1
    | .inr w => (ordW P X π lng).entry (.inr w.1)

def wstate : State L where
  k := X.k
  part := X.part
  isPart := X.isPart
  gate := X.gate
  U := newU P X π lng
  plus := X.plus
  aIdx := X.aIdx ⊕ {i // i ∈ short P X π lng}
  aFin := inferInstance
  atom
    | .inl j => X.atom j
    | .inr i => I1WPass.promote X π i.1
  ord := ordW' P X π lng
  pend := pendW' P X π lng
  Npos := Npos P X π lng
  Nres := fun y p => X.Nres y p + ∑' n : NewIdx P X π lng, (newEntry P X π lng n).resW y p

abbrev ZSeed := {i // i ∈ Weak.sel P X ∧ R P X π lng i = 0}

abbrev ZWord := Σ m : ℕ, {w : ZSeed P X π lng × (Fin m → AccIx P X π lng) //
  1 ≤ m ∧ RetK P X π lng (Weak.base X w.1.1) w.2}

def zCoef (w : ZWord P X π lng) : ℝ :=
  if lng w.2.1.1.1 then 1 / w.1.factorial else 1 / (w.1 + 1).factorial
def zOp (w : ZWord P X π lng) : Op L :=
  ((zCoef P X π lng w : ℝ) : ℂ) • nest P X π lng (R P X π lng w.2.1.1.1) w.2.1.2
def zGrade (w : ZWord P X π lng) : ℕ :=
  (X.ord.entry w.2.1.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def zWeight (w : ZWord P X π lng) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * Rweight P X π lng w.2.1.1.1 *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def zExt (w : ZWord P X π lng) : Finset (Fin X.part.n) :=
  Weak.base X w.2.1.1.1 ∪ univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def zRec (w : ZWord P X π lng) : PRecord L X.part.n :=
  ⟨⟨zOp P X π lng w, zGrade P X π lng w, (X.ord.entry w.2.1.1.1).anchor, zWeight P X π lng w, zExt P X π lng w⟩,
    zExt P X π lng w⟩

def pendWZ : PLedger L X.part.n where
  idx := (pendW' P X π lng).idx ⊕ ZWord P X π lng
  entry
    | .inl q => (pendW' P X π lng).entry q
    | .inr z => zRec P X π lng z

def wstateZ : State L :=
  { wstate P X π lng with
    pend := pendWZ P X π lng
    Nres := fun y p => (wstate P X π lng).Nres y p + ∑' z : ZWord P X π lng, (zRec P X π lng z).resW y p }

end Pass

section GPass
variable (P : Params)

def passGeo (Y : GState L) (π : Prim Y.st) (lng : Y.st.ord.idx → Prop) : Geo L :=
  { Y.geo with
    oIdx := Y.geo.oIdx ⊕ {i // i ∈ Weak.sel P Y.st}
    origin := fun
      | .inl o => Y.geo.origin o
      | .inr i => ⟨Y.st.part.phys (Weak.base Y.st i.1), (Y.st.ord.entry i.1).grade,
          decide (R P Y.st π lng i.1 ≠ 0)⟩
    live := fun
      | .inl o => Y.geo.live o
      | .inr _ => true }

def passOrig (Y : GState L) (π : Prim Y.st) (lng : Y.st.ord.idx → Prop) : (pendW' P Y.st π lng).idx → (passGeo P Y π lng).oIdx
  | .inl q => .inl (Y.orig q)
  | .inr (.inl i) => .inr i
  | .inr (.inr (.inl w)) => .inr ⟨_, rword_sel P Y.st π lng w⟩
  | .inr (.inr (.inr w)) => .inl (Y.orig w.2.1.1)

def passOrigZ (Y : GState L) (π : Prim Y.st) (lng : Y.st.ord.idx → Prop) : (pendWZ P Y.st π lng).idx → (passGeo P Y π lng).oIdx
  | .inl q => passOrig P Y π lng q
  | .inr z => .inr ⟨z.2.1.1.1, z.2.1.1.2.1⟩

/-- **The weak pass with given primitives and refusal predicate**: `gpassZ` with `Weak.gd`, `Weak.A`
replaced by `π.gd`, `π.A` and `Weak.IsLong` by `lng`. -/
def cpassC (Y : GState L) (π : Prim Y.st) (lng : Y.st.ord.idx → Prop) : GState L where
  st := wstateZ P Y.st π lng
  geo := passGeo P Y π lng
  orig := passOrigZ P Y π lng

end GPass


/-! ## The bridges -/

section Bridge
variable (P : Params)

section P1b
variable {L : ℕ} (P : Params) (X : State L) (lng : X.ord.idx → Prop)

theorem P1_newEntry_rule :
    newEntry P X (rulePrim P X) lng = I1JPass.newEntry P X lng := by
  funext w; rcases w with i | w | w <;> rfl

theorem P1_zRec_rule : zRec P X (rulePrim P X) lng = I1JPass.zRec P X lng := by
  funext w; rfl

theorem P1_ordW'_rule : ordW' P X (rulePrim P X) lng = I1JPass.ordW' P X lng := by
  unfold ordW' I1JPass.ordW'; congr 1; funext x; rcases x with i | w <;> rfl

theorem P1_pendW'_rule : pendW' P X (rulePrim P X) lng = I1JPass.pendW' P X lng := by
  unfold pendW' I1JPass.pendW'; congr 1; funext x; rcases x with q | i | w | w <;> rfl

theorem P1_pendWZ_rule : pendWZ P X (rulePrim P X) lng = I1JPass.pendWZ P X lng := by
  unfold pendWZ I1JPass.pendWZ; congr 1; funext x; rcases x with (q | i | w | w) | z <;> rfl

theorem P1_wstate_rule : wstate P X (rulePrim P X) lng = I1JPass.wstate P X lng := by
  refine I1WPass.state_ext' rfl rfl HEq.rfl HEq.rfl rfl rfl rfl HEq.rfl ?_ ?_ ?_ rfl ?_
  · refine heq_of_eq ?_
    funext x; rcases x with j | i <;> rfl
  · exact heq_of_eq (P1_ordW'_rule P X lng)
  · exact heq_of_eq (P1_pendW'_rule P X lng)
  · funext y p
    show X.Nres y p + ∑' n : NewIdx P X (rulePrim P X) lng,
        (newEntry P X (rulePrim P X) lng n).resW y p =
      X.Nres y p + ∑' n : I1JPass.NewIdx P X lng, (I1JPass.newEntry P X lng n).resW y p
    rw [P1_newEntry_rule]
    rfl

theorem P1_wstateZ_rule : wstateZ P X (rulePrim P X) lng = I1JPass.wstateZ P X lng := by
  refine I1WPass.state_ext' rfl rfl HEq.rfl HEq.rfl rfl rfl rfl HEq.rfl ?_ ?_ ?_ rfl ?_
  · show HEq (wstate P X (rulePrim P X) lng).atom (I1JPass.wstate P X lng).atom
    rw [P1_wstate_rule]
  · show HEq (wstate P X (rulePrim P X) lng).ord (I1JPass.wstate P X lng).ord
    rw [P1_wstate_rule]
  · exact heq_of_eq (P1_pendWZ_rule P X lng)
  · funext y p
    show (wstate P X (rulePrim P X) lng).Nres y p +
        ∑' z : ZWord P X (rulePrim P X) lng, (zRec P X (rulePrim P X) lng z).resW y p =
      (I1JPass.wstate P X lng).Nres y p + ∑' z : I1JPass.ZWord P X lng, (I1JPass.zRec P X lng z).resW y p
    rw [P1_wstate_rule, P1_zRec_rule]
    rfl

end P1b

/-- **At the rule's primitives, the pass is `I1JPass.cpass`.** -/
theorem cpassC_rulePrim (Y : GState L) (lng : Y.st.ord.idx → Prop) :
    cpassC P Y (rulePrim P Y.st) lng = I1JPass.cpass P Y lng := by
  have ho : HEq (passOrigZ P Y (rulePrim P Y.st) lng) (I1JPass.passOrigZ P Y lng) := by
    refine heq_of_eq ?_
    funext x
    rcases x with (q | i | w | w) | z <;> rfl
  exact I1WPass.gstate_ext' (P1_wstateZ_rule P Y.st lng) rfl ho

end Bridge

end PX.FC
