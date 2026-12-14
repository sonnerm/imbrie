import imbrie.QPGaugeRun
import imbrie.QPBXMEx

/-! # QPGaugeWeak · the weak pass is gauge covariant (`resid`, `weak` of `GaugeRunHyp`)

Neither the weak pass (`PXWeak`, `RPDefs.gpassZ`) nor its register reads `gate` or `U` except
through `Weak.newU` (field `U`, which `physG` erases): `State.S` occurs only in `Weak.gen`.

The index types of the pass (`short`, `Word`, `ZWord`, ...) are only propositionally equal for
`X` and `cjOps p X`. So the pass is re-expressed with its dependent types computed from a
parameter `Par` (`gpassN`, the text of `FCPass.cpassC` without primitives): `gpassZ P Y =
gpassN P Y (parOf P Y.st)` by `rfl`; the parameters of `cjOps p Y` and `Y` are equal; and for equal
parameters the two passes have the same types and are compared value by value. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPGaugeWeak

open MBL Matrix ImbrieModel PX QPGauge
open PX.PW (GState Geo)

variable {L : ℕ}

/-! ## The pass with its dependent types as parameters -/

/-- The data that fix the index types of the pass (a function of the index types only, so that
`Par P X` and `Par P (cjOps p Y).st` are the same type). -/
structure ParG (T A : Type) (sel : Finset T) where
  lng : T → Prop
  short : Finset T
  long : Finset T
  seeds : Finset T
  z0 : T → Prop
  ac : T → Finset (ShellIx A)
  short_sub : short ⊆ sel
  long_sub : long ⊆ sel
  seeds_sub : seeds ⊆ sel

abbrev Par (P : Params) (X : State L) := ParG X.ord.idx X.aIdx (Weak.sel P X)

/-- The parameters of the rule's pass. -/
def parOf (P : Params) (X : State L) : Par P X where
  lng := Weak.IsLong P X
  short := Weak.short P X
  long := Weak.long P X
  seeds := Weak.seeds P X
  z0 := fun i => Weak.R P X i = 0
  ac := Weak.acc P X
  short_sub := Finset.filter_subset _ _
  long_sub := Finset.filter_subset _ _
  seeds_sub := Finset.filter_subset _ _

section Pass
variable (P : Params) (X : State L) (K : Par P X)

def Rweight (i : X.ord.idx) : ℝ :=
  if K.lng i then (X.ord.entry i).weight
  else P.Cres * (1 + (X.ord.entry i).grade) ^ 5 * (X.ord.entry i).weight

def R (i : X.ord.idx) : Op L :=
  if K.lng i then (X.ord.entry i).op else Weak.goff X i + comm (Weak.Aghat P X i) X.D

def accSet : Finset (X.ord.idx × ShellIx X.aIdx) :=
  K.short.biUnion fun i => (K.ac i).image fun t => (i, t)

abbrev AccIx := {x // x ∈ accSet P X K}

def ValidSeed (s : X.ord.idx × Weak.SeedKind) : Prop :=
  match s.2 with
  | .unsel => s.1 ∉ Weak.sel P X
  | .diag => s.1 ∈ K.short
  | .off => s.1 ∈ K.short
  | .res => s.1 ∈ K.short ∧ s.1 ∈ K.seeds
  | .long => s.1 ∈ K.long ∧ s.1 ∈ K.seeds

abbrev Seed := {s : X.ord.idx × Weak.SeedKind // ValidSeed P X K s}

def sOp (s : Seed P X K) : Op L :=
  match s.1.2 with
  | .unsel => (X.ord.entry s.1.1).op
  | .diag => Weak.gd X s.1.1
  | .off => Weak.goff X s.1.1
  | .res => R P X K s.1.1
  | .long => (X.ord.entry s.1.1).op

def sWeight (s : Seed P X K) : ℝ :=
  match s.1.2 with
  | .off => 2 * (X.ord.entry s.1.1).weight
  | .res => Rweight P X K s.1.1
  | _ => (X.ord.entry s.1.1).weight

def sBook (s : Seed P X K) : Finset (Fin X.part.n) :=
  match s.1.2 with
  | .res => Weak.base X s.1.1
  | .long => Weak.base X s.1.1
  | _ => (X.ord.entry s.1.1).book

def coef (s : Seed P X K) (m : ℕ) : ℝ :=
  match s.1.2 with
  | .off => m / (m + 1).factorial
  | .res => 1 / (m + 1).factorial
  | _ => 1 / m.factorial

def Retained (s : Seed P X K) {m : ℕ} (w : Fin m → AccIx P X K) : Prop :=
  ∀ i : Fin m, (Weak.tBook X (w i).1.1 (w i).1.2 ∩
    (sBook P X K s ∪ (univ.filter fun j : Fin m => j < i).biUnion
      fun j => Weak.tBook X (w j).1.1 (w j).1.2)).Nonempty

abbrev Word := Σ m : ℕ, {w : Seed P X K × (Fin m → AccIx P X K) //
  1 ≤ m ∧ Retained P X K w.1 w.2}

def nest {m : ℕ} (F₀ : Op L) (w : Fin m → AccIx P X K) : Op L :=
  (List.ofFn w).foldl (fun Y t => comm (Weak.Ahat P X t.1.1 t.1.2) Y) F₀

def wOp (w : Word P X K) : Op L :=
  ((coef P X K w.2.1.1 w.1 : ℝ) : ℂ) • nest P X K (sOp P X K w.2.1.1) w.2.1.2

def wGrade (w : Word P X K) : ℕ :=
  (X.ord.entry w.2.1.1.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def wWeight (w : Word P X K) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * sWeight P X K w.2.1.1 *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def wBook (w : Word P X K) : Finset (Fin X.part.n) :=
  sBook P X K w.2.1.1 ∪ univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def ordW : Ledger L X.part.n where
  idx := {i // i ∉ Weak.sel P X} ⊕ Word P X K
  entry := Sum.elim (fun i => X.ord.entry i.1)
    (fun w => ⟨wOp P X K w, wGrade P X K w, (X.ord.entry w.2.1.1.1.1).anchor, wWeight P X K w,
        wBook P X K w⟩)

abbrev OWord := {w : Word P X K // PX.PW.OrdKind w.2.1.1.1.2 = true}
abbrev RWord := {w : Word P X K // ¬ PX.PW.OrdKind w.2.1.1.1.2 = true}

def RetK (K' : Finset (Fin X.part.n)) {m : ℕ} (w : Fin m → AccIx P X K) : Prop :=
  ∀ i : Fin m, (Weak.tBook X (w i).1.1 (w i).1.2 ∩
    (K' ∪ (univ.filter fun j : Fin m => j < i).biUnion
      fun j => Weak.tBook X (w j).1.1 (w j).1.2)).Nonempty

abbrev QWord := Σ m : ℕ, {w : X.pend.idx × (Fin m → AccIx P X K) //
  1 ≤ m ∧ RetK P X K (X.pend.entry w.1).base w.2}

theorem rword_sel (w : RWord P X K) : w.1.2.1.1.1.1 ∈ Weak.sel P X := by
  obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
  cases κ <;> simp [PX.PW.OrdKind] at hk <;> simp only [ValidSeed] at hv
  · exact K.short_sub hv.1
  · exact K.long_sub hv.1

def qOp (w : QWord P X K) : Op L :=
  (((1 : ℝ) / w.1.factorial : ℝ) : ℂ) • nest P X K (X.pend.entry w.2.1.1).op w.2.1.2
def qGrade (w : QWord P X K) : ℕ :=
  (X.pend.entry w.2.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def qWeight (w : QWord P X K) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * (X.pend.entry w.2.1.1).weight *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def qShellBook (w : QWord P X K) : Finset (Fin X.part.n) :=
  univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def qExt (w : QWord P X K) : Finset (Fin X.part.n) :=
  (X.pend.entry w.2.1.1).base ∪ qShellBook P X K w
def qRec (w : QWord P X K) : PRecord L X.part.n :=
  ⟨⟨qOp P X K w, qGrade P X K w, (X.pend.entry w.2.1.1).anchor, qWeight P X K w,
    qExt P X K w⟩, qExt P X K w⟩

def rRec (i : {i // i ∈ Weak.sel P X}) : PRecord L X.part.n :=
  ⟨⟨R P X K i.1, (X.ord.entry i.1).grade, (X.ord.entry i.1).anchor, Rweight P X K i.1,
    (X.ord.entry i.1).book⟩, Weak.base X i.1⟩

def rwRec (w : RWord P X K) : PRecord L X.part.n :=
  ⟨(ordW P X K).entry (.inr w.1), wBook P X K w.1⟩

abbrev NewIdx := {i // i ∈ Weak.sel P X} ⊕ RWord P X K ⊕ QWord P X K

def newEntry : NewIdx P X K → PRecord L X.part.n :=
  Sum.elim (rRec P X K) (Sum.elim (rwRec P X K) (qRec P X K))

def pendW' : PLedger L X.part.n where
  idx := X.pend.idx ⊕ NewIdx P X K
  entry := Sum.elim (fun q => X.pend.entry q) (newEntry P X K)

def ordW' : Ledger L X.part.n where
  idx := {i // i ∉ Weak.sel P X} ⊕ OWord P X K
  entry := Sum.elim (fun i => X.ord.entry i.1) (fun w => (ordW P X K).entry (.inr w.1))

def wstate : State L where
  k := X.k
  part := X.part
  isPart := X.isPart
  gate := X.gate
  U := Weak.newU P X
  plus := X.plus
  aIdx := X.aIdx ⊕ {i // i ∈ K.short}
  aFin := inferInstance
  atom := Sum.elim (fun j => X.atom j) (fun i => Weak.promote X i.1)
  ord := ordW' P X K
  pend := pendW' P X K
  Npos := fun y p => X.Npos y p + ∑ i ∈ K.short.filter
      (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), (X.ord.entry i).weight
  Nres := fun y p => X.Nres y p + ∑' n : NewIdx P X K, (newEntry P X K n).resW y p

abbrev ZSeed := {i // i ∈ Weak.sel P X ∧ K.z0 i}

abbrev ZWord := Σ m : ℕ, {w : ZSeed P X K × (Fin m → AccIx P X K) //
  1 ≤ m ∧ RetK P X K (Weak.base X w.1.1) w.2}

def zCoef (w : ZWord P X K) : ℝ :=
  if K.lng w.2.1.1.1 then 1 / w.1.factorial else 1 / (w.1 + 1).factorial
def zOp (w : ZWord P X K) : Op L :=
  ((zCoef P X K w : ℝ) : ℂ) • nest P X K (R P X K w.2.1.1.1) w.2.1.2
def zGrade (w : ZWord P X K) : ℕ :=
  (X.ord.entry w.2.1.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def zWeight (w : ZWord P X K) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * Rweight P X K w.2.1.1.1 *
    ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def zExt (w : ZWord P X K) : Finset (Fin X.part.n) :=
  Weak.base X w.2.1.1.1 ∪ univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
def zRec (w : ZWord P X K) : PRecord L X.part.n :=
  ⟨⟨zOp P X K w, zGrade P X K w, (X.ord.entry w.2.1.1.1).anchor, zWeight P X K w, zExt P X K w⟩,
    zExt P X K w⟩

def pendWZ : PLedger L X.part.n where
  idx := (pendW' P X K).idx ⊕ ZWord P X K
  entry := Sum.elim (fun q => (pendW' P X K).entry q) (fun z => zRec P X K z)

def wstateZ : State L :=
  { wstate P X K with
    pend := pendWZ P X K
    Nres := fun y p => (wstate P X K).Nres y p + ∑' z : ZWord P X K, (zRec P X K z).resW y p }

end Pass

section GPass
variable (P : Params)

def passOrig (Y : GState L) (K : Par P Y.st) :
    (pendW' P Y.st K).idx → (PX.PW.passGeo P Y).oIdx :=
  Sum.elim (fun q => .inl (Y.orig q)) (Sum.elim (fun i => .inr i)
    (Sum.elim (fun w => .inr ⟨_, rword_sel P Y.st K w⟩) (fun w => .inl (Y.orig w.2.1.1))))

def passOrigZ (Y : GState L) (K : Par P Y.st) : (pendWZ P Y.st K).idx → (PX.PW.passGeo P Y).oIdx :=
  Sum.elim (fun q => passOrig P Y K q) (fun z => .inr ⟨z.2.1.1.1, z.2.1.1.2.1⟩)

def gpassN (Y : GState L) (K : Par P Y.st) : GState L where
  st := wstateZ P Y.st K
  geo := PX.PW.passGeo P Y
  orig := passOrigZ P Y K

theorem ledger_ext {n : ℕ} {T : Type} {f g : T → Record L n} (h : ∀ x, f x = g x) :
    (⟨T, f⟩ : Ledger L n) = ⟨T, g⟩ := congrArg _ (funext h)

theorem pledger_ext {n : ℕ} {T : Type} {f g : T → PRecord L n} (h : ∀ x, f x = g x) :
    (⟨T, f⟩ : PLedger L n) = ⟨T, g⟩ := congrArg _ (funext h)

theorem ordW'_eq (X : State L) : PX.PW.ordW' P X = ordW' P X (parOf P X) :=
  ledger_ext fun x => by rcases x with x | x <;> rfl

theorem newEntry_eq (X : State L) (n : PX.PW.NewIdx P X) :
    PX.PW.newEntry P X n = newEntry P X (parOf P X) n := by
  rcases n with n | n | n <;> rfl

theorem pendW'_entry (X : State L) (x : (PX.PW.pendW' P X).idx) :
    (PX.PW.pendW' P X).entry x = (pendW' P X (parOf P X)).entry x := by
  rcases x with x | x <;> first | rfl | exact newEntry_eq P X x

theorem pendWZ_eq (X : State L) : PX.RP.pendWZ P X = pendWZ P X (parOf P X) := by
  refine pledger_ext fun x => ?_
  rcases x with x | x
  · exact pendW'_entry P X x
  · rfl

theorem wstateZ_eq (X : State L) : PX.RP.wstateZ P X = wstateZ P X (parOf P X) := by
  have hatom : (PX.RP.wstateZ P X).atom = (wstateZ P X (parOf P X)).atom :=
    funext fun j => by rcases j with j | j <;> rfl
  have hN : (PX.RP.wstateZ P X).Nres = (wstateZ P X (parOf P X)).Nres := by
    funext y p
    show X.Nres y p + ∑' n : PX.PW.NewIdx P X, (PX.PW.newEntry P X n).resW y p +
        ∑' z : PX.RP.ZWord P X, z.rec.resW y p =
      X.Nres y p + ∑' n : NewIdx P X (parOf P X), (newEntry P X (parOf P X) n).resW y p +
        ∑' z : ZWord P X (parOf P X), (zRec P X (parOf P X) z).resW y p
    congr 2
    exact tsum_congr fun n => by rw [newEntry_eq]
  have key : ∀ (a a' : (X.aIdx ⊕ {i // i ∈ Weak.short P X}) → Atom L X.part.n)
      (o o' : Ledger L X.part.n) (q q' : PLedger L X.part.n) (N N' : Fin L → ℕ → ℝ),
      a = a' → o = o' → q = q' → N = N' →
      (State.mk X.k X.part X.isPart X.gate (Weak.newU P X) X.plus
        (X.aIdx ⊕ {i // i ∈ Weak.short P X}) inferInstance a o q
        (Weak.interState P X).Npos N : State L) =
      State.mk X.k X.part X.isPart X.gate (Weak.newU P X) X.plus
        (X.aIdx ⊕ {i // i ∈ Weak.short P X}) inferInstance a' o' q'
        (Weak.interState P X).Npos N' := by
    intros; subst_vars; rfl
  exact key _ _ _ _ _ _ _ _ hatom (ordW'_eq P X) (pendWZ_eq P X) hN

theorem gpassZ_eq (Y : GState L) : PX.RP.gpassZ P Y = gpassN P Y (parOf P Y.st) := by
  have hst := wstateZ_eq P Y.st
  have key : ∀ (st st' : State L) (G : Geo L) (o : st.pend.idx → G.oIdx)
      (o' : st'.pend.idx → G.oIdx), st = st' → (∀ q q', HEq q q' → o q = o' q') →
      (⟨st, G, o⟩ : GState L) = ⟨st', G, o'⟩ := by
    intro st st' G o o' h ho
    subst h
    exact congrArg _ (funext fun q => ho q q HEq.rfl)
  refine key _ _ _ _ _ hst fun q q' hq => ?_
  obtain rfl := eq_of_heq hq
  rcases q with (q | i | w | w) | z <;> rfl

theorem gstate_congr {st st' : State L} {G G' : Geo L} {o : st.pend.idx → G.oIdx}
    {o' : st'.pend.idx → G'.oIdx} (hs : st = st') (hG : G = G') (ho : HEq o o') :
    (⟨st, G, o⟩ : GState L) = ⟨st', G', o'⟩ := by
  subst hs; subst hG; cases ho; rfl

theorem passGeo_physG (Y : GState L) : PX.PW.passGeo P Y = PX.PW.passGeo P (physG Y) := by
  unfold PX.PW.passGeo
  show Geo.mk _ _ _ _ _ _ _ _ _ _ = Geo.mk _ _ _ _ _ _ _ _ _ _
  congr 1
  all_goals (funext o; rcases o with o | i <;> rfl)

theorem physG_gpassN (Y : GState L) (K : Par P Y.st) :
    physG (gpassN P Y K) = physG (gpassN P (physG Y) K) :=
  gstate_congr rfl (passGeo_physG P Y) HEq.rfl

theorem parOf_physG (Y : GState L) : parOf P (physG Y).st = parOf P Y.st := rfl

theorem physG_pass (Y : GState L) :
    physG (PX.RP.gpassZ P Y) = physG (PX.RP.gpassZ P (physG Y)) := by
  rw [gpassZ_eq, gpassZ_eq, parOf_physG, physG_gpassN]

end GPass

/-! ## Covariance of the primitives -/

section Cov
variable (P : Params) (p : Phase (Config L)) (Y : GState L)

theorem D_cj : (cjOps p Y).st.D = cj p.U Y.st.D := by
  unfold State.D
  show ∑ j, cj p.U (Y.st.atom j).op = _
  rw [cj_sum]

theorem gd_cj (i : Y.st.ord.idx) : Weak.gd (cjOps p Y).st i = Weak.gd Y.st i := by
  unfold Weak.gd
  exact pinch_cj p _

theorem cj_gd (i : Y.st.ord.idx) : cj p.U (Weak.gd Y.st i) = Weak.gd Y.st i := by
  unfold Weak.gd PX.pinch
  exact cj_of_isDiag p (Matrix.isDiag_diagonal _)

theorem goff_cj (i : Y.st.ord.idx) : Weak.goff (cjOps p Y).st i = cj p.U (Weak.goff Y.st i) := by
  unfold Weak.goff
  rw [gd_cj, cj_sub, cj_gd]
  rfl

theorem atomOf_cj (Q : Partition L) (d : Atom L Q.n) :
    Transfer.atomOf Q (⟨cj p.U d.op, d.kind, d.book⟩ : Atom L Q.n) = Transfer.atomOf Q d := by
  unfold Transfer.atomOf
  congr 1
  funext c
  exact congrArg Complex.re (cj_diag_entry p d.op _)

theorem frame_cj (i : Y.st.ord.idx) : Weak.frame (cjOps p Y).st i = Weak.frame Y.st i := by
  unfold Weak.frame State.pvFrame
  congr 1
  funext j
  exact atomOf_cj p Y.st.part (Y.st.atom j)

theorem shells_cj (i : Y.st.ord.idx) : Weak.shells (cjOps p Y).st i = Weak.shells Y.st i := by
  unfold Weak.shells Weak.conn
  rw [frame_cj]
  rfl

theorem shKer_cj (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    QPBXM.shKer P (cjOps p Y).st i t = QPBXM.shKer P Y.st i t := by
  unfold QPBXM.shKer
  rw [frame_cj]
  rfl

theorem A_cj (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    Weak.A P (cjOps p Y).st i t = cj p.U (Weak.A P Y.st i t) := by
  have h1 := QPBXM.A_eq_ker P (cjOps p Y).st i t
  have h2 := QPBXM.A_eq_ker P Y.st i t
  rw [h1, h2, ← antisym_cj, shKer_cj, goff_cj]
  congr 1
  ext u v
  simp only [Matrix.of_apply, cj_apply]
  ring

theorem cap_cj (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    Weak.cap P (cjOps p Y).st i t = Weak.cap P Y.st i t := by
  unfold Weak.cap
  have hA := A_cj P p Y i t
  rw [hA, norm_cj]
  rfl

theorem Ahat_cj (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    Weak.Ahat P (cjOps p Y).st i t = cj p.U (Weak.Ahat P Y.st i t) := by
  unfold Weak.Ahat
  rw [cap_cj, A_cj, cj_smul]

theorem acc_cj (i : Y.st.ord.idx) : Weak.acc P (cjOps p Y).st i = Weak.acc P Y.st i := by
  unfold Weak.acc
  rw [shells_cj]
  rfl

theorem Aghat_cj (i : Y.st.ord.idx) :
    Weak.Aghat P (cjOps p Y).st i = cj p.U (Weak.Aghat P Y.st i) := by
  unfold Weak.Aghat
  rw [acc_cj, cj_sum]
  exact Finset.sum_congr rfl fun t _ => Ahat_cj P p Y i t

theorem admitted_cj (i : Y.st.ord.idx) :
    Weak.Admitted P (cjOps p Y).st i ↔ Weak.Admitted P Y.st i := by
  unfold Weak.Admitted
  rw [shells_cj]
  refine forall₂_congr fun t _ => ?_
  have hA := A_cj P p Y i t
  rw [hA, norm_cj]
  exact Iff.rfl

theorem isLong_cj (i : Y.st.ord.idx) :
    Weak.IsLong P (cjOps p Y).st i ↔ Weak.IsLong P Y.st i := by
  unfold Weak.IsLong
  exact or_congr Iff.rfl (and_congr Iff.rfl (not_congr (admitted_cj P p Y i)))

theorem isLong_eq : Weak.IsLong P (cjOps p Y).st = Weak.IsLong P Y.st :=
  funext fun i => propext (isLong_cj P p Y i)

theorem R_cj (i : Y.st.ord.idx) :
    Weak.R P (cjOps p Y).st i = cj p.U (Weak.R P Y.st i) := by
  unfold Weak.R
  by_cases h : Weak.IsLong P Y.st i
  · have h' := (isLong_cj P p Y i).2 h
    simp only [h, h', ↓reduceIte]
    rfl
  · have h' : ¬ Weak.IsLong P (cjOps p Y).st i := fun h'' => h ((isLong_cj P p Y i).1 h'')
    simp only [h, h', ↓reduceIte]
    rw [goff_cj, Aghat_cj, D_cj, comm_cj, cj_add]

end Cov

theorem ParG.ext' {T A : Type} {sel : Finset T} {K K' : ParG T A sel} (h1 : K.lng = K'.lng)
    (h2 : K.short = K'.short) (h3 : K.long = K'.long) (h4 : K.seeds = K'.seeds)
    (h5 : K.z0 = K'.z0) (h6 : K.ac = K'.ac) : K = K' := by
  cases K; cases K'
  simp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

section Cov2
variable (P : Params) (p : Phase (Config L)) (Y : GState L)

theorem filter_iff {α : Type} {s s' : Finset α} {p q : α → Prop} (ip : DecidablePred p)
    (iq : DecidablePred q) (hs : s = s') (h : ∀ i, p i ↔ q i) :
    @Finset.filter α p ip s = @Finset.filter α q iq s' := by
  subst hs
  exact Finset.filter_congr fun i _ => h i

theorem short_cj : Weak.short P (cjOps p Y).st = Weak.short P Y.st := by
  unfold Weak.short
  rw [isLong_eq]
  rfl

theorem long_cj : Weak.long P (cjOps p Y).st = Weak.long P Y.st := by
  unfold Weak.long
  rw [isLong_eq]
  rfl

theorem seeds_cj : Weak.seeds P (cjOps p Y).st = Weak.seeds P Y.st := by
  refine filter_iff _ _ rfl fun i => ?_
  have h := R_cj P p Y i
  show Weak.R P (cjOps p Y).st i ≠ 0 ↔ Weak.R P Y.st i ≠ 0
  rw [h, ne_eq, cj_eq_zero_iff]

theorem parOf_cj : parOf P (cjOps p Y).st = (parOf P Y.st : Par P (cjOps p Y).st) := by
  refine ParG.ext' (isLong_eq P p Y) (short_cj P p Y) (long_cj P p Y) (seeds_cj P p Y) ?_ ?_
  · funext i
    apply propext
    show Weak.R P (cjOps p Y).st i = 0 ↔ Weak.R P Y.st i = 0
    rw [R_cj P p Y i, cj_eq_zero_iff]
  · funext i
    exact acc_cj P p Y i

end Cov2

theorem resid_gauge : ∀ (P : Params) (p : Phase (Config L)) (Y : GState L) (i : Y.st.ord.idx),
    Weak.R P (cjOps p Y).st i = cj p.U (Weak.R P Y.st i) :=
  fun P p Y i => R_cj P p Y i

end QPGaugeWeak
