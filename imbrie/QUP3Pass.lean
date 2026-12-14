import imbrie.I1WPass
import imbrie.QPGaugeAlg
import imbrie.QPGaugeWeak

/-! # QUP3Pass · the completed pass `FC.wPassC` is covariant under a diagonal phase gauge

Round of 2026-12-07 21:00, row `QUP3` (`UP_BRIEF2.md`). Log: `QU_P3_log.md`. Upstream's gauge package
(`QP_GAUGE_log.md` §5 item 6, §8) never proved the covariance of the COMPLETED pass; `QPGaugeWeak` treats the
rule's pass `gpassZ` (primitives `Weak.gd`, `Weak.A`) and stops at the residual. Here: the completed pass
`FC.cpassC P Y π lng` with the completed primitives `I1WTRun.compPrimT` (split `splitT`, shells `shellS`) and the
refusal `I1JPass.IsLongF` (the pass of `FC.wPassC`).

**The mapped state** `mapG m Y gs U`: every operator of `Y` (atoms, ordinary and pending records) replaced by
its image under `m` (`QPGauge.mapOps`), the cell gates replaced by `gs` and the weak frame by `U`; the conjugate
by a diagonal phase is `cjG Ψ = mapG (cj Ψ.U)`. The completed pass reads the gates only through the frame
`S = ∏ gates` (`phys = S* · S` in the split and in the cores' physical tables; `gen` feeds only `U`, which
nothing reads), so the relation is `S(gs) = Ψ·S(Y)`. The general lemmas keep `m` and the conjugated primitives
abstract (with hypotheses `m = cj Ψ.U` pointwise): the kernel never compares a conjugated operator with the
original one.

* `cpassN P Y π K`: the text of `FC.cpassC` with its value-dependent index types (`short`, `long`, `seeds`,
  zero residuals, accepted shells) read from a parameter `K : QPGaugeWeak.Par P Y.st` (upstream's `ParG`);
  the geometry `passGeoN P Y K`, `passOrigZN P Y K` reads no primitive. **`cpassC_eqN`**:
  `FC.cpassC P Y π lng = cpassN P Y π (parC P Y.st π lng)`.
* Covariance of the pieces (abstract `m`, `π'`): `goff_m`, `cap_m`, `Ahat_m`, `Aghat_m`, `R_m`, `RN_m`,
  `nestN_m`, `sOpN_m`, `wOpN_m`, `qOpN_m`, `zOpN_m`; invariance `acc_m`, `shells_m` (diagonal entries);
  **`parC_m`** (equal parameters), **`cpassN_m`**, **`cpassC_m`**.
* The primitives: `phys_m`, `tabSum_m`, `coreList_m` (the cores' physical tables are invariant),
  **`splitT_m`**, **`shellS_m`**, `isLongF_m`.
* **`wPassC_cjG`**: the completed pass of `⟨cjG Ψ a.Y gs U, a.F, a.gt⟩` is, up to gates and `U`, the
  conjugate of the completed pass of `a`, when `S(gs) = Ψ S(a)`; **`eq_cjG_of_physG`** turns this into
  `wPassC g = cjG Ψ (wPassC a) gs' U'`.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QUP3

open MBL Matrix PX QPGauge
open PX.PW (GState Geo)
open I1WPass (Prim)

variable {L : ℕ}

/-! ## 0. The mapped state -/

/-- **The state `Y` with every operator mapped by `m`**, the gates `gs` and the weak frame `U`; index types,
kinds, bookings, grades, the register `𝔊` and the origins unchanged. -/
def mapG (m : Op L → Op L) (Y : GState L) (gs : Fin Y.st.part.n → unitaryGroup (Config L) ℂ)
    (U : unitaryGroup (Config L) ℂ) : GState L :=
  ⟨{ (mapOps m Y).st with gate := gs, U := U }, Y.geo, Y.orig⟩

/-- **The conjugate of a state by the phase `Ψ`**, with the gates `gs` and the weak frame `U`. -/
abbrev cjG (Ψ : Phase (Config L)) (Y : GState L) (gs : Fin Y.st.part.n → unitaryGroup (Config L) ℂ)
    (U : unitaryGroup (Config L) ℂ) : GState L :=
  mapG (cj Ψ.U) Y gs U

/-! ## 1. The completed pass with its dependent index types as a parameter -/

/-- **The parameters of the completed pass** `FC.cpassC P X π lng` (upstream's `QPGaugeWeak.ParG`). -/
def parC (P : Params) (X : State L) (π : Prim X) (lng : X.ord.idx → Prop) : QPGaugeWeak.Par P X where
  lng := lng
  short := PX.FC.short P X π lng
  long := PX.FC.long P X π lng
  seeds := PX.FC.seeds P X π lng
  z0 := fun i => PX.FC.R P X π lng i = 0
  ac := Weak.acc P X
  short_sub := Finset.filter_subset _ _
  long_sub := Finset.filter_subset _ _
  seeds_sub := Finset.filter_subset _ _

/-- The new pending names of the pass. -/
abbrev NIdx (P : Params) (X : State L) (K : QPGaugeWeak.Par P X) : Type :=
  X.pend.idx ⊕ QPGaugeWeak.NewIdx P X K

/-- The pending names after the pass (with the (ZN) words). -/
abbrev PIdxN (P : Params) (X : State L) (K : QPGaugeWeak.Par P X) : Type :=
  NIdx P X K ⊕ QPGaugeWeak.ZWord P X K

/-- The origins after the pass. -/
abbrev OIdxN (P : Params) (Y : GState L) : Type := Y.geo.oIdx ⊕ {i // i ∈ Weak.sel P Y.st}

section PassN
variable (P : Params) (X : State L) (π : Prim X) (K : QPGaugeWeak.Par P X)

/-- The residual (W8), with the refusal of `K`. -/
def RN (i : X.ord.idx) : Op L :=
  if K.lng i then (X.ord.entry i).op else I1WPass.goff X π i + PX.comm (I1WPass.Aghat P X π i) X.D

def sOpN (s : QPGaugeWeak.Seed P X K) : Op L :=
  match s.1.2 with
  | .unsel => (X.ord.entry s.1.1).op
  | .diag => π.gd s.1.1
  | .off => I1WPass.goff X π s.1.1
  | .res => RN P X π K s.1.1
  | .long => (X.ord.entry s.1.1).op

def nestN {m : ℕ} (F₀ : Op L) (w : Fin m → QPGaugeWeak.AccIx P X K) : Op L :=
  (List.ofFn w).foldl (fun Y t => PX.comm (I1WPass.Ahat P X π t.1.1 t.1.2) Y) F₀

def wOpN (w : QPGaugeWeak.Word P X K) : Op L :=
  ((QPGaugeWeak.coef P X K w.2.1.1 w.1 : ℝ) : ℂ) • nestN P X π K (sOpN P X π K w.2.1.1) w.2.1.2

def ordWN : Ledger L X.part.n where
  idx := {i // i ∉ Weak.sel P X} ⊕ QPGaugeWeak.Word P X K
  entry := Sum.elim (fun i => X.ord.entry i.1)
    (fun w => ⟨wOpN P X π K w, QPGaugeWeak.wGrade P X K w, (X.ord.entry w.2.1.1.1.1).anchor,
      QPGaugeWeak.wWeight P X K w, QPGaugeWeak.wBook P X K w⟩)

def qOpN (w : QPGaugeWeak.QWord P X K) : Op L :=
  (((1 : ℝ) / w.1.factorial : ℝ) : ℂ) • nestN P X π K (X.pend.entry w.2.1.1).op w.2.1.2

def qRecN (w : QPGaugeWeak.QWord P X K) : PRecord L X.part.n :=
  ⟨⟨qOpN P X π K w, QPGaugeWeak.qGrade P X K w, (X.pend.entry w.2.1.1).anchor,
    QPGaugeWeak.qWeight P X K w, QPGaugeWeak.qExt P X K w⟩, QPGaugeWeak.qExt P X K w⟩

def rRecN (i : {i // i ∈ Weak.sel P X}) : PRecord L X.part.n :=
  ⟨⟨RN P X π K i.1, (X.ord.entry i.1).grade, (X.ord.entry i.1).anchor,
    QPGaugeWeak.Rweight P X K i.1, (X.ord.entry i.1).book⟩, Weak.base X i.1⟩

def rwRecN (w : QPGaugeWeak.RWord P X K) : PRecord L X.part.n :=
  ⟨(ordWN P X π K).entry (.inr w.1), QPGaugeWeak.wBook P X K w.1⟩

def newEntryN : QPGaugeWeak.NewIdx P X K → PRecord L X.part.n :=
  Sum.elim (rRecN P X π K) (Sum.elim (rwRecN P X π K) (qRecN P X π K))

def pendW'N : PLedger L X.part.n where
  idx := NIdx P X K
  entry := Sum.elim (fun q => X.pend.entry q) (newEntryN P X π K)

def ordW'N : Ledger L X.part.n where
  idx := {i // i ∉ Weak.sel P X} ⊕ QPGaugeWeak.OWord P X K
  entry := Sum.elim (fun i => X.ord.entry i.1) (fun w => (ordWN P X π K).entry (.inr w.1))

/-- The residual weights of the new pending names (read from metadata only). -/
def resNewN (y : Fin L) (p : ℕ) : QPGaugeWeak.NewIdx P X K → ℝ :=
  Sum.elim
    (fun i => if (X.ord.entry i.1).anchor = y ∧ (X.ord.entry i.1).grade = p then
      QPGaugeWeak.Rweight P X K i.1 else 0)
    (Sum.elim
      (fun w => if (X.ord.entry w.1.2.1.1.1.1).anchor = y ∧ QPGaugeWeak.wGrade P X K w.1 = p then
        QPGaugeWeak.wWeight P X K w.1 else 0)
      (fun w => if (X.pend.entry w.2.1.1).anchor = y ∧ QPGaugeWeak.qGrade P X K w = p then
        QPGaugeWeak.qWeight P X K w else 0))

/-- The residual weights of the (ZN) words (read from metadata only). -/
def resZN (y : Fin L) (p : ℕ) (w : QPGaugeWeak.ZWord P X K) : ℝ :=
  if (X.ord.entry w.2.1.1.1).anchor = y ∧ QPGaugeWeak.zGrade P X K w = p then
    QPGaugeWeak.zWeight P X K w else 0

def wstateN : State L where
  k := X.k
  part := X.part
  isPart := X.isPart
  gate := X.gate
  U := PX.FC.newU P X π K.lng
  plus := X.plus
  aIdx := X.aIdx ⊕ {i // i ∈ K.short}
  aFin := inferInstance
  atom := Sum.elim (fun j => X.atom j) (fun i => I1WPass.promote X π i.1)
  ord := ordW'N P X π K
  pend := pendW'N P X π K
  Npos := fun y p => X.Npos y p + ∑ i ∈ K.short.filter
      (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), (X.ord.entry i).weight
  Nres := fun y p => X.Nres y p + ∑' n : QPGaugeWeak.NewIdx P X K, resNewN P X K y p n

def zOpN (w : QPGaugeWeak.ZWord P X K) : Op L :=
  ((QPGaugeWeak.zCoef P X K w : ℝ) : ℂ) • nestN P X π K (RN P X π K w.2.1.1.1) w.2.1.2

def zRecN (w : QPGaugeWeak.ZWord P X K) : PRecord L X.part.n :=
  ⟨⟨zOpN P X π K w, QPGaugeWeak.zGrade P X K w, (X.ord.entry w.2.1.1.1).anchor,
    QPGaugeWeak.zWeight P X K w, QPGaugeWeak.zExt P X K w⟩, QPGaugeWeak.zExt P X K w⟩

def pendWZN : PLedger L X.part.n where
  idx := PIdxN P X K
  entry := Sum.elim (fun q => (pendW'N P X π K).entry q) (fun z => zRecN P X π K z)

def wstateZN : State L :=
  { wstateN P X π K with
    pend := pendWZN P X π K
    Nres := fun y p => (wstateN P X π K).Nres y p + ∑' z : QPGaugeWeak.ZWord P X K, resZN P X K y p z }

end PassN

section GPassN
variable (P : Params)

/-- The register after the pass; it reads the residuals only through the zero pattern of `K`. -/
def passGeoN (Y : GState L) (K : QPGaugeWeak.Par P Y.st) : Geo L :=
  { Y.geo with
    oIdx := Y.geo.oIdx ⊕ {i // i ∈ Weak.sel P Y.st}
    origin := Sum.elim (fun o => Y.geo.origin o) (fun i =>
      ⟨Y.st.part.phys (Weak.base Y.st i.1), (Y.st.ord.entry i.1).grade, decide (¬ K.z0 i.1)⟩)
    live := Sum.elim (fun o => Y.geo.live o) (fun _ => true) }

def passOrigN (Y : GState L) (K : QPGaugeWeak.Par P Y.st) : NIdx P Y.st K → OIdxN P Y :=
  Sum.elim (fun q => .inl (Y.orig q)) (Sum.elim (fun i => .inr i)
    (Sum.elim (fun w => .inr ⟨_, QPGaugeWeak.rword_sel P Y.st K w⟩)
      (fun w => .inl (Y.orig w.2.1.1))))

def passOrigZN (Y : GState L) (K : QPGaugeWeak.Par P Y.st) : PIdxN P Y.st K → OIdxN P Y :=
  Sum.elim (fun q => passOrigN P Y K q) (fun z => .inr ⟨z.2.1.1.1, z.2.1.1.2.1⟩)

/-- **The completed pass with its index types from `K`.** -/
def cpassN (Y : GState L) (π : Prim Y.st) (K : QPGaugeWeak.Par P Y.st) : GState L where
  st := wstateZN P Y.st π K
  geo := passGeoN P Y K
  orig := passOrigZN P Y K

end GPassN

/-! ## 2. The bridge: `FC.cpassC` is `cpassN` at its own parameters -/

section Bridge
variable (P : Params) (X : State L) (π : Prim X) (lng : X.ord.idx → Prop)

theorem ordW'_eqN : PX.FC.ordW' P X π lng = ordW'N P X π (parC P X π lng) :=
  QPGaugeWeak.ledger_ext fun x => by rcases x with x | x <;> rfl

theorem newEntry_eqN (n : PX.FC.NewIdx P X π lng) :
    PX.FC.newEntry P X π lng n = newEntryN P X π (parC P X π lng) n := by
  rcases n with n | n | n <;> rfl

theorem pendW'_entryN (x : (PX.FC.pendW' P X π lng).idx) :
    (PX.FC.pendW' P X π lng).entry x = (pendW'N P X π (parC P X π lng)).entry x := by
  rcases x with x | x
  · rfl
  · exact newEntry_eqN P X π lng x

theorem pendWZ_eqN : PX.FC.pendWZ P X π lng = pendWZN P X π (parC P X π lng) := by
  refine QPGaugeWeak.pledger_ext fun x => ?_
  rcases x with x | x
  · exact pendW'_entryN P X π lng x
  · rfl

theorem wstateZ_eqN : PX.FC.wstateZ P X π lng = wstateZN P X π (parC P X π lng) := by
  have hatom : (PX.FC.wstateZ P X π lng).atom = (wstateZN P X π (parC P X π lng)).atom :=
    funext fun j => by rcases j with j | j <;> rfl
  have hN : (PX.FC.wstateZ P X π lng).Nres = (wstateZN P X π (parC P X π lng)).Nres := by
    funext y p
    show X.Nres y p + ∑' n : PX.FC.NewIdx P X π lng, (PX.FC.newEntry P X π lng n).resW y p +
        ∑' z : PX.FC.ZWord P X π lng, (PX.FC.zRec P X π lng z).resW y p =
      X.Nres y p + ∑' n : QPGaugeWeak.NewIdx P X (parC P X π lng), resNewN P X (parC P X π lng) y p n +
        ∑' z : QPGaugeWeak.ZWord P X (parC P X π lng), resZN P X (parC P X π lng) y p z
    have h1 : ∀ n : PX.FC.NewIdx P X π lng,
        (PX.FC.newEntry P X π lng n).resW y p = resNewN P X (parC P X π lng) y p n := fun n => by
      rcases n with i | w | w <;> rfl
    have h2 : ∀ z : PX.FC.ZWord P X π lng,
        (PX.FC.zRec P X π lng z).resW y p = resZN P X (parC P X π lng) y p z := fun z => rfl
    rw [tsum_congr h1, tsum_congr h2]
    rfl
  have key : ∀ (a a' : (X.aIdx ⊕ {i // i ∈ PX.FC.short P X π lng}) → Atom L X.part.n)
      (o o' : Ledger L X.part.n) (q q' : PLedger L X.part.n) (N N' : Fin L → ℕ → ℝ),
      a = a' → o = o' → q = q' → N = N' →
      (State.mk X.k X.part X.isPart X.gate (PX.FC.newU P X π lng) X.plus
        (X.aIdx ⊕ {i // i ∈ PX.FC.short P X π lng}) inferInstance a o q
        (PX.FC.Npos P X π lng) N : State L) =
      State.mk X.k X.part X.isPart X.gate (PX.FC.newU P X π lng) X.plus
        (X.aIdx ⊕ {i // i ∈ PX.FC.short P X π lng}) inferInstance a' o' q'
        (PX.FC.Npos P X π lng) N' := by
    intros; subst_vars; rfl
  exact key _ _ _ _ _ _ _ _ hatom (ordW'_eqN P X π lng) (pendWZ_eqN P X π lng) hN

theorem passGeo_eqN (Y : GState L) (π : Prim Y.st) (lng : Y.st.ord.idx → Prop) :
    PX.FC.passGeo P Y π lng = passGeoN P Y (parC P Y.st π lng) := by
  unfold PX.FC.passGeo passGeoN
  show Geo.mk _ _ _ _ _ _ _ _ _ _ = Geo.mk _ _ _ _ _ _ _ _ _ _
  congr 1
  · funext o
    rcases o with o | i
    · rfl
    · show PX.PW.Origin.mk _ _ _ = PX.PW.Origin.mk _ _ _
      congr 1
      exact decide_eq_decide.2 Iff.rfl
  · funext o
    rcases o with o | i <;> rfl

/-- **The bridge**: the completed pass is `cpassN` at its own parameters. -/
theorem cpassC_eqN (Y : GState L) (π : Prim Y.st) (lng : Y.st.ord.idx → Prop) :
    PX.FC.cpassC P Y π lng = cpassN P Y π (parC P Y.st π lng) := by
  refine QPGaugeWeak.gstate_congr (wstateZ_eqN P Y.st π lng) (passGeo_eqN P Y π lng) ?_
  refine Function.hfunext rfl fun q q' hq => ?_
  obtain rfl := eq_of_heq hq
  rcases q with (q | i | w | w) | z <;> rfl

end Bridge

/-! ## 3. Covariance of the pieces of the pass (abstract `m`, abstract conjugated primitives) -/

section Cov
variable (P : Params) (Ψ : Phase (Config L)) {m : Op L → Op L} (hm : ∀ A, m A = cj Ψ.U A)
  (Y : GState L) (gs : Fin Y.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ)
  (π : Prim Y.st) (π' : Prim (mapG m Y gs U).st)
  (hgd : ∀ i : Y.st.ord.idx, π'.gd i = m (π.gd i))
  (hA : ∀ (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx), π'.A i t = m (π.A i t))
include hm

theorem m_add (A B : Op L) : m (A + B) = m A + m B := by rw [hm, hm, hm, cj_add]
theorem m_sub (A B : Op L) : m (A - B) = m A - m B := by rw [hm, hm, hm, cj_sub]
theorem m_smul (c : ℂ) (A : Op L) : m (c • A) = c • m A := by rw [hm, hm, cj_smul]
theorem m_comm (A B : Op L) : PX.comm (m A) (m B) = m (PX.comm A B) := by rw [hm, hm, hm, comm_cj]
theorem m_norm (A : Op L) : ‖m A‖ = ‖A‖ := by rw [hm, norm_cj]
theorem m_eq_zero (A : Op L) : m A = 0 ↔ A = 0 := by rw [hm, cj_eq_zero_iff]
theorem m_sum {ι : Type*} (s : Finset ι) (A : ι → Op L) : m (∑ i ∈ s, A i) = ∑ i ∈ s, m (A i) := by
  rw [hm, cj_sum]
  exact Finset.sum_congr rfl fun i _ => (hm _).symm

theorem D_m : (mapG m Y gs U).st.D = m Y.st.D := by
  unfold State.D
  show ∑ j, m (Y.st.atom j).op = _
  rw [m_sum Ψ hm]

include hgd in
theorem goff_m (i : Y.st.ord.idx) :
    I1WPass.goff (mapG m Y gs U).st π' i = m (I1WPass.goff Y.st π i) := by
  show m (Y.st.ord.entry i).op - π'.gd i = m ((Y.st.ord.entry i).op - π.gd i)
  rw [hgd, m_sub Ψ hm]

include hA in
theorem cap_m (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    I1WPass.cap P (mapG m Y gs U).st π' i t = I1WPass.cap P Y.st π i t := by
  have hn : ‖π'.A i t‖ = ‖π.A i t‖ := by rw [hA, m_norm Ψ hm]
  unfold I1WPass.cap
  rw [hn]
  rfl

include hA in
theorem Ahat_m (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    I1WPass.Ahat P (mapG m Y gs U).st π' i t = m (I1WPass.Ahat P Y.st π i t) := by
  unfold I1WPass.Ahat
  rw [cap_m P Ψ hm Y gs U π π' hA i t, hA, m_smul Ψ hm]

theorem acc_m (i : Y.st.ord.idx) : Weak.acc P (mapG m Y gs U).st i = Weak.acc P Y.st i := by
  have hm' : m = cj Ψ.U := funext hm
  subst hm'
  exact QPGaugeWeak.acc_cj P Ψ Y i

theorem shells_m (i : Y.st.ord.idx) : Weak.shells (mapG m Y gs U).st i = Weak.shells Y.st i := by
  have hm' : m = cj Ψ.U := funext hm
  subst hm'
  exact QPGaugeWeak.shells_cj Ψ Y i

include hA in
theorem Aghat_m (i : Y.st.ord.idx) :
    I1WPass.Aghat P (mapG m Y gs U).st π' i = m (I1WPass.Aghat P Y.st π i) := by
  unfold I1WPass.Aghat
  rw [acc_m P Ψ hm Y gs U i, m_sum Ψ hm]
  exact Finset.sum_congr rfl fun t _ => Ahat_m P Ψ hm Y gs U π π' hA i t

include hgd hA in
theorem R_m (lng : Y.st.ord.idx → Prop) (i : Y.st.ord.idx) :
    PX.FC.R P (mapG m Y gs U).st π' lng i = m (PX.FC.R P Y.st π lng i) := by
  unfold PX.FC.R
  by_cases h : lng i
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, goff_m Ψ hm Y gs U π π' hgd i, Aghat_m P Ψ hm Y gs U π π' hA i,
      D_m Ψ hm Y gs U, m_comm Ψ hm, m_add Ψ hm]

include hgd hA in
theorem RN_m (K : QPGaugeWeak.Par P Y.st) (i : Y.st.ord.idx) :
    RN P (mapG m Y gs U).st π' K i = m (RN P Y.st π K i) := by
  unfold RN
  by_cases h : K.lng i
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, goff_m Ψ hm Y gs U π π' hgd i, Aghat_m P Ψ hm Y gs U π π' hA i,
      D_m Ψ hm Y gs U, m_comm Ψ hm, m_add Ψ hm]

theorem foldl_comm_m {α : Type*} (l : List α) (A A' : α → Op L)
    (h : ∀ t, A' t = m (A t)) (F : Op L) :
    l.foldl (fun Z t => PX.comm (A' t) Z) (m F) = m (l.foldl (fun Z t => PX.comm (A t) Z) F) := by
  induction l generalizing F with
  | nil => rfl
  | cons t l ih =>
    simp only [List.foldl_cons]
    rw [h t, m_comm Ψ hm]
    exact ih _

include hA in
theorem nestN_m (K : QPGaugeWeak.Par P Y.st) {k : ℕ} (F : Op L)
    (w : Fin k → QPGaugeWeak.AccIx P Y.st K) :
    nestN P (mapG m Y gs U).st π' K (m F) w = m (nestN P Y.st π K F w) :=
  foldl_comm_m Ψ hm (List.ofFn w) _ _ (fun t => Ahat_m P Ψ hm Y gs U π π' hA t.1.1 t.1.2) F

include hgd hA in
theorem sOpN_m (K : QPGaugeWeak.Par P Y.st) (s : QPGaugeWeak.Seed P Y.st K) :
    sOpN P (mapG m Y gs U).st π' K s = m (sOpN P Y.st π K s) := by
  obtain ⟨⟨i, κ⟩, h⟩ := s
  cases κ
  · rfl
  · exact hgd i
  · exact goff_m Ψ hm Y gs U π π' hgd i
  · exact RN_m P Ψ hm Y gs U π π' hgd hA K i
  · rfl

include hgd hA in
theorem wOpN_m (K : QPGaugeWeak.Par P Y.st) (w : QPGaugeWeak.Word P Y.st K) :
    wOpN P (mapG m Y gs U).st π' K w = m (wOpN P Y.st π K w) := by
  have h1 := congrArg (fun F => nestN P (mapG m Y gs U).st π' K F w.2.1.2)
    (sOpN_m P Ψ hm Y gs U π π' hgd hA K w.2.1.1)
  have h2 := h1.trans (nestN_m P Ψ hm Y gs U π π' hA K (sOpN P Y.st π K w.2.1.1) w.2.1.2)
  have h3 := congrArg (fun F => ((QPGaugeWeak.coef P Y.st K w.2.1.1 w.1 : ℝ) : ℂ) • F) h2
  exact h3.trans (m_smul Ψ hm _ _).symm

include hA in
theorem qOpN_m (K : QPGaugeWeak.Par P Y.st) (w : QPGaugeWeak.QWord P Y.st K) :
    qOpN P (mapG m Y gs U).st π' K w = m (qOpN P Y.st π K w) := by
  have h2 := nestN_m P Ψ hm Y gs U π π' hA K (Y.st.pend.entry w.2.1.1).op w.2.1.2
  have h3 := congrArg (fun F => ((((1 : ℝ) / w.1.factorial : ℝ)) : ℂ) • F) h2
  exact h3.trans (m_smul Ψ hm _ _).symm

include hgd hA in
theorem zOpN_m (K : QPGaugeWeak.Par P Y.st) (w : QPGaugeWeak.ZWord P Y.st K) :
    zOpN P (mapG m Y gs U).st π' K w = m (zOpN P Y.st π K w) := by
  have h1 := congrArg (fun F => nestN P (mapG m Y gs U).st π' K F w.2.1.2)
    (RN_m P Ψ hm Y gs U π π' hgd hA K w.2.1.1.1)
  have h2 := h1.trans (nestN_m P Ψ hm Y gs U π π' hA K (RN P Y.st π K w.2.1.1.1) w.2.1.2)
  have h3 := congrArg (fun F => ((QPGaugeWeak.zCoef P Y.st K w : ℝ) : ℂ) • F) h2
  exact h3.trans (m_smul Ψ hm _ _).symm

include hgd hA in
/-- **The parameters of the two passes are equal**: the refusal, `short`, `long` are the same terms; the
seeds and the zero residuals agree because the residual is mapped; the accepted shells read only the diagonal
entries of the atoms. -/
theorem parC_m (lng : Y.st.ord.idx → Prop) :
    parC P (mapG m Y gs U).st π' lng = (parC P Y.st π lng : QPGaugeWeak.Par P (mapG m Y gs U).st) := by
  refine QPGaugeWeak.ParG.ext' rfl rfl rfl ?_ ?_ ?_
  · refine QPGaugeWeak.filter_iff _ _ rfl fun i => ?_
    have h := R_m P Ψ hm Y gs U π π' hgd hA lng i
    show PX.FC.R P (mapG m Y gs U).st π' lng i ≠ 0 ↔ PX.FC.R P Y.st π lng i ≠ 0
    rw [h, ne_eq, m_eq_zero Ψ hm]
  · funext i
    apply propext
    have h := R_m P Ψ hm Y gs U π π' hgd hA lng i
    show PX.FC.R P (mapG m Y gs U).st π' lng i = 0 ↔ PX.FC.R P Y.st π lng i = 0
    rw [h, m_eq_zero Ψ hm]
  · funext i
    exact acc_m P Ψ hm Y gs U i

include hgd hA in
/-- **The completed pass with parameters is covariant** (up to the gates and `U`, which `physG` forgets). -/
theorem cpassN_m (K : QPGaugeWeak.Par P Y.st) :
    physG (cpassN P (mapG m Y gs U) π' K) = physG (mapOps m (cpassN P Y π K)) := by
  dsimp only [physG, mapOps, cpassN, wstateZN, wstateN, mapG]
  refine QPGaugeWeak.gstate_congr ?_ rfl HEq.rfl
  refine I1WPass.state_ext' rfl rfl HEq.rfl HEq.rfl rfl rfl rfl HEq.rfl ?_ ?_ ?_ rfl rfl
  · refine heq_of_eq (funext fun x => ?_)
    rcases x with j | i
    · rfl
    · exact congrArg (fun o => (⟨o, _, _⟩ : Atom L Y.st.part.n)) (hgd i.1)
  · refine heq_of_eq ?_
    show Ledger.mk _ _ = Ledger.mk _ _
    refine congrArg (Ledger.mk _) (funext fun x => ?_)
    rcases x with i | w
    · rfl
    · exact congrArg (fun o => (⟨o, _, _, _, _⟩ : Record L Y.st.part.n))
        (wOpN_m P Ψ hm Y gs U π π' hgd hA K w.1)
  · refine heq_of_eq ?_
    show PLedger.mk _ _ = PLedger.mk _ _
    refine congrArg (PLedger.mk _) (funext fun x => ?_)
    rcases x with (q | i | w | w) | z
    · rfl
    · exact congrArg (fun o => (⟨⟨o, _, _, _, _⟩, _⟩ : PRecord L Y.st.part.n))
        (RN_m P Ψ hm Y gs U π π' hgd hA K i.1)
    · exact congrArg (fun o => (⟨⟨o, _, _, _, _⟩, _⟩ : PRecord L Y.st.part.n))
        (wOpN_m P Ψ hm Y gs U π π' hgd hA K w.1)
    · exact congrArg (fun o => (⟨⟨o, _, _, _, _⟩, _⟩ : PRecord L Y.st.part.n))
        (qOpN_m P Ψ hm Y gs U π π' hA K w)
    · exact congrArg (fun o => (⟨⟨o, _, _, _, _⟩, _⟩ : PRecord L Y.st.part.n))
        (zOpN_m P Ψ hm Y gs U π π' hgd hA K z)

include hgd hA in
/-- **The completed pass (any primitives, any refusal) is covariant**: on the mapped state with the mapped
primitives and the same refusal, it is the mapped pass, up to gates and `U`. -/
theorem cpassC_m (lng : Y.st.ord.idx → Prop) :
    physG (PX.FC.cpassC P (mapG m Y gs U) π' lng) = physG (mapOps m (PX.FC.cpassC P Y π lng)) := by
  rw [cpassC_eqN P (mapG m Y gs U) π' lng, cpassC_eqN P Y π lng,
    parC_m P Ψ hm Y gs U π π' hgd hA lng]
  exact cpassN_m P Ψ hm Y gs U π π' hgd hA _

end Cov

/-! ## 4. The completed primitives and the refusal -/

section Prims
variable (P : Params) (Ψ : Phase (Config L)) {m : Op L → Op L} (hm : ∀ A, m A = cj Ψ.U A)
  (Y : GState L) (gs : Fin Y.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ)
include hm

/-- **The physical value is invariant** when the frame is `Ψ S`. -/
theorem phys_m (hS : ((mapG m Y gs U).st.S : Op L) = Ψ.U.val * (Y.st.S : Op L)) (A : Op L) :
    I1OpPhys.phys (mapG m Y gs U).st (m A) = I1OpPhys.phys Y.st A := by
  unfold I1OpPhys.phys
  rw [hS, hm, cj, star_mul]
  have h1 : star Ψ.U.val * Ψ.U.val = 1 := Unitary.coe_star_mul_self Ψ.U
  calc star (Y.st.S : Op L) * star Ψ.U.val * (Ψ.U.val * A * star Ψ.U.val) *
        (Ψ.U.val * (Y.st.S : Op L))
      = star (Y.st.S : Op L) * (star Ψ.U.val * Ψ.U.val) * A * (star Ψ.U.val * Ψ.U.val) *
          (Y.st.S : Op L) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_one, Matrix.mul_one]

/-- **The cores' physical tables are invariant.** -/
theorem tabSum_m (hS : ((mapG m Y gs U).st.S : Op L) = Ψ.U.val * (Y.st.S : Op L))
    (K : Finset (Fin L)) : I1TCover.tabSum (mapG m Y gs U).st K = I1TCover.tabSum Y.st K := by
  unfold I1TCover.tabSum
  exact Finset.sum_congr rfl fun j _ => phys_m Ψ hm Y gs U hS (Y.st.atom j).op

theorem coreList_m (hS : ((mapG m Y gs U).st.S : Op L) = Ψ.U.val * (Y.st.S : Op L))
    (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) :
    I1TCover.coreList (mapG m Y gs U).st F gt = I1TCover.coreList Y.st F gt := by
  unfold I1TCover.coreList
  refine List.map_congr_left fun Pc _ => ?_
  unfold I1TCover.coreOfReg
  rw [tabSum_m Ψ hm Y gs U hS]

/-- **The completed split is covariant** (it acts on physical values, which are invariant). -/
theorem splitT_m (par : I1FRun.Params) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (hS : ((mapG m Y gs U).st.S : Op L) = Ψ.U.val * (Y.st.S : Op L)) (W : Op L) :
    I1WTRun.splitT par (mapG m Y gs U).st F gt (m W) = m (I1WTRun.splitT par Y.st F gt W) := by
  unfold I1WTRun.splitT
  rw [phys_m Ψ hm Y gs U hS, coreList_m Ψ hm Y gs U hS, hS, star_mul, hm, cj]
  simp only [Matrix.mul_assoc]

/-- **The shells of Definition S are covariant.** -/
theorem shellS_m (cs : I1WPrim.Units L) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    I1WPrim.shellS P cs (mapG m Y gs U).st i t = m (I1WPrim.shellS P cs Y.st i t) := by
  have hm' : m = cj Ψ.U := funext hm
  subst hm'
  unfold I1WPrim.shellS
  rw [cj_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [cj_smul]
  exact congrArg₂ (· • ·) rfl (QPGaugeWeak.A_cj P Ψ ⟨{ Y.st with plus := y }, Y.geo, Y.orig⟩ i t)

/-- **The refusal of the completed pass reads no value** that the gauge changes. -/
theorem isLongF_m : I1JPass.IsLongF P (mapG m Y gs U).st = I1JPass.IsLongF P Y.st := by
  funext i
  apply propext
  unfold I1JPass.IsLongF I1JPass.AdmittedF
  rw [shells_m Ψ hm Y gs U i]
  exact Iff.rfl

end Prims

/-! ## 5. The completed pass of the run -/

section WPass
variable (Ψ : Phase (Config L))

/-- **The completed pass is gauge covariant.** If the state of the second run is the first run's state with
every operator conjugated by `Ψ`, gates `gs` with frame `S(gs) = Ψ·S`, any `U`, the same register and the same
stored gates, then its completed pass is, up to the gates and `U`, the conjugate of the first run's pass. -/
theorem wPassC_cjG (par : I1FRun.Params) (W : I1WRun.WPar) (a : I1WRun.WSt L)
    (gs : Fin a.Y.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ)
    (hS : ((cjG Ψ a.Y gs U).st.S : Op L) = Ψ.U.val * (a.Y.st.S : Op L)) :
    physG (PX.FC.wPassC par W ⟨cjG Ψ a.Y gs U, a.F, a.gt⟩) =
      physG (cjOps Ψ (PX.FC.wPassC par W a)) := by
  have hm : ∀ A, cj Ψ.U A = cj Ψ.U A := fun _ => rfl
  have hgd : ∀ i, (I1WTRun.compPrimT par W.P a.F a.gt (cjG Ψ a.Y gs U).st).gd i =
      cj Ψ.U ((I1WTRun.compPrimT par W.P a.F a.gt a.Y.st).gd i) := fun i =>
    splitT_m (m := cj Ψ.U) Ψ hm a.Y gs U par a.F a.gt hS (a.Y.st.ord.entry i).op
  have hA : ∀ i t, (I1WTRun.compPrimT par W.P a.F a.gt (cjG Ψ a.Y gs U).st).A i t =
      cj Ψ.U ((I1WTRun.compPrimT par W.P a.F a.gt a.Y.st).A i t) := fun i t =>
    shellS_m (m := cj Ψ.U) W.P Ψ hm a.Y gs U _ i t
  have hl := isLongF_m (m := cj Ψ.U) W.P Ψ hm a.Y gs U
  unfold PX.FC.wPassC
  show physG (PX.FC.cpassC W.P (cjG Ψ a.Y gs U)
      (I1WTRun.compPrimT par W.P a.F a.gt (cjG Ψ a.Y gs U).st)
      (I1JPass.IsLongF W.P (cjG Ψ a.Y gs U).st)) = _
  rw [hl]
  exact cpassC_m (m := cj Ψ.U) W.P Ψ hm a.Y gs U _ _ hgd hA _

theorem wPassC_S (par : I1FRun.Params) (W : I1WRun.WPar) (x : I1WRun.WSt L) :
    (PX.FC.wPassC par W x).st.S = x.Y.st.S := rfl

/-- **A state that agrees with the conjugate of `Z` up to gates and `U` is `cjG Ψ Z gs U`** for its own
gates and `U`. -/
theorem eq_cjG_of_physG {Z Z' : GState L} (h : physG Z' = physG (cjOps Ψ Z)) :
    ∃ (gs : Fin Z.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ),
      Z' = cjG Ψ Z gs U := by
  obtain ⟨⟨k', part', isPart', gate', U', plus', aIdx', aFin', atom', ord', pend', Npos', Nres'⟩,
    geo', orig'⟩ := Z'
  obtain ⟨⟨k, part, isPart, gate, U, plus, aIdx, aFin, atom, ord, pend, Npos, Nres⟩, geo, orig⟩ := Z
  dsimp only [physG, cjOps, mapOps] at h
  injection h with hst hgeo horig
  injection hst with hk hpart hisPart hgate hU hplus haIdx haFin hatom hord hpend hNpos hNres
  subst hk hpart hplus haIdx hNpos hNres hgeo
  cases hisPart
  cases haFin
  cases hatom
  cases hord
  cases hpend
  cases horig
  exact ⟨gate', U', rfl⟩

end WPass

end QUP3
