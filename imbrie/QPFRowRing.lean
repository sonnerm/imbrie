import imbrie.QPFRowPend
import imbrie.QCRouteC
import imbrie.QPFRowRad
import imbrie.QPRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPFRow
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QCIso
import imbrie.QPT2Code
import imbrie.QUBxRowsRef
import imbrie.QPBXTCCertP

/-! # QPFRowRing · option (d) for the pending-record problem: the ghost reaches the row only through a later
birth absorbing its origin, and the row is sensitive to it only through that birth's data

Round of 2026-12-08 (log `QP_FROWRING_log.md`). Problem and frame: `QPFRowPend` (`gate_blind`,
`isoAt_iff_bad_zero`), Dan's `QCDesc` (descendants of a pending record), `QCRouteC` (ring births).

**§1. The readout reads no pending record.** `setPend Z A` replaces the operators of ALL pending records by
`A` (grade, base, origin, atoms, ordinary ledger untouched). `readG_setPend`: the row value of a state does
not change (`readG` reads the reference `D = Σ atoms`).

**§2. One step reads a pending record only if a birth of the step absorbs its origin.**
* `asgQ_setPend`, `rel_setPend`: assignment and release do not read operators (`rfl`).
* **`stay_of_unabsorbed`**: if no birth of the step has `I_o ⊆ C_τ`, the record is neither assigned nor
  released: it stays pending (release needs the origin RETIRED, `sRet`, i.e. absorbed too).
* **`atab_setPend`**: the assigned sum of every birth of the step (the only operator input of its new table,
  `QCDesc.out_atom_new_*`) is unchanged if `A` agrees with the operators on the ASSIGNED records.
* **`birthOp_setPend`**, **`sRot_setPend`**, **`birthGate_setPend`**: the birth matrix `K_B`, the rule's
  rotation and the gate `(χ_B, g_B)` of a birth `(C, B, S)` are unchanged if `A` agrees on the records assigned
  to `C`. So a record enters the step's atoms, rotations and gates only through the birth absorbing its origin:
  as a summand of that birth's table AND of its birth matrix, hence of its in-run rotation and of its gate
  (the gate is read by the next passes' shells: `FC.wPassC` reads `x.gt`). Three channels, one object.

**§3. The filtered run and the isolated run.** `wRunF`: Dan's provider copy `wRunR` with a state filter `fl k`
applied to the pass state of clock `k` before its births act; `wRunF_id` (the identity filter gives `wRunR`),
`wRunF_eq_of_fix` (a filter that fixes the visited pass states gives `wRunR`). `zeroBad P bs Z` sets every BAD
record (`QPFRowPend.Bad`) to `0`; **`isoAt_zeroBad`**: the result satisfies `IsoAt` with no hypothesis;
`zeroBad_of_isoAt`: `zeroBad` is the identity on states with `IsoAt`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUO2aRun QUO2a QPFRow I1OpStep I1OpRun I1WRun

namespace QPFRowRing

open QCIso QPFRowPend

variable {L : ℕ}

/-! ## 1. Replacing the operators of the pending records; the readout -/

/-- **`Z` with the operator of every pending record `q` replaced by `A q`**; grade, base, anchor, weight,
origin, atoms, ordinary ledger, partition, clock, register unchanged. -/
def setPend (Z : GState L) (A : Z.st.pend.idx → Op L) : GState L where
  st := { Z.st with pend := ⟨Z.st.pend.idx, fun q => { Z.st.pend.entry q with op := A q }⟩ }
  geo := Z.geo
  orig := Z.orig

theorem setPend_op (Z : GState L) (A : Z.st.pend.idx → Op L) (q : Z.st.pend.idx) :
    ((setPend Z A).st.pend.entry q).op = A q := rfl

theorem setPend_grade (Z : GState L) (A : Z.st.pend.idx → Op L) (q : Z.st.pend.idx) :
    ((setPend Z A).st.pend.entry q).grade = (Z.st.pend.entry q).grade := rfl

/-- Replacing every operator by itself changes nothing (structure eta). -/
theorem setPend_self (Z : GState L) : setPend Z (fun q => (Z.st.pend.entry q).op) = Z := rfl

theorem setPend_D (Z : GState L) (A : Z.st.pend.idx → Op L) : (setPend Z A).st.D = Z.st.D := rfl

/-- **The row value of a state reads no pending record.** -/
theorem readG_setPend (ρ : FormalRow) (w : WSt ρ.L) (A : w.Y.st.pend.idx → Op ρ.L) :
    readG ρ ⟨setPend w.Y A, w.F, w.gt⟩ = readG ρ w := rfl

/-! ## 2. One step -/

section Step
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
  (t : Fin bs.length → unitaryGroup (Config L) ℂ)

theorem asgPend_setPend_iff (A : Z.st.pend.idx → Op L) (C : PP.Iv) (q : Z.st.pend.idx) :
    AsgPend P (setPend Z A) C q ↔ AsgPend P Z C q := Iff.rfl

/-- Assignment does not read operators. -/
theorem asgQ_setPend (A : Z.st.pend.idx → Op L) :
    (stepDataT P (setPend Z A) R' bs t).asgQ = (stepDataT P Z R' bs t).asgQ := rfl

/-- Release does not read operators. -/
theorem rel_setPend (A : Z.st.pend.idx → Op L) :
    (stepDataT P (setPend Z A) R' bs t).rel = (stepDataT P Z R' bs t).rel := rfl

/-- **A pending record whose origin is absorbed by no birth of the step stays pending**: it is not assigned
(`AsgPend` needs `I_o ⊆ C_τ`) and not released (release needs the origin retired, `sRet`, which needs
`I_o ⊆ C_τ` too). -/
theorem stay_of_unabsorbed {q : Z.st.pend.idx}
    (hno : ¬ ∃ τ : TIx L bs, (Z.ori q).I ⊆ clip L (tC τ)) :
    (stepDataT P Z R' bs t).asgQ q = none ∧ (stepDataT P Z R' bs t).rel q = false := by
  constructor
  · show (if h : ∃ τ : TIx L bs, AsgPend P Z (tC τ) q then some (Classical.choose h) else none) = none
    have hn : ¬ ∃ τ : TIx L bs, AsgPend P Z (tC τ) q := fun ⟨τ, hτ⟩ => hno ⟨τ, hτ.2.2⟩
    simp only [hn, ↓reduceDIte]
  · show (decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) && sRet Z bs (Z.orig q)) = false
    have hr : sRet Z bs (Z.orig q) = false := by
      unfold sRet
      simp only [decide_eq_false_iff_not, not_and]
      exact fun _ => hno
    rw [hr, Bool.and_false]

/-- **The assigned sum of a birth of the step is unchanged** if `A` agrees with the operators on the records
assigned to it. -/
theorem atab_setPend (A : Z.st.pend.idx → Op L) (τ : TIx L bs)
    (hA : ∀ q, (stepDataT P Z R' bs t).asgQ q = some τ → A q = (Z.st.pend.entry q).op) :
    (stepDataT P (setPend Z A) R' bs t).Atab τ = (stepDataT P Z R' bs t).Atab τ := by
  unfold PX.StrongData.Atab
  congr 1
  refine tsum_congr fun q => ?_
  split_ifs with h1 h2 h2
  · exact hA q h2
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

/- The atoms of the step's output follow: an old atom is rebooked verbatim (`QCDesc.out_atom_old`), a new
table is `canonTab (clip L B_τ) (Atab τ)` or `Tall (Atab τ) Tall*` (`QCDesc.out_atom_new_canon`,
`out_atom_new_own`), so by `atab_setPend` every atom is unchanged when `A` agrees on the assigned records.
(A Lean statement comparing the two outputs atom by atom is not compiled: its kernel check unfolds the two
step data and is too slow.) -/

end Step

section Birth
variable (P : PX.Params) (Z : GState L)

/-- **The birth matrix of `(C, B)` is unchanged** if `A` agrees with the operators on the records assigned
to `C` (generalises `QPFRowPend.birthOp_setOp`). -/
theorem birthOp_setPend (A : Z.st.pend.idx → Op L) (C B : PP.Iv)
    (hA : ∀ q, AsgPend P Z C q → A q = (Z.st.pend.entry q).op) :
    birthOp P (setPend Z A) C B = birthOp P Z C B := by
  unfold birthOp
  congr 1
  refine tsum_congr fun q => ?_
  split_ifs with h1 h2 h2
  · exact hA q h2
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

/-- **The rule's rotation of `(C, B)`** is unchanged under the same hypothesis. -/
theorem sRot_setPend (D : Diag L) (A : Z.st.pend.idx → Op L) (C B : PP.Iv)
    (hA : ∀ q, AsgPend P Z C q → A q = (Z.st.pend.entry q).op) :
    sRot P D (setPend Z A) C B = sRot P D Z C B :=
  QCRouteC.sRot_eq_of_birthOp P D (birthOp_setPend P Z A C B hA)

/-- **The gate `(χ_B, g_B)` of `(C, B, S)`** is unchanged under the same hypothesis. -/
theorem birthGate_setPend (W : WPar) (ω : Disorder) (o : ℤ) (A : Z.st.pend.idx → Op L) (b : Trip)
    (hA : ∀ q, AsgPend W.P Z b.1 q → A q = (Z.st.pend.entry q).op) :
    birthGate W ω o (setPend Z A) b = birthGate W ω o Z b := by
  unfold birthGate
  rw [birthOp_setPend W.P Z A b.1 b.2.1 hA]
  rfl

end Birth

/-! ## 3. The filtered run; the isolated run -/

section Filt
variable (par : I1FRun.Params) (W : WPar)

/-- **One clock of the filtered copy**: the completed pass, then the filter `fl j`, then the births of the
clock (rotations from `R`, tables by `cn`, gates) on the filtered state. -/
def wStepF (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (fl : ℕ → GState L → GState L) (j : ℕ)
    (bs : List Trip) (x : WSt L) : WSt L :=
  ⟨(opStepT W.P (cfg W.par x.Y.st.k) (fl j (FC.wPassC par W x)) x.F bs
      (fun i => R j (bs.get i) (fl j (FC.wPassC par W x))) (fun i => cn j (bs.get i))).1,
    (opStepT W.P (cfg W.par x.Y.st.k) (fl j (FC.wPassC par W x)) x.F bs
      (fun i => R j (bs.get i) (fl j (FC.wPassC par W x))) (fun i => cn j (bs.get i))).2,
    setGates W ω o (fl j (FC.wPassC par W x)) x.gt bs⟩

/-- **The filtered copy.** -/
def wRunF (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (fl : ℕ → GState L → GState L)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) : ℕ → WSt L
  | 0 => wStart Y0 F0
  | j + 1 => wStepF par W R cn ω o fl j (birthsAt H j) (wRunF R cn ω o fl Y0 F0 H j)

theorem wStepF_id (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (j : ℕ) (bs : List Trip)
    (x : WSt L) : wStepF par W R cn ω o (fun _ => id) j bs x = wStepR par W R cn ω o j bs x := rfl

/-- **The identity filter gives Dan's copy.** -/
theorem wRunF_id (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) (N : ℕ) :
    wRunF par W R cn ω o (fun _ => id) Y0 F0 H N = wRunR par W R cn ω o Y0 F0 H N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show wStepF par W R cn ω o (fun _ => id) N (birthsAt H N) (wRunF par W R cn ω o (fun _ => id) Y0 F0 H N)
      = wStepR par W R cn ω o N (birthsAt H N) (wRunR par W R cn ω o Y0 F0 H N)
    rw [ih]
    rfl

/-- **A filter that fixes the pass states of Dan's copy does not change it.** -/
theorem wRunF_eq_of_fix (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
    (fl : ℕ → GState L → GState L) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (N : ℕ)
    (hfix : ∀ j < N, fl j (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H j)) =
      FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H j)) :
    wRunF par W R cn ω o fl Y0 F0 H N = wRunR par W R cn ω o Y0 F0 H N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show wStepF par W R cn ω o fl N (birthsAt H N) (wRunF par W R cn ω o fl Y0 F0 H N)
      = wStepR par W R cn ω o N (birthsAt H N) (wRunR par W R cn ω o Y0 F0 H N)
    rw [ih (fun j hj => hfix j (Nat.lt_succ_of_lt hj))]
    unfold wStepF wStepR
    rw [hfix N (Nat.lt_succ_self N)]

end Filt

section Zero
variable (P : PX.Params)

/-- **Every BAD record (`QPFRowPend.Bad`: low, meeting a guard of `bs`, origin not live-inside its `C`) set
to `0`**, every other record unchanged. -/
def zeroBad (bs : List Trip) (Z : GState L) : GState L :=
  setPend Z fun q => if Bad P Z bs q then 0 else (Z.st.pend.entry q).op

theorem bad_setPend_iff {Z : GState L} (A : Z.st.pend.idx → Op L) (bs : List Trip) (q : Z.st.pend.idx) :
    Bad P (setPend Z A) bs q ↔ Bad P Z bs q := Iff.rfl

/-- **The zeroed state is isolated, with no hypothesis.** -/
theorem isoAt_zeroBad (bs : List Trip) (Z : GState L) : IsoAt P (zeroBad P bs Z) bs := by
  rw [isoAt_iff_bad_zero]
  intro q hq
  have hq' : Bad P Z bs q := hq
  show (if Bad P Z bs q then (0 : Op L) else (Z.st.pend.entry q).op) = 0
  simp only [hq', ↓reduceIte]

/-- **On an isolated state the filter is the identity.** -/
theorem zeroBad_of_isoAt {bs : List Trip} {Z : GState L} (h : IsoAt P Z bs) : zeroBad P bs Z = Z := by
  have hf : (fun q => if Bad P Z bs q then (0 : Op L) else (Z.st.pend.entry q).op) =
      fun q => (Z.st.pend.entry q).op := by
    funext q
    by_cases hq : Bad P Z bs q
    · simp only [hq, ↓reduceIte]
      exact (op_eq_zero_of_isoAt h hq).symm
    · simp only [hq, ↓reduceIte]
  unfold zeroBad
  rw [hf]
  rfl

/-- With no birth to test there is nothing to zero. -/
theorem zeroBad_nil (Z : GState L) : zeroBad P [] Z = Z :=
  zeroBad_of_isoAt P (fun _ hb => absurd hb List.not_mem_nil)

end Zero

/-! ## 4. The ghost-free run of a formal row; `RingBlindG`; the reduction of P5 -/

section IsoRun
variable (ρ : FormalRow)

/-- **The isolation filter of a row** at `y`: at clock `k`, the bad records for the tested births of clock `k`
are set to `0` (the ghosts are killed at the tested birth they would cross). -/
def isoFl (y : ρ.κ → ℝ) : ℕ → GState ρ.L → GState ρ.L := fun k => zeroBad (W ρ y).P (tstAt ρ k)

/-- **The ghost-free copy** of the row at `y` (provider `R`, tables `cn`). -/
def runIsoG (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) : ℕ → WSt ρ.L :=
  wRunF ρ.par' (W ρ y) R cn (ρ.emb y) 0 (isoFl ρ y) (start ρ y) I1Geom.reg0 ρ.hist

/-- The row value of the ghost-free copy. -/
def FeIsoG (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) : ℝ := readG ρ (runIsoG ρ R cn y ρ.clock)

/-- **`Φ` of the ghost-free copy**: births of `T` frozen at `p`, the others in-run at `y`. -/
def PhiIsoG (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) : ℝ :=
  FeIsoG ρ (mixProv T (frzProv p) (ownG ρ y)) cn y

/-- The state on which the births of clock `k` act in the ghost-free copy. -/
def zIsoG (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) (k : ℕ) : GState ρ.L :=
  isoFl ρ y k (FC.wPassC ρ.par' (W ρ y) (runIsoG ρ R cn y k))

/-- **The ghost-free copy is isolated at every tested birth, with no hypothesis** (Dan's `IsoAt`). -/
theorem isoAt_zIsoG (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) (k : ℕ) :
    IsoAt (W ρ y).P (zIsoG ρ R cn y k) (tstAt ρ k) :=
  isoAt_zeroBad _ _ _

/-- **Where the copy is already isolated, the ghost-free copy is the copy.** -/
theorem runIsoG_eq_of_iso (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) (N : ℕ)
    (h : ∀ k < N, IsoAt (W ρ y).P (FC.wPassC ρ.par' (W ρ y) (runG ρ R cn y k)) (tstAt ρ k)) :
    runIsoG ρ R cn y N = runG ρ R cn y N :=
  wRunF_eq_of_fix ρ.par' (W ρ y) R cn (ρ.emb y) 0 (isoFl ρ y) (start ρ y) I1Geom.reg0 ρ.hist N
    fun k hk => zeroBad_of_isoAt _ (h k hk)

/-- With no tested birth before clock `N` the ghost-free copy is the copy. -/
theorem runIsoG_eq_of_noTested (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) (N : ℕ)
    (h : ∀ k < N, tstAt ρ k = []) : runIsoG ρ R cn y N = runG ρ R cn y N :=
  runIsoG_eq_of_iso ρ R cn y N fun k hk => by
    rw [h k hk]
    exact fun _ hb => absurd hb List.not_mem_nil

end IsoRun

section Stmts
variable {ρ : FormalRow} (rt : RouteG ρ)

/-- `Φ` of the ghost-free copy of a route. -/
abbrev PhiIsoR (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) : ℝ := PhiIsoG ρ rt.T rt.cn y p

/-- **RING-BLIND (the named statement of option (d))**, invariance form, generic in the formal row: on the
domain, for every frame tuple, killing the ghosts at their tested births does not change the row value.
By §2 a ghost reaches the step's atoms, rotations and gates only through a later birth absorbing its origin
(for the Type II rows a ring birth, §5), so this says: **the data of the ring births that absorb ghosts (their
tables, rotations and gates) are blind to the row.** It is implied by isolation (`ringBlindG_of_iso`). -/
def RingBlindG : Prop := ∀ y ∈ ρ.dom, ∀ p : Bix → Frm ρ.L, PhiIsoR rt y p = PhiR rt y p

/-- `RingBlindG` on a pair set, only at the two frame tuples P5 compares. -/
def RingBlindGR (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) : Prop :=
  ∀ x y, Pr x y → PhiIsoR rt y (piR rt x y) = PhiR rt y (piR rt x y) ∧
    PhiIsoR rt y (piR rt x x) = PhiR rt y (piR rt x x)

/-- **P5 for the ghost-free copy** (the frames are still the comparison frames `π` of the real gauge run). -/
def SensIsoG (J : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  (∀ b ∈ IxG rt, ∀ y ∈ ρ.dom, 0 ≤ J b y) ∧
    ∀ S : Finset ρ.κ, ∀ x ∈ ρ.dom, ∀ y ∈ ρ.dom, QPDRA2.Rel ρ.box S x y →
      |PhiIsoR rt y (piR rt x y) - PhiIsoR rt y (piR rt x x)| ≤
        ∑ b ∈ IxG rt, J b y * dist (piR rt x y b) (piR rt x x b)

/-- P5 for the ghost-free copy on a pair set (`QPFRowRad.SensGR`'s form). -/
def SensIsoGR (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) :
    Prop :=
  (∀ b ∈ IxG rt, ∀ y ∈ D, 0 ≤ J b y) ∧
    ∀ x y, Pr x y → |PhiIsoR rt y (piR rt x y) - PhiIsoR rt y (piR rt x x)| ≤
      ∑ b ∈ IxG rt, J b y * dist (piR rt x y b) (piR rt x x b)

/-- P5 for `Ψ = Φ − Lam` of the ghost-free copy on a pair set (`QPFRowRad.SensPsiGR`'s form). -/
def SensPsiIsoGR (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (J : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  (∀ b ∈ IxG rt, ∀ y ∈ D, 0 ≤ J b y) ∧
    ∀ x y, Pr x y →
      |(PhiIsoR rt y (piR rt x y) - Lam y (piR rt x y)) - (PhiIsoR rt y (piR rt x x) - Lam y (piR rt x x))| ≤
        ∑ b ∈ IxG rt, J b y * dist (piR rt x y b) (piR rt x x b)

variable {rt}

/-- **THE REDUCTION (rung 3).** P5 at the row, with the SAME weight `J`, from `RingBlindG` and P5 of the
ghost-free copy (a copy that is isolated at every tested birth by construction, `isoAt_zIsoG`). No isolation
hypothesis on the real run. -/
theorem sensG_of_ringBlind {J : Bix → (ρ.κ → ℝ) → ℝ} (hb : RingBlindG rt) (hs : SensIsoG rt J) :
    SensG rt J := by
  refine ⟨hs.1, fun S x hx y hy hr => ?_⟩
  rw [← hb y hy (piR rt x y), ← hb y hy (piR rt x x)]
  exact hs.2 S x hx y hy hr

/-- Conversely P5 of the real copy gives P5 of the ghost-free copy under `RingBlindG`: the two are the same
statement, so `RingBlindG` is exactly what lets the weight forget the ghosts. -/
theorem sensIsoG_of_ringBlind {J : Bix → (ρ.κ → ℝ) → ℝ} (hb : RingBlindG rt) (hs : SensG rt J) :
    SensIsoG rt J := by
  refine ⟨hs.1, fun S x hx y hy hr => ?_⟩
  rw [hb y hy (piR rt x y), hb y hy (piR rt x x)]
  exact hs.2 S x hx y hy hr

/-- **The reduction on a pair set** (`QPFRowRad.SensGR`, for our pairs `JointP`). -/
theorem sensGR_of_ringBlind {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {J : Bix → (ρ.κ → ℝ) → ℝ} (hb : RingBlindGR rt Pr) (hs : SensIsoGR rt D Pr J) :
    QPFRowRad.SensGR rt D Pr J := by
  refine ⟨hs.1, fun x y hxy => ?_⟩
  rw [← (hb x y hxy).1, ← (hb x y hxy).2]
  exact hs.2 x y hxy

/-- **The reduction, remainder form on a pair set** (`QPFRowRad.SensPsiGR`). -/
theorem sensPsiGR_of_ringBlind {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {J : Bix → (ρ.κ → ℝ) → ℝ} (hb : RingBlindGR rt Pr)
    (hs : SensPsiIsoGR rt D Pr Lam J) : QPFRowRad.SensPsiGR rt D Pr Lam J := by
  refine ⟨hs.1, fun x y hxy => ?_⟩
  rw [← (hb x y hxy).1, ← (hb x y hxy).2]
  exact hs.2 x y hxy

/-- The full statement gives the pair-set statement on any pair set inside the domain. -/
theorem ringBlindGR_of_ringBlindG {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    (hPd : ∀ x y, Pr x y → y ∈ ρ.dom) (hb : RingBlindG rt) : RingBlindGR rt Pr :=
  fun x y hxy => ⟨hb y (hPd x y hxy) _, hb y (hPd x y hxy) _⟩

/-- **`RingBlindG` is implied by isolation** of the frozen copies (the hypothesis the old route needed): so
option (d) is a weakening of the isolation route, never a strengthening. -/
theorem ringBlindG_of_iso
    (h : ∀ y ∈ ρ.dom, ∀ p : Bix → Frm ρ.L, ∀ k < ρ.clock,
      IsoAt (W ρ y).P (FC.wPassC ρ.par' (W ρ y) (runG ρ (mixProv rt.T (frzProv p) (ownG ρ y)) rt.cn y k))
        (tstAt ρ k)) :
    RingBlindG rt := by
  intro y hy p
  show readG ρ (runIsoG ρ _ rt.cn y ρ.clock) = readG ρ (runG ρ _ rt.cn y ρ.clock)
  rw [runIsoG_eq_of_iso ρ _ rt.cn y ρ.clock (h y hy p)]

/-- **Vacuity check**: with no tested birth before the clock, `RingBlindG` holds (nothing is killed). -/
theorem ringBlindG_of_noTested (h : ∀ k < ρ.clock, tstAt ρ k = []) : RingBlindG rt := by
  intro y _ p
  show readG ρ (runIsoG ρ _ rt.cn y ρ.clock) = readG ρ (runG ρ _ rt.cn y ρ.clock)
  rw [runIsoG_eq_of_noTested ρ _ rt.cn y ρ.clock h]

end Stmts

/-! ## 5. The local (diagonal) form; the Type II labels -/

section Local
variable (ρ : FormalRow)

/-- **The local form** (Dan's `QCDesc.OtherTablesBlind` with "other than the core's table" replaced by a
predicate `ring` on the atoms): every `ring` atom of the state `X` has equal diagonal entries at the row's two
labels. NOT sufficient for `RingBlindG` (see the log: a ghost also enters the ring birth's rotation and gate). -/
def RingTabBlindAt (X : State ρ.L) (ring : X.aIdx → Prop) : Prop :=
  ∀ j, ring j → ((X.atom j).op (ρ.u X.plus) (ρ.u X.plus)).re = ((X.atom j).op (ρ.u' X.plus) (ρ.u' X.plus)).re

/-- **Under the local form, the row value of a state is the sum over its non-`ring` atoms** (Dan's
`QCDesc.rest_eq_nontable`, for any row). -/
theorem readG_eq_nonring (w : WSt ρ.L) (ring : w.Y.st.aIdx → Prop)
    (h : RingTabBlindAt ρ w.Y.st ring) :
    readG ρ w = ∑ j ∈ Finset.univ.filter (fun j => ¬ ring j),
      (((w.Y.st.atom j).op (ρ.u w.Y.st.plus) (ρ.u w.Y.st.plus)).re -
        ((w.Y.st.atom j).op (ρ.u' w.Y.st.plus) (ρ.u' w.Y.st.plus)).re) := by
  unfold readG
  rw [QCTab.eref_eq_sum, QCTab.eref_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : ring j
  · simp only [hj, not_true_eq_false, ↓reduceIte, h j hj, sub_self]
  · simp only [hj, not_false_eq_true, ↓reduceIte]

end Local

section LabII

/-- **The Type II labels agree off the row's window `I`.** -/
theorem lab_eq_off {L : ℕ} (Z Z' : Finset ℤ) (I : PP.Iv) (plus : Config L) (i : Fin L)
    (hi : ¬ (I.lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ I.hi)) :
    QPT2Cat.lab Z I plus i = QPT2Cat.lab Z' I plus i := by
  unfold QPT2Cat.lab
  have h1 : ¬ (I.lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ I.hi ∧ (i : ℤ) ∈ Z) := fun h => hi ⟨h.1, h.2.1⟩
  have h2 : ¬ (I.lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ I.hi ∧ (i : ℤ) ∈ Z') := fun h => hi ⟨h.1, h.2.1⟩
  simp only [h1, h2, ↓reduceIte]

/-- **An operator supported off the row's window is blind to the Type II row's labels**
(`QCDesc.blind_of_supported` at `lab z I`, `lab z' I`). -/
theorem blind_lab_of_off {L : ℕ} {A : Op L} {S : Finset (Fin L)} (hS : MFI.SupportedOn S A)
    (Z Z' : Finset ℤ) (I : PP.Iv) (plus : Config L)
    (hoff : ∀ i ∈ S, ¬ (I.lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ I.hi)) :
    (A (QPT2Cat.lab Z I plus) (QPT2Cat.lab Z I plus)).re =
      (A (QPT2Cat.lab Z' I plus) (QPT2Cat.lab Z' I plus)).re :=
  QCDesc.blind_of_supported hS fun i hi => lab_eq_off Z Z' I plus i (hoff i hi)

end LabII

/-! ## 6. The absorber of a ghost (Type II geometry) -/

section Absorb
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
  (t : Fin bs.length → unitaryGroup (Config L) ℂ)

/-- **A pending record that leaves the pending ledger at a step was absorbed**: some birth of the step has
`I_o ⊆ C_τ` (contrapositive of `stay_of_unabsorbed`). -/
theorem absorbed_of_moved {q : Z.st.pend.idx}
    (h : (stepDataT P Z R' bs t).asgQ q ≠ none ∨ (stepDataT P Z R' bs t).rel q = true) :
    ∃ τ : TIx L bs, (Z.ori q).I ⊆ clip L (tC τ) := by
  by_contra hno
  obtain ⟨h1, h2⟩ := stay_of_unabsorbed P Z R' bs t hno
  rcases h with h | h
  · exact h h1
  · rw [h2] at h
    exact Bool.false_ne_true h

end Absorb

section Ring
open QPT2Code QUBxRowsRef QPBXTCCertP

variable {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key}

theorem mem_birthsAt_of_mem {H : I1Hist.Hist} {b : PX.FH.BirthRec} (hb : b ∈ H) :
    (b.C, b.B, b.S) ∈ birthsAt H b.k := by
  unfold birthsAt
  exact List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simp⟩, rfl⟩

/-- **Ring-ness is inherited upward** (the Type II copy of the contrapositive of Dan's `QCRem.tst_of_nested`):
a later birth `b` of the local history whose guard contains the guards of an earlier non-`BoxOK` birth `b₀`
(the schedule nondecreasing between the clocks, the inner guards meeting `Λ` from the left) is not `BoxOK`. -/
theorem not_boxOK_of_nested {b₀ b : PX.FH.BirthRec} (h0 : ¬ BoxOK F γ L ω j e b₀)
    (hb : b ∈ locHist F γ L ω j e) (hk : b₀.k ≤ b.k) (ha : (F.P γ).a (b₀.k + 1) ≤ (F.P γ).a (b.k + 1))
    (hS : ∀ q₀ ∈ birthsAt (locHist F γ L ω j e) b₀.k, q₀.2.1 = b₀.B →
      q₀.2.2.Sub b.S ∧ q₀.2.2.lo ≤ (L : ℤ) - 1) :
    ¬ BoxOK F γ L ω j e b := by
  intro hB
  apply h0
  intro q₀ hq₀ hB₀
  obtain ⟨hsub, hlo⟩ := hS q₀ hq₀ hB₀
  have hbox : bbox F γ L b.k b.S ⊆ QPT2Cat.Qu e := hB (b.C, b.B, b.S) (mem_birthsAt_of_mem hb) rfl
  unfold bbox at hbox ⊢
  exact Finset.Subset.trans
    (QCRem.boxS_sites_mono F.bp (F.P γ) 0 L hsub (Nat.succ_le_succ hk) ha hlo) hbox

/-- **`ReadCov` makes every non-`BoxOK` birth read by a kept row `inert` for it**, when the class's pivots are
`BoxOK` (true for the records of the class catalogue under `PivOkF`: `QUBxRowsRef.pivOk_iff`). -/
theorem inert_of_not_boxOK {G : DRGeoP} {c : QPT2Cat.T2Class} (hR : ReadCov G c)
    (hpiv : ∀ b ∈ c.piv, BoxOK F γ L ω j e b) {h : QPT2Cat.KRow} (hh : h ∈ c.rows)
    {b : PX.FH.BirthRec} (hb : b ∈ c.hist) (hbt : b.k < h.t) (hn : ¬ BoxOK F γ L ω j e b) :
    G.inert c h b :=
  (hR h hh b hb hbt).resolve_left fun hp => hn (hpiv b hp)

/-- **The absorber of a ghost is inert (rung 1, the structural half).** If the class's history is the local
history, its pivots are `BoxOK`, `ReadCov` holds, and a birth `b''` read by the kept row `h` has its guard over
the guards of an earlier non-`BoxOK` (ring) birth `b₀`, then `b''` is not `BoxOK` and `G.inert c h b''`. -/
theorem absorber_inert {G : DRGeoP} {c : QPT2Cat.T2Class} (hR : ReadCov G c)
    (hhist : c.hist = locHist F γ L ω j e) (hpiv : ∀ b ∈ c.piv, BoxOK F γ L ω j e b)
    {h : QPT2Cat.KRow} (hh : h ∈ c.rows) {b₀ b'' : PX.FH.BirthRec} (h0 : ¬ BoxOK F γ L ω j e b₀)
    (hb : b'' ∈ c.hist) (hbt : b''.k < h.t) (hk : b₀.k ≤ b''.k)
    (ha : (F.P γ).a (b₀.k + 1) ≤ (F.P γ).a (b''.k + 1))
    (hS : ∀ q₀ ∈ birthsAt (locHist F γ L ω j e) b₀.k, q₀.2.1 = b₀.B →
      q₀.2.2.Sub b''.S ∧ q₀.2.2.lo ≤ (L : ℤ) - 1) :
    ¬ BoxOK F γ L ω j e b'' ∧ G.inert c h b'' := by
  have hn := not_boxOK_of_nested h0 (hhist ▸ hb) hk ha hS
  exact ⟨hn, inert_of_not_boxOK hR hpiv hh hb hbt hn⟩

end Ring

end QPFRowRing
