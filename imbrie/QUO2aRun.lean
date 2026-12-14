import imbrie.QUT1Ref
import imbrie.QPRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUO2aRun · DR-O2: the provider run copy `runR` (birth rotations from a provider)

Round of 2026-12-07 20:00, row `QUO2a` (`UP_BRIEF2.md`; upstream's design `handoff_DRO2.md`, no Lean
upstream). Log: `QU_O2A_log.md`. The frozen statements and the L theorems are in `QUO2aStmt.lean`.

**The copy.** The completed run `FC.wRunC` reads the diagonalisation rule `D` in exactly one place: the
rotation `I1OpStep.sRot P D Z C B` of each birth, inside `I1OpStep.stepStrong` (field `T`). The copy
`wRunR par W R cn …` is `FC.wRunC` with
* the rotation of the birth `q = (C, B, S)` of history clock `j` supplied by a **provider**
  `R : Prov L = ℕ → Trip → GState L → unitary` (`R j q Z`, `Z` the state after the completed pass of
  that clock), passed to the step as the list `t i = R j (bs.get i) Z` (`stepDataT`, `opStepT`);
* the new table of the birth `q` of clock `j` written **canonically** where `cn j q = true`:
  `canonTab Q A = ⊕_e diag(sorted eigenvalues of the slice e of A)` on the block `Q = clip L B`, for the
  assigned sum `A = Atab τ` (frame-free; `handoff_DRO2.md` finding 2), and as the run writes it,
  `Tall · A · Tall*`, where `cn j q = false` (`outAtom`, `outStR`, `outR`).
Everything else (pass, assignment, release, register, gates `setGates`) is the run's, verbatim.

**P3a, proved here (mechanical).**
* `wRunR_own` / `runR_own` / `FeR_own`: at the run's own provider `ownProv P D` (`sRot`) and with every
  table written as the run writes it, the copy IS the run (`FC.wRunC`, `QPRLT1.runL`, `QUT1Ref.Fe`), by
  induction on clocks (each step is `rfl` up to `outR_false`).
* `wRunR_freeze` / `runR_freeze` / `FeR_freeze`: for ANY provider `R`, table modes `cn` and set `T` of
  births, freezing the rotations of the births of `T` at the values `R` produced along its own run
  (`framesW`, `framesR`: the tuple `b ↦ R b.1 b.2 (Z_{b.1})`) gives the same run.
* `fe_eq_own_frames`: hence `Fe x = Φ x (own frames)` for the frozen-frame value with the run's tables.
* `wRunR_congr` / `runR_congr`: the copy reads the provider and the modes only at the births it executes.
* `conj_canonTab`: at the rule `D_full` the run's own table `T K T*` IS the
  canonical table when the birth matrix is block diagonal in its contexts (`flips K ⊆ Q`) with Hermitian
  slices (`QPDFull.UFm_canon`): the table part of the gauge statement P3b at the run's own frames.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUO2aRun

open MBL Matrix ImbrieModel PX PX.PW PX.RS QPRun I1OpStep I1OpRun I1WRun

section Gen
variable {L : ℕ}

/-- A birth `(C, B, S)`. -/
abbrev Trip := PP.Iv × PP.Iv × PP.Iv

/-- The index of a birth of a history: its clock and `(C, B, S)` (= `QUGCaRoot.Bix`). -/
abbrev Bix := ℕ × Trip

/-- **A rotation provider**: the rotation of the birth `q` of history clock `j`, as a function of the
intermediate state `Z` (the state after the completed pass of that clock). -/
abbrev Prov (L : ℕ) := ℕ → Trip → GState L → unitaryGroup (Config L) ℂ

/-- **Table modes**: `cn j q = true` writes the new table of the birth `q` of clock `j` canonically. -/
abbrev TabMode := ℕ → Trip → Bool

/-- **The run's own provider**: the rule `D` on the slices of the birth matrix (`I1OpStep.sRot`). -/
def ownProv (P : PX.Params) (D : Diag L) : Prov L := fun _ q Z => sRot P D Z q.1 q.2.1

/-- **The canonical value of a table** on the block `Q`: in every context `e` of `Q`, the diagonal of the
sorted eigenvalues of the slice `e` of `A` (`QUGaugeBorel.eig`). It reads no frame. -/
def canonTab (Q : Finset (Fin L)) (A : Op L) : Op L :=
  BHFibers.join Q fun e =>
    Matrix.diagonal fun a => ((QUGaugeBorel.eig (BHFibers.slice Q A e) a : ℝ) : ℂ)

/-! ## The step with the rotations as arguments -/

section Step
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)

/-- `I1OpStep.stepStrong` with the rotation of the birth `bs.get i` given as `t i`. -/
def stepStrongT (t : Fin bs.length → unitaryGroup (Config L) ℂ) : PX.StrongData Z.inter where
  part := sPart L R'
  isPart := flagOf L R'.cells (sPart L R')
  T := fun c' =>
    if h : ∃ τ : TIx L bs, sCell R' bs τ = c' then t (Classical.choose h).1 else 1
  plus := Z.st.plus
  tIdx := TIx L bs
  tFin := inferInstance
  tCell := sCell R' bs
  tCore := fun τ => clip L (tB τ)
  asgA := fun j =>
    if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then
      some (Classical.choose h)
    else none
  asgQ := fun q =>
    if h : ∃ τ : TIx L bs, AsgPend P Z (tC τ) q then
      some (Classical.choose h)
    else none

/-- `I1OpStep.stepData` with the rotation of the birth `bs.get i` given as `t i`. -/
def stepDataT (t : Fin bs.length → unitaryGroup (Config L) ℂ) : GData Z :=
  { stepStrongT P Z R' bs t with
    rel := fun q => decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) && sRet Z bs (Z.orig q)
    ret := sRet Z bs
    geo' := geoView Z.geo (sRet Z bs) R'
    omap := id }

/-- At the rotations of the rule `D`, the step datum is the run's. -/
theorem stepDataT_own (D : Diag L) :
    stepDataT P Z R' bs (fun i => sRot P D Z (bs.get i).1 (bs.get i).2.1) = stepData P D Z R' bs :=
  rfl

end Step

/-! ## The output with the tables written by mode -/

section Out
variable {Z : GState L}

/-- The atoms of the output: the run's, except that a new table `τ` with `cn τ` is written canonically
(`canonTab` of its block and its assigned sum; kind and booking unchanged). -/
def outAtom (g : GData Z) (cn : g.tIdx → Bool) :
    ({j // g.asgA j = none} ⊕ g.tIdx) → Atom L g.part.n
  | .inl j => g.toStrongData.out.atom (.inl j)
  | .inr τ => cond (cn τ)
      ⟨canonTab (g.tCore τ) (g.Atab τ), .table (g.tCore τ) (g.rho τ), {g.tCell τ}⟩
      (g.toStrongData.out.atom (.inr τ))

/-- The output state (`PW.GData.outSt` with the atoms `outAtom`). -/
def outStR (g : GData Z) (cn : g.tIdx → Bool) : State L :=
  { g.outSt with atom := outAtom g cn }

theorem outAtom_false (g : GData Z) : outAtom g (fun _ => false) = g.outSt.atom := by
  funext a
  rcases a with j | τ <;> rfl

theorem outStR_false (g : GData Z) : outStR g (fun _ => false) = g.outSt := by
  unfold outStR
  rw [outAtom_false]

/-- The output `(X′, 𝔊′)` (`PW.GData.out` with the atoms `outAtom`). -/
def outR (g : GData Z) (cn : g.tIdx → Bool) : GState L :=
  ⟨outStR g cn, g.geo', fun q => g.omap (Z.orig q.1)⟩

/-- With no canonical table the output is the run's. -/
theorem outR_false (g : GData Z) : outR g (fun _ => false) = g.out :=
  gstate_ext (outStR_false g) rfl HEq.rfl

end Out

/-- **`I1OpStep.opStep` with the rotations `t` and the table modes `m` of the births of the list.** -/
def opStepT (P : PX.Params) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (m : Fin bs.length → Bool) :
    GState L × PP.Reg :=
  (outR (stepDataT P Z (cc (commitBs c F bs)) bs t) (fun τ => m τ.1), cc (commitBs c F bs))

/-- At the rotations of the rule `D` and with the run's tables, the step is `opStep`. -/
theorem opStepT_own (P : PX.Params) (D : Diag L) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List Trip) :
    opStepT P c Z F bs (fun i => sRot P D Z (bs.get i).1 (bs.get i).2.1) (fun _ => false) =
      opStep P D c Z F bs := by
  unfold opStepT opStep
  rw [← stepDataT_own P Z _ bs D]
  exact Prod.ext (outR_false _) rfl

/-! ## The run -/

section Run
variable (par : I1FRun.Params) (W : WPar)

/-- **One clock of the copy** (`FC.wStepC` with the rotations from `R` and the tables by `cn`). -/
def wStepR (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (j : ℕ) (bs : List Trip)
    (x : WSt L) : WSt L :=
  ⟨(opStepT W.P (cfg W.par x.Y.st.k) (FC.wPassC par W x) x.F bs
      (fun i => R j (bs.get i) (FC.wPassC par W x)) (fun i => cn j (bs.get i))).1,
    (opStepT W.P (cfg W.par x.Y.st.k) (FC.wPassC par W x) x.F bs
      (fun i => R j (bs.get i) (FC.wPassC par W x)) (fun i => cn j (bs.get i))).2,
    setGates W ω o (FC.wPassC par W x) x.gt bs⟩

/-- **The provider run copy `runR`** (`FC.wRunC` with the rotations from `R`, tables by `cn`). -/
def wRunR (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) : ℕ → WSt L
  | 0 => wStart Y0 F0
  | j + 1 => wStepR par W R cn ω o j (birthsAt H j) (wRunR R cn ω o Y0 F0 H j)

theorem wRunR_zero (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) : wRunR par W R cn ω o Y0 F0 H 0 = wStart Y0 F0 := rfl

theorem wRunR_succ (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) (j : ℕ) :
    wRunR par W R cn ω o Y0 F0 H (j + 1) =
      wStepR par W R cn ω o j (birthsAt H j) (wRunR par W R cn ω o Y0 F0 H j) := rfl

theorem wStepR_own (D : Diag L) (ω : Disorder) (o : ℤ) (j : ℕ) (bs : List Trip) (x : WSt L) :
    wStepR par W (ownProv W.P D) (fun _ _ => false) ω o j bs x = FC.wStepC par W D ω o bs x := by
  unfold wStepR FC.wStepC ownProv
  rw [opStepT_own]

/-- **P3a (i). At the run's own provider, with the run's tables, the copy is the run.** -/
theorem wRunR_own (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) (N : ℕ) :
    wRunR par W (ownProv W.P D) (fun _ _ => false) ω o Y0 F0 H N =
      FC.wRunC par W D ω o Y0 F0 H N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [wRunR_succ, FC.wRunC_succ, ih, wStepR_own]

theorem wStepR_congr {R1 R2 : Prov L} {cn1 cn2 : TabMode} (ω : Disorder) (o : ℤ) (j : ℕ)
    (bs : List Trip) (x : WSt L)
    (hR : ∀ q ∈ bs, R1 j q (FC.wPassC par W x) = R2 j q (FC.wPassC par W x))
    (hc : ∀ q ∈ bs, cn1 j q = cn2 j q) :
    wStepR par W R1 cn1 ω o j bs x = wStepR par W R2 cn2 ω o j bs x := by
  have ht : (fun i => R1 j (bs.get i) (FC.wPassC par W x)) =
      (fun i => R2 j (bs.get i) (FC.wPassC par W x)) :=
    funext fun i => hR _ (List.get_mem bs i)
  have hm : (fun i => cn1 j (bs.get i)) = (fun i => cn2 j (bs.get i)) :=
    funext fun i => hc _ (List.get_mem bs i)
  unfold wStepR
  rw [ht, hm]

/-- **The copy reads the provider and the modes only at the births it executes**, and the provider
only at the states of the run. -/
theorem wRunR_congr {R1 R2 : Prov L} {cn1 cn2 : TabMode} (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) (N : ℕ)
    (hR : ∀ j < N, ∀ q ∈ birthsAt H j,
      R1 j q (FC.wPassC par W (wRunR par W R2 cn2 ω o Y0 F0 H j)) =
        R2 j q (FC.wPassC par W (wRunR par W R2 cn2 ω o Y0 F0 H j)))
    (hc : ∀ j < N, ∀ q ∈ birthsAt H j, cn1 j q = cn2 j q) :
    wRunR par W R1 cn1 ω o Y0 F0 H N = wRunR par W R2 cn2 ω o Y0 F0 H N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [wRunR_succ, wRunR_succ,
      ih (fun j hj => hR j (Nat.lt_succ_of_lt hj)) (fun j hj => hc j (Nat.lt_succ_of_lt hj))]
    exact wStepR_congr par W ω o N _ _ (hR N (Nat.lt_succ_self N)) (hc N (Nat.lt_succ_self N))

/-- **The frozen provider** of a frame tuple `p`: the birth `b = (j, q)` gets `p b`, whatever the state. -/
def frzProv (p : Bix → unitaryGroup (Config L) ℂ) : Prov L := fun j q _ => p (j, q)

/-- **The provider `R1` on the births of `T`, `R2` on the others.** -/
def mixProv (T : Bix → Prop) (R1 R2 : Prov L) : Prov L :=
  fun j q Z => if T (j, q) then R1 j q Z else R2 j q Z

/-- **The table modes "canonical exactly on `T`".** -/
def modeOf (T : Bix → Prop) : TabMode := fun j q => decide (T (j, q))

/-- **The frames of a provider along its own run**: the birth `b` gets the rotation `R` produced at the
state after the completed pass of the clock `b.1`. -/
def framesW (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) : Bix → unitaryGroup (Config L) ℂ :=
  fun b => R b.1 b.2 (FC.wPassC par W (wRunR par W R cn ω o Y0 F0 H b.1))

/-- **P3a (ii). Freezing a provider at its own frames does not change the run**, for every set `T` of
frozen births. -/
theorem wRunR_freeze (T : Bix → Prop) (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (N : ℕ) :
    wRunR par W (mixProv T (frzProv (framesW par W R cn ω o Y0 F0 H)) R) cn ω o Y0 F0 H N =
      wRunR par W R cn ω o Y0 F0 H N :=
  wRunR_congr par W ω o Y0 F0 H N
    (fun j _ q _ => by
      unfold mixProv frzProv framesW
      split_ifs <;> rfl)
    (fun _ _ _ _ => rfl)

end Run

end Gen

/-! ## The local run of a row -/

section Row
open QPT1Def QPT1Price QPRLT1
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **The provider run copy of the local run of a row** (`QPRLT1.runL` with the rotations from `R`, the
tables by `cn`): canonical start at the local mask, empty formal register, history `decH r.1`. -/
def runR (R : Prov L) (cn : TabMode) (x : coords e → ℝ) : ℕ → WSt L :=
  wRunR par' (WT F par' γ (ofBox e x)) R cn (ofBox e x) 0
    (FC.fstartY (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
    I1Geom.reg0 (decH r.1)

/-- **Its row value** `E_ref(labL u_Q) − E_ref(labL v_Q)` at the row's clock (`QUT1Ref.Fe`'s formula). -/
def FeR (R : Prov L) (cn : TabMode) (x : coords e → ℝ) : ℝ :=
  Weak.eref (runR F par' γ L e r R cn x (jOf F.par e)).Y.st (labL r.2.2.1) -
    Weak.eref (runR F par' γ L e r R cn x (jOf F.par e)).Y.st (labL r.2.2.2)

/-- The run's own provider at the input `x` (the rule `F.D L`, parameters of the local sample). -/
def ownAt (x : coords e → ℝ) : Prov L := ownProv (F.Pr γ (ofBox e x)) (F.D L)

/-- **P3a (i) at a row**: the copy at the run's own provider and tables is the local run. -/
theorem runR_own (x : coords e → ℝ) (N : ℕ) :
    runR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x N = runL F par' γ L e r x N :=
  wRunR_own par' _ (F.D L) _ _ _ _ _ N

theorem FeR_own (x : coords e → ℝ) :
    FeR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x = QUT1Ref.Fe F par' γ L e r x := by
  unfold FeR QUT1Ref.Fe
  rw [runR_own]

/-- The frames of a provider along the copy at `x`. -/
def framesR (R : Prov L) (cn : TabMode) (x : coords e → ℝ) : Bix → unitaryGroup (Config L) ℂ :=
  framesW par' (WT F par' γ (ofBox e x)) R cn (ofBox e x) 0
    (FC.fstartY (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
    I1Geom.reg0 (decH r.1)

/-- **P3a (ii) at a row.** -/
theorem runR_freeze (T : Bix → Prop) (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (N : ℕ) :
    runR F par' γ L e r (mixProv T (frzProv (framesR F par' γ L e r R cn x)) R) cn x N =
      runR F par' γ L e r R cn x N :=
  wRunR_freeze par' _ T R cn _ _ _ _ _ N

theorem FeR_freeze (T : Bix → Prop) (R : Prov L) (cn : TabMode) (x : coords e → ℝ) :
    FeR F par' γ L e r (mixProv T (frzProv (framesR F par' γ L e r R cn x)) R) cn x =
      FeR F par' γ L e r R cn x := by
  unfold FeR
  rw [runR_freeze]

/-- **P3a: `Fe x = Φ x (own frames)`** (with the run's tables): freeze the births of any set `T` at the
rotations the run itself produces at `x`, keep the others in-run; the row value is `Fe x`. -/
theorem fe_eq_own_frames (T : Bix → Prop) (x : coords e → ℝ) :
    QUT1Ref.Fe F par' γ L e r x =
      FeR F par' γ L e r (mixProv T (frzProv (framesR F par' γ L e r (ownAt F γ L e x)
        (fun _ _ => false) x)) (ownAt F γ L e x)) (fun _ _ => false) x := by
  rw [FeR_freeze, FeR_own]

/-- The copy at a row reads the provider and the modes only at the births it executes. -/
theorem runR_congr {R1 R2 : Prov L} {cn1 cn2 : TabMode} (x : coords e → ℝ) (N : ℕ)
    (hR : ∀ j < N, ∀ q ∈ birthsAt (decH r.1) j, ∀ Z, R1 j q Z = R2 j q Z)
    (hc : ∀ j < N, ∀ q ∈ birthsAt (decH r.1) j, cn1 j q = cn2 j q) :
    runR F par' γ L e r R1 cn1 x N = runR F par' γ L e r R2 cn2 x N :=
  wRunR_congr par' _ _ _ _ _ _ N (fun j hj q hq => hR j hj q hq _) hc

end Row

/-! ## Canonical tables at the rule `D_full` -/

section Canon
variable {L : ℕ}

/-- **At the rule `D_full`, conjugation by the birth rotation writes the canonical table**, when the
birth matrix acts inside its contexts (`flips K ⊆ Q`) and every slice is Hermitian
(`QPDFull.UFm_canon` slice by slice). -/
theorem conj_canonTab (Q : Finset (Fin L)) (A : Op L) (hfl : BHFibers.flips A ⊆ Q)
    (hH : ∀ e, (BHFibers.slice Q A e).IsHermitian) :
    (QPDFull.rotF Q A).val * A * star (QPDFull.rotF Q A).val = canonTab Q A := by
  have hA : A = BHFibers.join Q (BHFibers.slice Q A) := BHFibers.recover A Q hfl
  have hrot : (QPDFull.rotF Q A).val =
      BHFibers.join Q (fun e => QPDFull.UFm (BHFibers.slice Q A e)) := by
    unfold QPDFull.rotF BHFibers.controlled
    exact congrArg (BHFibers.join Q) (funext fun e => QPDFull.Dfull_U _)
  unfold canonTab
  rw [hrot]
  generalize hs : BHFibers.slice Q A = s at hA hH ⊢
  rw [hA, BHFibers.star_join, ← BHFibers.mul_join, ← BHFibers.mul_join]
  congr 1
  funext e
  rw [QPDFull.UFm_canon (hH e), QUGaugeBorel.eig_of (hH e)]

end Canon

end QUO2aRun
