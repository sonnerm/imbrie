import imbrie.QPFRowII
import imbrie.QCIso
import imbrie.QPRun
import imbrie.QUO2aRun

/-! # QPFRowPend · Dan's pending-record mechanism (QCIso/QCDom) on the Type II class domain `D_c`

Round of 2026-12-08 (log `QP_FROWPEND_log.md`). Truth check: does the failure of isolation that Dan found
for Type I (a pending record zero at the witness, nonzero at another point of the row domain, meeting a
tested guard) also occur on our class domain `D_c = domR`, which we cannot shrink?

**§1 (P1). Same objects.** The Type II row's state after the pass of clock `k` at `x` is
`QPFRow.zG (rowII …) x k`, the completed pass of the class run `frun` (`runG_own_rowII`); it is a state of
the generic provider run `QUO2aRun.wRunR`, so Dan's ledger, `QCIso.LiveAll` and `QCIso.IsoAt` apply verbatim.
`liveAll_zG`: no pending record of ANY formal row (so of `rowII`) has a dead origin.

**§2. The isolation domain of a formal row.** `tstAt ρ k` (the tested births of clock `k`), `IsoRow ρ x k`
(`IsoAt` of the own run at `x` at the tested births of clock `k`), `DStarG ρ` (the points of `ρ.dom` with
`IsoRow` at every clock before the row's): the generic form of Dan's `QCDom.DStar`; `dStarG_sub`.
`op_eq_zero_of_isoRow`: on `DStarG`, every BAD record (grade `< b`, extent meeting a tested guard, origin not
live-inside `C`) has operator `0`: `D*` is the common zero set of the bad records.

**§3 (P2). The gate is blind to unassigned pending records.** `setOp Z q A`: the state `Z` with the operator
of the pending record `q` replaced by `A` (everything else, grade, extent and origin included, unchanged).
* `asgPend_setOp_iff`: assignment does not read operators.
* **`birthOp_setOp`**: if `q` is not assigned to `C`, the birth matrix `K_B` of `(C, B)` is unchanged.
* **`birthGate_setOp`**: hence the gate `(χ_B, g_B)` of `(C, B, S)` is unchanged.
* **`not_isoAt_setOp`**: if `q` is bad for a birth `b ∈ bs` and `A ≠ 0`, `IsoAt` fails at `setOp Z q A`.
* **`gate_blind`**: the summary: a bad record changes no gate of a birth it is not assigned to, and with any
  nonzero operator breaks `IsoAt`; with operator `0` it does not (`isoAt_setOp_zero`).
So no pointwise condition that reads only gates (as `D_c` does: `QPT2Cat.Dom`, `QPFRowII.domGated_rowII`) can
imply `IsoAt` from the state alone. Whether the class run REACHES such a state at a point of `D_c` is a
question about the run (log, P3), not settled here.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUO2aRun QPFRow

namespace QPFRowPend

open QCIso

variable {L : ℕ}

/-! ## 1. The Type II row's state carries Dan's pending ledger -/

/-- **No dead origin in the state of any formal row**, at every clock (`QCIso.liveAll_wRunR` from the
canonical start, then the pass). -/
theorem liveAll_zG (ρ : FormalRow) (x : ρ.κ → ℝ) (k : ℕ) : LiveAll (zG ρ x k) :=
  liveAll_wPassC ρ.par' (W ρ x) _
    (liveAll_wRunR ρ.par' (W ρ x) (ownG ρ x) (fun _ _ => false) (ρ.emb x) 0 (start ρ x) I1Geom.reg0
      ρ.hist (liveAll_fstartY _ _ _ _ _ _) k)

/-- **The Type II row's state is the completed pass of the class run `frun`** (so its pending records are
the pending records of `frun`, the objects of Dan's `QCDom.zOwn`). -/
theorem zG_rowII (T : QPT2Cat.T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : QPT2Cat.T2Class)
    (h : QPT2Cat.KRow) (hϑ : T.ϑ = T.fp.ϑ) (x : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ) (k : ℕ) :
    zG (rowII T F γ L e c h) x k =
      FC.wPassC T.fp (W (rowII T F γ L e c h) x)
        (QPT2Cat.frun T F γ L (QPT2Cat.Qu e) c (QPT2Cat.ofSample (QPT2Cat.QuC e) x) k) := by
  unfold zG
  rw [runG_own_rowII hϑ]

/-! ## 2. The isolation domain of a formal row -/

section Dom
variable (ρ : FormalRow)

/-- The tested births of clock `k` of the row's history. -/
def tstAt (k : ℕ) : List Trip :=
  (I1OpRun.birthsAt ρ.hist k).filter fun b => decide (ρ.tst (k, b))

/-- **Isolation of the own run at `x` at the tested births of clock `k`** (`QCIso.IsoAt`, the run's own
parameters at `x`). -/
def IsoRow (x : ρ.κ → ℝ) (k : ℕ) : Prop := IsoAt (W ρ x).P (zG ρ x k) (tstAt ρ k)

/-- **The isolation domain of a formal row** (Dan's `QCDom.DStar` for a generic row; for `rowII`, a
subset of `D_c`). -/
def DStarG : Set (ρ.κ → ℝ) := {x | x ∈ ρ.dom ∧ ∀ k, k < ρ.clock → IsoRow ρ x k}

theorem dStarG_sub : DStarG ρ ⊆ ρ.dom := fun _ hx => hx.1

/-- A BAD record for the births `bs`: low, extent meeting the guard of some `b ∈ bs`, origin not
live-inside `C_b`. -/
def Bad (P : Params) (Z : GState L) (bs : List Trip) (q : Z.st.pend.idx) : Prop :=
  (Z.st.pend.entry q).grade < P.b Z.st.k ∧ ∃ b ∈ bs,
    (Z.st.part.phys (Z.st.pend.entry q).base ∩ clip L b.2.2).Nonempty ∧
    ¬ (Z.geo.live (Z.orig q) = true ∧ (Z.ori q).I ⊆ clip L b.1)

/-- **Under `IsoAt` every bad record is zero.** -/
theorem op_eq_zero_of_isoAt {P : Params} {Z : GState L} {bs : List Trip} (hI : IsoAt P Z bs)
    {q : Z.st.pend.idx} (hq : Bad P Z bs q) : (Z.st.pend.entry q).op = 0 := by
  by_contra h0
  obtain ⟨hg, b, hb, hm, hno⟩ := hq
  exact hno (hI b hb q hg h0 hm)

/-- `IsoAt` is exactly: every bad record is zero. -/
theorem isoAt_iff_bad_zero {P : Params} {Z : GState L} {bs : List Trip} :
    IsoAt P Z bs ↔ ∀ q, Bad P Z bs q → (Z.st.pend.entry q).op = 0 := by
  refine ⟨fun h q hq => op_eq_zero_of_isoAt h hq, fun h b hb q hg h0 hm => ?_⟩
  by_contra hno
  exact h0 (h q ⟨hg, b, hb, hm, hno⟩)

/-- **On `DStarG`, every bad record of the own run at a tested birth is zero.** -/
theorem op_eq_zero_of_dStarG {x : ρ.κ → ℝ} (hx : x ∈ DStarG ρ) {k : ℕ} (hk : k < ρ.clock)
    {q : (zG ρ x k).st.pend.idx} (hq : Bad (W ρ x).P (zG ρ x k) (tstAt ρ k) q) :
    ((zG ρ x k).st.pend.entry q).op = 0 :=
  op_eq_zero_of_isoAt (hx.2 k hk) hq

end Dom

/-! ## 3. The gate is blind to unassigned pending records -/

section Blind
variable (P : Params)

/-- **`Z` with the operator of the pending record `q` replaced by `A`**; grade, extent, origin, atoms,
partition, clock unchanged. -/
def setOp (Z : GState L) (q : Z.st.pend.idx) (A : Op L) : GState L where
  st := { Z.st with
    pend := ⟨Z.st.pend.idx, fun q' => if q' = q then { Z.st.pend.entry q' with op := A }
      else Z.st.pend.entry q'⟩ }
  geo := Z.geo
  orig := Z.orig

variable {Z : GState L} {q : Z.st.pend.idx} {A : Op L}

theorem setOp_entry_ne {q' : Z.st.pend.idx} (h : q' ≠ q) :
    (setOp Z q A).st.pend.entry q' = Z.st.pend.entry q' := by
  simp only [setOp, h, ↓reduceIte]

theorem setOp_op_self : ((setOp Z q A).st.pend.entry q).op = A := by
  simp only [setOp, ↓reduceIte]

/-- The operators of the other records are unchanged (explicit arguments). -/
theorem setOp_op_ne (Z : GState L) (q : Z.st.pend.idx) (A : Op L) (q' : Z.st.pend.idx) (h : q' ≠ q) :
    ((setOp Z q A).st.pend.entry q').op = (Z.st.pend.entry q').op := by
  simp only [setOp, h, ↓reduceIte]

/-- The operator of `q` itself (explicit arguments). -/
theorem setOp_op_eq (Z : GState L) (q : Z.st.pend.idx) (A : Op L) (q' : Z.st.pend.idx) (h : q' = q) :
    ((setOp Z q A).st.pend.entry q').op = A := by
  simp only [setOp, h, ↓reduceIte]

theorem setOp_grade (q' : Z.st.pend.idx) :
    ((setOp Z q A).st.pend.entry q').grade = (Z.st.pend.entry q').grade := by
  by_cases h : q' = q
  · subst h; simp only [setOp, ↓reduceIte]
  · rw [setOp_entry_ne h]

theorem setOp_base (q' : Z.st.pend.idx) :
    ((setOp Z q A).st.pend.entry q').base = (Z.st.pend.entry q').base := by
  by_cases h : q' = q
  · subst h; simp only [setOp, ↓reduceIte]
  · rw [setOp_entry_ne h]

/-- **Assignment does not read operators.** -/
theorem asgPend_setOp_iff (C : PP.Iv) (q' : Z.st.pend.idx) :
    AsgPend P (setOp Z q A) C q' ↔ AsgPend P Z C q' := by
  unfold AsgPend
  rw [setOp_grade]
  rfl

/-- **The birth matrix does not see an unassigned record**: if `q` is not assigned to `C`, `K_B` of `(C, B)`
is the same with any operator at `q`. -/
theorem birthOp_setOp {C : PP.Iv} (B : PP.Iv) (hq : ¬ AsgPend P Z C q) :
    birthOp P (setOp Z q A) C B = birthOp P Z C B := by
  unfold birthOp
  congr 1
  refine tsum_congr fun q' => ?_
  have hiff := asgPend_setOp_iff (Z := Z) (q := q) (A := A) P C q'
  by_cases ha : AsgPend P Z C q'
  · have hne : q' ≠ q := fun h => hq (h ▸ ha)
    have he : ((setOp Z q A).st.pend.entry q').op = (Z.st.pend.entry q').op :=
      setOp_op_ne Z q A q' hne
    simp only [hiff.2 ha, ha, ↓reduceIte]
    exact he
  · have h1 : ¬ AsgPend P (setOp Z q A) C q' := fun h' => ha (hiff.1 h')
    simp only [h1, ha, ↓reduceIte]

/-- **The gate `(χ_B, g_B)` does not see an unassigned record.** -/
theorem birthGate_setOp (W : I1WRun.WPar) (ω : Disorder) (o : ℤ) (b : Trip)
    (hq : ¬ AsgPend W.P Z b.1 q) :
    I1WRun.birthGate W ω o (setOp Z q A) b = I1WRun.birthGate W ω o Z b := by
  unfold I1WRun.birthGate
  rw [birthOp_setOp W.P b.2.1 hq]
  rfl

theorem bad_setOp_iff {bs : List Trip} (q' : Z.st.pend.idx) :
    Bad P (setOp Z q A) bs q' ↔ Bad P Z bs q' := by
  unfold Bad
  rw [setOp_grade, setOp_base]
  rfl

/-- **A nonzero bad record breaks `IsoAt`.** -/
theorem not_isoAt_setOp {bs : List Trip} (hq : Bad P Z bs q) (hA : A ≠ 0) :
    ¬ IsoAt P (setOp Z q A) bs := by
  intro hI
  have h0 := op_eq_zero_of_isoAt hI ((bad_setOp_iff (Z := Z) (q := q) (A := A) P q).2 hq)
  have hs : ((setOp Z q A).st.pend.entry q).op = A := setOp_op_self
  exact hA (hs.symm.trans h0)

/-- **With operator `0` the record does not matter**: `IsoAt` at `setOp Z q 0` iff every OTHER bad record of
`Z` is zero. -/
theorem isoAt_setOp_zero {bs : List Trip} :
    IsoAt P (setOp Z q 0) bs ↔ ∀ q', q' ≠ q → Bad P Z bs q' → (Z.st.pend.entry q').op = 0 := by
  rw [isoAt_iff_bad_zero]
  constructor
  · intro h q' hne hb
    have h1 := h q' ((bad_setOp_iff (Z := Z) (q := q) (A := 0) P q').2 hb)
    have he : ((setOp Z q (0 : Op L)).st.pend.entry q').op = (Z.st.pend.entry q').op :=
      setOp_op_ne Z q 0 q' hne
    exact he.symm.trans h1
  · intro h q' hb
    have hb' : Bad P Z bs q' := (bad_setOp_iff (Z := Z) (q := q) (A := 0) P q').1 hb
    by_cases hne : @Eq Z.st.pend.idx q' q
    · exact setOp_op_eq Z q 0 q' hne
    · have he : ((setOp Z q (0 : Op L)).st.pend.entry q').op = (Z.st.pend.entry q').op :=
        setOp_op_ne Z q 0 q' hne
      exact he.trans (h q' hne hb')

/-- **Gate blindness (P2).** Let `q` be bad for the births `bs` and assume every other bad record of `Z`
vanishes. Then the two states `Z₀ = setOp Z q 0` (the record zero, as at a class sample) and
`Z₁ = setOp Z q A`, `A ≠ 0` (the record nonzero, as at another point of the domain) have the SAME gate
`(χ_B, g_B)` at every birth to which `q` is not assigned (in particular at every birth of `bs` for which
`q` is bad), while `IsoAt` holds at `Z₀` and fails at `Z₁`. -/
theorem gate_blind (W : I1WRun.WPar) (ω : Disorder) (o : ℤ) {bs : List Trip} (hq : Bad W.P Z bs q)
    (hoth : ∀ q', q' ≠ q → Bad W.P Z bs q' → (Z.st.pend.entry q').op = 0) (hA : A ≠ 0) :
    (∀ b : Trip, ¬ AsgPend W.P Z b.1 q →
      I1WRun.birthGate W ω o (setOp Z q A) b = I1WRun.birthGate W ω o (setOp Z q 0) b) ∧
      IsoAt W.P (setOp Z q 0) bs ∧ ¬ IsoAt W.P (setOp Z q A) bs :=
  ⟨fun b hb => by rw [birthGate_setOp W ω o b hb, birthGate_setOp W ω o b hb],
    (isoAt_setOp_zero W.P).2 hoth, not_isoAt_setOp W.P hq hA⟩

end Blind

/-! ## 4. Non-vacuity of `gate_blind` at the state level (a one-site toy state, NOT a state of the run) -/

section Toy

/-- The one-cell partition of `Λ = Fin 1`. -/
abbrev part1 : PX.Partition 1 := ⟨1, fun i => i.val, Fin.val_strictMono, rfl, rfl⟩

/-- **A toy state**: one site, one cell, no atom, no ordinary record, one pending record of grade `0` with
extent the cell and a ZERO, live origin `I_o = {0}`. -/
abbrev toyZ : GState 1 where
  st :=
    { k := 0, part := part1, isPart := fun _ => true, gate := fun _ => 1, U := 1, plus := fun _ => 0,
      aIdx := Empty, aFin := inferInstance, atom := fun e => e.elim, ord := ⟨Empty, fun e => e.elim⟩,
      pend := ⟨Unit, fun _ => ⟨⟨0, 0, 0, 0, ∅⟩, {⟨0, Nat.one_pos⟩}⟩⟩, Npos := fun _ _ => 0, Nres := fun _ _ => 0 }
  geo :=
    { oIdx := Unit, origin := fun _ => ⟨{0}, 0, false⟩, live := fun _ => true,
      wIdx := Empty, wInt := fun e => e.elim, wReq := fun e => e.elim,
      cIdx := Empty, core := fun e => e.elim, tag := fun e => e.elim, guard := fun e => e.elim }
  orig := fun _ => ()

/-- The toy birth: waiting interval `C = [5, 5]` (off `Λ`), candidate and guard `[0, 0]`. -/
def toyB : Trip := (⟨5, 5, le_rfl⟩, ⟨0, 0, le_rfl⟩, ⟨0, 0, le_rfl⟩)

/-- **The toy record is bad for the toy birth** whenever `b_0 > 0`. -/
theorem toy_bad (P : Params) (hb : 0 < P.b 0) :
    Bad P toyZ [toyB] (() : toyZ.st.pend.idx) := by
  refine ⟨hb, toyB, List.mem_singleton_self _, ⟨0, ?_⟩, ?_⟩
  · simp [toyZ, toyB, part1, Partition.phys, Partition.cell, clip]
  · rintro ⟨-, hsub⟩
    have h0 : (0 : Fin 1) ∈ clip 1 toyB.1 := hsub (by simp [GState.ori])
    simp [toyB, clip] at h0

/-- The toy record is not assigned to the toy birth. -/
theorem toy_not_asg (P : Params) : ¬ AsgPend P toyZ toyB.1 (() : toyZ.st.pend.idx) := by
  rintro ⟨-, -, hsub⟩
  have h0 : (0 : Fin 1) ∈ clip 1 toyB.1 := hsub (by simp [GState.ori])
  simp [toyB, clip] at h0

/-- **`gate_blind` is not vacuous at the state level**: at the toy state (zero origin, `b_0 > 0`), the record
with operator `0` and with operator `1` gives the same gate at the toy birth, `IsoAt` with `0`, not with `1`. -/
theorem gate_blind_toy (W : I1WRun.WPar) (ω : Disorder) (o : ℤ) (hb : 0 < W.P.b 0) :
    I1WRun.birthGate W ω o (setOp toyZ () 1) toyB = I1WRun.birthGate W ω o (setOp toyZ () 0) toyB ∧
      IsoAt W.P (setOp toyZ () 0) [toyB] ∧ ¬ IsoAt W.P (setOp toyZ () 1) [toyB] := by
  have hq := toy_bad W.P hb
  have hne : (1 : Op 1) ≠ 0 := one_ne_zero
  obtain ⟨hg, hI0, hI1⟩ := gate_blind (A := (1 : Op 1)) W ω o hq
    (fun q' h _ => absurd (Subsingleton.elim (α := Unit) q' ()) h) hne
  exact ⟨hg toyB (toy_not_asg W.P), hI0, hI1⟩

end Toy

end QPFRowPend
