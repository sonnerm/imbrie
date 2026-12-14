import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT2CatDef
import imbrie.QRCSDKey
import imbrie.QRCSDStmtBG
import imbrie.QRCSPar
import imbrie.QXFinal3

/-! # QRCDTgt · the consumer-exact CD target of the collar strip (FROZEN statements)

Log: `QR_CDTGT_log.md`. Advisor answer 16 (2) (`QR_ADVISOR.md` §16), Michael's go (2026-12-10).

The soft/free/hard clauses `h5*`, `h6` of the old bundles (`CDHypRt`, `CDPadCoarseHypTt`, `CDHypHardColt`) were
inherited from `t = 1` as hypotheses but are a case distinction. Here:

* **`CDTgtWStmt s F par' γ loc`** (FROZEN; OPEN; the primary target): hypotheses = only what the gate (b) context
  gives (`CDTgtHyp`: `wit`, h1–h4, `hist`/`histQ`/`histW` at clocks `k ≤ t`; `t ≤ j`, `1 ≤ t`, `p ≤ t`, `LocLegal`,
  `PendZR`, `KeyBdK`, the family's `FC.LegalRunHyp`, and the link `HLink ∨ HLinkCell` at `WRun … t`).
  Conclusion `CDCoreW`: the local record compared with the strip's own witness set `WSet`, budget `a (t + 2)`,
  charged set as it stands (local sites free in the local pass state at every clock `≤ t`).
* **Proof cases** (`CDCaseStmt` with a case datum, each FROZEN; OPEN):
  - `SoftFreeCaseStmt` (`SoftFreeD`: witness collar soft, witness pad hard, collar free locally and in the
    witness, pad free locally, at every clock `≤ t`): the old `CDRelBGtStmt` route.
  - `HardColD` (witness collar hard, collar free locally and in the witness at every clock `≤ t`; pad soft or
    hard): U3 without `h6`.
* **Exclusions / run facts** (FROZEN; OPEN):
  - `SoftPadColVoidStmt` (witness pad and collar soft, collar free in the witness at every clock `≤ t`: no link),
    via the run invariant `CutInv` (`QR_U1_log.md` §4): per operation `CutStartStmt`, `CutPassStmt`,
    `CutStepStmt`; `CutRunStmt`; state level `NotLinkCutStmt`.
  - `GuardLenStmt` (every witness guard has `≥ 2` sites in `ℤ`).
* **`CoreBridgeWStmt`** (FROZEN; OPEN, `QR_CSD_log.md` §6): `CDCoreW` of the local point instance at every `p ≤ t`
  gives the leaf's `SupportedOn`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QRCSD

open ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun QPRun QPT1Def QPT1Price QPRLT1 QRCSPar QXFinal3 QPT2Cat

variable {L : ℕ}

namespace Tgt

open _root_.QRCSD.KeyB

/-! ## 1. The gate-derived hypotheses -/

/-- **The gate-derived hypotheses of the target (FROZEN).** Exactly the clauses of `CDHypRt` that the gate (b)
context gives (`QR_CSDBUNDLE_log.md`, `QR_CSDHISTKEY_log.md`): no `h5*`, no `h6`. -/
structure CDTgtHyp (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (ω : Disorder)
    (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : I1Hist.Hist) (t : ℕ) :
    Prop where
  wit : ∃ r : RowKey, RowWit F par' γ L e r ω H μ j
  h1 : 0 ≤ padS s e ∧ padS s e < L
  h2 : ∀ z : Fin L, dS s e (z.val : ℤ) < 0 → QUSup.Dec ω' 0 z
  h3 : ∀ z : ℤ, dS s e z ≤ 0 → μ' z = true
  h4 : ∀ z ∈ Qu e, μ' z = μ z
  hist : ∀ k ≤ t, ∀ b ∈ birthsAt H' k, b ∈ birthsAt H k
  histQ : ∀ k ≤ t, ∀ b ∈ birthsAt H' k, b.2.2.lo ≤ CD.hi e ∧ CD.lo e + 1 ≤ b.2.2.hi
  histW : ∀ k ≤ t, ∀ b ∈ birthsAt H k, (b.2.2.lo ≤ CD.hi e ∧ CD.lo e + 1 ≤ b.2.2.hi) → b ∈ birthsAt H' k

/-- The witness link of the target: an atom crossing the collar, or the collar cell reaching `dS ≥ 1`. -/
abbrev LinkW (s : Side) (e : CD.Key) (Z : GState L) : Prop := HLink s e Z ∨ HLinkCell s e Z

/-- The conclusion of every CD statement of the strip at the local run family `loc`: `CDCore` at clock `p`,
budget `a (t + 2)`, charged sites = local sites free in the local pass state at every clock `≤ t`. -/
abbrev CDConcl (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (loc : LocFam F par' γ) (L : ℕ)
    (e : CD.Key) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (ω' : Disorder) (μ' : ℤ → Bool)
    (H' : I1Hist.Hist) (fl : ℕ → GState L → GState L) (t p : ℕ) : Prop :=
  CDCore s e ((loc L ω' μ' H' fl).Y p) (WRunY F par' γ L ω μ H) t (WRun F par' γ L ω μ H t)
    (fun x => ∀ k ≤ t, FreeAt ((loc L ω' μ' H' fl).pass k) x) (fun g => g < (F.P γ).a (t + 2))

/-! ## 3. The proof cases (FROZEN; OPEN) -/

/-- A case datum: a predicate on the witness, the local data and the clock. -/
abbrev CaseD (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Type 1 :=
  ∀ (L : ℕ) (e : CD.Key) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (ω' : Disorder) (μ' : ℤ → Bool)
    (H' : I1Hist.Hist) (fl : ℕ → GState L → GState L) (t : ℕ), Prop

/-- The trivial case datum. -/
def TrueD (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : CaseD F par' γ := fun _ _ _ _ _ _ _ _ _ _ => True

/-- **The target under a case datum `D`** (the target's hypotheses plus `D`). -/
def CDCaseStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (loc : LocFam F par' γ)
    (D : CaseD F par' γ) : Prop :=
  ∀ {C θ0 β' : ℝ} {K : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K →
    ∀ (L : ℕ) (e : CD.Key) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ) (ω' : Disorder)
      (μ' : ℤ → Bool) (H' : I1Hist.Hist) (fl : ℕ → GState L → GState L) (t p : ℕ),
      PendZR fl → 1 ≤ t → t ≤ j → p ≤ t → KeyBdK L e →
      CDTgtHyp s F par' γ L e ω μ H j ω' μ' H' t → LocLegal F par' γ L ω' μ' H' t →
      LinkW s e (WRun F par' γ L ω μ H t) →
      D L e ω μ H ω' μ' H' fl t →
      CDConcl s F par' γ loc L e ω μ H ω' μ' H' fl t p

/-- **SoftFree datum**: witness collar soft, witness pad hard, collar free in the local pass state and in the
witness at every clock `≤ t`, pad free in the local pass state at every clock `≤ t` (= the `h5*`, `h6` of
`CDHypRGt`). -/
def SoftFreeD (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (loc : LocFam F par' γ) :
    CaseD F par' γ :=
  fun L e ω μ H ω' μ' H' fl t =>
    μ (colS s e) = false ∧ μ (padS s e) = true ∧
    (∀ z : Fin L, (z.val : ℤ) = padS s e → ∀ k ≤ t, FreeAt ((loc L ω' μ' H' fl).pass k) z) ∧
    (∀ z : Fin L, (z.val : ℤ) = colS s e → ∀ k ≤ t,
      FreeAt ((loc L ω' μ' H' fl).pass k) z ∧ FreeAt (WRun F par' γ L ω μ H k) z)

/-- **HardCol datum**: witness collar hard, collar free in the local pass state and in the witness at every clock
`≤ t`. Nothing on the pad (U3 without `h6`; soft pad, hard free collar included). -/
def HardColD (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (loc : LocFam F par' γ) :
    CaseD F par' γ :=
  fun L e ω μ H ω' μ' H' fl t =>
    μ (colS s e) = true ∧
    (∀ z : Fin L, (z.val : ℤ) = colS s e → ∀ k ≤ t,
      FreeAt ((loc L ω' μ' H' fl).pass k) z ∧ FreeAt (WRun F par' γ L ω μ H k) z)

/-- **CD, soft-free case (FROZEN; OPEN).** Implied by the old `CDRelBGtStmt` (to be proved). -/
def SoftFreeCaseStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (loc : LocFam F par' γ) : Prop :=
  CDCaseStmt s F par' γ loc (SoftFreeD s F par' γ loc)

/-! ## 5. Witness guards have two sites (FROZEN; OPEN) -/

/-- **Every witness guard has `≥ 2` sites in `ℤ` (FROZEN; OPEN).** Paper: `B ⊇ preimage(C, collar)`
(`GF.collar_sub_B`), `collar = ⌈K₀ a_{k+1}⌉ ≥ 1` (`K0_ge`, `a_pos`), so `B.lo < C.lo ≤ C.hi < B.hi`, and
`B ⊆ S`. -/
def GuardLenStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ),
    RowWit F par' γ L e r ω H μ j →
    ∀ i, ∀ b ∈ birthsAt H i, b.2.2.lo + 1 ≤ b.2.2.hi

/-! ## 6. The soft-pad exclusion: the cut invariant (FROZEN; OPEN) -/

/-- Pad and collar sites inside `Λ`. -/
def PadColIn (L : ℕ) (s : Side) (e : CD.Key) : Prop :=
  0 ≤ padS s e ∧ padS s e < L ∧ 0 ≤ colS s e ∧ colS s e < L

/-- The witness mask is soft at the pad and at the collar. -/
def SoftCut (s : Side) (e : CD.Key) (μ : ℤ → Bool) : Prop := μ (padS s e) = false ∧ μ (colS s e) = false

/-- The collar cell is free at the state `Z`. -/
def ColFree (s : Side) (e : CD.Key) (Z : GState L) : Prop :=
  ∀ z : Fin L, (z.val : ℤ) = colS s e → FreeAt Z z

/-- A set of sites lies on one side of the cut between pad (`dS ≤ −1`) and collar (`dS ≥ 0`). -/
def OneSide (s : Side) (e : CD.Key) (S : Finset (Fin L)) : Prop :=
  (∀ z ∈ S, dS s e (z.val : ℤ) ≤ -1) ∨ (∀ z ∈ S, 0 ≤ dS s e (z.val : ℤ))

/-- A set of sites does not straddle the collar (bare atoms: `{c−1, c}` and `{c, c+1}` allowed). -/
def NoStr (s : Side) (e : CD.Key) (S : Finset (Fin L)) : Prop :=
  (∀ z ∈ S, dS s e (z.val : ℤ) ≤ 0) ∨ (∀ z ∈ S, 0 ≤ dS s e (z.val : ℤ))

/-- **The cut invariant at one state (FROZEN)** (`QR_U1_log.md` §4): ordinary bookings and positive-atom bookings
are one-sided, non-table atom bookings do not straddle the collar, a pending base is one-sided or its origin
contains the collar. Physical sites throughout. -/
structure CutInv (s : Side) (e : CD.Key) (Z : GState L) : Prop where
  ord : ∀ i, OneSide s e (Z.st.part.phys (Z.st.ord.entry i).book)
  pos : ∀ a, (Z.st.atom a).IsPos → OneSide s e (Z.st.part.phys (Z.st.atom a).book)
  nt : ∀ a, ¬ (Z.st.atom a).IsTable → NoStr s e (Z.st.part.phys (Z.st.atom a).book)
  pend : ∀ q, OneSide s e (Z.st.part.phys (Z.st.pend.entry q).base) ∨
    ∃ x ∈ (Z.ori q).I, (x.val : ℤ) = colS s e

/-- **START (FROZEN; OPEN).** At a row witness under `FC.LegalRunHyp`, with a soft pad and a soft collar inside
`Λ`, the witness start state satisfies `CutInv` (roster: regular/diagonal/tail visits all hard; pending visits
contain at most their seed's soft leaf, which lies in the origin). -/
def CutStartStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ {C θ0 β' : ℝ} {K : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K →
    ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ),
      RowWit F par' γ L e r ω H μ j → SoftCut s e μ → PadColIn L s e →
      CutInv s e (runT F par' γ L ω μ H 0).Y

/-- **PASS (FROZEN; OPEN).** The completed pass of clock `k` keeps `CutInv` while the collar cell is free
(cell sharing cannot cross a singleton collar cell; Q-words inherit a crossing seed's origin). -/
def CutPassStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ {C θ0 β' : ℝ} {K : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K →
    ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ),
      RowWit F par' γ L e r ω H μ j → SoftCut s e μ → PadColIn L s e →
      ∀ k, CutInv s e (runT F par' γ L ω μ H k).Y → ColFree s e (WRun F par' γ L ω μ H k) →
        CutInv s e (WRun F par' γ L ω μ H k)

/-- **STEP (FROZEN; OPEN).** The strong step of clock `k` keeps `CutInv` while the collar cell is free before and
after it (rebooking keeps one-sidedness; a released record crosses only if its origin contains the collar, and
release (`I ⊆ C ⊆ S`) then puts the collar into a stored cell). -/
def CutStepStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ {C θ0 β' : ℝ} {K : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K →
    ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ),
      RowWit F par' γ L e r ω H μ j → SoftCut s e μ → PadColIn L s e →
      ∀ k, CutInv s e (WRun F par' γ L ω μ H k) → ColFree s e (WRun F par' γ L ω μ H k) →
        ColFree s e (WRun F par' γ L ω μ H (k + 1)) → CutInv s e (runT F par' γ L ω μ H (k + 1)).Y

/-- **The run invariant (FROZEN; from the three operations).** -/
def CutRunStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ {C θ0 β' : ℝ} {K : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K →
    ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ),
      RowWit F par' γ L e r ω H μ j → SoftCut s e μ → PadColIn L s e →
      ∀ t, (∀ k ≤ t, ColFree s e (WRun F par' γ L ω μ H k)) →
        CutInv s e (runT F par' γ L ω μ H t).Y ∧ CutInv s e (WRun F par' γ L ω μ H t)

/-- **No link at a cut state (FROZEN; OPEN, state level).** At a row witness, a free collar cell inside `Λ` and
`CutInv` exclude both `HLink` and `HLinkCell` at `WRun … t`. -/
def NotLinkCutStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ),
    RowWit F par' γ L e r ω H μ j → PadColIn L s e → ∀ t,
      CutInv s e (WRun F par' γ L ω μ H t) → ColFree s e (WRun F par' γ L ω μ H t) →
      ¬ HLink s e (WRun F par' γ L ω μ H t) ∧ ¬ HLinkCell s e (WRun F par' γ L ω μ H t)

/-- **The soft-pad exclusion (FROZEN; OPEN; `QR_U1_log.md` verdict (a), 80%).** Witness pad and collar soft,
collar free in the witness at every clock `≤ t`: no witness link at `WRun … t`. With `LinkOfBirth` at a gate (b)
pad birth this makes the configuration void. -/
def SoftPadColVoidStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ {C θ0 β' : ℝ} {K : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K →
    ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ),
      RowWit F par' γ L e r ω H μ j → SoftCut s e μ → PadColIn L s e →
      ∀ t, (∀ k ≤ t, ColFree s e (WRun F par' γ L ω μ H k)) → ¬ LinkW s e (WRun F par' γ L ω μ H t)

/-! ## 9. PRIMARY target: the witness side is the strip's own witness set (FROZEN; OPEN)

Main session 2026-12-10 after `QR_CDBRIDGE_log.md` (M1–M3: `CDCore`'s witness record need not be an atom assigned
to `B_τ`, so its reach need not lie in `wSites`). The primary conclusion `CDCoreW` compares the local record with
`W = wSites (WRun … t) (runT … t).F B` itself — the set gate (b) reads — so the bridge needs no witness-side work. -/

/-- A ledger record of `Z` is assigned to the interval `B`: its physical booking meets `clip L B`. -/
def RecAsg (Z : GState L) (B : PP.Iv) (g : Z.st.ord.idx) : Prop :=
  ∃ z ∈ Z.st.part.phys (Z.st.ord.entry g).book, z ∈ clip L B

/-- **The comparison with the strip's witness set.** Every nonzero local record of `Zl` booked on the pad cell,
assigned to `B`, under the budget, with no odd parity at a charged site, acts inside `DomSet W ∪ ExtSet`. -/
def CDCoreW (s : Side) (e : CD.Key) (Zl : GState L) (W : Finset (Fin L)) (B : PP.Iv) (Ch : Fin L → Prop)
    (Gok : ℕ → Prop) : Prop :=
  ∀ g : Zl.st.ord.idx, PadIn s e Zl (Zl.st.ord.entry g).book → RecAsg Zl B g → Gok (Zl.st.ord.entry g).grade →
    (Zl.st.ord.entry g).op ≠ 0 → (∀ x, Ch x → ¬ ParAt x true (Zl.st.ord.entry g).op) →
    MFI.SupportedOn (DomSet s e W ∪ ExtSet s e) (Zl.st.ord.entry g).op

/-- The witness set of `B` at clock `t` (`QRCLS.wSites` of the witness pass state, register of clock `t`). -/
abbrev WSet (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool)
    (H : I1Hist.Hist) (t : ℕ) (B : PP.Iv) : Finset (Fin L) :=
  QRCLS.wSites (WRun F par' γ L ω μ H t) (runT F par' γ L ω μ H t).F B

/-- A conclusion family with the birth interval `B`. -/
abbrev ConclFB (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Type 1 :=
  ∀ (L : ℕ) (e : CD.Key) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (ω' : Disorder) (μ' : ℤ → Bool)
    (H' : I1Hist.Hist) (fl : ℕ → GState L → GState L) (t p : ℕ) (B : PP.Iv), Prop

/-- The primary conclusion at the local family `loc`. -/
abbrev CDConclW (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (loc : LocFam F par' γ) :
    ConclFB F par' γ :=
  fun L e ω μ H ω' μ' H' fl t p B =>
    CDCoreW s e ((loc L ω' μ' H' fl).Y p) (WSet F par' γ L ω μ H t B) B
      (fun x => ∀ k ≤ t, FreeAt ((loc L ω' μ' H' fl).pass k) x) (fun g => g < (F.P γ).a (t + 2))

/-- **The target's hypotheses, a pad birth `B` of the local history at clock `t`, and a case datum `D` ⇒ `Q`.**
The birth data are what gate (b) gives: `B = tB τ` for `τ` a birth of `decH r.1` at clock `t`, `padBeyond`, and a
nonempty clip (from the assigned non-table atom, `clipB_nonempty`). -/
def CDCaseBStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (Q : ConclFB F par' γ)
    (D : CaseD F par' γ) : Prop :=
  ∀ {C θ0 β' : ℝ} {K : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K →
    ∀ (L : ℕ) (e : CD.Key) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ) (ω' : Disorder)
      (μ' : ℤ → Bool) (H' : I1Hist.Hist) (fl : ℕ → GState L → GState L) (t p : ℕ) (B : PP.Iv),
      PendZR fl → 1 ≤ t → t ≤ j → p ≤ t → KeyBdK L e →
      CDTgtHyp s F par' γ L e ω μ H j ω' μ' H' t → LocLegal F par' γ L ω' μ' H' t →
      LinkW s e (WRun F par' γ L ω μ H t) →
      (∃ b ∈ birthsAt H' t, b.2.1 = B) → padBeyond s e B → (clip L B).Nonempty →
      D L e ω μ H ω' μ' H' fl t →
      Q L e ω μ H ω' μ' H' fl t p B

/-- **THE PRIMARY CONSUMER-EXACT TARGET (FROZEN; OPEN).** `CDCaseBStmt` with the trivial datum and the
`wSites` conclusion `CDConclW`. -/
def CDTgtWStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (loc : LocFam F par' γ) : Prop :=
  CDCaseBStmt s F par' γ (CDConclW s F par' γ loc) (TrueD F par' γ)

/-- The hard-collar proof case of the primary target (FROZEN; OPEN). -/
def HardColCaseWStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (loc : LocFam F par' γ) : Prop :=
  CDCaseBStmt s F par' γ (CDConclW s F par' γ loc) (HardColD s F par' γ loc)

section BridgeW
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **The bridge for the primary target (FROZEN; OPEN).** At a gate (b) pad birth, `CDCoreW` of the local point
instance at every `p ≤ t` (with `B = tB τ`) gives the `hreach` input of gate (b) (`CDRelAtomPt`'s body) for the
assigned non-table local ATOM `i` of `passD t`. Residual content (no witness side left): local provenance (an atom
of `passD t` is a start atom or the promotion of a record of `LRunY p`, `p ≤ t`) and `Tall` carry spread within
cells; atoms assigned to `B` but not booked on the pad (`QR_CDBRIDGE_log.md` M3(i): act outward, `ExtSet`);
zero/odd-parity records (E1); bare/start atoms. -/
def CoreBridgeWStmt (s : Side) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → KeyBdK L e →
    ∀ y : coords e → ℝ, QRCSP.PtD (F3g Crec P q) par' γ L e r y →
    ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        padBeyond s e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        (∀ p ≤ t, CDCoreW s e (LRunY (F3g Crec P q) par' γ L (ofBox e y) (maskL e r) (decH r.1) (fun _ => id) p)
          (WSet (F3g Crec P q) par' γ L ω μ H t (tB τ)) (tB τ)
          (fun x => ∀ k ≤ t, FreeAt (LRun (F3g Crec P q) par' γ L (ofBox e y) (maskL e r) (decH r.1)
            (fun _ => id) k) x) (fun g => g < ((F3g Crec P q).P γ).a (t + 2))) →
        MFI.SupportedOn (((DomSet s e (QRCLS.wSites (FC.wPassC par' (WT (F3g Crec P q) par' γ ω)
              (runT (F3g Crec P q) par' γ L ω μ H t)) (runT (F3g Crec P q) par' γ L ω μ H t).F (tB τ)) ∪
              ExtSet s e) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

end BridgeW

end Tgt

end QRCSD
