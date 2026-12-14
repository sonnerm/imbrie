import imbrie.QRCSDGate
import imbrie.QRCSPar
import imbrie.QPS6eLgRRun
import imbrie.QPS6eIvF3
import imbrie.QPGateL

/-! # QRCSDStmt · the frozen crossing-domination lemma CD_s^Rel (items 3 and 6)

Log: `QR_CSD_log.md` §3, §6. Inputs: `QR_CSM_log.md` §4 (H1–H9), `QR_CSR_log.md` §4 (CD_s^Rel, E1–E7, H4-P),
`QR_CSR2_log.md` (M1, R9, Job T), `QR_ADVISOR.md` §9.

**Run parametrisation ("records zeroed or rescaled", not Φ).** The local side is the completed pass state of the
FILTERED completed run `QPS6eIv.runF` at an arbitrary sample `ω'`, mask `μ'`, history `H'` and filter family `fl`,
with the only assumption on `fl` that it zeroes or rescales pending records (`PendZR`, via `QPFRowRing.setPend`).
Instances: the identity (the unfiltered run, Type I / M12 point runs `passD`,
`passD_eq_LRun`; route C's class run `ZCg … flId`) and the ghost filter `QPS6eIv.flC` (option (e):
`ZCg … flCf`, `zCg_eq_LRun`). The witness side is the actual run's pass state (`WRun`, as in `QRCLS.wSites`).

* `CDHyp`: H1 (pad site in Λ), H2 (decoupled outward), H3 (local mask hard at the collar and outward), H4 (mask
  agreement on `Q`), H5 (pad setting: witness collar soft; pad and collar cells singleton and birthless through clock
  `t` in both runs; no straddling is then automatic), H6 (witness pad hard: the self-term crossing), the history
  relation (local births are witness births, each meeting `Q`), and the witness's `RowWit`. H7 (parity) and E1–E7 are
  proof lemmas, not hypotheses (E2 = `PadPlaceStmt` here; E1, E5, E3, E4, E6, E7 paper or removed, `QR_CSD_log.md` §3). H8 is the window in the conclusion. H9: `ω'` is arbitrary and the
  statement reads values only through `op ≠ 0` and flip parity.
* `CDCore`: the comparison at one clock. Local side: EVERY record of the local ordinary ledger of the state of clock
  `p ≤ t` (`LRunY`: words formed at passes `< p`, older records, records `relRec` released at the steps `< p`, words
  with released components: Job R's widening) booked on the pad cell, with grade under the budget, nonzero, and **no odd flip parity at any
  charged site** (parity form of `gd ≠ 0`). Charged sites: cells singleton and birthless in the local run at every
  clock `≤ t` (advisor §9 (1); Job T's variant C charges only cells singleton in the final partition). Witness side:
  a record of the witness ledger of the same clock (zero allowed), booked on the pad cell, same budget, whose
  booking, rebooked at clock `t`, dominates the local action inside the window `[lo e, hi e + 1]` non-strictly.
* **`CDRelStmt s`** (frozen).
* Satisfiability: `Toy.cdCore_sat` (premises hold for a local record and `CDCore` holds) and `Toy.not_cdCore_empty`
  (with no witness record it fails: `CDCore` is not a tautology).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCSD

open MBL ImbrieModel PX PX.PW PX.RS I1OpRun QPRun QPT1Def QPT1Price QPRLT1
  QUZ QPConstEx QXFinal3 QPT2Cat QPT2Cover QPT2Code QPRLT2 QRCSPar
open Finset

variable {L : ℕ}

/-! ## 1. Filters that zero or rescale pending records -/

/-- **A filter family that only zeroes or rescales pending records** (every other field unchanged). -/
def PendZR (fl : ℕ → GState L → GState L) : Prop :=
  ∀ k (Z : GState L), ∃ c : Z.st.pend.idx → ℂ,
    fl k Z = QPFRowRing.setPend Z fun q => c q • (Z.st.pend.entry q).op

/-! ## 2. The local (filtered) run and the witness run -/

/-- **The local run**: the completed pass state at clock `k` of the filtered completed run at sample `ω'`, mask
`μ'`, history `H'`, filter `fl`, parameters of `(F, par', γ)`. -/
abbrev LRun (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool)
    (H' : I1Hist.Hist) (fl : ℕ → GState L → GState L) (k : ℕ) : GState L :=
  FC.wPassC par' (WT F par' γ ω') (QPS6eIv.runF par' (WT F par' γ ω') (F.D L) ω' 0
    (FC.fstartY (WT F par' γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' fl k)

/-- **The witness run**: the actual run's completed pass state at clock `k` (the state of `QRCLS.wSites`). -/
abbrev WRun (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool)
    (H : I1Hist.Hist) (k : ℕ) : GState L :=
  FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)

/-- **Instance: the Type I / M12 point run** (`QUGCdStmt.passD` at the rule `F.D L`) is the local run at the
identity filter. -/
theorem passD_eq_LRun (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (t : ℕ) :
    QUGCdStmt.passD F par' γ L e r (F.D L) y t =
      LRun F par' γ L (ofBox e y) (maskL e r) (decH r.1) (fun _ => id) t := by
  simp only [LRun, QPS6eLgR.runF_id_eq]
  rfl

/-- **Instance: the class run at any filter family** (`QRD3B.ZCg … fl`) is the local run at the class sample, mask
and history, at the filter `fl L ω e c` (given `T.ϑ = T.fp.ϑ`, so that `wpar = WT`). -/
theorem zCg_eq_LRun {T : T2Par} {F : RuleFam} {γ : ℝ} (hϑ : T.ϑ = T.fp.ϑ) (fl : QRD3B.FlFam) (L : ℕ)
    (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (c : T2Class) (k : ℕ) :
    QRD3B.ZCg T F γ fl L ω j i c k =
      LRun F T.fp γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (fl L ω (key F γ ω L j i) c) k := by
  simp only [QRD3B.ZCg, QPS6eIv.R2F, LRun, QPGateL.wpar_eq hϑ]

/-! ## 3. The comparison at one pass -/

/-- The booking `bk` of a record of `Z` contains the pad site of side `s` (physically). -/
def PadIn (s : Side) (e : CD.Key) (Z : GState L) (bk : Finset (Fin Z.st.part.n)) : Prop :=
  ∃ z ∈ Z.st.part.phys bk, (z.val : ℤ) = padS s e

/-- The cell of `x` is a singleton never produced by a strong step (birthless) at the state `Z`. -/
def FreeAt (Z : GState L) (x : Fin L) : Prop := Z.st.isPart (Z.st.part.cellOf x) = false

/-- The sites of the cells of `Zk` meeting `S` (a physical booking `S` rebooked at a later state `Zk`). -/
def reachAt (Zk : GState L) (S : Finset (Fin L)) : Finset (Fin L) := Zk.st.part.phys (Zk.st.part.meeting S)

/-- **The comparison at one clock.** `Zl`: the local state whose ledger is compared; `Zw p'` (`p' ≤ T`): the witness
states whose ledgers may supply the dominating record (a witness record of clock `p' ≤ T` within the budget is
promoted by the pass of clock `T`); `Zwk`: the witness state at which reach is measured (rebooking); `Ch`: the
charged sites; `Gok`: the budget on grades. -/
def CDCore (s : Side) (e : CD.Key) (Zl : GState L) (Zw : ℕ → GState L) (T : ℕ) (Zwk : GState L)
    (Ch : Fin L → Prop) (Gok : ℕ → Prop) : Prop :=
  ∀ g : Zl.st.ord.idx, PadIn s e Zl (Zl.st.ord.entry g).book → Gok (Zl.st.ord.entry g).grade →
    (Zl.st.ord.entry g).op ≠ 0 → (∀ x, Ch x → ¬ ParAt x true (Zl.st.ord.entry g).op) →
    ∃ p' ≤ T, ∃ h : (Zw p').st.ord.idx, PadIn s e (Zw p') ((Zw p').st.ord.entry h).book ∧
      Gok ((Zw p').st.ord.entry h).grade ∧
      MFI.SupportedOn (univ.filter fun z : Fin L => ¬ InWin s e (z.val : ℤ) ∨
          ∃ w ∈ reachAt Zwk ((Zw p').st.part.phys ((Zw p').st.ord.entry h).book),
            dS s e (z.val : ℤ) ≤ dS s e (w.val : ℤ))
        (Zl.st.ord.entry g).op

/-! ## 4. The hypotheses -/

/-- **The hypothesis list of CD_s^Rel** (H1–H6 and the run relation; `QR_CSM_log.md` §4, `QR_CSR_log.md` §4), for
the pad setting of side `s` up to clock `t`. -/
structure CDHyp (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (ω : Disorder)
    (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : I1Hist.Hist)
    (fl : ℕ → GState L → GState L) (t : ℕ) : Prop where
  /-- the witness is a row witness of the key (some row key) -/
  wit : ∃ r : RowKey, RowWit F par' γ L e r ω H μ j
  /-- H1: the pad site lies in `Λ = [0, L)` -/
  h1 : 0 ≤ padS s e ∧ padS s e < L
  /-- H2: every site outward of the collar is decoupled in the local sample -/
  h2 : ∀ z : Fin L, dS s e (z.val : ℤ) < 0 → QUSup.Dec ω' 0 z
  /-- H3: the local mask is hard at the collar and outward -/
  h3 : ∀ z : ℤ, dS s e z ≤ 0 → μ' z = true
  /-- H4: the masks agree on `Q` -/
  h4 : ∀ z ∈ Qu e, μ' z = μ z
  /-- H5: the witness collar is soft -/
  h5soft : μ (colS s e) = false
  /-- H5: the pad and collar cells are singleton and birthless at every clock `≤ t`, in both runs -/
  h5cell : ∀ z : Fin L, ((z.val : ℤ) = padS s e ∨ (z.val : ℤ) = colS s e) → ∀ k ≤ t,
    FreeAt (LRun F par' γ L ω' μ' H' fl k) z ∧ FreeAt (WRun F par' γ L ω μ H k) z
  /-- H6: the witness pad site is hard (its self-term is the crossing connector) -/
  h6 : μ (padS s e) = true
  /-- local births are witness births -/
  hist : ∀ k, ∀ b ∈ birthsAt H' k, b ∈ birthsAt H k
  /-- local births meet `Q` -/
  histQ : ∀ k, ∀ b ∈ birthsAt H' k, b.2.2.lo ≤ CD.hi e ∧ CD.lo e + 1 ≤ b.2.2.hi
  /-- witness births meeting `Q` are local births -/
  histW : ∀ k, ∀ b ∈ birthsAt H k, (b.2.2.lo ≤ CD.hi e ∧ CD.lo e + 1 ≤ b.2.2.hi) → b ∈ birthsAt H' k

/-! ## 5. The frozen statement -/

/-- The local run's state at clock `p` (the state the pass of clock `p` acts on: its ledger holds the carried
records of earlier passes AND the records released at the step of clock `p − 1`). -/
abbrev LRunY (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool)
    (H' : I1Hist.Hist) (fl : ℕ → GState L → GState L) (p : ℕ) : GState L :=
  (QPS6eIv.runF par' (WT F par' γ ω') (F.D L) ω' 0
    (FC.fstartY (WT F par' γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' fl p).Y

/-- The witness run's state at clock `p`. -/
abbrev WRunY (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool)
    (H : I1Hist.Hist) (p : ℕ) : GState L :=
  (runT F par' γ L ω μ H p).Y

/-- **CD_s^Rel (FROZEN).** In the pad setting of side `s` up to clock `t ≤ j` (`CDHyp`), at every clock `p ≤ t`
(the ledger of the state the pass of clock `p` acts on: records formed at passes `< p`, carried, and records
released at the steps `< p`; every non-start atom of clock `t` is the promotion of such a record at some `p ≤ t`),
with the budget of clock `t` (grade `< (F.P γ).a (t + 1) = a_{t+2}`) and parity charged at the local sites that are
singleton and birthless at every clock `≤ t`: every nonzero local ordinary-ledger record booked on the pad cell, with
no odd parity at a charged site, has a witness record of some clock `p' ≤ t`, booked on the pad cell, within the budget
(zero allowed; at `p = 0` the local start records are matched by witness words formed at later passes), whose booking, rebooked at the pass state of clock `t`, dominates its action in the window
`[lo e, hi e + 1]` (non-strict). The local run is filtered by any `fl` that zeroes or rescales pending records. -/
def CDRelStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ) (ω' : Disorder)
    (μ' : ℤ → Bool) (H' : I1Hist.Hist) (fl : ℕ → GState L → GState L) (t p : ℕ),
    PendZR fl → 1 ≤ t → t ≤ j → p ≤ t → CDHyp s F par' γ L e ω μ H j ω' μ' H' fl t →
    CDCore s e (LRunY F par' γ L ω' μ' H' fl p) (WRunY F par' γ L ω μ H) t (WRun F par' γ L ω μ H t)
      (fun x => ∀ k ≤ t, FreeAt (LRun F par' γ L ω' μ' H' fl k) x) (fun g => g < (F.P γ).a (t + 1))

/-! ## 6. Proof lemma stated here: E2 (pad placement) -/

/-- **E2 (pad placement, OPEN; definition + Lean collar).** In the pad setting up to clock `t`, every pending
record of the local run at a clock `k < t` whose origin interval lies in the collar `C_ν` of a local birth `ν` of
clock `k` (the premise of `sRet`/`AsgPend`) has its origin at inward distance `≥ 1 + 8 a_{k+1}` (`8 (F.P γ).a k`)
from the collar of side `s`. -/
def PadPlaceStmt (s : Side) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (j : ℕ) (ω' : Disorder)
    (μ' : ℤ → Bool) (H' : I1Hist.Hist) (fl : ℕ → GState L → GState L) (t : ℕ),
    PendZR fl → 1 ≤ t → t ≤ j → CDHyp s F par' γ L e ω μ H j ω' μ' H' fl t →
    ∀ k < t, ∀ b ∈ birthsAt H' k, ∀ q : (LRun F par' γ L ω' μ' H' fl k).st.pend.idx,
      ((LRun F par' γ L ω' μ' H' fl k).ori q).I ⊆ clip L b.1 →
      ∀ z ∈ ((LRun F par' γ L ω' μ' H' fl k).ori q).I, 1 + 8 * ((F.P γ).a k : ℤ) ≤ dS s e (z.val : ℤ)

/-! ## 7. Satisfiability witness for the comparison -/

namespace Toy

/-- `σᶻ` at site `1` of two sites. -/
def zOp : Op 2 := Matrix.diagonal fun u => if u 1 = 0 then 1 else -1

/-- A two-site state, singleton birthless cells, one ordinary record `σᶻ₁` (grade 1) per index of `ι`, booked
on `bk`. -/
def st (ι : Type) (bk : Finset (Fin 2)) : State 2 where
  k := 0
  part := Partition.single 2
  isPart := fun _ => false
  gate := fun _ => 1
  U := 1
  plus := 0
  aIdx := Empty
  aFin := inferInstance
  atom := fun a => a.elim
  ord := ⟨ι, fun _ => ⟨zOp, 1, 0, 1, bk⟩⟩
  pend := ⟨Empty, fun q => q.elim⟩
  Npos := fun _ _ => 0
  Nres := fun _ _ => 0

def gs (ι : Type) (bk : Finset (Fin 2)) : GState 2 := ⟨st ι bk, Geo.empty 2, fun q => q.elim⟩

/-- The key `(0, 1, 1)`: `lo = hi = 1`; side `L`: pad site `0`, collar `1`, window `[1, 2]`. -/
def e0 : CD.Key := (0, 1, 1)

theorem zOp_ne : zOp ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  simp [zOp] at this

theorem zOp_noOdd (x : Fin 2) : ¬ ParAt x true zOp := by
  intro h
  have := (h (fun _ => 0) (fun _ => 0) (by simp [zOp])).2 rfl
  exact this rfl

theorem padIn_univ (ι : Type) : PadIn .L e0 (gs ι univ) univ :=
  ⟨0, (Partition.mem_phys _).2 (mem_univ _), by simp [padS, e0, CD.lo]⟩

theorem supp_univ {A : Op 2} : MFI.SupportedOn (univ : Finset (Fin 2)) A := fun j hj => absurd (mem_univ j) hj

/-- **Satisfiability witness.** A local record satisfies every premise of `CDCore` (booked on the pad cell, in budget,
nonzero, no odd parity at any site, every site charged), and `CDCore` holds. -/
theorem cdCore_sat :
    (∃ g : (gs Unit univ).st.ord.idx, PadIn .L e0 (gs Unit univ) ((gs Unit univ).st.ord.entry g).book ∧
      ((gs Unit univ).st.ord.entry g).grade < 2 ∧ ((gs Unit univ).st.ord.entry g).op ≠ 0 ∧
      ∀ x, (∀ k ≤ 1, FreeAt (gs Unit univ) x) → ¬ ParAt x true ((gs Unit univ).st.ord.entry g).op) ∧
    CDCore .L e0 (gs Unit univ) (fun _ => gs Unit univ) 0 (gs Unit univ)
      (fun x => ∀ k ≤ 1, FreeAt (gs Unit univ) x) (fun g => g < 2) := by
  refine ⟨⟨(), padIn_univ Unit, by decide, zOp_ne, fun x _ => zOp_noOdd x⟩, ?_⟩
  intro g _ _ _ _
  refine ⟨0, le_rfl, (), padIn_univ Unit, by show (1 : ℕ) < 2; decide, ?_⟩
  have hU : (univ.filter fun z : Fin 2 => ¬ InWin .L e0 (z.val : ℤ) ∨
      ∃ w ∈ reachAt (gs Unit univ) ((gs Unit univ).st.part.phys ((gs Unit univ).st.ord.entry ()).book),
        dS .L e0 (z.val : ℤ) ≤ dS .L e0 (w.val : ℤ)) = univ := by
    apply Finset.eq_univ_of_forall
    intro z
    refine Finset.mem_filter.2 ⟨mem_univ _, Or.inr ⟨z, ?_, le_rfl⟩⟩
    unfold reachAt
    exact Partition.subset_phys_meeting _ _ ((Partition.mem_phys _).2 (mem_univ _))
  rw [hU]
  exact supp_univ

/-- **Not a tautology**: with an empty witness ledger the same local record violates `CDCore`. -/
theorem not_cdCore_empty :
    ¬ CDCore .L e0 (gs Unit univ) (fun _ => gs Empty univ) 0 (gs Empty univ)
      (fun x => ∀ k ≤ 1, FreeAt (gs Unit univ) x) (fun g => g < 2) := by
  intro h
  obtain ⟨_, _, hw, -⟩ := h () (padIn_univ Unit) (by show (1 : ℕ) < 2; decide) zOp_ne (fun x _ => zOp_noOdd x)
  exact hw.elim

end Toy

end QRCSD
