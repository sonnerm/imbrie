import imbrie.QFEcFrzChk
import imbrie.I1OpStep
import imbrie.I1QNat
import imbrie.I1RLDefs
import imbrie.QFEgNeed
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPDRA2Ext
import imbrie.QPFRow
import imbrie.QPFRowGenEnd
import imbrie.QPFRowRad
import imbrie.QPGeoFzRows
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM12N
import imbrie.QUNearDef
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QFEgEnd · round four, geo's end of the FROZEN two-sample engine: W4 and W6 from `QFEcFrz.Eng`

QA workflow, round four, lead `enggeo` (Fable), PLAN call. New file; no existing file edited. The engine
statement is `QFEcFrz.Eng` (frozen by the `engcore` lead; canonical additive ledger `QFEcFrz.ledC`). This file
states, in Lean, every step from that statement to the two fields of `QFGeoAuditR3Top.RowLeafP` that geo's
end owns (W6 `QPFRowRad.FrozenGR`, W4 `QRRA.RelModGC`), and proves the assembly. The steps that are NOT
proved here are stated as `Prop`-valued definitions with the suffix `Stmt` (to be proved by the workers of
this round, each in its own file) or as named open interfaces.

* §1 (state level). `EntBd`: the entry bound of a birth `(C, B)` at a state `Z` under a table ledger `tb`
  (the bounds `aBd` of the atoms assigned to `B` plus the envelopes of any finite set of pending records
  assigned to `C` are at most `ent c`). `BirthReadStmt` (FOR A WORKER): under `QFEcFrz.Inv` between two states
  and `EntBd`, the birth matrix moves by at most `Σ_{c ∈ S} ent c · dv c`. `EntryStmt` (FOR A WORKER): at a
  strong step with separated assignment (`AsgSep`) and finite assigned fibres, `EntBd` of the new table `τ`
  holds at the
  additive ledger entry `QFEcFrz.ledgNext … (Sum.inr τ)` (the ledger entry of a birth IS the modulus of its
  birth matrix).
* §2 (row level). `SumFrz` (FOR A WORKER: summable pending norms after the pass of the all-frozen run),
  `NeFrz` (nonempty origins; a field of `TwoRun.OK`: `neFrz_of_ok`), `BirthSecL` (the read interface of W4's
  sample half: `EntBd` of every frozen birth at `gLG · θS`), `relSample_of_engL` (PROVED from `BirthReadStmt`:
  the all-frozen bound `hK` of `QFEgNeed.relSample_of_frz`), `relModGC_of_engL` (PROVED: W4 at `θF + θS` from
  the frame half, (SEP-K), the engine and `BirthSecL`), `EntryUnif` (NAMED, OPEN: the canonical entries of the
  frozen births are at most `gLG · θS`, uniformly on the pair set), `BirthSecOfEntryStmt` (FOR A WORKER:
  `EntryUnif` gives `BirthSecL` at the canonical ledger).
* §3 (consumer check). `w4w6_of_eng` and `rowLeafP_of_eng`: `QFGeoAuditR3Top.RowLeafP` with BOTH engine
  clauses (W4 and W6) from `QFEcFrz.Eng`, the named interfaces, and W5 / W7 as they stand.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QFEgEnd

/-! ## 1. State level: the entry bound of a birth and the read of its birth matrix -/

section State
open MBL Matrix PX PX.PW PX.RS I1RLDefs I1QNat I1OpStep QUNear

variable {L : ℕ}

/-- **The entry bound of the birth `(C, B)` at the state `Z` under the table ledger `tb`**: per column
`c ∈ S`, the (I2) bounds `aBd` of the atoms assigned to `B`, plus the envelopes of the pending records of ANY
finite set that are assigned to `C`, sum to at most `ent c`. -/
def EntBd (P : Params) (Z : GState L) (C B : PP.Iv) (W ε us : ℝ) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (tb : κ → Z.st.aIdx → ℝ) (ent : κ → ℝ) : Prop :=
  ∀ c ∈ S, ∀ s : Finset Z.st.pend.idx,
    ∑ j ∈ Finset.univ.filter (fun j => AsgAtom Z B j), QFEcFrz.aBd W ε us φ Z tb c j +
      ∑ q ∈ s.filter (fun q => AsgPend P Z C q),
        QPS2.env W ε us (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade 0
          (φ c (Z.st.pend.entry q).anchor) ≤ ent c

/-- **FOR A WORKER (the read of a birth matrix from the frozen invariant; generic, state level).** Two
states that correspond within `QFEcFrz.Inv` (ledger `tb`, columns `S`, distances `dv ≥ 0` on `S`), with
nonempty origins and summable pending norms; if the entry bound of the birth `(C, B)` holds at `ent`, the
birth matrix moves by at most `Σ_{c ∈ S} ent c · dv c`. -/
def BirthReadStmt (L : ℕ) : Prop :=
  ∀ {Z Z' : GState L} {P P' : Params} (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (C B : PP.Iv)
    (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ : QRS4C.Sec)
    (tb : κ → Z.st.aIdx → ℝ) (ent : κ → ℝ),
    (∀ c ∈ S, 0 ≤ dv c) →
    (Summable fun q => ‖(Z.st.pend.entry q).op‖) →
    (Summable fun q => ‖(Z'.st.pend.entry q).op‖) →
    QFEcFrz.Inv W ε us S φ dv σ tb e → EntBd P Z C B W ε us S φ tb ent →
    ‖birthOp P' Z' C B - birthOp P Z C B‖ ≤ ∑ c ∈ S, ent c * dv c

/-- **Separated assignment** of the births `bs` at the state `Z`: an atom is assigned to at most one new
table, a pending record to at most one (the fields `asgA`, `asgQ` of `I1VFrame.BirthSep`; they read the
roster of the state, not the operators). -/
def AsgSep (P : Params) (Z : GState L) (bs : List QUO2aRun.Trip) : Prop :=
  (∀ (τ τ' : TIx L bs) (j : Z.st.aIdx), AsgAtom Z (tB τ) j → AsgAtom Z (tB τ') j → τ = τ') ∧
    ∀ (τ τ' : TIx L bs) (q : Z.st.pend.idx), AsgPend P Z (tC τ) q → AsgPend P Z (tC τ') q → τ = τ'

theorem asgSep_of_birthSep {P : Params} {Z : GState L} {R' : PP.Reg} {bs : List QUO2aRun.Trip}
    (h : I1VFrame.BirthSep P Z R' bs) : AsgSep P Z bs := ⟨h.asgA, h.asgQ⟩

/-- **FOR A WORKER (the ledger entry of a new table is the entry bound of its birth).** At a strong step
with separated assignment (`AsgSep`) and finite assigned fibres (`QFEcFrz.AsgFin`), for `0 ≤ W`,
`0 ≤ ε`: the entry bound of the birth of the new table `τ` holds at the additive ledger entry
`QFEcFrz.ledgNext … (Sum.inr τ)` with the exact stock. -/
def EntryStmt (L : ℕ) : Prop :=
  ∀ (P : Params) (Z : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool) (W ε us : ℝ),
    0 ≤ W → 0 ≤ ε → ∀ {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (tb : κ → Z.st.aIdx → ℝ),
    AsgSep P Z bs → QFEcFrz.AsgFin P Z R' bs tr →
    ∀ τ : TIx L bs, EntBd P Z (tC τ) (tB τ) W ε us S φ tb
      (fun c => QFEcFrz.ledgNext P Z R' bs tr cn W ε us φ (QFEcFrz.stockC P Z R' bs tr) tb c (Sum.inr τ))

end State

/-! ## 2. Row level: the sample half of W4 from the frozen engine -/

section Row
open PX PX.RS I1QNat I1OpStep QUO2aRun QUO2a QPFRow QPFRowGen QPDRA2 QPFRowRad QFEgNeed

variable (ρ : FormalRow)

/-- **FOR A WORKER (summable pending norms after the pass of the all-frozen run).** -/
def SumFrz : Prop :=
  ∀ (cn : TabMode) (p : Bix → Frm ρ.L) (y : ρ.κ → ℝ) (j : ℕ),
    Summable fun q =>
      ‖((FC.wPassC ρ.par' (QPFRow.W ρ y) (runG ρ (frzProv p) cn y j)).st.pend.entry q).op‖

/-- **Nonempty origins after the pass, in both all-frozen runs, below the row's clock** (the fields `nePA`,
`nePB` of `QUNv.TwoRun.OK`). -/
def NeFrz (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) : Prop :=
  ∀ x y, Pr x y → ∀ j, j < ρ.clock →
    (∀ q, (((QFEcFrz.two ρ cn (fr x) x y).zA j).ori q).I.Nonempty) ∧
      ∀ q, (((QFEcFrz.two ρ cn (fr x) x y).zB j).ori q).I.Nonempty

theorem neFrz_of_ok {cn : TabMode} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {fr : (ρ.κ → ℝ) → Bix → Frm ρ.L}
    (h : ∀ x y, Pr x y → (QFEcFrz.two ρ cn (fr x) x y).OK ρ.clock) : NeFrz ρ cn Pr fr :=
  fun x y hxy j hj => ⟨(h x y hxy).nePA j hj, (h x y hxy).nePB j hj⟩

/-- **The read interface of W4's sample half (NAMED; produced by `BirthSecOfEntryStmt` at the canonical
ledger).** At every pair and every frozen birth `b` of the route, the entry bound of `b` at the state after
the pass of its clock in the all-frozen run at the base point, under the pair's ledger after that pass,
holds at `gLG ρ x b · θS b c`. -/
def BirthSecL (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (Wc ε us : ℝ)
    (φ : ρ.κ → Fin ρ.L → ℝ)
    (Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y) ρ.κ)
    (θS : Bix → ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
    EntBd (QPFRow.W ρ x).P ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).zA b.1)
      b.2.1 b.2.2.1 Wc ε us S φ ((Λ x y).z b.1) (fun c => gLG ρ x b * θS b c)

/-- **The all-frozen bound of the birth matrices from the frozen engine** (the hypothesis `hK` of
`QFEgNeed.relSample_of_frz`): the engine after the pass of the clock of `b` (second clause of
`QFEcFrz.EngOut`), read at the birth matrix by `BirthReadStmt`, at the entries of `BirthSecL`. -/
theorem relSample_of_engL {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} {Wc ε us : ℝ}
    {φ : ρ.κ → Fin ρ.L → ℝ}
    {Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y) ρ.κ}
    (θS : Bix → ρ.κ → ℝ) (hbr : BirthReadStmt ρ.L) (hsum : SumFrz ρ)
    (hne : NeFrz ρ (modeOf ρ.tst) Pr (baseFr (QRRA.routeAC ρ)))
    (heng : QFEcFrz.EngL ρ (modeOf ρ.tst) Pr S (baseFr (QRRA.routeAC ρ)) Wc ε us φ Λ)
    (hsec : BirthSecL ρ Pr S Wc ε us φ Λ θS) :
    ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KFrz ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b -
          KFrz ρ (modeOf ρ.tst) x x (baseFr (QRRA.routeAC ρ) x) b‖ ≤ gLG ρ x b * rho S (θS b) x y := by
  intro x y hxy b hb
  have hbc : b.1 < ρ.clock := ((mem_bixG ρ).1 (Finset.mem_filter.1 hb).1).1
  obtain ⟨pl, -, h2⟩ := heng x y hxy
  obtain ⟨E, hE⟩ := h2 b.1 hbc
  obtain ⟨n1, n2⟩ := hne x y hxy b.1 hbc
  have key := hbr (SameMeta.refl (QPFRow.W ρ x).P) E n1 n2 b.2.1 b.2.2.1 Wc ε us S φ
    (fun k => |x k - y k|) (pl.σP b.1) ((Λ x y).z b.1) (fun c => gLG ρ x b * θS b c)
    (fun c _ => abs_nonneg _) (hsum (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x b.1)
    (hsum (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) y b.1) hE (hsec x y hxy b hb)
  have e1 : gLG ρ x b * rho S (θS b) x y = ∑ c ∈ S, gLG ρ x b * θS b c * |x c - y c| := by
    unfold rho
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [e1]
  exact key

/-- **W4 from the frozen engine.** `RelModGC` at `θF + θS` from: the frame half `hF` (fixed sample, frame
tuples `π x y` against `π x x`; S2's kind, not the engine's), (SEP-K), the frozen engine at any ledger
selector, and the read interface `BirthSecL` at that ledger (with `BirthReadStmt`, `SumFrz`, `NeFrz`, a
canonical rule and (TC) below the clock). -/
theorem relModGC_of_engL {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} {Wc ε us : ℝ}
    {φ : ρ.κ → Fin ρ.L → ℝ}
    {Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y) ρ.κ}
    (θF θS : Bix → ρ.κ → ℝ) (hD : QPGauge.Canon (ρ.F.D ρ.L))
    (htc : ∀ x y, Pr x y → ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (hF : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b - KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b‖ ≤
        gLG ρ x b * rho S (θF b) x y)
    (hsepK : SepAllK ρ Pr) (hbr : BirthReadStmt ρ.L) (hsum : SumFrz ρ)
    (hne : NeFrz ρ (modeOf ρ.tst) Pr (baseFr (QRRA.routeAC ρ)))
    (heng : QFEcFrz.EngL ρ (modeOf ρ.tst) Pr S (baseFr (QRRA.routeAC ρ)) Wc ε us φ Λ)
    (hsec : BirthSecL ρ Pr S Wc ε us φ Λ θS) :
    QRRA.RelModGC ρ Pr S (fun b k => θF b k + θS b k) :=
  relModGC_of_split ρ θF θS hD htc hF
    (relSample_of_frz ρ θS hsepK (relSample_of_engL ρ θS hbr hsum hne heng hsec))

/-- **(NAMED, OPEN) The canonical entries of the frozen births are at most `gLG · θS`, uniformly on the
pair set.** At every pair, every clock `j` below the row's and every new table `τ` of clock `j` whose birth
is frozen by the row (`ρ.tst`), the additive entry of `τ` in the canonical ledger of the all-frozen pair at
the base frames is at most `gLG ρ x b · θS b c`, `b = (j, birth of τ)`. Content: the mass of the entry
(`QFEcFrz.ledgNext_le_mass` under `QFEcFrz.FloorIn`), the floor of the profile on the new support (the entry
decay), and a lower bound of `gLG` on the domain. `θS` has no sample argument. -/
def EntryUnif (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (Wc ε us : ℝ)
    (φ : ρ.κ → Fin ρ.L → ℝ) (θS : Bix → ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ j, j < ρ.clock →
    ∀ τ : TIx ρ.L ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j),
      ρ.tst (j, ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j).get τ.1) →
      ∀ c ∈ S,
        QFEcFrz.ledgNext (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).W.P
            ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).zA j)
            ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).reg j)
            ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j)
            ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).tA j)
            ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).cnj j) Wc ε us φ
            (QFEcFrz.stockC (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).W.P
              ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).zA j)
              ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).reg j)
              ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j)
              ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).tA j))
            ((QFEcFrz.ledC (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y)
              Wc ε us φ).z j) c (Sum.inr τ) ≤
          gLG ρ x (j, ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j).get τ.1) *
            θS (j, ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j).get τ.1) c

/-- **FOR A WORKER (`EntryUnif` gives the read interface at the canonical ledger).** With `EntryStmt`,
separated assignment and finite assigned fibres at every clock below the row's in the all-frozen run at the
base point, and frozen births whose quantum interval meets the volume. -/
def BirthSecOfEntryStmt : Prop :=
  ∀ (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (Wc ε us : ℝ) (φ : ρ.κ → Fin ρ.L → ℝ)
    (θS : Bix → ρ.κ → ℝ), 0 ≤ Wc → 0 ≤ ε → EntryStmt ρ.L →
    (∀ x y, Pr x y → ∀ j, j < ρ.clock →
      AsgSep (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).W.P
          ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).zA j)
          ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j) ∧
        QFEcFrz.AsgFin (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).W.P
          ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).zA j)
          ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).reg j)
          ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j)
          ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).tA j)) →
    (∀ b ∈ IxG (QRRA.routeAC ρ), (clip ρ.L b.2.2.1).Nonempty) →
    EntryUnif ρ Pr S Wc ε us φ θS →
    BirthSecL ρ Pr S Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y) Wc ε us φ)
      θS

/-! ## 3. Consumer check: both engine clauses of the row leaf from the frozen statement of record -/

/-- **W4 and W6 from `QFEcFrz.Eng`** (canonical ledger), at a generic row, pair set and column set. -/
theorem w4w6_of_eng {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ}
    {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ} {βL βS : ρ.κ → ℝ} (θF θS : Bix → ρ.κ → ℝ)
    (heng : QFEcFrz.Eng ρ (modeOf ρ.tst) Pr S (baseFr (QRRA.routeAC ρ)) Wc ε us φ)
    -- W6
    (hsep : SepAll (QRRA.routeAC ρ) Pr)
    (hread : QFEcFrzChk.LeadSecL (QRRA.routeAC ρ) Pr lead S Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y) Wc ε us φ)
      βL βS)
    -- W4
    (hD : QPGauge.Canon (ρ.F.D ρ.L))
    (htc : ∀ x y, Pr x y → ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (hF : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b - KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b‖ ≤
        gLG ρ x b * rho S (θF b) x y)
    (hsepK : SepAllK ρ Pr) (hbr : BirthReadStmt ρ.L) (hsum : SumFrz ρ)
    (hne : NeFrz ρ (modeOf ρ.tst) Pr (baseFr (QRRA.routeAC ρ)))
    (hsec : BirthSecL ρ Pr S Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y) Wc ε us φ)
      θS) :
    QRRA.RelModGC ρ Pr S (fun b k => θF b k + θS b k) ∧
      FrozenGR (QRRA.routeAC ρ) Pr lead S (fun k => βL k + βS k) :=
  ⟨relModGC_of_engL ρ θF θS hD htc hF hsepK hbr hsum hne heng hsec,
    QFEcFrzChk.frozenGR_of_eng (rt := QRRA.routeAC ρ) hsep heng hread⟩

end Row

/-! ### The row leaf of record -/

section Leaf
open ImbrieModel QUO2aRun QPFRow QPFRowGen QPRun QPDRA2 QRM12N QFEgNeed
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ)

/-- **Consumer check: `RowLeafP` with its W4 clause AND its W6 clause from the frozen engine.** At the row
and pair set of the leaf of record: W5 (`SensGR`) and W7 (`WProdOff`, at the modulus `θF + θS`) as they
stand; W4 and W6 from `QFEcFrz.Eng` at the base frames (table modes `modeOf tst`, columns the pivot
coordinates) and the named interfaces (`SepAll`, `LeadSecL`, the frame half `hF`, `SepAllK`, `BirthSecL`);
the share clause `βL + βS + frameFz ≤ betaFz`. -/
theorem rowLeafP_of_eng (G : DRGeoP) (Ld : Ledg) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW)
    {βL βS : (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ}
    (J : Bix → ((rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) → ℝ)
    (θF θS : Bix → (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ)
    (hs : SensGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) J)
    (hw : QFGeoLedP.WProdOff (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (QPGateL.domRGap T F γ L e c) (QPDR.piv (P.d.pivot (P.d.group v))) J
      (QRM12.Mθ (rowC T F γ sp L e c (c.rows.get v)) 2 (fun b k => θF b k + θS b k)) Ld
      (fun k => floorK C dstar (P.kind v k)) (QFGeoAuditR2.HomGrpC T F γ G P v))
    (hβ : ∀ k ∈ QPDR.piv (P.d.pivot (P.d.group v)),
      βL k + βS k + frameFz C dstar (P.kind v k) ≤ betaFz C dstar (P.kind v k))
    (hall : QRRA.RelModGC (rowC T F γ sp L e c (c.rows.get v))
        (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
        (QPDR.piv (P.d.pivot (P.d.group v))) (fun b k => θF b k + θS b k) ∧
      FrozenGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
        (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
        (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v)))
        (fun k => βL k + βS k)) :
    QFGeoAuditR3Top.RowLeafP T F γ Λp C dstar sp G Ld P v o :=
  ⟨J, fun b k => θF b k + θS b k, fun k => βL k + βS k, hs, hall.1, hall.2, hβ, hw⟩

/-- **Consumer check, in one statement: `RowLeafP` from the frozen engine statement of record.** The
hypotheses are: W5 and W7 as they stand, the share clause, `QFEcFrz.Eng` at the row of record, and the named
interfaces of W6 (`SepAll`, `LeadSecL`) and of W4 (canonical rule, (TC), the frame half `hF`, `SepAllK`,
`BirthReadStmt`, `SumFrz`, `NeFrz`, `BirthSecL`), the last two at the canonical ledger. -/
theorem rowLeafP_of_engFull (G : DRGeoP) (Ld : Ledg) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW) {Wc ε us : ℝ}
    {φ : (rowC T F γ sp L e c (c.rows.get v)).κ → Fin (rowC T F γ sp L e c (c.rows.get v)).L → ℝ}
    {βL βS : (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ}
    (J : Bix → ((rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) → ℝ)
    (θF θS : Bix → (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ)
    (hs : SensGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) J)
    (hw : QFGeoLedP.WProdOff (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (QPGateL.domRGap T F γ L e c) (QPDR.piv (P.d.pivot (P.d.group v))) J
      (QRM12.Mθ (rowC T F γ sp L e c (c.rows.get v)) 2 (fun b k => θF b k + θS b k)) Ld
      (fun k => floorK C dstar (P.kind v k)) (QFGeoAuditR2.HomGrpC T F γ G P v))
    (hβ : ∀ k ∈ (QPDR.piv (P.d.pivot (P.d.group v))),
      βL k + βS k + frameFz C dstar (P.kind v k) ≤ betaFz C dstar (P.kind v k))
    (heng : QFEcFrz.Eng (rowC T F γ sp L e c (c.rows.get v)) (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) (QPDR.piv (P.d.pivot (P.d.group v)))
      (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))) Wc ε us φ)
    (hsep : SepAll (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))))
    (hread : QFEcFrzChk.LeadSecL (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v))) Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two (rowC T F γ sp L e c (c.rows.get v)) (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x) x y) Wc ε us φ) βL βS)
    (hD : QPGauge.Canon ((rowC T F γ sp L e c (c.rows.get v)).F.D (rowC T F γ sp L e c (c.rows.get v)).L))
    (htc : ∀ x y, (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) x y →
      ∀ j < (rowC T F γ sp L e c (c.rows.get v)).clock, QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v)) (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j)
    (hF : ∀ x y, (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) x y →
      ∀ b ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))),
        ‖KPhi (rowC T F γ sp L e c (c.rows.get v)) x y (piR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x y) b -
            KPhi (rowC T F γ sp L e c (c.rows.get v)) x y (piR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x x) b‖ ≤
          gLG (rowC T F γ sp L e c (c.rows.get v)) x b * rho (QPDR.piv (P.d.pivot (P.d.group v))) (θF b) x y)
    (hsepK : SepAllK (rowC T F γ sp L e c (c.rows.get v)) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))))
    (hbr : QFEgEnd.BirthReadStmt (rowC T F γ sp L e c (c.rows.get v)).L) (hsum : SumFrz (rowC T F γ sp L e c (c.rows.get v)))
    (hne : NeFrz (rowC T F γ sp L e c (c.rows.get v)) (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))))
    (hsec : BirthSecL (rowC T F γ sp L e c (c.rows.get v)) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QPDR.piv (P.d.pivot (P.d.group v))) Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two (rowC T F γ sp L e c (c.rows.get v)) (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x) x y) Wc ε us φ) θS) :
    QFGeoAuditR3Top.RowLeafP T F γ Λp C dstar sp G Ld P v o :=
  rowLeafP_of_eng T F γ Λp C dstar sp G Ld P v o J θF θS hs hw hβ
    (w4w6_of_eng (rowC T F γ sp L e c (c.rows.get v)) θF θS heng hsep hread hD htc hF hsepK hbr hsum hne hsec)

end Leaf

end QFEgEnd
