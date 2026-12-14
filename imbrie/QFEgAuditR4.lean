import imbrie.QFEgBr
import imbrie.QFEgEn
import imbrie.QFEgAs
import imbrie.QFEgTh
import imbrie.QFEgLd
import imbrie.QFInrRegII
import imbrie.I1RLDefs
import imbrie.QFEgNeed
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPDRA2Ext
import imbrie.QPFRow
import imbrie.QPFRowGenEnd
import imbrie.QPFRowRad
import imbrie.QPGeoFzRows
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QRM12N
import imbrie.QUNearDef
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QXFinal3

/-! # QFEgAuditR4 · round four, lead `enggeo`, AUDIT call: the workers' results composed and checked against the consumer

QA workflow, round four, lead `enggeo` (Fable), audit. New file; no existing file edited. Log:
`imbrie/QF_EG_log_r4.md`; delivery: `qa-fable-inbox/enggeo-r4.md`. Nothing here closes a leaf of the QA target.
The file checks, in Lean, that the pieces delivered by the six workers of the round fit each other and the
consumer `QFGeoAuditR3Top.RowLeafP`, with the frozen engine `QFEcFrz.Eng` as a HYPOTHESIS.

* §1 (generic row) `birthSecL_of_entryUnif`, `relModGC_of_eng`: the sample half of W4 with the two proved
  statements (`QFEgBr.birthRead`, `QFEgBr.sumFrz`) and the two proved reductions (`QFEgEn.entry`,
  `QFEgEn.birthSec`) discharged. What is left of the sample half: the engine, (SEP-K), `NeFrz`, the step facts
  `AsgSep ∧ AsgFin`, nonempty clipped blocks, and `QFEgEnd.EntryUnif`.
* §2 `asgFin_recC` (the engine's budget leaf at record classes, no hypothesis), `facts_of_reg`, `neFrz_of_reg`: the step facts and `NeFrz` from the register data `QFInrRegDef.RowRegII`
  at the pair points and `QRD7.LocRunHypG` at the base points (`QFEgAs`, with Astra's `pendGF_provider_pass` /
  `fibre_finite` inside). `facts_recC`, `neFrz_recC`: at the record classes of `F3g` the register data is
  `QFInrRegII.regRecII_F3g`, so only `LocRunHypG` and the clock bound `clock ≤ j + 1` are left.
* §3 `entryUnif_of_g0`, `entryUnif_recC`: `QFEgEnd.EntryUnif` at `θS b c = E b c / g0 b` from a uniform entry
  bound `QFEgTh.EntryBd` (risk R1 settled at record classes: `QFEgTh.boxHard_recC`).
* §4 `rowLeafP_of_engR4`: the consumer check of the round. `QFGeoAuditR3Top.RowLeafP` from `QFEcFrz.Eng` and
  the interfaces that are still OPEN (named in the statement).
* §5 `frozenGR_free`: W6 for a free own witness at `βL = 0` (`QFEgLd.leadSecL_free` into
  `QFEcFrzChk.frozenGR_of_eng`).
* §6 `readCov_geoIP_top`: at the geometry of the target of record (`geoIP … iTop`) `ReadCov` is trivial, so
  `AdmP` says nothing about the births outside the frozen set (audit note on `QFEgSep`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QFEgAuditR4

/-! ## 1. The sample half of W4 at a generic row, proved statements discharged -/

section Row
open PX.RS QUO2aRun QPFRow QPFRowGen QPDRA2 QFEgNeed

variable (ρ : FormalRow)

/-- The step facts the sample half of W4 reads, at every pair and every clock before the row's: separated
assignment and finite assigned fibres at the state after the pass of the all-frozen run at the base point. -/
def StepFactsG (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) : Prop :=
  ∀ x y, Pr x y → ∀ j, j < ρ.clock →
    QFEgEnd.AsgSep (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).W.P
        ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).zA j)
        ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j) ∧
      QFEcFrz.AsgFin (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).W.P
        ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).zA j)
        ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).reg j)
        ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).bs j)
        ((QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y).tA j)

/-- **`BirthSecL` at the canonical ledger from `EntryUnif`** (`QFEgEn.birthSec` with `QFEgEn.entry`). -/
theorem birthSecL_of_entryUnif {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} {Wc ε us : ℝ}
    {φ : ρ.κ → Fin ρ.L → ℝ} {θS : Bix → ρ.κ → ℝ} (hW : 0 ≤ Wc) (hε : 0 ≤ ε)
    (hfacts : StepFactsG ρ Pr)
    (hclip : ∀ b ∈ IxG (QRRA.routeAC ρ), (clip ρ.L b.2.2.1).Nonempty)
    (hunif : QFEgEnd.EntryUnif ρ Pr S Wc ε us φ θS) :
    QFEgEnd.BirthSecL ρ Pr S Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y) Wc ε us φ)
      θS :=
  QFEgEn.birthSec ρ Pr S Wc ε us φ θS hW hε (QFEgEn.entry ρ.L) hfacts hclip hunif

/-- **W4 from the frozen engine of record, proved statements discharged.** `RelModGC` at `θF + θS` from the
frame half `hF`, (SEP-K), `NeFrz`, `QFEcFrz.Eng`, the step facts, nonempty clipped blocks and `EntryUnif`. -/
theorem relModGC_of_eng {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} {Wc ε us : ℝ}
    {φ : ρ.κ → Fin ρ.L → ℝ} (θF θS : Bix → ρ.κ → ℝ) (hW : 0 ≤ Wc) (hε : 0 ≤ ε)
    (hD : QPGauge.Canon (ρ.F.D ρ.L))
    (htc : ∀ x y, Pr x y → ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (hF : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b - KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b‖ ≤
        gLG ρ x b * rho S (θF b) x y)
    (hsepK : SepAllK ρ Pr)
    (hne : QFEgEnd.NeFrz ρ (modeOf ρ.tst) Pr (baseFr (QRRA.routeAC ρ)))
    (heng : QFEcFrz.Eng ρ (modeOf ρ.tst) Pr S (baseFr (QRRA.routeAC ρ)) Wc ε us φ)
    (hfacts : StepFactsG ρ Pr)
    (hclip : ∀ b ∈ IxG (QRRA.routeAC ρ), (clip ρ.L b.2.2.1).Nonempty)
    (hunif : QFEgEnd.EntryUnif ρ Pr S Wc ε us φ θS) :
    QRRA.RelModGC ρ Pr S (fun b k => θF b k + θS b k) :=
  QFEgEnd.relModGC_of_engL ρ θF θS hD htc hF hsepK (QFEgBr.birthRead ρ.L) (QFEgBr.sumFrz ρ) hne heng
    (birthSecL_of_entryUnif ρ hW hε hfacts hclip hunif)

/-! ## 2. The step facts and `NeFrz` from the register data -/

/-- **The step facts from the register data at the base points and `LocRunHypG` there.** -/
theorem facts_of_reg {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    (hR : ∀ x y, Pr x y → QFInrRegDef.RowRegII ρ x ρ.clock)
    (hloc : ∀ x y, Pr x y → QRD7.LocRunHypG ρ x) : StepFactsG ρ Pr := by
  intro x y hxy j hj
  have RR := hR x y hxy
  exact ⟨QFEgAs.asgSep_two ρ _ _ x y (hloc x y hxy) hj RR.start.k RR.hs RR.valid
      RR.start.roster.st.pendGF,
    QFEgAs.asgFin_two ρ (ρ.F.D ρ.L) _ _ x y j RR.start.k RR.hs RR.valid RR.start.roster.st.pendGF⟩

/-- **`NeFrz` from the register data at both points of every pair.** -/
theorem neFrz_of_reg {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    (hR : ∀ x y, Pr x y → QFInrRegDef.RowRegII ρ x ρ.clock ∧ QFInrRegDef.RowRegII ρ y ρ.clock) :
    QFEgEnd.NeFrz ρ (modeOf ρ.tst) Pr (baseFr (QRRA.routeAC ρ)) :=
  QFEgAs.neFrz_of_regII ρ hR

end Row

/-! ### At the record classes of `F3g` -/

section Rec
open ImbrieModel PX QPT2Cat QPT2Cover QPBXT QPBXTC
open QPBXTCCert QXFinal3
open QUO2aRun QUO2a

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The step facts at a record class of `F3g`**: the register data is `QFInrRegII.regRecII_F3g`; what is
left is `LocRunHypG` at the base points and the clock bound `clock ≤ j + 1`. -/
theorem facts_recC (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {L : ℕ} {ω : Disorder} {j : ℕ} (i : (St (F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx) (hcap : CapFail (F3g Crec P q) γ L ω j i t)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : QPBXTC.CLEx L) (sp : ℕ → ℝ) (h : KRow)
    (hN : (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ) h).clock ≤ j + 1)
    {Pr : (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) →
      (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) → Prop}
    (hloc : ∀ x y, Pr x y → QRD7.LocRunHypG (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L
      (key (F3g Crec P q) γ ω L j i) (recC (F3g Crec P q) γ L ω j i pv keep τ) h) x) :
    StepFactsG (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ) h) Pr :=
  facts_of_reg _ (fun x _ _ => QFInrRegII.regRecII_F3g P q hγ L ω j i t hcap pv keep τ sp h x _ hN) hloc

/-- **`NeFrz` at a record class of `F3g`** under the clock bound `clock ≤ j + 1` (no other hypothesis). -/
theorem neFrz_recC (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {L : ℕ} {ω : Disorder} {j : ℕ} (i : (St (F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx) (hcap : CapFail (F3g Crec P q) γ L ω j i t)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : QPBXTC.CLEx L) (sp : ℕ → ℝ) (h : KRow)
    (hN : (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ) h).clock ≤ j + 1)
    (Pr : (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) →
      (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) → Prop) :
    QFEgEnd.NeFrz (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h)
      (modeOf (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h).tst) Pr
      (QFEgNeed.baseFr (QRRA.routeAC (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L
        (key (F3g Crec P q) γ ω L j i) (recC (F3g Crec P q) γ L ω j i pv keep τ) h))) :=
  neFrz_of_reg _ (fun x y _ =>
    ⟨QFInrRegII.regRecII_F3g P q hγ L ω j i t hcap pv keep τ sp h x _ hN,
      QFInrRegII.regRecII_F3g P q hγ L ω j i t hcap pv keep τ sp h y _ hN⟩)

/-- **The budget leaf of the engine at the canonical ledger (`QFEcFrz.AsgFin`) holds at every clock of the
all-frozen pair of every record class of `F3g`**, for every row datum, spread, table modes, frames and pair of
inputs: no hypothesis is left (register data `QFInrRegII.regRecII_F3g` at `N = 0`, Astra's
`pendGF_provider_pass` and `fibre_finite` through `QFEgAs.asgFin_two_of_regII`). -/
theorem asgFin_recC (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {L : ℕ} {ω : Disorder} {j : ℕ} (i : (St (F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx) (hcap : CapFail (F3g Crec P q) γ L ω j i t)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : QPBXTC.CLEx L) (sp : ℕ → ℝ) (h : KRow)
    (cn : TabMode) (p : Bix → Frm L)
    (x y : (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ) h).κ → ℝ) (k : ℕ) :
    QFEcFrz.AsgFin
      (QFEcFrz.two (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h) cn p x y).W.P
      ((QFEcFrz.two (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h) cn p x y).zA k)
      ((QFEcFrz.two (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h) cn p x y).reg k)
      ((QFEcFrz.two (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h) cn p x y).bs k)
      ((QFEcFrz.two (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
        (recC (F3g Crec P q) γ L ω j i pv keep τ) h) cn p x y).tA k) :=
  QFEgAs.asgFin_two_of_regII
    (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ) h) cn p x y k
    (QFInrRegII.regRecII_F3g P q hγ L ω j i t hcap pv keep τ sp h x 0 (Nat.zero_le _))

end Rec

/-! ## 3. `EntryUnif` from a uniform entry bound and the lower bound of the gap scale -/

section Entry
open ImbrieModel
open QPRun QPT2Cat QPT2Cover QXFinal3
open QPBXT QPBXTC
open QUO2aRun QPBXTCCert QPBXTCCertP

/-- **`EntryUnif` at `θS b c = E b c / g0 b` at a class whose tested births have hard boxes**, on pairs with
base point in `D_c`. -/
theorem entryUnif_of_g0 {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}
    (sp : ℕ → ℝ) (h : KRow) {Pr : (crd (QuC e) → ℝ) → (crd (QuC e) → ℝ) → Prop}
    {S : Finset (crd (QuC e))} {Wc ε us : ℝ} {φ : crd (QuC e) → Fin L → ℝ}
    (E : Bix → crd (QuC e) → ℝ) (hε0 : 0 < (F.P γ).ε) (hτ : 0 < (F.n γ).τ0)
    (hPr : ∀ x y, Pr x y → x ∈ domR T F γ L e c)
    (hbox : ∀ b, (QRM12N.rowC T F γ sp L e c h).tst b → QFEgTh.BoxHard F γ L e c b)
    (hE0 : ∀ b, (QRM12N.rowC T F γ sp L e c h).tst b → ∀ k ∈ S, 0 ≤ E b k)
    (hE : QFEgTh.EntryBd (QRM12N.rowC T F γ sp L e c h) Pr S Wc ε us φ E) :
    QFEgEnd.EntryUnif (QRM12N.rowC T F γ sp L e c h) Pr S Wc ε us φ
      (fun b k => E b k / QFEgTh.g0 F γ b) :=
  QFEgTh.entryUnif_of_lower (QRM12N.rowC T F γ sp L e c h) E (QFEgTh.g0 F γ)
    (fun b _ => QFEgTh.g0_pos hε0 hτ b) hE0
    (fun x y hxy b hb => QFEgTh.gLG_lower sp h hε0.le hτ.le (hPr x y hxy) (hbox b hb)) hE

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The same at the record classes of `F3g`: no hypothesis on the boxes is left.** -/
theorem entryUnif_recC (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    (τ : QPBXTC.CLEx L) (sp : ℕ → ℝ) (h : KRow)
    {Pr : (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) →
      (crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) → Prop}
    {S : Finset (crd (QuC (key (F3g Crec P q) γ ω L j i)))} {Wc ε us : ℝ}
    {φ : crd (QuC (key (F3g Crec P q) γ ω L j i)) → Fin L → ℝ}
    (E : Bix → crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ)
    (hPr : ∀ x y, Pr x y → x ∈ domR (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ))
    (hE0 : ∀ b, (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ) h).tst b → ∀ k ∈ S, 0 ≤ E b k)
    (hE : QFEgTh.EntryBd (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L
      (key (F3g Crec P q) γ ω L j i) (recC (F3g Crec P q) γ L ω j i pv keep τ) h) Pr S Wc ε us φ E) :
    QFEgEnd.EntryUnif (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
      (recC (F3g Crec P q) γ L ω j i pv keep τ) h) Pr S Wc ε us φ
      (fun b k => E b k / QFEgTh.g0 (F3g Crec P q) γ b) :=
  entryUnif_of_g0 sp h E (QUDRFin.legal_F3g P q hγ).valid.ε_pos (QPConstEx.τT_pos P.densityBound) hPr
    (fun b hb => QFEgTh.boxHard_recC P q hγ hu i pv keep τ hb.1) hE0 hE

end Entry

/-! ## 4. The consumer check of the round: `RowLeafP` from the frozen engine and the OPEN interfaces -/

section Leaf
open ImbrieModel PX.RS QUO2aRun QPFRow QPFRowGen QPRun QPDRA2 QRM12N QFEgNeed
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ)

/-- **Consumer check (round four, audited): `RowLeafP` from `QFEcFrz.Eng`.** Hypotheses, all NAMED and OPEN
unless marked: W5 (`hs`) and W7 (`hw`) as they stand; the share clause (`hβ`); the frozen engine at the row of
record (`heng`); for W6: (SEP-all) and the read interface `LeadSecL` at the canonical ledger; for W4: a
canonical rule, (TC), the frame half `hF`, (SEP-K), `NeFrz`, the step facts `StepFactsG` (closed at record
classes up to `LocRunHypG` and a clock bound: `facts_recC`, `neFrz_recC`), nonempty clipped blocks, and
`EntryUnif`. `BirthReadStmt`, `SumFrz`, `EntryStmt`, `BirthSecOfEntryStmt` are no longer hypotheses. -/
theorem rowLeafP_of_engR4 (G : DRGeoP) (Ld : Ledg) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW) {Wc ε us : ℝ}
    {φ : (rowC T F γ sp L e c (c.rows.get v)).κ → Fin (rowC T F γ sp L e c (c.rows.get v)).L → ℝ}
    {βL βS : (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ}
    (J : Bix → ((rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) → ℝ)
    (θF θS : Bix → (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) (hW : 0 ≤ Wc) (hε : 0 ≤ ε)
    (hs : SensGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (QPGateL.domRGap T F γ L e c) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) J)
    (hw : QFGeoLedP.WProdOff (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (QPGateL.domRGap T F γ L e c) (QPDR.piv (P.d.pivot (P.d.group v))) J
      (QRM12.Mθ (rowC T F γ sp L e c (c.rows.get v)) 2 (fun b k => θF b k + θS b k)) Ld
      (fun k => floorK C dstar (P.kind v k)) (QFGeoAuditR2.HomGrpC T F γ G P v))
    (hβ : ∀ k ∈ (QPDR.piv (P.d.pivot (P.d.group v))), βL k + βS k + frameFz C dstar (P.kind v k) ≤ betaFz C dstar (P.kind v k))
    (heng : QFEcFrz.Eng (rowC T F γ sp L e c (c.rows.get v)) (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) (QPDR.piv (P.d.pivot (P.d.group v))) (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))) Wc ε us φ)
    (hsep : SepAll (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))))
    (hread : QFEcFrzChk.LeadSecL (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v))) Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two (rowC T F γ sp L e c (c.rows.get v)) (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x) x y) Wc ε us φ) βL βS)
    (hD : QPGauge.Canon ((rowC T F γ sp L e c (c.rows.get v)).F.D (rowC T F γ sp L e c (c.rows.get v)).L))
    (htc : ∀ x y, (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) x y → ∀ j < (rowC T F γ sp L e c (c.rows.get v)).clock, QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v)) (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j)
    (hF : ∀ x y, (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) x y → ∀ b ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))),
      ‖KPhi (rowC T F γ sp L e c (c.rows.get v)) x y (piR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x y) b - KPhi (rowC T F γ sp L e c (c.rows.get v)) x y (piR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x x) b‖ ≤
        gLG (rowC T F γ sp L e c (c.rows.get v)) x b * rho (QPDR.piv (P.d.pivot (P.d.group v))) (θF b) x y)
    (hsepK : SepAllK (rowC T F γ sp L e c (c.rows.get v)) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))))
    (hne : QFEgEnd.NeFrz (rowC T F γ sp L e c (c.rows.get v)) (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))))
    (hfacts : StepFactsG (rowC T F γ sp L e c (c.rows.get v)) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))))
    (hclip : ∀ b ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))), (clip (rowC T F γ sp L e c (c.rows.get v)).L b.2.2.1).Nonempty)
    (hunif : QFEgEnd.EntryUnif (rowC T F γ sp L e c (c.rows.get v)) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) (QPDR.piv (P.d.pivot (P.d.group v))) Wc ε us φ θS) :
    QFGeoAuditR3Top.RowLeafP T F γ Λp C dstar sp G Ld P v o :=
  QFEgEnd.rowLeafP_of_engFull T F γ Λp C dstar sp G Ld P v o J θF θS hs hw hβ heng hsep hread hD htc hF
    hsepK (QFEgBr.birthRead _) (QFEgBr.sumFrz _) hne
    (birthSecL_of_entryUnif (rowC T F γ sp L e c (c.rows.get v)) hW hε hfacts hclip hunif)

end Leaf

/-! ## 5. W6 for a free own witness -/

section Free
open ImbrieModel I1RLDefs QUNear QPRun QRM12N
open QPFRowRad QPBXTCCertP QPT2Cat QFEgNeed

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ)

/-- **W6 for a free own witness from the frozen engine**: `FrozenGR` at the share `0 + (βP + βT)` from
(SEP-all), `QFEcFrz.Eng`, the presence of the bare field atom of the free site in the base state at the row's
clock, and the inventory `QFEgLd.SecInv` at the leading set of that one atom (canonical ledger). -/
theorem frozenGR_free {L : ℕ} (e : CD.Key) (c : T2Class) (h : KRow)
    {Pr : (crd (QuC e) → ℝ) → (crd (QuC e) → ℝ) → Prop} {S : Finset (crd (QuC e))} {Wc ε us : ℝ}
    {φ : crd (QuC e) → Fin L → ℝ} {βP βT : crd (QuC e) → ℝ} (s : ℤ) (h0 : 0 ≤ s) (hL : s < (L : ℤ))
    (hlt : s.toNat < L)
    (hsep : SepAll (QRRA.routeAC (rowC T F γ sp L e c h)) Pr)
    (heng : QFEcFrz.Eng (rowC T F γ sp L e c h) (QRRA.routeAC (rowC T F γ sp L e c h)).cn Pr S
      (baseFr (QRRA.routeAC (rowC T F γ sp L e c h))) Wc ε us φ)
    (hat : ∀ x y, Pr x y → ∃ j0 : (stFz (QRRA.routeAC (rowC T F γ sp L e c h)) x x).Y.st.aIdx,
      ((stFz (QRRA.routeAC (rowC T F γ sp L e c h)) x x).Y.st.atom j0).kind =
          .bare (.inl ⟨s.toNat, hlt⟩) ∧
      ∀ E : LocIso (UL L) (stFz (QRRA.routeAC (rowC T F γ sp L e c h)) x x).Y
          (stFz (QRRA.routeAC (rowC T F γ sp L e c h)) x y).Y,
        QFEgLd.SecInv S Wc ε us φ (stFz (QRRA.routeAC (rowC T F γ sp L e c h)) x x)
          (stFz (QRRA.routeAC (rowC T F γ sp L e c h)) x y) E {j0}
          ((QFEcFrz.ledC (QFEcFrz.two (rowC T F γ sp L e c h) (QRRA.routeAC (rowC T F γ sp L e c h)).cn
            (baseFr (QRRA.routeAC (rowC T F γ sp L e c h)) x) x y) Wc ε us φ).a
              (rowC T F γ sp L e c h).clock) βP βT) :
    FrozenGR (QRRA.routeAC (rowC T F γ sp L e c h)) Pr
      (OwnW.lead (QRM11.prov T F γ) L e c h (.free s)) S (fun k => 0 + (βP k + βT k)) :=
  QFEcFrzChk.frozenGR_of_eng hsep heng
    (QFEgLd.leadSecL_free T F γ sp e c h (QRRA.routeAC (rowC T F γ sp L e c h)) s h0 hL hlt hat)

end Free

/-! ## 6. Audit note on the births outside the frozen set -/

section Cov
open QPRun QPBXTCCertP QPT2Cat

/-- **At the geometry of the target of record (`geoIP F γ iTop`) `ReadCov` is trivial**, so `AdmP` puts no
condition on the births that are not recorded pivots (compare `QRCI.readCov_top` for `geoI`). -/
theorem readCov_geoIP_top (F : RuleFam) (γ : ℝ) (c : T2Class) :
    ReadCov (QRGeoKP.geoIP F γ QRCI.iTop) c :=
  fun _ _ _ _ _ => Or.inr trivial

end Cov

end QFEgAuditR4
