import imbrie.QUSupClock0F
import imbrie.QUSurPass
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QUSupWire · the support start and `opIn` at clock 0 in the types of QUSur's consumers (worker QUSup)

Round of 2026-12-07 21:00 (extra worker `QUSup`). Log: `imbrie/QU_SUP_log.md` §4.

QUSur wired the support question to two inputs: `GF.StartS` of the local start at the free mask, and
`opIn` on the local completed (`QUSur.OpInLoc`) and formal (`QUSur.OpInForm`) runs at every clock. Here:

* the support start is discharged in every consumer (`QUSup.startS_fstartY_any`, any mask, any sample):
  **`h1Stmt_F3_of_opIn`**, **`locRunHyp_F3_of_opIn`**, **`ext_of_opIn`**, **`outC_of_opIn`**,
  **`outF_of_opIn`**, **`locSupp_F3_of_opIn`** take `opIn` only;
* `opIn` at CLOCK 0 only, from the witness-side statement `QUSup.Cover0`: **`opInLoc0_of_cover`**
  (`QUSur.OpInLoc … 0`) and **`opInForm0_of_cover`** (`QUSur.OpInForm … 0`). The clocks `≥ 1` are NOT
  proved (`QU_SUP_log.md` S1: a mechanism on the definitions by which they can fail). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUSup

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FC
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QXFinal3

/-! ## 1. `opIn` at clock 0 in QUSur's types -/

section Clock0
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`QUSur.OpInLoc` at clock 0** (completed local run, any input, any rule) from `Cover0`. -/
theorem opInLoc0_of_cover (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (hC : Cover0 F γ L e r x) (ha12 : (F.Pr γ (ofBox e x)).a 1 ≤ (F.Pr γ (ofBox e x)).a 2) :
    QUSur.OpInLoc F par' γ L e r D x 0 :=
  opIn0_of_cover hW D x hC ha12

/-- **`QUSur.OpInForm` at clock 0** (formal local run, any input, any rule) from `Cover0`. -/
theorem opInForm0_of_cover (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (hC : Cover0 F γ L e r x) (ha12 : (F.Pr γ (ofBox e x)).a 1 ≤ (F.Pr γ (ofBox e x)).a 2) :
    QUSur.OpInForm F par' γ L e r D x 0 :=
  opIn0F_of_cover hW D x hC ha12

end Clock0

/-! ## 2. The consumers with the support start discharged -/

/-- **QUGCd's (H1) at `F3` from `opIn` alone** (every `q`, `γ` in range). -/
theorem h1Stmt_F3_of_opIn (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ)
    (hop : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
      ∀ x ∈ Dr'' (F3 P q) par' γ L e n r, ∀ D : Diag L, ∀ t < jOf (F3 P q).par e,
        QUSur.OpInLoc (F3 P q) par' γ L e r.1 D x t) :
    QUGCdStmt.H1Stmt (F3 P q) par' γ :=
  QUSur.h1Stmt_F3_of_opIn P q hγ (fun L _ _ _ _ _ _ => startS_fstartY_any _ _ _ _ _ L _) hop

/-- **QUGCd's `LocRunHyp` at `F3` from `opIn` alone** (one row witness, input, rule). -/
theorem locRunHyp_F3_of_opIn (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (hop : ∀ t < jOf (F3 P q).par e, QUSur.OpInLoc (F3 P q) par' γ L e r D x t) :
    QUGCdRun.LocRunHyp (F3 P q) par' γ L e r D x :=
  QUSur.locRunHyp_F3_of_opIn P q hγ hW D x (startS_fstartY_any _ _ _ _ _ L _) hop

/-- **The field `ext` at a witnessed row from `opIn` alone** (QUSur's `ext_of_opIn` without its
support-start hypothesis). -/
theorem ext_of_opIn {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty)
    (hop : ∀ x ∈ Dr'' F par' γ L e n r, ∀ t < jOf F.par e, QUSur.OpInLoc F par' γ L e r.1 (F.D L) x t) :
    ∀ x ∈ Dr'' F par' γ L e n r, Fr'' F par' γ L e n r x = QUT1Ref.Fe F par' γ L e r.1 x :=
  QUSur.ext_of_opIn hL hCA hne (fun _ _ => startS_fstartY_any _ _ _ _ _ L _) hop

section Out
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **QULh's `outC` from `opIn` alone.** -/
theorem outC_of_opIn {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j) {k : ℕ} (hk : k ≤ j)
    (hop : ∀ t ≤ k, QUSur.OpInLoc F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) t)
    (Km : Finset (Fin L)) :
    QULh.SuppOut Km
      (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
        (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
          (decH r.1) k)) :=
  QUSur.outC_of_opIn hL hCA hW (startS_fstartY_any _ _ _ _ _ L _) hk hop Km

/-- **QULh's `outF` from the formal `opIn` alone.** -/
theorem outF_of_opIn {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j) {k : ℕ} (hk : k ≤ j + 1)
    (hop : ∀ t < k, QUSur.OpInForm F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) t)
    (A : Finset (Fin L)) :
    QULh.SuppOut A
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)) :=
  QUSur.outF_of_opIn hL hCA hW (startS_fstartY_any _ _ _ _ _ L _) hk hop A

end Out

/-- **QULp's hypothesis of the local pass at `F3` from the two `opIn` alone.** -/
theorem locSupp_F3_of_opIn (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3 P q) par' γ L e r ω H μ j)
    (hop : ∀ t < jOf (F3 P q).par e,
      QUSur.OpInLoc (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) t)
    (hopF : ∀ t < j, QUSur.OpInForm (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) t) :
    QULp.LocSupp (F3 P q) par' γ L e r ω j :=
  QUSur.locSupp_F3_of_opIn P q hγ hW (startS_fstartY_any _ _ _ _ _ L _) hop hopF

end QUSup

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUSup
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FC
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QXFinal3

theorem locRunHyp_F3_of_opIng (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (hop : ∀ t < jOf (F3g Crec P q).par e, QUSur.OpInLoc (F3g Crec P q) par' γ L e r D x t) :
    QUGCdRun.LocRunHyp (F3g Crec P q) par' γ L e r D x :=
  QUSur.locRunHyp_F3_of_opIng P q hγ hW D x (startS_fstartY_any _ _ _ _ _ L _) hop

theorem locSupp_F3_of_opIng (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j)
    (hop : ∀ t < jOf (F3g Crec P q).par e,
      QUSur.OpInLoc (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) t)
    (hopF : ∀ t < j, QUSur.OpInForm (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) t) :
    QULp.LocSupp (F3g Crec P q) par' γ L e r ω j :=
  QUSur.locSupp_F3_of_opIng P q hγ hW (startS_fstartY_any _ _ _ _ _ L _) hop hopF

end QUSup
