import imbrie.QUSurOne
import imbrie.QUSurMeta
import imbrie.QULpDT
import imbrie.QUGCdExt
import imbrie.QUGCdCollar
import imbrie.QUDRFin
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QUSurLoc · `QUGCdRun.LocRunHyp` of the local run from the operator clause `opIn` and the start

Round of 2026-12-07 21:00, worker `QUSur`. Log: `imbrie/QU_SUR_log.md`.

`QUGCdReg2.clockLoc_of_wit` left six clauses of `QUGCdRun.ClockLoc` on the local run: `diag`, `orig`,
`opIn`, `one`, `G4`, `pendFin`. `QUSurMeta` proves `orig`, `pendFin`, `G4`; `QUSurOne` proves `one`; here
`diag` is derived INSIDE the induction over clocks: at clock `N`, DT's frame clauses (QULp's
`QULp.dtf_wRunC`, which reads only `ClockLoc` at the clocks `< N`) give DT2 (`PX.DT.diagAll_of`: the
corrected split of EVERY operator is diagonal in the working frame), hence the split of every ordinary
record (`PX.DT.gd_diag_of_diagAll`): GF's `gd_diag_wRunC` needs `AdmC` only to run this same induction.
So `ClockLoc` at every clock of the local run follows from the support start and `opIn` alone:

* `OpInLoc` (the clause `opIn` of one clock, verbatim), `jOf_wit` (the row's clock is the witness's);
* **`clockLoc_of_opIn`**: `ClockLoc` at every clock `< jOf F.par e` of the local run (any input, any
  rule), from `LegalRunHyp`, `C_ph q₊ + 2 G ≤ A`, a row witness, `GF.StartS` of the local start and
  `OpInLoc` at those clocks;
* **`locRunHyp_of_opIn`**: `QUGCdRun.LocRunHyp` in its exact form;
* **`h1Stmt_of_opIn`**: QUGCd's (H1) (`QUGCdStmt.H1Stmt`) from the start and `opIn` at every point of
  `Dr''` of every witnessed row and every rule;
* at `F3`: `hCA_F3` (`183 · 19/10 + 2 · 216 ≤ 10^16`), **`locRunHyp_F3_of_opIn`**, **`h1Stmt_F3_of_opIn`**.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUSur

open ImbrieModel PX PX.RS I1OpStep I1OpRun
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK

/-- **The operator clause `opIn` of clock `t` of the local run** (the field `opIn` of
`QUGCdRun.ClockLoc` verbatim): every bare or positive atom of the state after the pass that is assigned
to a birth of the clock acts inside the clip of the birth's declared guard. -/
def OpInLoc (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (D : Diag L)
    (x : coords e → ℝ) (t : ℕ) : Prop :=
  ∀ (τ : TIx L (birthsAt (decH r.1) t)) (i : (QUGCdStmt.passD F par' γ L e r D x t).st.aIdx),
    AsgAtom (QUGCdStmt.passD F par' γ L e r D x t) (tB τ) i →
    ¬ ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).op

section Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The clock of the row is the witness's clock** (the schedule `P.a = par.a`). -/
theorem jOf_wit {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hW : RowWit F par' γ L e r ω H μ j) :
    jOf F.par e = j :=
  jOf_eq ((hL.sched.a (j + 1)).symm.trans hW.2.2.2.2.1)

/-- **`ClockLoc` at the clocks `< M` of the local run from `opIn` and the support start** (any input
`x`, any rule `D`, any horizon `M ≤ j + 1` of the row witness): the register clauses from the row witness
(`QUGCdReg2.clockLoc_of_wit`), `orig`, `pendFin`, `G4` (`QUSurMeta`), `one` (`QUSurOne`), and `diag` from
DT2 at the clock, whose frame clauses are carried by the clauses of the earlier clocks
(`QULp.dtf_wRunC`). -/
theorem clockLoc_upto {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (h0 : GF.StartS (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)))
    {M : ℕ} (hM : M ≤ j + 1) (hop : ∀ t < M, OpInLoc F par' γ L e r D x t) :
    ∀ t < M, QUGCdRun.ClockLoc par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) t := by
  have hε : 0 ≤ (WT F par' γ (ofBox e x)).P.ε := hL.valid.ε_pos.le
  have hsingle : ∀ c, ∃ i, (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L
      (F.plus L)).st.part.cell c = {i} := fun c => ⟨c, Partition.single_cell c⟩
  have hB0 : I1VFrame.FBf (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L
      (F.plus L)).st (cc I1Geom.reg0) := I1VAlong.FBf_of_gates_one _ _ fun _ => rfl
  have key : ∀ t, t < M → QUGCdRun.ClockLoc par' (WT F par' γ (ofBox e x)) D
      (ofBox e x) 0 (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
      I1Geom.reg0 (decH r.1) t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      have ihN : ∀ s < t, QUGCdRun.ClockLoc par' (WT F par' γ (ofBox e x)) D
          (ofBox e x) 0 (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1) s := fun s hs => ih s hs (by omega)
      have hNj : t ≤ j := by omega
      have hI := QULp.dtf_wRunC (par := par') (W := WT F par' γ (ofBox e x)) (D := D)
        (ω := ofBox e x) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1) rfl hε h0 hsingle rfl t ihN t
        le_rfl
      obtain ⟨⟨hR, -⟩, -⟩ := QUGCdRun.h1_wRunC h0 rfl t ihN t le_rfl
      have hreg := QUGCdReg.reg_runLD hW D x (t := t) (by omega)
      have hd := PX.DT.diagAll_of par' hI.frame hreg.regDisj hI.ord
        (PX.DT.wRunC_FBf par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
          (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
          (decH r.1) hB0 t) (fun k => hR.s.diag k) hR.herm hI.tabLoc hI.gap
      exact QUGCdReg2.clockLoc_of_wit hW D x hNj (PX.DT.gd_diag_of_diagAll hd)
        (orig_loc hL hW D x (by omega)) (hop t ht) (one_loc hL hCA hW D x hNj)
        (g4_loc hL hW D x hNj) (pendFin_loc hL hW D x (by omega))
  exact key

/-- **`ClockLoc` at every clock `< jOf` of the local run from `opIn` and the support start**. -/
theorem clockLoc_of_opIn {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (h0 : GF.StartS (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)))
    (hop : ∀ t < jOf F.par e, OpInLoc F par' γ L e r D x t) :
    ∀ t < jOf F.par e, QUGCdRun.ClockLoc par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) t :=
  clockLoc_upto hL hCA hW D x h0 (by rw [jOf_wit hL hW]; omega) hop

/-- **`QUGCdRun.LocRunHyp` from `opIn` and the support start**, in its exact form (any input, any
rule). -/
theorem locRunHyp_of_opIn {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (h0 : GF.StartS (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)))
    (hop : ∀ t < jOf F.par e, OpInLoc F par' γ L e r D x t) :
    QUGCdRun.LocRunHyp F par' γ L e r D x :=
  ⟨h0, clockLoc_of_opIn hL hCA hW D x h0 hop⟩

/-- **The field `start` of QUGCe's `QUGCeGuard.ZoneIn6`** (GF's metadata start of the local start at the
free mask; stated open there): `startM_free`. -/
theorem zone_start {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (x : coords e → ℝ) :
    GF.StartM (F.Pr γ (ofBox e x)) (QUGCeRun.startL F par' γ L e r x) I1Geom.reg0 :=
  startM_free hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L)

end Loc

/-- **QUGCd's (H1) from the support start and `opIn`** at every point of `Dr''` of every witnessed row,
for every rule. -/
theorem h1Stmt_of_opIn {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (h0 : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → ∀ x ∈ Dr'' F par' γ L e n r,
      GF.StartS (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L)))
    (hop : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → ∀ x ∈ Dr'' F par' γ L e n r,
      ∀ D : Diag L, ∀ t < jOf F.par e, OpInLoc F par' γ L e r.1 D x t) :
    QUGCdStmt.H1Stmt F par' γ :=
  QUGCdRun.h1_of_locRun fun L e n r hne x hx D => by
    obtain ⟨ω, hω⟩ := hne
    obtain ⟨H, μ, j, hW⟩ := QUGCdCollar.rowWit_of_rowBase'' hω
    exact locRunHyp_of_opIn hL hCA hW D x (h0 L e n r ⟨ω, hω⟩ x hx) (hop L e n r ⟨ω, hω⟩ x hx D)

/-- **The extension `Fr'' = Fe` on `Dr''`** (the support route of the field `ext`,
`QUGCdExt.ext_of_locRun`) at a witnessed row, from the support start and `opIn` of the local runs at the
rule `F.D L`, at every point of `Dr''`. -/
theorem ext_of_opIn {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty)
    (h0 : ∀ x ∈ Dr'' F par' γ L e n r,
      GF.StartS (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L)))
    (hop : ∀ x ∈ Dr'' F par' γ L e n r, ∀ t < jOf F.par e, OpInLoc F par' γ L e r.1 (F.D L) x t) :
    ∀ x ∈ Dr'' F par' γ L e n r, Fr'' F par' γ L e n r x = QUT1Ref.Fe F par' γ L e r.1 x := by
  obtain ⟨ω, hω⟩ := hne
  obtain ⟨H, μ, j, hW⟩ := QUGCdCollar.rowWit_of_rowBase'' hω
  exact QUGCdExt.ext_of_locRun ⟨ω, hω⟩ fun x hx =>
    locRunHyp_of_opIn hL hCA hW (F.D L) x (h0 x hx) (hop x hx)

/-! ## At `F3` -/

section F3
open QXFinal3

/-- **The parameter condition of `one` at `F3`**: `C_ph q₊ + 2 G = 183 · 19/10 + 432 ≤ A = 10^16`. -/
theorem hCA_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) :
    ((F3 P q).P γ).Cph * (F3 P q).par.qp + 2 * (F3 P q).par.G ≤ (F3 P q).par.A := by
  have h1 : ((F3 P q).P γ).Cph = 183 := rfl
  have h2 : (F3 P q).par.qp = 19 / 10 := rfl
  have h3 : (F3 P q).par.G = 216 := rfl
  have h4 : (F3 P q).par.A = 10 ^ 16 := rfl
  rw [h1, h2, h3, h4]
  norm_num

/-- **`QUGCdRun.LocRunHyp` at `F3`** (every `q`, `γ` in range) from a row witness, the support start
and `opIn`. -/
theorem locRunHyp_F3_of_opIn (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (h0 : GF.StartS (FC.fstartY ((F3 P q).Pr γ (ofBox e x)) ((F3 P q).n γ) (maskL e r) (ofBox e x) 0 L
      ((F3 P q).plus L)))
    (hop : ∀ t < jOf (F3 P q).par e, OpInLoc (F3 P q) par' γ L e r D x t) :
    QUGCdRun.LocRunHyp (F3 P q) par' γ L e r D x :=
  locRunHyp_of_opIn (QUDRFin.legal_F3 P q hγ) (hCA_F3 P q γ) hW D x h0 hop

/-- **QUGCd's (H1) at `F3`** (every `q`, `γ` in range) from the support start and `opIn`. -/
theorem h1Stmt_F3_of_opIn (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ)
    (h0 : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
      ∀ x ∈ Dr'' (F3 P q) par' γ L e n r,
      GF.StartS (FC.fstartY ((F3 P q).Pr γ (ofBox e x)) ((F3 P q).n γ) (maskL e r.1) (ofBox e x) 0 L
        ((F3 P q).plus L)))
    (hop : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
      ∀ x ∈ Dr'' (F3 P q) par' γ L e n r, ∀ D : Diag L, ∀ t < jOf (F3 P q).par e,
        OpInLoc (F3 P q) par' γ L e r.1 D x t) :
    QUGCdStmt.H1Stmt (F3 P q) par' γ :=
  h1Stmt_of_opIn (QUDRFin.legal_F3 P q hγ) (hCA_F3 P q γ) h0 hop

end F3

end QUSur

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QUSur
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX PX.RS
open QPT1Price QPRLT1
open QXFinal3

theorem hCA_F3g (P : DisorderLaw) (q : Par) (γ : ℝ) :
    ((F3g Crec P q).P γ).Cph * (F3g Crec P q).par.qp + 2 * (F3g Crec P q).par.G ≤ (F3g Crec P q).par.A := by
  have h1 : ((F3g Crec P q).P γ).Cph = 183 := rfl
  have h2 : (F3g Crec P q).par.qp = 19 / 10 := rfl
  have h3 : (F3g Crec P q).par.G = 216 := rfl
  have h4 : (F3g Crec P q).par.A = 10 ^ 16 := rfl
  rw [h1, h2, h3, h4]
  norm_num

theorem locRunHyp_F3_of_opIng (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    (h0 : GF.StartS (FC.fstartY ((F3g Crec P q).Pr γ (ofBox e x)) ((F3g Crec P q).n γ) (maskL e r) (ofBox e x) 0 L
      ((F3g Crec P q).plus L)))
    (hop : ∀ t < jOf (F3g Crec P q).par e, OpInLoc (F3g Crec P q) par' γ L e r D x t) :
    QUGCdRun.LocRunHyp (F3g Crec P q) par' γ L e r D x :=
  locRunHyp_of_opIn (QUDRFin.legal_F3g P q hγ) (hCA_F3g (Crec := Crec) P q γ) hW D x h0 hop

end QUSur
