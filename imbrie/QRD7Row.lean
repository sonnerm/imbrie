import imbrie.QPD7Loc
import imbrie.QPFRowII
import imbrie.QPGaugeAlg
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUO2aRun
import imbrie.QUP3Gauge
import imbrie.QPRun

/-! # QRD7Row · D7: the factorised gauge induction at a GENERIC formal row (`GaugeG`)

Roadmap item D7. Log: `QR_D7_log.md`.

`QPD7.stepHypF_row` / `fe_eq_gauge_loc` are written for the Type I row (`Wy`, `ZAy`, `ownAt`, `provG`, `Rj`, `bsj`
of `QUP3Gauge`). The generic row `QPFRow.FormalRow` (Dan's plan A3) reads the same run copy
`QUO2aRun.wRunR` through `runG`, so the induction transfers verbatim. Here:

* `ClockLocG ρ rt ref x y j`: the clock bundle at a generic row (all about the local run at `y`, except
  `RefLocG` about the reference at `x`);
* **`stepHypF_gen`**, **`gaugeG_of_clockLoc`**: `QPFRow.GaugeG rt` for every route `rt` whose provider is the
  aligned provider `alignedG ρ ref` on the tested births (and the run's rule `D_full`), from the bundle at every
  clock before the row's;
* `own_supp_loc_gen`, `clockLocG_of_loc`: the support clauses from QUGCd's `LocRunHyp` of the generic local run
  (`QUGCdRun.h1_wRunC` is generic in the run's data), so the bundle reduces to `LocRunHypG` at `y`, (S), (TC)
  and `RefLocG`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QRD7

open MBL Matrix ImbrieModel PX PX.PW PX.RS QPGauge I1OpStep I1OpRun QUO2aRun QUP3 QPFRow QPD7 QPRun

variable (ρ : FormalRow)

/-- The births of clock `j` of the row's history. -/
abbrev bsG (j : ℕ) : List Trip := birthsAt ρ.hist j

/-- The local run at `y` as a provider copy. -/
abbrev runAG (y : ρ.κ → ℝ) (j : ℕ) : I1WRun.WSt ρ.L := runG ρ (ownG ρ y) (fun _ _ => false) y j

/-- The post-pass state of the local run at clock `j`. -/
abbrev ZAG (y : ρ.κ → ℝ) (j : ℕ) : GState ρ.L := PX.FC.wPassC ρ.par' (W ρ y) (runAG ρ y j)

/-- The register of the step of clock `j`. -/
abbrev RgG (y : ρ.κ → ℝ) (j : ℕ) : PP.Reg := regAt (W ρ y) (bsG ρ j) (runAG ρ y j)

/-- The post-pass state of the gauge run of route `rt`, base `x`, at `y`. -/
abbrev ZGG (rt : RouteG ρ) (x y : ρ.κ → ℝ) (j : ℕ) : GState ρ.L :=
  PX.FC.wPassC ρ.par' (W ρ y) (runG ρ (gaugeProvG ρ rt.T rt.pv x y) rt.cn y j)

/-- The step datum of the local run at clock `j`. -/
abbrev gAG (y : ρ.κ → ℝ) (j : ℕ) : GData (ZAG ρ y j) :=
  stepDataT (W ρ y).P (ZAG ρ y j) (RgG ρ y j) (bsG ρ j)
    (fun i => ownG ρ y j ((bsG ρ j).get i) (ZAG ρ y j))

/-- The step datum of the gauge run at clock `j`. -/
abbrev gGG (rt : RouteG ρ) (x y : ρ.κ → ℝ) (j : ℕ) : GData (ZGG ρ rt x y j) :=
  stepDataT (W ρ y).P (ZGG ρ rt x y j) (RgG ρ y j) (bsG ρ j)
    (fun i => gaugeProvG ρ rt.T rt.pv x y j ((bsG ρ j).get i) (ZGG ρ rt x y j))

/-- **The aligned provider of base `x`**: on a birth, the aligned rotation `QUO2b.rotAc` of the birth matrix of
the current state against the reference `ref x j q`. -/
def alignedG (ref : (ρ.κ → ℝ) → ℕ → Trip → unitaryGroup (Config ρ.L) ℂ) (x : ρ.κ → ℝ) : Prov ρ.L :=
  fun j q Z => QUO2b.rotAc (clip ρ.L q.2.1) (ref x j q) (birthOp (ρ.F.Pr ρ.γ (ρ.emb x)) Z q.1 q.2.1)

/-- **(S)** the tested births of clock `j` have Hermitian slices with simple spectrum at `y`. -/
def SimpleG (T : Bix → Prop) (y : ρ.κ → ℝ) (j : ℕ) : Prop :=
  ∀ τ : TIx ρ.L (bsG ρ j), T (j, (bsG ρ j).get τ.1) →
    ∀ e' : BHFibers.Outside (clip ρ.L ((bsG ρ j).get τ.1).2.1),
      ∃ h : (BHFibers.slice (clip ρ.L ((bsG ρ j).get τ.1).2.1)
          (birthOp (W ρ y).P (ZAG ρ y j) ((bsG ρ j).get τ.1).1 ((bsG ρ j).get τ.1).2.1) e').IsHermitian,
        Function.Injective h.eigenvalues

/-- **(AD)** the atoms left unassigned by the births of clock `j` are diagonal. -/
def DiagUAG (y : ρ.κ → ℝ) (j : ℕ) : Prop :=
  ∀ a, (gAG ρ y j).asgA a = none → ((ZAG ρ y j).st.atom a).op.IsDiag

/-- **(TC)** at the births whose table the gauge run writes canonically. -/
def TabCanonG (cn : TabMode) (y : ρ.κ → ℝ) (j : ℕ) : Prop :=
  ∀ τ : TIx ρ.L (bsG ρ j), cn j ((bsG ρ j).get τ.1) = true →
    (gAG ρ y j).Ftab τ = canonTab (clip ρ.L (tB τ)) ((gAG ρ y j).Atab τ)

/-- **`RefLoc`**: the reference of a tested birth is supported on the birth's new cell of the step. -/
def RefLocG (T : Bix → Prop) (ref : (ρ.κ → ℝ) → ℕ → Trip → unitaryGroup (Config ρ.L) ℂ)
    (x y : ρ.κ → ℝ) (j : ℕ) : Prop :=
  ∀ τ : TIx ρ.L (bsG ρ j), T (j, (bsG ρ j).get τ.1) →
    MFI.SupportedOn ((sPart ρ.L (RgG ρ y j)).cell (sCell (RgG ρ y j) (bsG ρ j) τ))
      (ref x j ((bsG ρ j).get τ.1)).val

/-- **The clock bundle at a generic row.** -/
structure ClockLocG (T : Bix → Prop) (cn : TabMode)
    (ref : (ρ.κ → ℝ) → ℕ → Trip → unitaryGroup (Config ρ.L) ℂ) (x y : ρ.κ → ℝ) (j : ℕ) : Prop where
  fa : I1VFrame.FA (ZAG ρ y j).st
  coarsen : I1VCompose.Coarsen (ZAG ρ y j) (RgG ρ y j)
  birthLoc : I1VFrame.BirthLoc (W ρ y).P (ZAG ρ y j) (RgG ρ y j) (bsG ρ j)
  refLoc : RefLocG ρ T ref x y j
  simple : SimpleG ρ T y j
  diagUA : DiagUAG ρ y j
  tabCanon : TabCanonG ρ cn y j

/-- The gauge run's rotation of a birth at the conjugated post-pass state. -/
theorem provG_eval_gen (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (rt : RouteG ρ)
    (ref : (ρ.κ → ℝ) → ℕ → Trip → unitaryGroup (Config ρ.L) ℂ)
    (hpv : ∀ x, rt.pv x = alignedG ρ ref x) (x y : ρ.κ → ℝ) (j : ℕ) (Ψ : Phase (Config ρ.L))
    (gs : Fin (ZAG ρ y j).st.part.n → unitaryGroup (Config ρ.L) ℂ) (U : unitaryGroup (Config ρ.L) ℂ)
    (hZ : ZGG ρ rt x y j = cjG Ψ (ZAG ρ y j) gs U) (q : Trip) :
    gaugeProvG ρ rt.T rt.pv x y j q (ZGG ρ rt x y j) =
      if rt.T (j, q) then
        QUO2b.rotAc (clip ρ.L q.2.1) (ref x j q) (cj Ψ.U (birthOp (W ρ y).P (ZAG ρ y j) q.1 q.2.1))
      else sRot (W ρ y).P (QPDFull.Dfull ρ.L) (cjG Ψ (ZAG ρ y j) gs U) q.1 q.2.1 := by
  show mixProv rt.T (rt.pv x) (ownG ρ y) j q (ZGG ρ rt x y j) = _
  unfold mixProv
  rw [hZ]
  by_cases hT : rt.T (j, q)
  · simp only [hT, ↓reduceIte]
    rw [hpv x]
    show QUO2b.rotAc (clip ρ.L q.2.1) (ref x j q)
      (birthOp (ρ.F.Pr ρ.γ (ρ.emb x)) (cjG Ψ (ZAG ρ y j) gs U) q.1 q.2.1) = _
    rw [birthOp_cjG (ρ.F.Pr ρ.γ (ρ.emb x)) Ψ (ZAG ρ y j) gs U q.1 q.2.1]
    rfl
  · simp only [hT, ↓reduceIte]
    show sRot (W ρ y).P (ρ.F.D ρ.L) (cjG Ψ (ZAG ρ y j) gs U) q.1 q.2.1 = _
    rw [hD]

/-- **The clock hypotheses of D7 (factorised form) at a generic row, from the clock bundle.** -/
theorem stepHypF_gen (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (rt : RouteG ρ)
    (ref : (ρ.κ → ℝ) → ℕ → Trip → unitaryGroup (Config ρ.L) ℂ)
    (hpv : ∀ x, rt.pv x = alignedG ρ ref x) (x y : ρ.κ → ℝ) (j : ℕ)
    (h : ClockLocG ρ rt.T rt.cn ref x y j) :
    StepHypF (W ρ y) (ownG ρ y) (gaugeProvG ρ rt.T rt.pv x y) rt.cn j (bsG ρ j) (ZAG ρ y j)
      (ZGG ρ rt x y j) (RgG ρ y j) := by
  have hTA : ∀ c', MFI.SupportedOn ((sPart ρ.L (RgG ρ y j)).cell c') ((gAG ρ y j).T c' : Op ρ.L) :=
    fun c' => I1VFrame.T_supp (W ρ y).P (ρ.F.D ρ.L) (ZAG ρ y j) (RgG ρ y j) (bsG ρ j) h.birthLoc c'
  refine ⟨fun Ψ hp hfac hFAg => ?_, congrArg Subtype.val (S_outT (W ρ y).P (ZAG ρ y j) (RgG ρ y j)
    (bsG ρ j) (fun i => ownG ρ y j ((bsG ρ j).get i) (ZAG ρ y j)) (fun _ => false) h.fa hTA h.coarsen)⟩
  obtain ⟨gs, U, hZ, -⟩ := hp
  have hev := provG_eval_gen ρ hD rt ref hpv x y j Ψ gs U hZ
  have hbirth : ∀ τ : TIx ρ.L (bsG ρ j),
      (∃ q' : Phase (Config ρ.L),
        (gaugeProvG ρ rt.T rt.pv x y j ((bsG ρ j).get τ.1) (ZGG ρ rt x y j)).val =
          q'.U.val * (ownG ρ y j ((bsG ρ j).get τ.1) (ZAG ρ y j)).val * star Ψ.U.val) ∧
      MFI.SupportedOn ((sPart ρ.L (RgG ρ y j)).cell (sCell (RgG ρ y j) (bsG ρ j) τ))
        (gaugeProvG ρ rt.T rt.pv x y j ((bsG ρ j).get τ.1) (ZGG ρ rt x y j)).val := by
    intro τ
    set q := (bsG ρ j).get τ.1 with hq
    obtain ⟨hcl, hKs⟩ := h.birthLoc τ
    have hKg := cj_supp_of_factorised h.coarsen hfac _ hKs
    have hown : (ownG ρ y j q (ZAG ρ y j)).val =
        (QPDFull.rotF (clip ρ.L q.2.1) (birthOp (W ρ y).P (ZAG ρ y j) q.1 q.2.1)).val := by
      show (sRot (W ρ y).P (ρ.F.D ρ.L) (ZAG ρ y j) q.1 q.2.1).val = _
      rw [hD, QPDFull.sRot_Dfull]
    rw [hev q, hown]
    by_cases hT : rt.T (j, q)
    · simp only [hT, ↓reduceIte]
      exact ⟨rotAc_cjG_phase (clip ρ.L q.2.1) (ref x j q)
          (birthOp (W ρ y).P (ZAG ρ y j) q.1 q.2.1) Ψ (h.simple τ hT),
        rotAc_supp hcl (h.refLoc τ hT) hKg⟩
    · simp only [hT, ↓reduceIte]
      obtain ⟨q', hq'⟩ := sRot_cjG_phase (W ρ y).P Ψ (ZAG ρ y j) gs U q.1 q.2.1
      refine ⟨⟨q', by rw [hq', QPDFull.sRot_Dfull]⟩, ?_⟩
      refine I1VFrame.sRot_supp (W ρ y).P (QPDFull.Dfull ρ.L) (cjG Ψ (ZAG ρ y j) gs U) hcl ?_
      rw [birthOp_cjG]
      exact hKg
  have hTG : ∀ c', MFI.SupportedOn ((sPart ρ.L (RgG ρ y j)).cell c') ((gGG ρ rt x y j).T c' : Op ρ.L) :=
    T_suppT _ _ _ _ _ fun τ => (hbirth τ).2
  obtain ⟨Ψ', hfac', hT⟩ := tallT_gauge (W ρ y).P (ZAG ρ y j) (ZGG ρ rt x y j) (RgG ρ y j) (bsG ρ j)
    (fun i => ownG ρ y j ((bsG ρ j).get i) (ZAG ρ y j))
    (fun i => gaugeProvG ρ rt.T rt.pv x y j ((bsG ρ j).get i) (ZGG ρ rt x y j))
    h.coarsen hfac hTA hTG fun τ => (hbirth τ).1
  have hcoG : I1VCompose.Coarsen (ZGG ρ rt x y j) (RgG ρ y j) := by
    rw [hZ]
    exact h.coarsen
  refine ⟨Ψ', hfac', hT, fun a ha => ?_, fun τ hc => ?_, ?_, ?_⟩
  · exact (cj_of_isDiag Ψ (h.diagUA a ha)).trans (cj_of_isDiag Ψ' (h.diagUA a ha)).symm
  · rw [h.tabCanon τ hc, canonTab_cj, cj_of_isDiag Ψ' (canonTab_isDiag _ _)]
  · exact congrArg Subtype.val (S_outT (W ρ y).P (ZGG ρ rt x y j) (RgG ρ y j) (bsG ρ j)
      (fun i => gaugeProvG ρ rt.T rt.pv x y j ((bsG ρ j).get i) (ZGG ρ rt x y j))
      (fun τ => rt.cn j ((bsG ρ j).get τ.1)) hFAg hTG hcoG)
  · exact FA_outR _ _ _ _ _ _ hFAg hTG

/-- **QUGCd's `LocRunHyp` of the generic local run at `y`**: the support start and `ClockLoc` of every clock
before the row's. -/
def LocRunHypG (y : ρ.κ → ℝ) : Prop :=
  GF.StartS (start ρ y) ∧
    ∀ j < ρ.clock, QUGCdRun.ClockLoc ρ.par' (W ρ y) (ρ.F.D ρ.L) (ρ.emb y) 0 (start ρ y) I1Geom.reg0 ρ.hist j

/-- **(F-a), coarsening, (BL), (F-c)** at every clock before the row's, from `LocRunHypG`. -/
theorem own_supp_loc_gen (y : ρ.κ → ℝ) (h : LocRunHypG ρ y) {j : ℕ} (hj : j < ρ.clock) :
    I1VFrame.FA (ZAG ρ y j).st ∧ I1VCompose.Coarsen (ZAG ρ y j) (RgG ρ y j) ∧
      I1VFrame.BirthLoc (W ρ y).P (ZAG ρ y j) (RgG ρ y j) (bsG ρ j) ∧ I1VFrame.FC (ZAG ρ y j).st := by
  have hrun := QUGCdRun.h1_wRunC (par := ρ.par') (W := W ρ y) (D := ρ.F.D ρ.L) (ω := ρ.emb y) (o := 0)
    (F0 := I1Geom.reg0) (H := ρ.hist) h.1 rfl ρ.clock h.2
  have hR := (hrun j hj.le).1.1
  have hBL := ((hrun j hj.le).2 hj).1
  obtain ⟨hfa, hco, hfc⟩ := pass_loc hR (h.2 j hj)
  have hrunEq : runAG ρ y j = FC.wRunC ρ.par' (W ρ y) (ρ.F.D ρ.L) (ρ.emb y) 0 (start ρ y) I1Geom.reg0
      ρ.hist j := runG_own ρ y j
  unfold ZAG RgG bsG
  rw [hrunEq]
  exact ⟨hfa, hco, hBL, hfc⟩

/-- **The clock bundle from `LocRunHypG`, (S), `RefLocG` and (TC).** The unassigned atoms are diagonal by
(F-c) (`QUP3.diagUnassigned_of_FC` in its generic form below). -/
theorem clockLocG_of_loc (T : Bix → Prop) (cn : TabMode)
    (ref : (ρ.κ → ℝ) → ℕ → Trip → unitaryGroup (Config ρ.L) ℂ) (x y : ρ.κ → ℝ)
    (h : LocRunHypG ρ y) {j : ℕ} (hj : j < ρ.clock) (hS : SimpleG ρ T y j)
    (hR : RefLocG ρ T ref x y j) (hTC : TabCanonG ρ cn y j) :
    ClockLocG ρ T cn ref x y j := by
  obtain ⟨hfa, hco, hbl, hfc⟩ := own_supp_loc_gen ρ y h hj
  exact ⟨hfa, hco, hbl, hR, hS, fun a _ => hfc a, hTC⟩

/-- **`GaugeG` at a generic row** (P3b): for every route whose provider is the aligned provider of `ref` and a
family with the rule `D_full`, from the clock bundle at every clock before the row's (at least one). -/
theorem gaugeG_of_clockLoc (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (rt : RouteG ρ)
    (ref : (ρ.κ → ℝ) → ℕ → Trip → unitaryGroup (Config ρ.L) ℂ)
    (hpv : ∀ x, rt.pv x = alignedG ρ ref x) (h0 : ρ.clock ≠ 0)
    (h : ∀ x ∈ ρ.dom, ∀ y ∈ ρ.dom, ∀ j < ρ.clock, ClockLocG ρ rt.T rt.cn ref x y j) :
    GaugeG rt := by
  intro x hx y hy
  have hFA0 : I1VFrame.FA (start ρ y).st := (h x hx y hy 0 (Nat.pos_of_ne_zero h0)).fa
  have hz := eref_runF ρ.par' (W ρ y) (ownG ρ y) (gaugeProvG ρ rt.T rt.pv x y) rt.cn (ρ.emb y) 0
    (start ρ y) I1Geom.reg0 ρ.hist ρ.clock hFA0
    (fun j hj => stepHypF_gen ρ hD rt ref hpv x y j (h x hx y hy j hj))
  obtain ⟨Ψ, ⟨⟨gs, U, hY, -⟩, -, -⟩, -, -⟩ := run_relF ρ.par' (W ρ y) (ownG ρ y)
    (gaugeProvG ρ rt.T rt.pv x y) rt.cn (ρ.emb y) 0 (start ρ y) I1Geom.reg0 ρ.hist ρ.clock hFA0
    (fun j hj => stepHypF_gen ρ hD rt ref hpv x y j (h x hx y hy j hj)) ρ.clock le_rfl
  have hplus : (runG ρ (gaugeProvG ρ rt.T rt.pv x y) rt.cn y ρ.clock).Y.st.plus =
      (runG ρ (ownG ρ y) (fun _ _ => false) y ρ.clock).Y.st.plus := by
    show (wRunR ρ.par' (W ρ y) (gaugeProvG ρ rt.T rt.pv x y) rt.cn (ρ.emb y) 0 (start ρ y)
      I1Geom.reg0 ρ.hist ρ.clock).Y.st.plus = _
    rw [hY]
    rfl
  show readG ρ (runG ρ (ownG ρ y) (fun _ _ => false) y ρ.clock) =
    readG ρ (runG ρ (gaugeProvG ρ rt.T rt.pv x y) rt.cn y ρ.clock)
  unfold readG
  rw [hplus]
  exact congrArg₂ (· - ·) (hz _).symm (hz _).symm

/-- **The register of a step is the same at every point of a generic row.** -/
theorem RgG_point (x y : ρ.κ → ℝ) (j : ℕ) : RgG ρ x j = RgG ρ y j := by
  have h := wRunR_kF ρ.par' ρ.par' (W ρ x) (W ρ y) rfl (ownG ρ x) (ownG ρ y)
    (fun _ _ => false) (fun _ _ => false) (ρ.emb x) (ρ.emb y) 0 0 (start ρ x) (start ρ y) I1Geom.reg0
    ρ.hist rfl j
  unfold RgG regAt runAG runG
  rw [h.1, h.2]
  rfl

/-- **The run's own rotation of a birth at `x`** (the reference of the aligned provider). -/
def refOwn (x : ρ.κ → ℝ) (j : ℕ) (q : Trip) : unitaryGroup (Config ρ.L) ℂ :=
  sRot (W ρ x).P (ρ.F.D ρ.L) (ZAG ρ x j) q.1 q.2.1

/-- **`RefLocG` from (BL) of the local run at `x`** (reference = the run's own rotation at `x`). -/
theorem refLocG_of_BL (T : Bix → Prop) (x y : ρ.κ → ℝ) (j : ℕ)
    (h : I1VFrame.BirthLoc (W ρ x).P (ZAG ρ x j) (RgG ρ x j) (bsG ρ j)) :
    RefLocG ρ T (refOwn ρ) x y j := by
  intro τ _
  rw [← RgG_point ρ x y j]
  obtain ⟨hcl, hK⟩ := h τ
  exact I1VFrame.sRot_supp (W ρ x).P (ρ.F.D ρ.L) (ZAG ρ x j) hcl hK

/-- **P3b at a generic row from `LocRunHypG` at every point of the domain**, (S) at the tested births and (TC):
the aligned provider with the run's own rotation as reference, any route `rt` with that provider. (T), (UA),
(FL), (F-a), the coarsening and (BL) are derived. -/
theorem gaugeG_of_loc (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (rt : RouteG ρ)
    (hpv : ∀ x, rt.pv x = alignedG ρ (refOwn ρ) x) (h0 : ρ.clock ≠ 0)
    (hloc : ∀ y ∈ ρ.dom, LocRunHypG ρ y)
    (hS : ∀ y ∈ ρ.dom, ∀ j < ρ.clock, SimpleG ρ rt.T y j)
    (hTC : ∀ y ∈ ρ.dom, ∀ j < ρ.clock, TabCanonG ρ rt.cn y j) :
    GaugeG rt :=
  gaugeG_of_clockLoc ρ hD rt (refOwn ρ) hpv h0 fun x hx y hy j hj =>
    clockLocG_of_loc ρ rt.T rt.cn (refOwn ρ) x y (hloc y hy) hj (hS y hy j hj)
      (refLocG_of_BL ρ rt.T x y j (own_supp_loc_gen ρ x (hloc x hx) hj).2.2.1) (hTC y hy j hj)

/-- The route with the run's tables: the tested births frozen, tables as the run writes them. -/
def routeARTG (ref : (ρ.κ → ℝ) → ℕ → Trip → unitaryGroup (Config ρ.L) ℂ) : RouteG ρ :=
  ⟨ρ.tst, fun _ _ => false, alignedG ρ ref⟩

/-- **P3b at the Type II row `rowII T F γ L e c h`, route with the run's tables**, from the rule `D_full`,
`LocRunHypG` of the class run at every point of `D_c` (`domR`) and (S) at the pivot births. The class-run
`ClockLoc` is the Type II analogue of `opIn` (D3's `OpInCls`); it is the named input. -/
theorem gaugeG_rowII (T : QPT2Cat.T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : QPT2Cat.T2Class)
    (h : QPT2Cat.KRow) (hD : F.D L = QPDFull.Dfull L) (h0 : h.t ≠ 0)
    (hloc : ∀ y ∈ (rowII T F γ L e c h).dom, LocRunHypG (rowII T F γ L e c h) y)
    (hS : ∀ y ∈ (rowII T F γ L e c h).dom, ∀ j < h.t,
      SimpleG (rowII T F γ L e c h) (rowII T F γ L e c h).tst y j) :
    GaugeG (routeARTG (rowII T F γ L e c h) (refOwn (rowII T F γ L e c h))) :=
  gaugeG_of_loc (rowII T F γ L e c h) hD _ (fun _ => rfl) h0 hloc hS
    (fun _ _ _ _ τ hc => absurd hc (by simp [routeARTG]))

end QRD7
