import imbrie.QFEgAuditR4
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
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QFEgR5Sep · round five, lead `enggeo` (Opus): decision D-EG2, the step from the `Φ`-run to the all-frozen pair

QA workflow, round five, track `enggeo`. New file; no existing file edited. Log: `imbrie/QF_EG_log_r5.md`.

**D-EG2.** `QFEgNeed.SepAll` / `SepAllK` (round four) are exact identities: the `Φ`-run at `y` (births of `T`
frozen at `π x x`, every other birth with its own rotation at `y`) reads the same as the run at `y` with EVERY
birth frozen at the frames of the `Φ`-run at `x`. This file shows what they are equivalent to in terms of
frames, and replaces them by inequalities that are strictly weaker, with the consumer chain redone.

* §1 (frames). `framesG_mix_frz`: a run's frame at a birth of a frozen set is the frozen frame.
  **`sepAll_of_ringFrEq`**: `SepAll` from the inert lead's `QFInrSepII.SepRow` at a ring set `Ring` and
  `FrEqR` (at every executed birth outside `T ∪ Ring`, the frame of the `Φ`-run at `y`, ring births frozen at
  the base frames, IS the base frame). `sepAll_of_frEqAll`, **`sepAllK_of_frEqAll`**: both identities from
  `FrEqAll` (equal frames at every executed birth outside `T`). So the identities hold exactly when the births
  outside `T` that the read sees have equal frames at `x` and at `y`; nothing else is used.
* §2 (restatement). `SepBdW rt Pr S βN`, `SepBdK ρ Pr S θN`: the same two comparisons as INEQUALITIES with a
  defect share. `sepBdW_of_sepAll`, `sepBdK_of_sepAllK`: the identities are the zero-share case.
* §3 (the consumer chain with the defect shares). `frozenGR_of_engSep`: W6 `FrozenGR` at `βN + βL + βS`.
  `relModGC_of_engSep`: W4 `RelModGC` at `θF + θN + θS`. `relModGC_of_engM` with the frame half and the
  defect merged into one fixed-sample statement (`hFN`), `hFN_of_split`.
* §4 **`rowLeafP_of_engR5`**: `QFGeoAuditR3Top.RowLeafP` from `QFEcFrz.Eng` with `SepBdW`, `SepBdK` in place
  of `SepAll`, `SepAllK` (all other hypotheses as in `QFEgAuditR4.rowLeafP_of_engR4`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace QFEgR5Sep

/-! ## 1. The two identities in terms of frames -/

section Frames
open QUO2aRun QUO2a QPFRow QFEgNeed

variable {ρ : FormalRow}

/-- **The frame of a run at a birth of a frozen set is the frozen frame.** -/
theorem framesG_mix_frz (T : Bix → Prop) (p : Bix → Frm ρ.L) (R : Prov ρ.L) (cn : TabMode)
    (z : ρ.κ → ℝ) {b : Bix} (hT : T b) : framesG ρ (mixProv T (frzProv p) R) cn z b = p b := by
  obtain ⟨j, q⟩ := b
  show mixProv T (frzProv p) R j q _ = _
  unfold mixProv
  simp only [hT, ↓reduceIte]
  rfl

/-- **Frame equality off `T ∪ Ring` (the content of `SepAll` beyond the ring births).** At every pair and every
executed birth (clock below the row's) that is neither frozen by the route nor a ring birth, the frame of the
`Φ`-run at `y` (frame tuple `π x x`, ring births frozen at the base frames) is the base frame, i.e. the frame
of the `Φ`-run at `x`. -/
def FrEqR (rt : RouteG ρ) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (Ring : Bix → Prop) : Prop :=
  ∀ x y, Pr x y → ∀ j < ρ.clock, ∀ q ∈ I1OpRun.birthsAt ρ.hist j, ¬ rt.T (j, q) → ¬ Ring (j, q) →
    framesG ρ (mixProv Ring (frzProv (baseFr rt x)) (QFInrSepII.phiProv rt (piR rt x x) y)) rt.cn y (j, q) =
      baseFr rt x (j, q)

/-- **Frame equality off `T`**: the `Φ`-runs at `y` and at `x` (frame tuple `π x x`) have the same frame at every
executed birth that the route does not freeze. -/
def FrEqAll (rt : RouteG ρ) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) : Prop :=
  ∀ x y, Pr x y → ∀ j < ρ.clock, ∀ q ∈ I1OpRun.birthsAt ρ.hist j, ¬ rt.T (j, q) →
    QFInrSepII.frPhi rt (piR rt x x) y (j, q) = baseFr rt x (j, q)

/-- Two all-frozen runs at the same sample agree up to a clock if their frames agree at the executed births
below it. -/
theorem runG_frz_congr {p p' : Bix → Frm ρ.L} {cn : TabMode} {z : ρ.κ → ℝ} {N : ℕ}
    (h : ∀ j < N, ∀ q ∈ I1OpRun.birthsAt ρ.hist j, p (j, q) = p' (j, q)) :
    runG ρ (frzProv p) cn z N = runG ρ (frzProv p') cn z N :=
  wRunR_congr ρ.par' (W ρ z) (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist N
    (fun j hj q hq => h j hj q hq) (fun _ _ _ _ => rfl)

/-- **`SepAll` from `SepRow` at a ring set and frame equality off `T ∪ Ring`.** -/
theorem sepAll_of_ringFrEq {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {Ring : Bix → Prop}
    (hR : QFInrSepII.SepRow rt Pr Ring) (hF : FrEqR rt Pr Ring) : SepAll rt Pr := by
  intro x y hxy
  have h1 : QFInrSepII.phiRing rt Ring (QFInrSepII.frPhi rt (piR rt x x) x) y (piR rt x x) =
      PhiR rt y (piR rt x x) := hR x y hxy x (Or.inl rfl) _ (Or.inl rfl)
  rw [← h1]
  show readG ρ (runG ρ (frzProv (baseFr rt x)) rt.cn y ρ.clock) =
    readG ρ (runG ρ (mixProv Ring (frzProv (baseFr rt x)) (QFInrSepII.phiProv rt (piR rt x x) y)) rt.cn y
      ρ.clock)
  rw [← runG_frz_self (mixProv Ring (frzProv (baseFr rt x)) (QFInrSepII.phiProv rt (piR rt x x) y)) rt.cn y
    ρ.clock]
  congr 1
  refine runG_frz_congr fun j hj q hq => ?_
  by_cases hRq : Ring (j, q)
  · exact (framesG_mix_frz Ring (baseFr rt x) _ rt.cn y hRq).symm
  · by_cases hT : rt.T (j, q)
    · have e1 : framesG ρ (mixProv Ring (frzProv (baseFr rt x)) (QFInrSepII.phiProv rt (piR rt x x) y))
          rt.cn y (j, q) = piR rt x x (j, q) := by
        show mixProv Ring (frzProv (baseFr rt x)) (mixProv rt.T (frzProv (piR rt x x)) (ownG ρ y)) j q _ = _
        simp only [mixProv, hRq, hT, ↓reduceIte]
        rfl
      rw [e1, baseFr_T rt x hT]
    · exact (hF x y hxy j hj q hq hT hRq).symm

/-- **`SepAll` from frame equality off `T`** (no ring set). -/
theorem sepAll_of_frEqAll {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (hF : FrEqAll rt Pr) :
    SepAll rt Pr := by
  intro x y hxy
  show readG ρ (runG ρ (frzProv (baseFr rt x)) rt.cn y ρ.clock) =
    readG ρ (runG ρ (QFInrSepII.phiProv rt (piR rt x x) y) rt.cn y ρ.clock)
  rw [← runG_frz_self (QFInrSepII.phiProv rt (piR rt x x) y) rt.cn y ρ.clock]
  refine congrArg (readG ρ) (runG_frz_congr fun j hj q hq => ?_)
  by_cases hT : rt.T (j, q)
  · have e1 : QFInrSepII.frPhi rt (piR rt x x) y (j, q) = piR rt x x (j, q) :=
      framesG_mix_frz rt.T (piR rt x x) (ownG ρ y) rt.cn y hT
    rw [baseFr_T rt x hT]
    exact e1.symm
  · exact (hF x y hxy j hj q hq hT).symm

end Frames

section FramesK
open PX PX.RS QUO2aRun QPFRow QFEgNeed

variable (ρ : FormalRow)

/-- **`SepAllK` from frame equality off `T`** (at the route `routeAC`). -/
theorem sepAllK_of_frEqAll {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (hF : FrEqAll (QRRA.routeAC ρ) Pr) :
    SepAllK ρ Pr := by
  intro x y hxy b hb
  have hbc : b.1 < ρ.clock := ((mem_bixG ρ).1 (Finset.mem_filter.1 hb).1).1
  show birthOp (QPFRow.W ρ x).P (FC.wPassC ρ.par' (QPFRow.W ρ y)
      (runG ρ (QFInrSepII.phiProv (QRRA.routeAC ρ) (piR (QRRA.routeAC ρ) x x) y) (modeOf ρ.tst) y b.1))
      b.2.1 b.2.2.1 = birthOp (QPFRow.W ρ x).P (FC.wPassC ρ.par' (QPFRow.W ρ y)
      (runG ρ (frzProv (baseFr (QRRA.routeAC ρ) x)) (modeOf ρ.tst) y b.1)) b.2.1 b.2.2.1
  rw [← runG_frz_self (QFInrSepII.phiProv (QRRA.routeAC ρ) (piR (QRRA.routeAC ρ) x x) y) (modeOf ρ.tst) y
    b.1]
  have hrun : runG ρ (frzProv (framesG ρ (QFInrSepII.phiProv (QRRA.routeAC ρ) (piR (QRRA.routeAC ρ) x x) y)
      (modeOf ρ.tst) y)) (modeOf ρ.tst) y b.1 =
      runG ρ (frzProv (baseFr (QRRA.routeAC ρ) x)) (modeOf ρ.tst) y b.1 := by
    refine runG_frz_congr fun j hj q hq => ?_
    by_cases hT : (QRRA.routeAC ρ).T (j, q)
    · have e1 : QFInrSepII.frPhi (QRRA.routeAC ρ) (piR (QRRA.routeAC ρ) x x) y (j, q) =
          piR (QRRA.routeAC ρ) x x (j, q) :=
        framesG_mix_frz (QRRA.routeAC ρ).T (piR (QRRA.routeAC ρ) x x) (ownG ρ y) (QRRA.routeAC ρ).cn y hT
      rw [baseFr_T (QRRA.routeAC ρ) x hT]
      exact e1
    · exact hF x y hxy j (lt_trans hj hbc) q hq hT
  rw [hrun]

end FramesK

/-! ## 2. The restatement: the two comparisons with a defect share -/

section Bd
open QUO2aRun QPFRow QPFRowGen QPDRA2 QFEgNeed

/-- **(SEP-W) with a defect share (RESTATEMENT of `QFEgNeed.SepAll`).** At every pair, the `Φ`-run at `y` with
the frame tuple `π x x` and the all-frozen run at `y` with the base frames read values that differ by at most
`ρ_S(βN)(x, y)`. -/
def SepBdW {ρ : FormalRow} (rt : RouteG ρ) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (βN : ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → |PhiR rt y (piR rt x x) - FeG ρ (frzProv (baseFr rt x)) rt.cn y| ≤ rho S βN x y

/-- **(SEP-K) with a defect share (RESTATEMENT of `QFEgNeed.SepAllK`).** At every pair and frozen birth `b`, the
birth matrices of `b` in the `Φ`-run at `y` (frame tuple `π x x`) and in the all-frozen run at `y` (base frames)
differ by at most `gLG ρ x b · ρ_S(θN b)(x, y)`. -/
def SepBdK (ρ : FormalRow) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (θN : Bix → ρ.κ → ℝ) :
    Prop :=
  ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
    ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b - KFrz ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b‖ ≤
      gLG ρ x b * rho S (θN b) x y

theorem rho_zero {κ : Type} (S : Finset κ) (x y : κ → ℝ) : rho S (fun _ => 0) x y = 0 := by
  unfold rho
  simp

/-- The identity is the zero-share case of the inequality. -/
theorem sepBdW_of_sepAll {ρ : FormalRow} {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    (S : Finset ρ.κ) (h : SepAll rt Pr) : SepBdW rt Pr S (fun _ => 0) := by
  intro x y hxy
  rw [← h x y hxy, sub_self, abs_zero, rho_zero]

/-- The identity is the zero-share case of the inequality. -/
theorem sepBdK_of_sepAllK {ρ : FormalRow} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (S : Finset ρ.κ)
    (h : SepAllK ρ Pr) : SepBdK ρ Pr S (fun _ _ => 0) := by
  intro x y hxy b hb
  rw [h x y hxy b hb, sub_self, norm_zero, rho_zero, mul_zero]

end Bd

/-! ## 3. The consumer chain with the defect shares -/

section Chain
open QUO2aRun QPFRow QPFRowGen QPDRA2 QPFRowRad QFEgNeed

/-- **W6 from the engine, with the defect share of (SEP-W).** `FrozenGR` at `βN + βL + βS` from `SepBdW` at
`βN`, the frozen engine of record and the read interface `LeadSecL` at the canonical ledger. -/
theorem frozenGR_of_engSep {ρ : FormalRow} {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {βN βL βS : ρ.κ → ℝ} (hsep : SepBdW rt Pr S βN)
    (heng : QFEcFrz.Eng ρ rt.cn Pr S (baseFr rt) Wc ε us φ)
    (hread : QFEcFrzChk.LeadSecL rt Pr lead S Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) Wc ε us φ) βL βS) :
    FrozenGR rt Pr lead S (fun k => βN k + βL k + βS k) := by
  intro x y hxy
  obtain ⟨pl, hout⟩ := heng x y hxy
  obtain ⟨E, hE⟩ := hout.1 ρ.clock le_rfl
  obtain ⟨Ld, hl, hs⟩ := hread x y hxy E
  have key := QFEcFrzChk.frozen_of_frz (w := stFz rt x x) (w' := stFz rt x y)
    (fun c _ => abs_nonneg (x c - y c)) hE Ld (lead x) (lead y) βL βS hl hs
  have e2 := feG_baseFr rt x
  have h1 := hsep x y hxy
  have ey : readG ρ (stFz rt x y) = FeG ρ (frzProv (baseFr rt x)) rt.cn y := rfl
  have ex : readG ρ (stFz rt x x) = PhiR rt x (piR rt x x) := e2
  rw [ey, ex] at key
  have e3 : rho S (fun k => βN k + βL k + βS k) x y = rho S βN x y + ∑ c ∈ S, (βL c + βS c) * |x c - y c| := by
    unfold rho
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [e3]
  have e4 : (PhiR rt y (piR rt x x) - lead y) - (PhiR rt x (piR rt x x) - lead x) =
      (PhiR rt y (piR rt x x) - FeG ρ (frzProv (baseFr rt x)) rt.cn y) +
        ((FeG ρ (frzProv (baseFr rt x)) rt.cn y - lead y) - (PhiR rt x (piR rt x x) - lead x)) := by ring
  rw [e4]
  exact (abs_add_le _ _).trans (add_le_add h1 key)

variable (ρ : FormalRow)

/-- **W4 from the engine, with the defect share of (SEP-K).** `RelModGC` at `θF + θN + θS` from the frame half
`hF`, `SepBdK` at `θN`, the frozen engine at any ledger selector and `BirthSecL` at that ledger (with
`BirthReadStmt`, `SumFrz`, `NeFrz`, a canonical rule and (TC) below the clock). -/
theorem relModGC_of_engSep {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} {Wc ε us : ℝ}
    {φ : ρ.κ → Fin ρ.L → ℝ}
    {Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y) ρ.κ}
    (θF θN θS : Bix → ρ.κ → ℝ) (hD : QPGauge.Canon (ρ.F.D ρ.L))
    (htc : ∀ x y, Pr x y → ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (hF : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b - KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b‖ ≤
        gLG ρ x b * rho S (θF b) x y)
    (hsepK : SepBdK ρ Pr S θN) (hbr : QFEgEnd.BirthReadStmt ρ.L) (hsum : QFEgEnd.SumFrz ρ)
    (hne : QFEgEnd.NeFrz ρ (modeOf ρ.tst) Pr (baseFr (QRRA.routeAC ρ)))
    (heng : QFEcFrz.EngL ρ (modeOf ρ.tst) Pr S (baseFr (QRRA.routeAC ρ)) Wc ε us φ Λ)
    (hsec : QFEgEnd.BirthSecL ρ Pr S Wc ε us φ Λ θS) :
    QRRA.RelModGC ρ Pr S (fun b k => θF b k + θN b k + θS b k) := by
  intro x y hxy b hb
  have hbc : b.1 < ρ.clock := ((mem_bixG ρ).1 (Finset.mem_filter.1 hb).1).1
  have hS := QFEgEnd.relSample_of_engL ρ θS hbr hsum hne heng hsec x y hxy b hb
  rw [kgCG_eq, kbG_eq ρ hD (fun j' hj' => htc x y hxy j' (lt_trans hj' hbc)), kPhi_base]
  have e1 : rho S (fun k => θF b k + θN b k + θS b k) x y =
      rho S (θF b) x y + rho S (θN b) x y + rho S (θS b) x y := by
    unfold rho
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [e1, mul_add, mul_add]
  have h1 := hF x y hxy b hb
  have h2 := hsepK x y hxy b hb
  have h3 := norm_sub_le_norm_sub_add_norm_sub (KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b)
    (KFrz ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b)
    (KFrz ρ (modeOf ρ.tst) x x (baseFr (QRRA.routeAC ρ) x) b)
  have h4 := norm_sub_le_norm_sub_add_norm_sub (KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b)
    (KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b) (KFrz ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b)
  linarith

/-- **W4 with the frame half and the defect merged** (one fixed-sample statement `hFN`: the birth matrix of `b`
in the gauge copy at `y` against the all-frozen run at `y`, base frames). -/
theorem relModGC_of_engM {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} {Wc ε us : ℝ}
    {φ : ρ.κ → Fin ρ.L → ℝ}
    {Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y) ρ.κ}
    (θM θS : Bix → ρ.κ → ℝ) (hD : QPGauge.Canon (ρ.F.D ρ.L))
    (htc : ∀ x y, Pr x y → ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (hFN : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b -
          KFrz ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b‖ ≤ gLG ρ x b * rho S (θM b) x y)
    (hbr : QFEgEnd.BirthReadStmt ρ.L) (hsum : QFEgEnd.SumFrz ρ)
    (hne : QFEgEnd.NeFrz ρ (modeOf ρ.tst) Pr (baseFr (QRRA.routeAC ρ)))
    (heng : QFEcFrz.EngL ρ (modeOf ρ.tst) Pr S (baseFr (QRRA.routeAC ρ)) Wc ε us φ Λ)
    (hsec : QFEgEnd.BirthSecL ρ Pr S Wc ε us φ Λ θS) :
    QRRA.RelModGC ρ Pr S (fun b k => θM b k + θS b k) := by
  intro x y hxy b hb
  have hbc : b.1 < ρ.clock := ((mem_bixG ρ).1 (Finset.mem_filter.1 hb).1).1
  have hS := QFEgEnd.relSample_of_engL ρ θS hbr hsum hne heng hsec x y hxy b hb
  rw [kgCG_eq, kbG_eq ρ hD (fun j' hj' => htc x y hxy j' (lt_trans hj' hbc)), kPhi_base, rho_add, mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hFN x y hxy b hb) hS)

/-- The merged fixed-sample statement from the frame half and the defect. -/
theorem hFN_of_split {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} (θF θN : Bix → ρ.κ → ℝ)
    (hF : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b - KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b‖ ≤
        gLG ρ x b * rho S (θF b) x y)
    (hsepK : SepBdK ρ Pr S θN) :
    ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b -
          KFrz ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b‖ ≤
        gLG ρ x b * rho S (fun k => θF b k + θN b k) x y := by
  intro x y hxy b hb
  rw [rho_add, mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hF x y hxy b hb) (hsepK x y hxy b hb))

end Chain

/-! ## 4. The consumer check of the round: `RowLeafP` with the restated step -/

section Leaf
open ImbrieModel PX.RS QUO2aRun QPFRow QPFRowGen QPRun QPDRA2 QRM12N QFEgNeed
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ)

/-- **Consumer check (round five): `RowLeafP` from `QFEcFrz.Eng` with the restated step.** As
`QFEgAuditR4.rowLeafP_of_engR4`, with `SepAll`, `SepAllK` replaced by `SepBdW` at `βN`, `SepBdK` at `θN`; the
share clause reads `βN + βL + βS + frameFz ≤ betaFz` and W7 is asked at the modulus `θF + θN + θS`. -/
theorem rowLeafP_of_engR5 (G : DRGeoP) (Ld : Ledg) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW) {Wc ε us : ℝ}
    {φ : (rowC T F γ sp L e c (c.rows.get v)).κ → Fin (rowC T F γ sp L e c (c.rows.get v)).L → ℝ}
    {βN βL βS : (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ}
    (J : Bix → ((rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) → ℝ)
    (θF θN θS : Bix → (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) (hW : 0 ≤ Wc) (hε : 0 ≤ ε)
    (hs : SensGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) J)
    (hw : QFGeoLedP.WProdOff (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (QPGateL.domRGap T F γ L e c) (QPDR.piv (P.d.pivot (P.d.group v))) J
      (QRM12.Mθ (rowC T F γ sp L e c (c.rows.get v)) 2 (fun b k => θF b k + θN b k + θS b k)) Ld
      (fun k => floorK C dstar (P.kind v k)) (QFGeoAuditR2.HomGrpC T F γ G P v))
    (hβ : ∀ k ∈ QPDR.piv (P.d.pivot (P.d.group v)),
      βN k + βL k + βS k + frameFz C dstar (P.kind v k) ≤ betaFz C dstar (P.kind v k))
    (heng : QFEcFrz.Eng (rowC T F γ sp L e c (c.rows.get v))
      (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QPDR.piv (P.d.pivot (P.d.group v)))
      (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))) Wc ε us φ)
    (hsep : SepBdW (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QPDR.piv (P.d.pivot (P.d.group v))) βN)
    (hread : QFEcFrzChk.LeadSecL (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v))) Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two (rowC T F γ sp L e c (c.rows.get v))
        (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst)
        (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x) x y) Wc ε us φ) βL βS)
    (hD : QPGauge.Canon ((rowC T F γ sp L e c (c.rows.get v)).F.D (rowC T F γ sp L e c (c.rows.get v)).L))
    (htc : ∀ x y, (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) x y →
      ∀ j < (rowC T F γ sp L e c (c.rows.get v)).clock,
        QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v)) (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j)
    (hF : ∀ x y, (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) x y →
      ∀ b ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))),
        ‖KPhi (rowC T F γ sp L e c (c.rows.get v)) x y
            (piR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x y) b -
          KPhi (rowC T F γ sp L e c (c.rows.get v)) x y
            (piR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x x) b‖ ≤
        gLG (rowC T F γ sp L e c (c.rows.get v)) x b * rho (QPDR.piv (P.d.pivot (P.d.group v))) (θF b) x y)
    (hsepK : SepBdK (rowC T F γ sp L e c (c.rows.get v))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) (QPDR.piv (P.d.pivot (P.d.group v))) θN)
    (hne : QFEgEnd.NeFrz (rowC T F γ sp L e c (c.rows.get v)) (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))))
    (hfacts : QFEgAuditR4.StepFactsG (rowC T F γ sp L e c (c.rows.get v))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))))
    (hclip : ∀ b ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))),
      (clip (rowC T F γ sp L e c (c.rows.get v)).L b.2.2.1).Nonempty)
    (hunif : QFEgEnd.EntryUnif (rowC T F γ sp L e c (c.rows.get v))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) (QPDR.piv (P.d.pivot (P.d.group v)))
      Wc ε us φ θS) :
    QFGeoAuditR3Top.RowLeafP T F γ Λp C dstar sp G Ld P v o := by
  refine ⟨J, fun b k => θF b k + θN b k + θS b k, fun k => βN k + βL k + βS k, hs, ?_,
    frozenGR_of_engSep hsep heng hread, hβ, hw⟩
  exact relModGC_of_engSep (rowC T F γ sp L e c (c.rows.get v)) θF θN θS hD htc hF hsepK
    (QFEgBr.birthRead _) (QFEgBr.sumFrz _) hne heng
    (QFEgAuditR4.birthSecL_of_entryUnif (rowC T F γ sp L e c (c.rows.get v)) hW hε hfacts hclip hunif)

end Leaf

end QFEgR5Sep
