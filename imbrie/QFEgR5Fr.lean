import imbrie.QFEgR5Sep
import imbrie.QRM12

/-! # QFEgR5Fr · round five, lead `enggeo` (Opus): the frame half of W4 as a recursion along the clock

QA workflow, round five, track `enggeo`. New file; no existing file edited. Log: `imbrie/QF_EG_log_r5.md`.

The frame half `hF` of W4 (`QFEgNeed.relModGC_of_split`, open since round four): at a fixed sample `y`, the
birth matrix of a frozen birth `b` moves when the frames of the EARLIER frozen births move from `π x x` to
`π x y`. Those frame moves are W4's own conclusion at the earlier births, read through P6. So W4 is a
recursion along the clock, and its only new input is a sensitivity of the birth matrix to earlier frames.

* §1 `endpoint_at`: P6 at ONE birth (the per-birth content of `QRM12.endGR_P6_ACD`).
* §2 `KSens` (NAMED, OPEN; S2's kind): the birth matrix of a frozen birth `b`, in the gauge copy at `y`
  against the `Φ`-run at `y` with the frame tuple `π x x`, moves by at most `Σ_{b' frozen, clock < clock b}
  JK b b' y · dist(π x y b', π x x b')`. `FrClos` (arithmetic closure of the recursion): at every frozen birth
  and coordinate, `Σ_{b' earlier} JK b b' y · Mθ(θF + θR) b' k ≤ gLG(x, b) · θF b k`.
  **`relModGC_rec`**: `RelModGC` at `θF + θR` from `KSens`, `FrClos`, the remaining half `hR` (the `Φ`-run at
  `π x x` against the base matrix; from the engine: `QFEgR5Sep`), and the gap test, slice context and (TC) at
  the base points, by strong induction on the clock.
* §3 `relModGC_rec_eng`: the same with `hR` produced by `SepBdK` and the frozen engine (`QFEgR5Sep`), so that
  W4 rests on `KSens`, `FrClos`, `SepBdK` and the engine's read.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QFEgR5Fr

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun QUO2aRun QUO2a QPFRow QPFRowGen
  QPRun QPT1Def QPT1Price QPRLT1 QPRLK QPDRA2 QFEgNeed

/-! ## 1. P6 at one birth -/

section End
variable (ρ : FormalRow)

/-- **P6 at one frozen birth** (the per-birth content of `QRM12.endGR_P6_ACD`): a relative bound of the gauge-copy
matrix of `b` gives the endpoint bound of its frame, with the gap test, the slice context and (TC) below the
clock of `b` at the base point. -/
theorem endpoint_at {c : ℝ} (hc : 0 < c) (hD : QPGauge.Canon (ρ.F.D ρ.L)) {x y : ρ.κ → ℝ} {b : Bix}
    (hT : ρ.tst b) (hgap : GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 c) (hctx : SlicesOnGuardG ρ x b)
    (htc : ∀ j' < b.1, QRD7.TabCanonG ρ (modeOf ρ.tst) x j') {S : Finset ρ.κ} {θb : ρ.κ → ℝ}
    (hrel : ‖QRRA.KgCG ρ x y b - KbG ρ x b‖ ≤ gLG ρ x b * rho S θb x y) :
    dist (piR (QRRA.routeAC ρ) x y b) (piR (QRRA.routeAC ρ) x x b) ≤
      rho S (fun c' => 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) * θb c') x y := by
  have hx0 := QPS3.herm_start ρ x
  have hπx : ((piR (QRRA.routeAC ρ) x x b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ) = refG ρ x b := by
    rw [QRRA.piR_routeAC ρ x x hT]
    have hK : QRRA.KgCG ρ x x b = KbG ρ x b := by
      show birthOp (W ρ x).P (QRRA.ZgCG ρ x x b.1) b.2.1 b.2.2.1 = _
      rw [QRRA.zgCG_base ρ hD htc]
    rw [hK]
    exact QUO2b.rotAc_rule hD _ _ (slicesG_herm ρ hx0 b)
  have hg : 0 < gLG ρ x b := hgap.1
  have hmain := endpoint_testedG ρ hc hD hgap hctx hx0 (QRRA.KgCG ρ x y b) (QRRA.kgCG_herm ρ x y b)
  have e2 : dist (piR (QRRA.routeAC ρ) x y b) (piR (QRRA.routeAC ρ) x x b) =
      ‖(QUO2b.rotAc (clip ρ.L b.2.2.1) (refG ρ x b) (QRRA.KgCG ρ x y b)).val - (refG ρ x b).val‖ := by
    show dist ((piR (QRRA.routeAC ρ) x y b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ)
      ((piR (QRRA.routeAC ρ) x x b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ) = _
    rw [QRRA.piR_routeAC ρ x y hT, hπx]
    exact QUO2b.dist_unitary _ _
  rw [e2, QUO2b.rho_smul]
  refine hmain.trans ?_
  rw [div_le_iff₀ hg]
  calc 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) *
        ‖QRRA.KgCG ρ x y b - KbG ρ x b‖
      ≤ 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) *
          (gLG ρ x b * QPDRA2.rho S θb x y) := by
        gcongr
    _ = _ := by ring

end End

/-! ## 2. The recursion -/

section Rec
variable (ρ : FormalRow)

/-- The frozen births of the route born strictly before the birth `b`. -/
abbrev Before (b : Bix) : Finset Bix := (IxG (QRRA.routeAC ρ)).filter (fun b' => b'.1 < b.1)

/-- **(NAMED, OPEN; S2's kind) The sensitivity of a frozen birth matrix to the earlier frozen frames.** At every
pair and frozen birth `b`, the birth matrix of `b` in the `Φ`-run at `y` moves, between the frame tuples
`π x y` and `π x x`, by at most `Σ_{b' frozen, earlier} JK b b' y · dist(π x y b', π x x b')`. -/
def KSens (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (JK : Bix → Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
    ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b - KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b‖ ≤
      ∑ b' ∈ Before ρ b, JK b b' y * dist (piR (QRRA.routeAC ρ) x y b') (piR (QRRA.routeAC ρ) x x b')

/-- **(NAMED; arithmetic) The closure of the recursion.** At every pair, frozen birth `b` and column `k`, the
earlier births' endpoint moduli at `θF + θR`, weighted by `JK`, are paid by `gLG(x, b) · θF b k`. -/
def FrClos (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (JK : Bix → Bix → (ρ.κ → ℝ) → ℝ)
    (θF θR : Bix → ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), ∀ k ∈ S,
    ∑ b' ∈ Before ρ b, JK b b' y * QRM12.Mθ ρ 2 (fun b'' k' => θF b'' k' + θR b'' k') b' y k ≤
      gLG ρ x b * θF b k

/-- **W4 by recursion along the clock.** `RelModGC` at `θF + θR` from `KSens` (weights `JK ≥ 0`), the closure
`FrClos`, the remaining half `hR` (`Φ`-run at `π x x` against the base matrix), and at the base points the gap
test at factor `2`, the slice context and (TC). -/
theorem relModGC_rec (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D) {S : Finset ρ.κ}
    (hgap : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 2)
    (hctx : ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b)
    (htc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (JK : Bix → Bix → (ρ.κ → ℝ) → ℝ) (θF θR : Bix → ρ.κ → ℝ)
    (hJK : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), ∀ b' ∈ Before ρ b, 0 ≤ JK b b' y)
    (hsens : KSens ρ Pr JK) (hcl : FrClos ρ Pr S JK θF θR)
    (hR : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b - KbG ρ x b‖ ≤ gLG ρ x b * rho S (θR b) x y) :
    QRRA.RelModGC ρ Pr S (fun b k => θF b k + θR b k) := by
  intro x y hxy
  have hx : x ∈ D := (hPd x y hxy).1
  -- strong induction on the clock of the birth
  suffices H : ∀ n : ℕ, ∀ b ∈ IxG (QRRA.routeAC ρ), b.1 = n →
      ‖QRRA.KgCG ρ x y b - KbG ρ x b‖ ≤ gLG ρ x b * rho S (fun k => θF b k + θR b k) x y from
    fun b hb => H b.1 b hb rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hb hbn
    have hbI := Finset.mem_filter.1 hb
    -- endpoint bounds at the earlier frozen births
    have hend : ∀ b' ∈ Before ρ b, dist (piR (QRRA.routeAC ρ) x y b') (piR (QRRA.routeAC ρ) x x b') ≤
        rho S (QRM12.Mθ ρ 2 (fun b'' k' => θF b'' k' + θR b'' k') b' y) x y := by
      intro b' hb'
      have hb'I := Finset.mem_filter.1 hb'
      have hb'x := Finset.mem_filter.1 hb'I.1
      have hb'c : b'.1 < ρ.clock := ((mem_bixG ρ).1 hb'x.1).1
      have hrel := ih b'.1 (hbn ▸ hb'I.2) b' hb'I.1 rfl
      exact endpoint_at ρ (by norm_num) hD hb'x.2 (hgap x hx b' hb'x.1 hb'x.2) (hctx x hx b' hb'I.1)
        (fun j' hj' => htc x hx j' (lt_trans hj' hb'c)) hrel
    -- the frame half by the recursion
    have hF : ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b - KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b‖ ≤
        gLG ρ x b * rho S (θF b) x y := by
      refine (hsens x y hxy b hb).trans ?_
      calc ∑ b' ∈ Before ρ b, JK b b' y * dist (piR (QRRA.routeAC ρ) x y b') (piR (QRRA.routeAC ρ) x x b')
          ≤ ∑ b' ∈ Before ρ b, JK b b' y *
              ∑ k ∈ S, QRM12.Mθ ρ 2 (fun b'' k' => θF b'' k' + θR b'' k') b' y k * |x k - y k| :=
            Finset.sum_le_sum fun b' hb' => mul_le_mul_of_nonneg_left (hend b' hb') (hJK x y hxy b hb b' hb')
        _ = ∑ k ∈ S, (∑ b' ∈ Before ρ b, JK b b' y *
              QRM12.Mθ ρ 2 (fun b'' k' => θF b'' k' + θR b'' k') b' y k) * |x k - y k| := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b' _ => by ring
        _ ≤ ∑ k ∈ S, (gLG ρ x b * θF b k) * |x k - y k| :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hcl x y hxy b hb k hk) (abs_nonneg _)
        _ = gLG ρ x b * rho S (θF b) x y := by
            unfold rho
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
    have h2 := hR x y hxy b hb
    have h3 := norm_sub_le_norm_sub_add_norm_sub (KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b)
      (KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b) (KbG ρ x b)
    have e1 : rho S (fun k => θF b k + θR b k) x y = rho S (θF b) x y + rho S (θR b) x y :=
      rho_add ρ S (θF b) (θR b) x y
    rw [kgCG_eq, e1, mul_add]
    linarith

end Rec

/-! ## 3. W4 from the recursion and the engine -/

section Eng
variable (ρ : FormalRow)

/-- **W4 from `KSens`, the closure, `SepBdK` and the frozen engine.** The remaining half of the recursion is
`SepBdK` at `θN` plus the all-frozen sample bound (`QFEgEnd.relSample_of_engL`), so `θR = θN + θS`. -/
theorem relModGC_rec_eng (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D) {S : Finset ρ.κ}
    {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y) ρ.κ}
    (hgap : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 2)
    (hctx : ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b)
    (htc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (JK : Bix → Bix → (ρ.κ → ℝ) → ℝ) (θF θN θS : Bix → ρ.κ → ℝ)
    (hJK : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), ∀ b' ∈ Before ρ b, 0 ≤ JK b b' y)
    (hsens : KSens ρ Pr JK) (hcl : FrClos ρ Pr S JK θF (fun b k => θN b k + θS b k))
    (hsepK : QFEgR5Sep.SepBdK ρ Pr S θN) (hbr : QFEgEnd.BirthReadStmt ρ.L) (hsum : QFEgEnd.SumFrz ρ)
    (hne : QFEgEnd.NeFrz ρ (modeOf ρ.tst) Pr (baseFr (QRRA.routeAC ρ)))
    (heng : QFEcFrz.EngL ρ (modeOf ρ.tst) Pr S (baseFr (QRRA.routeAC ρ)) Wc ε us φ Λ)
    (hsec : QFEgEnd.BirthSecL ρ Pr S Wc ε us φ Λ θS) :
    QRRA.RelModGC ρ Pr S (fun b k => θF b k + (θN b k + θS b k)) := by
  refine relModGC_rec ρ hD hPd hgap hctx htc JK θF (fun b k => θN b k + θS b k) hJK hsens hcl ?_
  intro x y hxy b hb
  have hbc : b.1 < ρ.clock := ((mem_bixG ρ).1 (Finset.mem_filter.1 hb).1).1
  have hx : x ∈ D := (hPd x y hxy).1
  have hS := QFEgEnd.relSample_of_engL ρ θS hbr hsum hne heng hsec x y hxy b hb
  have hN := hsepK x y hxy b hb
  rw [kbG_eq ρ hD (fun j' hj' => htc x hx j' (lt_trans hj' hbc)), kPhi_base, rho_add, mul_add]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b)
    (KFrz ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b)
    (KFrz ρ (modeOf ρ.tst) x x (baseFr (QRRA.routeAC ρ) x) b)
  linarith

end Eng

end QFEgR5Fr

namespace QFEgR5Fr

/-! ## 4. The row leaf with the frame half replaced by the recursion -/

section Leaf
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun QUO2aRun QUO2a QPFRow QPFRowGen
  QPRun QPT1Def QPT1Price QPRLT1 QPRLK QPDRA2 QRM12N QFEgNeed
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat QUBxRowsDR

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ)

/-- **Consumer check (round five): `RowLeafP` with W4 by the recursion.** As `QFEgR5Sep.rowLeafP_of_engR5`, with
the frame half `hF` replaced by `KSens` (weights `JK ≥ 0`) and the closure `FrClos`, and the gap test, slice
context and (TC) on `D_c^{gap}`; W7 is asked at `θF + (θN + θS)`. -/
theorem rowLeafP_of_engR5rec (G : DRGeoP) (Ld : Ledg) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW) {Wc ε us : ℝ}
    {φ : (rowC T F γ sp L e c (c.rows.get v)).κ → Fin (rowC T F γ sp L e c (c.rows.get v)).L → ℝ}
    {βN βL βS : (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ}
    (J : Bix → ((rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) → ℝ)
    (JK : Bix → Bix → ((rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) → ℝ)
    (θF θN θS : Bix → (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) (hW : 0 ≤ Wc) (hε : 0 ≤ ε)
    (hs : SensGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) J)
    (hw : QFGeoLedP.WProdOff (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (QPGateL.domRGap T F γ L e c) (QPDR.piv (P.d.pivot (P.d.group v))) J
      (QRM12.Mθ (rowC T F γ sp L e c (c.rows.get v)) 2 (fun b k => θF b k + (θN b k + θS b k))) Ld
      (fun k => floorK C dstar (P.kind v k)) (QFGeoAuditR2.HomGrpC T F γ G P v))
    (hβ : ∀ k ∈ QPDR.piv (P.d.pivot (P.d.group v)),
      βN k + βL k + βS k + frameFz C dstar (P.kind v k) ≤ betaFz C dstar (P.kind v k))
    (heng : QFEcFrz.Eng (rowC T F γ sp L e c (c.rows.get v))
      (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QPDR.piv (P.d.pivot (P.d.group v)))
      (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))) Wc ε us φ)
    (hsep : QFEgR5Sep.SepBdW (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QPDR.piv (P.d.pivot (P.d.group v))) βN)
    (hread : QFEcFrzChk.LeadSecL (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v))) Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two (rowC T F γ sp L e c (c.rows.get v))
        (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst)
        (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x) x y) Wc ε us φ) βL βS)
    (hD : QPGauge.Canon ((rowC T F γ sp L e c (c.rows.get v)).F.D (rowC T F γ sp L e c (c.rows.get v)).L))
    (hgap : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ b ∈ bixG (rowC T F γ sp L e c (c.rows.get v)),
      (rowC T F γ sp L e c (c.rows.get v)).tst b →
        GapC (QPFRow.W (rowC T F γ sp L e c (c.rows.get v)) x) ((rowC T F γ sp L e c (c.rows.get v)).emb x) 0
          (zG (rowC T F γ sp L e c (c.rows.get v)) x b.1) b.2 2)
    (hctx : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ b ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))),
      SlicesOnGuardG (rowC T F γ sp L e c (c.rows.get v)) x b)
    (htc : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (rowC T F γ sp L e c (c.rows.get v)).clock,
      QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v)) (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j)
    (hJK : ∀ x y, (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) x y →
      ∀ b ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))),
        ∀ b' ∈ Before (rowC T F γ sp L e c (c.rows.get v)) b, 0 ≤ JK b b' y)
    (hsens : KSens (rowC T F γ sp L e c (c.rows.get v))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) JK)
    (hcl : FrClos (rowC T F γ sp L e c (c.rows.get v))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) (QPDR.piv (P.d.pivot (P.d.group v))) JK
      θF (fun b k => θN b k + θS b k))
    (hsepK : QFEgR5Sep.SepBdK (rowC T F γ sp L e c (c.rows.get v))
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
  refine ⟨J, fun b k => θF b k + (θN b k + θS b k), fun k => βN k + βL k + βS k, hs, ?_,
    QFEgR5Sep.frozenGR_of_engSep hsep heng hread, hβ, hw⟩
  exact relModGC_rec_eng (rowC T F γ sp L e c (c.rows.get v)) hD (fun x y hxy => ⟨hxy.1, hxy.2.1⟩) hgap
    hctx htc JK θF θN θS hJK hsens hcl hsepK (QFEgBr.birthRead _) (QFEgBr.sumFrz _) hne heng
    (QFEgAuditR4.birthSecL_of_entryUnif (rowC T F γ sp L e c (c.rows.get v)) hW hε hfacts hclip hunif)

end Leaf

end QFEgR5Fr
