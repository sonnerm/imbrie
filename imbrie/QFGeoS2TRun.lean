import imbrie.I1OpStep
import imbrie.I1QNat
import imbrie.I1RLDefs
import imbrie.QFGeoPJ
import imbrie.QFGeoPKStep
import imbrie.QFGeoS2TDef
import imbrie.QPFRow
import imbrie.QPS2IFilt
import imbrie.QPS2IRun
import imbrie.QPS2Inv
import imbrie.QPS2JCols
import imbrie.QPS2JRun
import imbrie.QPS2KBudget
import imbrie.QPS2KCols
import imbrie.QPS2KData
import imbrie.QPS2KStep
import imbrie.QRRARoute
import imbrie.QRRAS2
import imbrie.QUNearDef
import imbrie.QUNearStep

/-! # QFGeoS2TRun · the run level of the S2 series port: `SensACTStmt` PROVED

QA workflow, geo, round 2, Fable lead (audit call). Log: `imbrie/QF_GEO_log_r2F.md` part B. New file; no existing
file edited.

This file is the junction check of the three ported layers of round 2 (`QFGeoPJ.itemInv_step_T`,
`QFGeoPK.asg_series_le`, `QFGeoPKStep.step_bounds_T`) and it closes the frozen target of the port.

* `itemInv_step_of_primT`: one localized step from the reduced witness `QFGeoS2TDef.StepPrimT`, with no finite
  cover (`QPS2K.itemInv_step_of_witness` composed with `QRRA.stepWitness_of_prim`, in series form). The
  summability `hupS` that `itemInv_step_T` asks is DERIVED from the transfer inventory and the envelope
  (`QFGeoPK.asg_series_le`): it is not an extra input.
* `itemInv_stZF_T`: the clock induction on the two frozen filtered copies from `S2ResT`
  (`QPS2K.itemInv_stZF_from_primitives`).
* `sens_ledSp_primT`, and **`sensACT : QFGeoS2TDef.SensACTStmt`** (`QRRA.sens_AC` from the repaired residual).

(`sensOff_of_S2ResT'` and `s2ResT_id_of` were removed as unused in the restructure of 2026-12-11.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QFGeoS2TRun

open MBL Matrix PX PX.PW I1RLDefs I1QNat I1OpStep QUNear QPS2 QPFRow QPS2K QRRA QFGeoS2TDef

variable {L : ℕ}

/-! ## 1. One step from the reduced witness, no finite cover -/

/-- **The step invariant from `StepPrimT`** (series form of `QPS2K.itemInv_step_of_witness` at the witness
`QRRA.stepWitness_of_prim`): Hermitian states, run-mode tables canonical at both copies, summable pending norms
at both copies. -/
theorem itemInv_step_of_primT {P : Params} {Z Z' : GState L}
    {hne : ∀ q, (Z.ori q).I.Nonempty} {hne' : ∀ q, (Z'.ori q).I.Nonempty}
    {R' : PP.Reg} {bs : List QUO2aRun.Trip}
    {t t' : Fin bs.length → unitaryGroup (Config L) ℂ} {cn : TIx L bs → Bool}
    {W W' ε u Γ : ℝ} {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ}
    {old cols : Finset QUO2aRun.Bix} {d : QUO2aRun.Bix → ℝ} {e : LocIso (UL L) Z Z'}
    {ua : QUO2aRun.Bix → Z.st.aIdx → ℝ} {uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ}
    {up : QUO2aRun.Bix → PSub (UL L) Z → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u)
    (hsub : old ⊆ cols) (hB : ItemInvB W ε u Pf φ old d e ua uo up)
    (hH : I1WHerm.HermSt Z.st) (hH' : I1WHerm.HermSt Z'.st)
    (hTab : ∀ τ, cn τ = false → TabIsCanon P Z R' bs t τ ∧ TabIsCanon P Z' R' bs t' τ)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖)
    (s : StepPrimT P Z Z' hne hne' R' bs t t' W W' ε u Γ Pf φ old cols d e) :
    ItemInv W' ε u Pf φ cols d (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn)
      (QUO2aRun.outR (QUO2aRun.stepDataT P Z' R' bs t') cn) := by
  have hDn : (dataT (Z := Z) (bs := bs) s.Mo s.Bo s.Mp s.Bp s.rho).Nonneg :=
    ⟨s.moNonneg, s.mpNonneg, fun _ => le_rfl, s.rhoNonneg⟩
  let raw : QUO2aRun.Bix → Z.st.pend.idx → ℝ :=
    fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩
  let a := zeroExtend old ua
  let o := zeroExtend old uo
  let p := zeroExtend old raw
  have hW : 0 ≤ W := by linarith [s.rates.initial, s.rates.reachOne]
  have hc : ∀ b, ColBounds Z (colWeight old W b) ε u Pf φ b (a b) (o b) (p b) :=
    fun b => colBounds_zeroExtend hne hB b
  have hreach : Reach (P := P) R' t cn (dataT (Z := Z) (bs := bs) s.Mo s.Bo s.Mp s.Bp s.rho)
      s.weights s.Rt s.Ro s.Rp := ⟨fun i => by
      have : (univ.filter fun τ : TIx L bs => i ∈ (∅ : Finset (Fin bs.length))) = ∅ := by
        ext τ; simp
      show ∑ τ ∈ univ.filter (fun τ : TIx L bs => i ∈ (∅ : Finset (Fin bs.length))),
        (dataT (Z := Z) (bs := bs) s.Mo s.Bo s.Mp s.Bp s.rho).runMt cn τ ≤ s.Rt * s.weights i
      rw [this, Finset.sum_empty]
      exact s.reachT i, s.reachOrd, s.reachPend⟩
  have ht : ∀ b ∈ cols, colWeight old W b = 0 ∨
      TransferT (Z := Z) (P := P) (bs := bs) R' t ε u Pf φ b s.θA s.θO := by
    intro b hb
    by_cases hbOld : b ∈ old
    · exact Or.inr (s.transfer b hb hbOld)
    · exact Or.inl (by simp [colWeight, hbOld])
  have ho : ∀ b ∈ cols, QFGeoPKStep.OutputBoundsT (P := P) R' t cn
      (dataT (Z := Z) (bs := bs) s.Mo s.Bo s.Mp s.Bp s.rho) W' ε u Pf φ b a o p := by
    intro b hb
    have hbudget := budget_cols (s.response b hb).nonneg s.rates (s.oldRate b hb) (s.freshRate b hb)
    have hbudget' : Budget (colWeight old W b) W' s.Rt s.Ro s.Rp s.θA s.θO (s.rate b) :=
      ⟨hbudget.point.trans s.loss, hbudget.atom.trans s.loss,
        hbudget.ord.trans s.loss, hbudget.pend.trans s.loss⟩
    exact QFGeoPKStep.step_bounds_T R' t cn _ (colWeight_nonneg old hW b) hε hε1 hu hΓ0 hΓ hDn
      s.rates.tableNonneg s.rates.ordNonneg s.rates.pendNonneg (hc b) (s.floor b hb) hreach
      (ht b hb) (s.response b hb) hbudget'
  -- the summability of the assigned pending coefficients: derived, not assumed
  have hupS : ∀ b ∈ cols, ∀ τ : TIx L bs, Summable fun q =>
      if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then p b q else 0 := fun b hb =>
    (QFGeoPK.asg_series_le (P := P) R' t (colWeight_nonneg old hW b) (p b) (hc b).pNonneg
      (hc b).pEnv (ht b hb)).1
  obtain ⟨ha0, ho0, hp0, ha1, ho1, hp1, _⟩ := hB
  have ha : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤
      ∑ b ∈ cols, a b j * d b := fun j =>
    (ha1 j).trans (le_of_eq (zeroExtend_sum hsub ua d j).symm)
  have hordinary : ∀ i, ‖(Z'.st.ord.entry (eoU e i)).op - (Z.st.ord.entry i).op‖ ≤
      ∑ b ∈ cols, o b i * d b := fun i =>
    (ho1 i).trans (le_of_eq (zeroExtend_sum hsub uo d i).symm)
  have hp : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤
      ∑ b ∈ cols, p b q * d b := by
    intro q
    have hh := hp1 ⟨q, Finset.subset_univ _, hne q⟩
    rw [epU_apply]
    exact hh.trans (le_of_eq (zeroExtend_sum hsub raw d q).symm)
  exact QFGeoPJ.itemInv_step_T (SameMeta.refl P) e hne hne' R' bs t t' cn a o p
    (zeroExtend_nonneg old ha0) (zeroExtend_nonneg old ho0)
    (zeroExtend_nonneg old (fun b q => hp0 b _)) ha hordinary hp s.rho s.rhoNonneg s.rotation
    s.Mo s.moNonneg s.Bo s.ordLocal s.Mp s.mpNonneg s.Bp s.pendLocal
    (fun _ => 0) (fun _ => le_rfl) (fun _ => ∅)
    (fun τ hcn => locConjB_zero_of_canon P Z Z' R' bs t t' τ (hTab τ hcn).1 (hTab τ hcn).2 hH hH' _)
    (fun τ _ c => atab_slice_herm P Z R' bs t hH τ c)
    (fun τ _ c => (atab_herm P Z' R' bs t' hH' τ).submatrix _)
    hs hs' hupS
    (fun b hb => (ho b hb).aEnv) (fun b hb => (ho b hb).oEnv) (fun b hb => (ho b hb).pEnv)
    (fun b hb => (ho b hb).aSector) (fun b hb => (ho b hb).oSector) (fun b hb => (ho b hb).pSector)

/-! ## 2. The clock induction from the repaired residual -/

section Run
variable {ρ : FormalRow}

/-- **The invariant along the two frozen filtered copies, from `S2ResT`** (any route, any metadata filter that
keeps Hermiticity): `QPS2K.itemInv_stZF_from_primitives` with the step of §1. -/
theorem itemInv_stZF_T (rt : RouteG ρ) (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L)
    (x y : ρ.κ → ℝ) (hfl : MetaZF (fl y))
    (hflH : ∀ j Z, I1WHerm.HermSt Z.st → I1WHerm.HermSt (fl y j Z).st)
    {C ε Γ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ (160 : ℝ))
    (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin ρ.L → ℝ) (θP θS : ℕ → ℝ)
    (h : S2ResT rt fl x y C ε Γ Pf φ θP θS) :
    ∀ j ≤ ρ.clock, ItemInv (Wrun (3983 * (1 + C)) (thetaPS θP θS) j) ε 160 Pf φ (colsAt (IxG rt) j)
      (fun b => dist (piR rt x y b) (piR rt x x b))
      (stZF ρ fl rt.T rt.cn y (piR rt x x) j).Y (stZF ρ fl rt.T rt.cn y (piR rt x y) j).Y := by
  have hW₀ : (0 : ℝ) ≤ 3983 * (1 + C) := by positivity
  refine itemInv_run_cols _ _ (3983 * (1 + C)) (thetaPS θP θS) ρ.clock ?_ fun k hk hI => ?_
  · rw [colsAt_zero]
    exact itemInv_start_ZF ρ fl rt.T rt.cn (W := 3983 * (1 + C)) hW₀ hε.le Pf φ ∅ _ y (piR rt x x)
      (piR rt x y)
  · have hW2 : Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + thetaPS θP θS k) =
        Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k) * (1 + θS k) := by unfold thetaPS; ring
    rw [hW2]
    -- the pass, then the filter
    have h1 := itemInv_passRes (h.pass k hk) hI
    have h2 := itemInv_metaZF hfl k h1
    -- the step, from the reduced witness of the residual
    obtain ⟨e, ua, uo, up, hB⟩ := h2
    obtain ⟨s⟩ := h.prim k hk e ua uo up hB
    have h4 := itemInv_step_of_primT
      (cn := fun τ => rt.cn k ((I1OpRun.birthsAt ρ.hist k).get τ.1))
      hε hε1 (by norm_num : (0 : ℝ) ≤ 160) hΓ0 hΓ (colsAt_mono (IxG rt) (Nat.le_succ k)) hB
      (hermSt_stZF ρ fl rt.T rt.cn y (piR rt x x) hflH k).2
      (hermSt_stZF ρ fl rt.T rt.cn y (piR rt x y) hflH k).2 (fun τ hcn => h.canon k hk τ hcn)
      (h.sumA k hk) (h.sumB k hk) s
    -- the second run commits the same register
    obtain ⟨hkk, hFF⟩ := stZF_kF ρ fl rt.T rt.cn y (metaZF_k hfl) (piR rt x x) (piR rt x y) k
    have hR : rgF ρ fl rt.T rt.cn y (piR rt x y) k = rgF ρ fl rt.T rt.cn y (piR rt x x) k := by
      unfold rgF; rw [hkk, hFF]
    rw [stZF_succ_Y, stZF_succ_Y, hR]
    exact h4

/-- **P5 at `ledSp`'s weights on any route from the repaired residual** (`QRRA.sens_ledSp_prim` without
finiteness). -/
theorem sens_ledSp_primT (rt : RouteG ρ) (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L)
    (x y : ρ.κ → ℝ) (hfl : MetaZF (fl y))
    (hflH : ∀ j Z, I1WHerm.HermSt Z.st → I1WHerm.HermSt (fl y j Z).st)
    {C ε Γ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ (160 : ℝ))
    (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin ρ.L → ℝ) (θP θS : ℕ → ℝ) (hθP : ∀ k, 0 ≤ θP k)
    (hθS : ∀ k, 0 ≤ θS k) (hsum : ∑ k ∈ range ρ.clock, thetaPS θP θS k ≤ 1 / 2)
    (h : S2ResT rt fl x y C ε Γ Pf φ θP θS) :
    |readG ρ (stZF ρ fl rt.T rt.cn y (piR rt x y) ρ.clock) -
        readG ρ (stZF ρ fl rt.T rt.cn y (piR rt x x) ρ.clock)| ≤
      ∑ b ∈ IxG rt, 16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (Pf b : ℝ)) *
        dist (piR rt x y b) (piR rt x x b) := by
  have hI := itemInv_stZF_T rt fl x y hfl hflH hC hε hε1 hΓ0 hΓ Pf φ θP θS h ρ.clock le_rfl
  rw [colsAt_IxG] at hI
  have h' := sens_of_itemInv_ZF (rt := rt) fl (Pr := fun a b => a = x ∧ b = y)
    (u := 160) (W := Wrun (3983 * (1 + C)) (thetaPS θP θS) ρ.clock) (Pf := Pf) (φ := φ)
    (by rintro a b ⟨rfl, rfl⟩; exact hI) x y ⟨rfl, rfl⟩
  refine h'.trans (Finset.sum_le_sum fun b _ => ?_)
  have hfit := run_fits_ledSp hC hε.le (thetaPS θP θS) (thetaPS_nonneg hθP hθS) ρ.clock hsum (Pf b)
  exact mul_le_mul_of_nonneg_right hfit dist_nonneg

end Run

/-- **THE FROZEN TARGET OF THE PORT, PROVED**: `QRRA.sens_AC` from the repaired residual `S2ResT`, at every
row, filter and pair. -/
theorem sensACT : SensACTStmt := by
  intro ρ fl x y hfl hflH C ε Γ hC hε hε1 hΓ0 hΓ Pf φ θP θS hθP hθS hsum h
  exact sens_ledSp_primT (routeAC ρ) fl x y hfl hflH hC hε hε1 hΓ0 hΓ Pf φ θP θS hθP hθS hsum h

end QFGeoS2TRun
