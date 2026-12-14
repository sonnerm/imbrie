import imbrie.QRM12N3
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.QPFRow
import imbrie.QPFRowGenSens
import imbrie.QPS2IFilt
import imbrie.QPS2IRun
import imbrie.QPS2IStep
import imbrie.QPS2Inv
import imbrie.QPS2JCols
import imbrie.QPS2JRun
import imbrie.QPS2KData
import imbrie.QPS2KStep
import imbrie.QRRARoute
import imbrie.QRRAS2
import imbrie.QUNearDef
import imbrie.QUNearStep

/-! # QFGeoS2TDef · FROZEN: the S2 step and residual with assigned pending SERIES (repair of `QRRA.S2Res`)

QA workflow, geo, round 2 (Fable lead). Log: `imbrie/QF_GEO_log_r2F.md` §3. New file; no existing file edited.

**Why.** `QRRA.S2Res` has the field `fin` (finite pending ledgers), which is false on a row whose run retains a
shell (`QFGeoS2FinRes.not_s2Res_of_shell`). The field is there because the two-run step lemmas cover the pending
records assigned to a new table by a `Finset`: `QUNear.pendSum_sub_le`, `QUNv.atab_sub_le`, `QUNv.step_item`,
`QPS2.step_cols`, `QPS2.step_colsL`, `QPS2.itemInv_step` take `(S : TIx L bs → Finset Z.st.pend.idx)` with
`hS : asgQ q = some τ → q ∈ S τ`, and `QPS2K.Data` carries that `S`. The model sums the assigned records with `∑'`
(`PX.StrongData.Atab`). The repair replaces the finite cover by the series over the assigned records.

**Translation rule (T)** for the port of a lemma that has `S`, `hS`:
* delete the binders `S` and `hS`;
* add `(hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)` and `(hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖)`
  where the lemma compares operators of the two copies; in column form add the summability of the pending
  coefficients over the assigned records where a `∑'` of them is formed;
* replace `∑ q ∈ S τ, f q` by `∑' q, if (stepDataT P Z R' bs t).asgQ q = some τ then f q else 0`, i.e.
  `QUNv.asgB … S τ` by `asgBT … τ`, `QUNv.tabB` by `tabBT`, `QPS2.tabLB` by `tabLBT`, `QPS2.stA` by `stAT`
  (`stO`, `stP` do not read `S` and are unchanged);
* `QPS2K.Data` is kept (its field `S` is no longer read: `dataT` sets it to `∅`); `QPS2K.Transfer.assigned` is
  replaced by the finite-subset form `TransferT.assigned`.

**Frozen here.** `asgBT`, `tabBT`, `tabLBT`, `stAT`, `dataT`, `TransferT`, `StepPrimT` (`QRRA.StepPrim` without
`[Finite]`), `S2ResT` (`QRRA.S2Res` with `fin` replaced by the summability of the pending norms at the two copies,
`sumA`, `sumB`), and the target `SensACTStmt` (the statement of `QRRA.sens_AC` from `S2ResT`).

**Proved here.** The consumer check `sensGR_AC_T`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QFGeoS2TDef

open MBL Matrix PX PX.PW I1RLDefs I1OpStep QUNear QPS2 QPFRow QPFRowGen QPS2K QRRA

variable {L : ℕ}

/-! ## 1. The coefficients of a new table, series form -/

section Coef
variable (P : Params) (Z : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
  (t : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)

/-- **The bound of the assigned sum of a birth, series form** (`QUNv.asgB` with the finite cover replaced by
the series over the assigned pending records). -/
def asgBT (ηa : Z.st.aIdx → ℝ) (ηp : Z.st.pend.idx → ℝ) (τ : TIx L bs) : ℝ :=
  ∑ j, (if (QUO2aRun.stepDataT P Z R' bs t).asgA j = some τ then ηa j else 0) +
    ∑' q, if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then ηp q else 0

/-- `QUNv.tabB`, series form. -/
def tabBT (ηa : Z.st.aIdx → ℝ) (ηp : Z.st.pend.idx → ℝ) (δT : ℝ) (τ : TIx L bs) : ℝ :=
  asgBT P Z R' bs t ηa ηp τ +
    (if cn τ = true then 0 else 2 * ‖(QUO2aRun.stepDataT P Z R' bs t).Atab τ‖ * δT)

/-- `QPS2.tabLB`, series form. -/
def tabLBT (ua : Z.st.aIdx → ℝ) (up : Z.st.pend.idx → ℝ) (Mt : TIx L bs → ℝ)
    (Bt : TIx L bs → Finset (Fin bs.length)) (ρ : Fin bs.length → ℝ) (τ : TIx L bs) : ℝ :=
  asgBT P Z R' bs t ua up τ + (if cn τ = true then 0 else 2 * Mt τ * ∑ k ∈ Bt τ, ρ k)

/-- `QPS2.stA`, series form: kept atoms keep their coefficient, a new table gets `tabLBT`. -/
def stAT (ua : QUO2aRun.Bix → Z.st.aIdx → ℝ) (upU : QUO2aRun.Bix → Z.st.pend.idx → ℝ)
    (Mt : TIx L bs → ℝ) (Bt : TIx L bs → Finset (Fin bs.length))
    (ρ : QUO2aRun.Bix → Fin bs.length → ℝ) (b : QUO2aRun.Bix) :
    (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.aIdx → ℝ :=
  fun x => Sum.elim (fun j => ua b j.1)
    (fun τ => tabLBT P Z R' bs t cn (ua b) (upU b) Mt Bt (ρ b) τ) x

end Coef

/-! ## 2. The scalar data without the finite cover -/

section Data
variable {Z : GState L} {P : Params} {bs : List QUO2aRun.Trip}

/-- **The data of the repaired route, no finite cover**: no table injection (`Mt = 0`, `Bt = ∅`); the field
`S` of `QPS2K.Data` is not read by the series form and is set to `∅`. -/
def dataT (Mo : Z.st.ord.idx → ℝ) (Bo : Z.st.ord.idx → Finset (Fin bs.length))
    (Mp : Z.st.pend.idx → ℝ) (Bp : Z.st.pend.idx → Finset (Fin bs.length))
    (rho : QUO2aRun.Bix → Fin bs.length → ℝ) : Data Z bs :=
  ⟨Mo, Bo, Mp, Bp, fun _ => 0, fun _ => ∅, fun _ => ∅, rho⟩

/-- **`QPS2K.Transfer` without the finite cover** (FROZEN): the weighted inventory of the ASSIGNED pending
records, over every finite set of them (the tables' assigned sets are disjoint, so this is the double sum of
`Transfer.assigned` at the exact assigned sets), and the released inventory unchanged. -/
structure TransferT (R' : PP.Reg) (t : Fin bs.length → unitaryGroup (Config L) ℂ) (ε u : ℝ)
    (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin L → ℝ) (b : QUO2aRun.Bix) (θA θO : ℝ) : Prop where
  assigned : ∀ s : Finset Z.st.pend.idx,
    (∀ q ∈ s, (QUO2aRun.stepDataT P Z R' bs t).asgQ q ≠ none) →
    ∑ q ∈ s, |(Z.st.pend.entry q).weight| * ε ^
      (u * max (max ((Z.st.pend.entry q).grade : ℝ) (Pf b : ℝ))
        (φ b (Z.st.pend.entry q).anchor)) ≤ θA * ε ^ (u * (Pf b : ℝ))
  released : ∀ s : Finset (QUO2aRun.stepDataT P Z R' bs t).Rel,
    ∑ q ∈ s, |(Z.st.pend.entry q.1).weight| * ε ^
      (u * max (max ((Z.st.pend.entry q.1).grade : ℝ) (Pf b : ℝ))
        (φ b (Z.st.pend.entry q.1).anchor)) ≤ θO * ε ^ (u * (Pf b : ℝ))

end Data

/-! ## 3. The reduced witness and the residual, without finiteness -/

/-- **`QRRA.StepPrim` without `[Finite Z.st.pend.idx]`** (FROZEN): the same fields, with `dataT` for `dataAC`
(`Floors`, `Response` do not read the field `S`) and `TransferT` for `Transfer`. -/
structure StepPrimT (P : Params) (Z Z' : GState L) (hne : ∀ q, (Z.ori q).I.Nonempty)
    (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (W W' ε u Γ : ℝ) (Pf : QUO2aRun.Bix → ℕ)
    (φ : QUO2aRun.Bix → Fin L → ℝ) (old cols : Finset QUO2aRun.Bix) (d : QUO2aRun.Bix → ℝ)
    (e : LocIso (UL L) Z Z') where
  Mo : Z.st.ord.idx → ℝ
  Bo : Z.st.ord.idx → Finset (Fin bs.length)
  Mp : Z.st.pend.idx → ℝ
  Bp : Z.st.pend.idx → Finset (Fin bs.length)
  rho : QUO2aRun.Bix → Fin bs.length → ℝ
  weights : Fin bs.length → ℝ
  rate : QUO2aRun.Bix → ℝ
  R : ℝ
  Rt : ℝ
  Ro : ℝ
  Rp : ℝ
  η : ℝ
  θ : ℝ
  θA : ℝ
  θO : ℝ
  rates : Rates W R Rt Ro Rp η θ θA θO
  loss : W * (1 + θ + 2 * R * η) ≤ W'
  moNonneg : ∀ i, 0 ≤ Mo i
  mpNonneg : ∀ q, 0 ≤ Mp q
  rhoNonneg : ∀ b i, 0 ≤ rho b i
  rotation : ∀ i, ‖(t' i : Op L) - (t i : Op L)‖ ≤ ∑ b ∈ cols, rho b i * d b
  ordLocal : ∀ i, LocConjB (P := P) (P' := P) (Z := Z) (Z' := Z') R' bs t t'
    (Z.st.ord.entry i).op (Z'.st.ord.entry (eoU e i)).op (Mo i) (Bo i)
  pendLocal : ∀ q, LocConjB (P := P) (P' := P) (Z := Z) (Z' := Z') R' bs t t'
    (Z.st.pend.entry q).op (Z'.st.pend.entry (epU e hne hne' q)).op (Mp q) (Bp q)
  floor : ∀ b ∈ cols, Floors (P := P) R' t (dataT (Z := Z) (bs := bs) Mo Bo Mp Bp rho) Γ Pf φ old b
  reachT : ∀ i, 0 ≤ Rt * weights i
  reachOrd : ∀ (s : Finset Z.st.ord.idx) i,
    ∑ q ∈ s.filter (fun q => i ∈ Bo q), Mo q ≤ Ro * weights i
  reachPend : ∀ (s : Finset Z.st.pend.idx),
    (∀ q ∈ s, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = none) → ∀ i,
    ∑ q ∈ s.filter (fun q => i ∈ Bp q), Mp q ≤ Rp * weights i
  transfer : ∀ b ∈ cols, b ∈ old →
    TransferT (Z := Z) (P := P) (bs := bs) R' t ε u Pf φ b θA θO
  response : ∀ b ∈ cols,
    (dataT (Z := Z) (bs := bs) Mo Bo Mp Bp rho).Response old ε u Pf b weights (rate b)
  oldRate : ∀ b ∈ cols, b ∈ old → rate b ≤ η * W
  freshRate : ∀ b ∈ cols, b ∉ old → rate b ≤ 1

section Res
variable {ρ : FormalRow}

/-- **The per-pair residual of S2 on a route, repaired** (FROZEN): `QRRA.S2Res` with the false field `fin`
replaced by the summability of the pending norms of the two frozen copies after every pass below the row's
clock (`sumA` at the base frames, `sumB` at the pair's frames), and `StepPrimT` for `StepPrim`. -/
structure S2ResT (rt : RouteG ρ) (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L) (x y : ρ.κ → ℝ)
    (C ε Γ : ℝ) (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin ρ.L → ℝ) (θP θS : ℕ → ℝ) : Prop where
  ok : OKF ρ fl rt.T rt.cn y (piR rt x x) (piR rt x y) ρ.clock
  pass : ∀ k (hk : k < ρ.clock), PassRes (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x x) k).Y
    (stZF ρ fl rt.T rt.cn y (piR rt x y) k).Y (ok.okA k hk) (ok.okB k hk) (ok.neA k hk) (ok.neB k hk)
    (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x x) k).F
      (stZF ρ fl rt.T rt.cn y (piR rt x x) k).gt (stZF ρ fl rt.T rt.cn y (piR rt x x) k).Y.st)
    (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x y) k).F
      (stZF ρ fl rt.T rt.cn y (piR rt x y) k).gt (stZF ρ fl rt.T rt.cn y (piR rt x y) k).Y.st)
    (Wrun (3983 * (1 + C)) (thetaPS θP θS) k) (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k))
    ε 160 Pf φ (colsAt (IxG rt) k) (fun b => dist (piR rt x y b) (piR rt x x b))
  canon : InRunCanonZF fl rt x y
  sumA : ∀ k < ρ.clock,
    Summable fun q => ‖((zF ρ fl rt.T rt.cn y (piR rt x x) k).st.pend.entry q).op‖
  sumB : ∀ k < ρ.clock,
    Summable fun q => ‖((zF ρ fl rt.T rt.cn y (piR rt x y) k).st.pend.entry q).op‖
  prim : ∀ k (hk : k < ρ.clock), ∀ (e : LocIso (UL ρ.L) (zF ρ fl rt.T rt.cn y (piR rt x x) k)
      (zF ρ fl rt.T rt.cn y (piR rt x y) k)) ua uo up,
    ItemInvB (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k)) ε 160 Pf φ (colsAt (IxG rt) k)
      (fun b => dist (piR rt x y b) (piR rt x x b)) e ua uo up →
    Nonempty (StepPrimT (W ρ y).P (zF ρ fl rt.T rt.cn y (piR rt x x) k)
      (zF ρ fl rt.T rt.cn y (piR rt x y) k) (ok.nfA k hk) (ok.nfB k hk)
      (rgF ρ fl rt.T rt.cn y (piR rt x x) k) (I1OpRun.birthsAt ρ.hist k)
      (tMix rt.T (piR rt x x) (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k)
        (zF ρ fl rt.T rt.cn y (piR rt x x) k))
      (tMix rt.T (piR rt x y) (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k)
        (zF ρ fl rt.T rt.cn y (piR rt x y) k))
      (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k))
      (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k) * (1 + θS k)) ε 160 Γ Pf φ
      (colsAt (IxG rt) k) (colsAt (IxG rt) (k + 1)) (fun b => dist (piR rt x y b) (piR rt x x b)) e)

end Res

/-! ## 4. The target of the port, and the consumer check -/

/-- **TARGET of the port (FROZEN, not proved here)**: `QRRA.sens_AC` from the repaired residual, at every row,
filter and pair. -/
def SensACTStmt : Prop :=
  ∀ {ρ : FormalRow} (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L) (x y : ρ.κ → ℝ),
    MetaZF (fl y) → (∀ j Z, I1WHerm.HermSt Z.st → I1WHerm.HermSt (fl y j Z).st) →
    ∀ {C ε Γ : ℝ}, 0 ≤ C → 0 < ε → ε ≤ 1 → 0 ≤ Γ → Γ ≤ ε ^ (160 : ℝ) →
    ∀ (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin ρ.L → ℝ) (θP θS : ℕ → ℝ),
    (∀ k, 0 ≤ θP k) → (∀ k, 0 ≤ θS k) → ∑ k ∈ range ρ.clock, thetaPS θP θS k ≤ 1 / 2 →
    S2ResT (routeAC ρ) fl x y C ε Γ Pf φ θP θS →
    |readG ρ (stZF ρ fl (routeAC ρ).T (routeAC ρ).cn y (piR (routeAC ρ) x y) ρ.clock) -
        readG ρ (stZF ρ fl (routeAC ρ).T (routeAC ρ).cn y (piR (routeAC ρ) x x) ρ.clock)| ≤
      ∑ b ∈ IxG (routeAC ρ), 16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (Pf b : ℝ)) *
        dist (piR (routeAC ρ) x y b) (piR (routeAC ρ) x x b)

section Consumer
variable (ρ : FormalRow)

/-- **Consumer check 1: P5 (`SensGR`) on `routeAC` from the repaired residual** (as `QRRA.sensGR_AC`). -/
theorem sensGR_AC_T (hT : SensACTStmt) {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {C ε Γ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ (160 : ℝ))
    (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin ρ.L → ℝ) (θP θS : ℕ → ℝ) (hθP : ∀ k, 0 ≤ θP k)
    (hθS : ∀ k, 0 ≤ θS k) (hsum : ∑ k ∈ range ρ.clock, thetaPS θP θS k ≤ 1 / 2)
    (h : ∀ x y, Pr x y → S2ResT (routeAC ρ) (fun _ _ => id) x y C ε Γ Pf φ θP θS) :
    QPFRowRad.SensGR (routeAC ρ) D Pr
      (fun b _ => 16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (Pf b : ℝ))) := by
  refine ⟨fun b _ y _ => ?_, fun x y hxy => ?_⟩
  · have := Real.rpow_nonneg hε.le ((160 : ℝ) * (Pf b : ℝ))
    positivity
  · rw [phiR_eq, phiR_eq, ← stZF_id, ← stZF_id]
    exact hT (fun _ _ => id) x y metaZF_id (hermFl_id y) hC hε hε1 hΓ0 hΓ Pf φ θP θS hθP hθS hsum
      (h x y hxy)

end Consumer

end QFGeoS2TDef
