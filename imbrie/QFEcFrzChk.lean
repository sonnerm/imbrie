import imbrie.QFEcFrz
import imbrie.QFEgNeed
import imbrie.QFEtNeed
import imbrie.I1RLDefs
import imbrie.I1WRun
import imbrie.QPDRA2Ext
import imbrie.QPFRow
import imbrie.QPFRowI
import imbrie.QPFRowRad
import imbrie.QPRLKey
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRS4C
import imbrie.QRS4CInv
import imbrie.QRS4CStep
import imbrie.QUNearDef
import imbrie.QUNvRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.SLPolar

/-! # QFEcFrzChk · consumer checks of the frozen two-sample engine (`QFEcFrz`), both ends

QA workflow, round four, track `engcore`, freeze call. Memo: `imbrie/QF_EC_freeze_r4.md`. New file. It imports
the scoping files of the two consumer leads (`QFEgNeed`, `QFEtNeed`) and checks, in Lean, that the frozen form
serves each of them.

**Type I** (`frzTwo`, `κ = coords e`).
* `two_rowI` (`rfl`): at a Type I row the frozen two-run `QFEcFrz.two` is `QRS4C.frzTwo`.
* `stepFacts_of_sStepFacts`, `engOut_of_sampIn`: the leaves of record of S4 (`QRS4C.SampIn`: `SampStart`,
  `SampPass`, `SStepFacts`) give the frozen conclusion at the closed-form ledger `tbE` (the old statement is an
  instance of the generic definition, with the step leaf proved).
* **`sampHP_of_engL`**: the frozen row-level statement at the closed-form ledger feeds `QRS4C.sampHP_of_inv`.
* `hpAt_of_frz`, `needHP_of_engL`, **`sampHP_of_eng`**: the frozen statement of record (canonical ledger; in
  fact ANY ledger) gives `QFEtNeed.NeedHP`, hence `SampHP` with W3's interface `HPSecEnv`.

**Geo** (`frzTwoG`, joint pairs, `|x k − y k|`).
* `two_eq_frzTwoG` (`rfl`).
* **`engG_of_engL`**: geo's need `QFEgNeed.EngG` is the frozen row-level statement at the closed-form ledger.
* `frozen_of_frz`, `LeadSecL`, **`frozenGR_of_engL`**, `frozenGR_of_eng`: W6 `FrozenGR` from (SEP-all), the
  frozen statement at ANY ledger (in particular the canonical one) and the read interface restated at the
  frozen bound `aBd`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QFEcFrzChk

/-! ## 1. Type I -/

section TyI
open MBL Matrix ImbrieModel PX.PW QPRun QPT1Price QUO2aRun
open I1RLDefs QUNear QUNv QRD8 ImbrieModel.SLPolar QRS4C QPRLK

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **At a Type I row the frozen two-run is `QRS4C.frzTwo`.** -/
theorem two_rowI (n : ℕ) (r : RowKey'') (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ)
    (x y : coords e → ℝ) :
    QFEcFrz.two (QPFRow.rowI F par' γ L e n r) cn p x y = QRS4C.frzTwo F par' γ L e r.1 cn p x y := rfl

/-- On `S` the distance of a radial pair is `|x c| |u − 1|`. -/
theorem abs_sub_dil {κ : Type} (S : Finset κ) [DecidablePred (· ∈ S)] (u : ℝ) (x : κ → ℝ) {c : κ}
    (hc : c ∈ S) : |x c - dil S u x c| = |x c| * |u - 1| := by
  have h1 : dil S u x c = u * x c := by
    simp only [dil, hc, ↓reduceIte]
  have h2 : x c - u * x c = x c * (1 - u) := by ring
  rw [h1, h2, abs_mul, abs_sub_comm 1 u]

/-- **The step facts of record at the closed-form ledger**: `QRS4C.SStepFacts` gives `QFEcFrz.StepFacts` at
`tbE` (carried tables by the monotonicity of the envelope; the budget is the field `asg`). -/
theorem stepFacts_of_sStepFacts {W ε us Ct : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    (T : TwoRun L) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (j : ℕ)
    (h : SStepFacts T W ε us Ct S φ j) :
    QFEcFrz.StepFacts T W ε us S φ (QFEcFrz.TLedg.ofBook T (QFEcFrz.tbE W ε us Ct φ)) j := by
  refine ⟨⟨h.rot, h.herm, h.herm'⟩, ?_, ?_⟩
  · intro c _ i _
    have hs := aSupp_out_inl (P := T.W.P) (R' := T.reg j) (tr := T.tA j) (cn := T.cnj j) i
    exact env_anti hW hε hε1 hus _ _ (sFloor_anti (φ c) hs.1 hs.2)
  · obtain ⟨Sq, h1, h2⟩ := h.asg
    refine ⟨Sq, h1, fun τ c hc => ?_⟩
    have h3 := h2 τ c hc
    rw [← env_out_inr (P := T.W.P) (Z := T.zA j) (R' := T.reg j) (bs := T.bs j) (tr := T.tA j)
      (T.cnj j) τ W ε us Ct (φ c)] at h3
    refine le_trans (le_of_eq ?_) h3
    congr 1
    exact Finset.sum_congr rfl fun i _ => QFEcFrz.aBd_tbE W ε us Ct φ _ c i

/-- **The leaves of record of S4 give the frozen conclusion at the closed-form ledger** (`QRS4C.SampIn`
⇒ `QFEcFrz.EngOut` at `tbE`; the generic step is `QFEcFrz.step`). -/
theorem engOut_of_sampIn (r : RowKey) {cn : TabMode} {p : Bix → unitaryGroup (Config L) ℂ}
    {W ε us Ct : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    {S : Finset (coords e)} {φ : coords e → Fin L → ℝ} {x y : coords e → ℝ} {dv : coords e → ℝ}
    (h : SampIn F par' γ L e r cn p W ε us Ct S φ x y dv) :
    ∃ pl : SPlan, QFEcFrz.EngOut (frzTwo F par' γ L e r cn p x y) (jOf F.par e) W ε us S φ dv pl
      (QFEcFrz.TLedg.ofBook _ (QFEcFrz.tbE W ε us Ct φ)) := by
  obtain ⟨ok, pl, har, ⟨e0, h0⟩, hp, hf⟩ := h
  refine ⟨pl, QFEcFrz.engine _ _ W ε us hW hε hε1 hus S φ dv pl _ ⟨ok, har, ⟨e0, ?_⟩, ?_, ?_⟩⟩
  · exact (QFEcFrz.inv_tbE_iff S φ dv _ e0).2 h0
  · intro j hj e1 he1
    exact (QFEcFrz.inv_tbE_iff S φ dv _ _).2 (hp j hj e1 ((QFEcFrz.inv_tbE_iff S φ dv _ e1).1 he1))
  · intro j hj
    exact stepFacts_of_sStepFacts hW hε hε1 hus _ S φ j (hf j hj)

/-- **Consumer check (Type I, the instance at the closed-form ledger feeds `QRS4C.sampHP_of_inv`).** The
frozen row-level statement at the Type I row, on the radial pairs of `D`, at the frames `π x x`. -/
theorem sampHP_of_engL (n : ℕ) (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (βF : coords e → ℝ)
    {W ε us Ct : ℝ} {φ : coords e → Fin L → ℝ}
    (heng : QFEcFrz.EngL (QPFRow.rowI F par' γ L e n r) cn
      (fun x y => x ∈ D ∧ ∃ u : ℝ, 0 < u ∧ y = dil S u x ∧ y ∈ D) S
      (fun x => piM F par' γ L e r.1 T Rx cn x x) W ε us φ
      (fun _ _ => QFEcFrz.TLedg.ofBook _ (QFEcFrz.tbE W ε us Ct φ)))
    (hsec : HPSecEnv F par' γ L e r.1 T D S Rx cn m W ε us Ct φ βF) :
    SampHP F par' γ L e r.1 T D S Rx cn m βF := by
  refine sampHP_of_inv T D S Rx cn m βF (fun x hx u hu hux => ?_) hsec
  obtain ⟨pl, hout⟩ := heng x (dil S u x) ⟨hx, u, hu, rfl, hux⟩
  obtain ⟨E, hE⟩ := hout.1 _ le_rfl
  have hE' := QFEcFrz.inv_congr_dv (dv' := fun c => |x c| * |u - 1|)
    (fun c hc => abs_sub_dil S u x hc) hE
  exact ⟨pl.σ _, E, (QFEcFrz.inv_tbE_iff S φ _ _ E).1 hE'⟩

/-- **The frozen invariant gives Type I's need `HPAt` at every ledger** (a high positive atom is not a
table, so its bound is its own envelope). -/
theorem hpAt_of_frz {m : ℕ} {W ε us : ℝ} {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
    {σ : Sec} {Y Y' : GState L} {tb : κ → Y.st.aIdx → ℝ} {E : LocIso (UL L) Y Y'}
    (h : QFEcFrz.Inv W ε us S φ dv σ tb E) : QFEtNeed.HPAt m W ε us S φ dv E := by
  obtain ⟨ua, -, -, hua, -, -, hI1, -, -, hI2, -, -, -, -, -⟩ := h
  refine ⟨ua, hua, fun j _ => hI1 j, fun c hc j hj => ?_⟩
  have h2 := hI2 c hc j
  have hnt : ¬ (Y.st.atom j).IsTable := by
    obtain ⟨p, x, α, I0, hk, -⟩ := hj
    rintro ⟨K, ρ, hk'⟩
    rw [hk] at hk'
    cases hk'
  rwa [QFEcFrz.aBd_ntab hnt] at h2

/-- **Type I's need from the frozen row-level statement, at any ledger selector.** -/
theorem needHP_of_engL (n : ℕ) (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ)
    {W ε us : ℝ} {φ : coords e → Fin L → ℝ}
    {Λ : ∀ x y : coords e → ℝ, QFEcFrz.TLedg
      (QFEcFrz.two (QPFRow.rowI F par' γ L e n r) cn (piM F par' γ L e r.1 T Rx cn x x) x y) (coords e)}
    (heng : QFEcFrz.EngL (QPFRow.rowI F par' γ L e n r) cn
      (fun x y => x ∈ D ∧ ∃ u : ℝ, 0 < u ∧ y = dil S u x ∧ y ∈ D) S
      (fun x => piM F par' γ L e r.1 T Rx cn x x) W ε us φ Λ) :
    QFEtNeed.NeedHP F par' γ L e r.1 T D S Rx cn m W ε us φ := by
  intro x hx u hu hux
  obtain ⟨pl, hout⟩ := heng x (dil S u x) ⟨hx, u, hu, rfl, hux⟩
  obtain ⟨E, hE⟩ := hout.1 _ le_rfl
  exact ⟨E, hpAt_of_frz (QFEcFrz.inv_congr_dv (dv' := fun c => |x c| * |u - 1|)
    (fun c hc => abs_sub_dil S u x hc) hE)⟩

/-- **Consumer check (Type I, the statement of record): `SampHP` from the frozen engine at the canonical
ledger** and W3's interface `HPSecEnv` (at any table constant). -/
theorem sampHP_of_eng (n : ℕ) (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (βF : coords e → ℝ)
    {W ε us Ct : ℝ} {φ : coords e → Fin L → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (heng : QFEcFrz.Eng (QPFRow.rowI F par' γ L e n r) cn
      (fun x y => x ∈ D ∧ ∃ u : ℝ, 0 < u ∧ y = dil S u x ∧ y ∈ D) S
      (fun x => piM F par' γ L e r.1 T Rx cn x x) W ε us φ)
    (hsec : HPSecEnv F par' γ L e r.1 T D S Rx cn m W ε us Ct φ βF) :
    SampHP F par' γ L e r.1 T D S Rx cn m βF :=
  QFEtNeed.sampHP_of_need T D S Rx cn m βF hW hε (needHP_of_engL n r T D S Rx cn m heng) hsec

end TyI

/-! ## 2. Geo -/

section Geo
open I1WRun I1RLDefs QUNear QUO2aRun QUO2a QPFRow QPDRA2 QPFRowRad QFEgNeed

variable {ρ : FormalRow}

/-- **The frozen two-run is geo's `frzTwoG`.** -/
theorem two_eq_frzTwoG (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) :
    QFEcFrz.two ρ cn p x y = frzTwoG ρ cn p x y := rfl

/-- **Consumer check (geo, instance): geo's need `QFEgNeed.EngG` is the frozen row-level statement at the
closed-form ledger `tbE`.** -/
theorem engG_of_engL {cn : TabMode} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}
    {fr : (ρ.κ → ℝ) → Bix → Frm ρ.L} {Wc ε us Ct : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    (h : QFEcFrz.EngL ρ cn Pr S fr Wc ε us φ
      (fun _ _ => QFEcFrz.TLedg.ofBook _ (QFEcFrz.tbE Wc ε us Ct φ))) :
    EngG ρ cn Pr S fr Wc ε us Ct φ := by
  intro x y hxy
  obtain ⟨pl, h1, h2⟩ := h x y hxy
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨E, hE⟩ := h1 j hj
    exact ⟨pl.σ j, E, (QFEcFrz.inv_tbE_iff S φ _ _ E).1 hE⟩
  · obtain ⟨E, hE⟩ := h2 j hj
    exact ⟨pl.σP j, E, (QFEcFrz.inv_tbE_iff S φ _ _ E).1 hE⟩

/-- **The two-point bound of `read − lead` from the frozen invariant, at any ledger** (`QFEgNeed.frozen_of_inv`
with the envelope hypothesis of `hsec` read at the frozen bound `aBd`). -/
theorem frozen_of_frz {Wc ε us : ℝ} {S : Finset ρ.κ} {φ : ρ.κ → Fin ρ.L → ℝ} {dv : ρ.κ → ℝ}
    {σ : QRS4C.Sec} (hdv : ∀ c ∈ S, 0 ≤ dv c) {w w' : WSt ρ.L} {e : LocIso (UL ρ.L) w.Y w'.Y}
    {tb : ρ.κ → w.Y.st.aIdx → ℝ} (h : QFEcFrz.Inv Wc ε us S φ dv σ tb e) (Ld : Finset w.Y.st.aIdx)
    (l l' : ℝ) (βL βS : ρ.κ → ℝ)
    (hlead : |∑ j ∈ Ld, dRow w w' e j - (l' - l)| ≤ ∑ c ∈ S, βL c * dv c)
    (hsec : ∀ ua : ρ.κ → w.Y.st.aIdx → ℝ, (∀ c j, 0 ≤ ua c j) →
      (∀ c ∈ S, ∀ j, ua c j ≤ QFEcFrz.aBd Wc ε us φ w.Y tb c j) →
      ∀ c ∈ S, ∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ e j then 2 * ua c j else 0) ≤ βS c) :
    |(readG ρ w' - l') - (readG ρ w - l)| ≤ ∑ c ∈ S, (βL c + βS c) * dv c := by
  obtain ⟨ua, -, -, hua, -, -, hI1, -, -, hI2, -, -, -, -, -⟩ := h
  have hs := hsec ua hua hI2
  have h2 : ∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ e j then
        2 * ‖(w'.Y.st.atom (eaU e j)).op - (w.Y.st.atom j).op‖ else 0) ≤ ∑ c ∈ S, βS c * dv c := by
    calc ∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ e j then
          2 * ‖(w'.Y.st.atom (eaU e j)).op - (w.Y.st.atom j).op‖ else 0)
        ≤ ∑ j ∈ Ldᶜ, ∑ c ∈ S, (if QFGeoExit.Sees ρ e j then 2 * ua c j else 0) * dv c := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hsj : QFGeoExit.Sees ρ e j
          · simp only [hsj, ↓reduceIte]
            have h1 := hI1 j
            have e2 : ∑ c ∈ S, 2 * ua c j * dv c = 2 * ∑ c ∈ S, ua c j * dv c := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun c _ => by ring
            rw [e2]
            linarith
          · simp only [hsj, ↓reduceIte, zero_mul, Finset.sum_const_zero, le_refl]
      _ = ∑ c ∈ S, (∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ e j then 2 * ua c j else 0)) * dv c := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ c ∈ S, βS c * dv c :=
          Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right (hs c hc) (hdv c hc)
  have e3 : ∑ c ∈ S, (βL c + βS c) * dv c = ∑ c ∈ S, βL c * dv c + ∑ c ∈ S, βS c * dv c := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [e3]
  exact (read_lead_le w w' e Ld l l').trans (add_le_add hlead h2)

/-- **The read interface of W6 at the frozen bound** (`QFEgNeed.LeadSec` with the envelope hypothesis read
at `aBd` and the ledger of the pair at the row's clock: bare and positive atoms as before, tables at their
ledger entries). -/
def LeadSecL (rt : RouteG ρ) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (lead : (ρ.κ → ℝ) → ℝ)
    (S : Finset ρ.κ) (Wc ε us : ℝ) (φ : ρ.κ → Fin ρ.L → ℝ)
    (Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) ρ.κ) (βL βS : ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ E : LocIso (UL ρ.L) (stFz rt x x).Y (stFz rt x y).Y,
    ∃ Ld : Finset (stFz rt x x).Y.st.aIdx,
      |∑ j ∈ Ld, dRow (stFz rt x x) (stFz rt x y) E j - (lead y - lead x)| ≤ rho S βL x y ∧
      ∀ ua : ρ.κ → (stFz rt x x).Y.st.aIdx → ℝ, (∀ c j, 0 ≤ ua c j) →
        (∀ c ∈ S, ∀ j, ua c j ≤ QFEcFrz.aBd Wc ε us φ (stFz rt x x).Y ((Λ x y).a ρ.clock) c j) →
        ∀ c ∈ S, ∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ E j then 2 * ua c j else 0) ≤ βS c

/-- **Consumer check (geo, W6): `FrozenGR` at the share `βL + βS` from (SEP-all), the frozen row-level
statement at any ledger selector and the read interface at that ledger.** -/
theorem frozenGR_of_engL {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {Λ : ∀ x y, QFEcFrz.TLedg (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) ρ.κ}
    {βL βS : ρ.κ → ℝ} (hsep : SepAll rt Pr)
    (heng : QFEcFrz.EngL ρ rt.cn Pr S (baseFr rt) Wc ε us φ Λ)
    (hread : LeadSecL rt Pr lead S Wc ε us φ Λ βL βS) :
    FrozenGR rt Pr lead S (fun k => βL k + βS k) := by
  intro x y hxy
  obtain ⟨pl, hout⟩ := heng x y hxy
  obtain ⟨E, hE⟩ := hout.1 ρ.clock le_rfl
  obtain ⟨Ld, hl, hs⟩ := hread x y hxy E
  have e1 := hsep x y hxy
  have e2 := feG_baseFr rt x
  have key := frozen_of_frz (w := stFz rt x x) (w' := stFz rt x y)
    (fun c _ => abs_nonneg (x c - y c)) hE Ld (lead x) (lead y) βL βS hl hs
  rw [← e1, ← e2]
  exact key

/-- **The same at the statement of record (canonical ledger).** -/
theorem frozenGR_of_eng {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {βL βS : ρ.κ → ℝ} (hsep : SepAll rt Pr)
    (heng : QFEcFrz.Eng ρ rt.cn Pr S (baseFr rt) Wc ε us φ)
    (hread : LeadSecL rt Pr lead S Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) Wc ε us φ) βL βS) :
    FrozenGR rt Pr lead S (fun k => βL k + βS k) :=
  frozenGR_of_engL hsep heng hread

end Geo

end QFEcFrzChk
