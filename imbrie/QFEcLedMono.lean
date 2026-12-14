import imbrie.QFEcPassW
import imbrie.QFEcFrzChk
import imbrie.I1OpStep
import imbrie.QFEgNeed
import imbrie.QPFRow
import imbrie.QPFRowI
import imbrie.QPFRowRad
import imbrie.QPRLKey
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRS4C
import imbrie.QRS4CInv
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QFEcLedMono · monotonicity of the canonical ledger in the clock constants

Round four, track `engcore`, task `ec1-ledmono`. New file; nothing existing is edited.

* `ledgNext_mono`, `ledgPass_mono`: entrywise monotonicity of the two ledger maps.
* **`ledMono`**: `QFEcPassW.LedMonoStmt L` (verbatim), by induction on the clock.
* **`eng_of_leavesW'`**: `QFEcPassW.eng_of_leavesW` without its hypothesis `hmono`.
* **`sampHP_of_leavesW`**, **`frozenGR_of_leavesW`**: the consumer checks `QFEcFrzChk.sampHP_of_eng` /
  `frozenGR_of_eng` from `QFEcPassW.EngLeavesW` (with `Wt` as the constant of the frozen statement).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical
open Finset

namespace QFEcLedMono

open MBL Matrix ImbrieModel PX PX.PW I1OpStep QPRun QPT1Price QPRLK QUO2aRun QUO2a QRS4C

variable {L : ℕ}

/-- The ledger after a step is monotone in the constant and entrywise in the input ledger. -/
theorem ledgNext_mono (P : Params) (Z : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    {W W' ε us : ℝ} (hε : 0 ≤ ε) (hWW : W ≤ W') {κ : Type} (φ : κ → Fin L → ℝ)
    (Sq : (QUO2aRun.stepDataT P Z R' bs tr).tIdx → Finset Z.st.pend.idx)
    {tb tb' : κ → Z.st.aIdx → ℝ} (h : ∀ c j, tb c j ≤ tb' c j) (c : κ)
    (x : (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.aIdx) :
    QFEcFrz.ledgNext P Z R' bs tr cn W ε us φ Sq tb c x ≤
      QFEcFrz.ledgNext P Z R' bs tr cn W' ε us φ Sq tb' c x := by
  rcases x with i | τ
  · exact h c i.1
  · show (∑ j ∈ Finset.univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ),
          QFEcFrz.aBd W ε us φ Z tb c j +
        ∑ q ∈ Sq τ, QPS2.env W ε us (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade 0
          (φ c (Z.st.pend.entry q).anchor)) ≤
      (∑ j ∈ Finset.univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ),
          QFEcFrz.aBd W' ε us φ Z tb' c j +
        ∑ q ∈ Sq τ, QPS2.env W' ε us (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade 0
          (φ c (Z.st.pend.entry q).anchor))
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun q _ => ?_)
    · exact QFEcPassW.aBd_mono hε hWW φ Z (fun _ => h c j)
    · exact QFEcPassW.env_mono_W hε hWW _ _ _ _

/-- The ledger after a pass is monotone entrywise. -/
theorem ledgPass_mono {P : Params} {Y : GState L} (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    {κ : Type} {tb tb' : κ → Y.st.aIdx → ℝ} (h : ∀ c j, tb c j ≤ tb' c j) (c : κ)
    (x : (PX.FC.cpassC P Y π lng).st.aIdx) :
    QFEcFrz.ledgPass (P := P) π lng tb c x ≤ QFEcFrz.ledgPass (P := P) π lng tb' c x := by
  rcases x with i | i
  · exact h c i
  · exact le_rfl

/-- **`QFEcPassW.LedMonoStmt L`.** -/
theorem ledMono (L : ℕ) : QFEcPassW.LedMonoStmt L := by
  intro T κ Wz Wt ε us φ hε hW j
  induction j with
  | zero => intro c x; exact le_rfl
  | succ j ih =>
    intro c x
    exact ledgNext_mono T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) hε (hW j) φ _
      (fun c' y => ledgPass_mono (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st)
        (fun c'' z => ih c'' z) c' y) c x

section Row
variable (ρ : QPFRow.FormalRow)

/-- **`QFEcPassW.eng_of_leavesW` without `hmono`.** -/
theorem eng_of_leavesW' {cn : TabMode}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} {fr : (ρ.κ → ℝ) → Bix → Frm ρ.L}
    {Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ} {Wt ε us : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    {φ : ρ.κ → Fin ρ.L → ℝ} (hW : ∀ x y, Pr x y → ∀ j, Wz x y j ≤ Wt)
    (h : QFEcPassW.EngLeavesW ρ cn Pr S fr Wa Wz Wt ε us φ) : QFEcFrz.Eng ρ cn Pr S fr Wt ε us φ :=
  QFEcPassW.eng_of_leavesW ρ (ledMono ρ.L) hε hε1 hus hW h

end Row

/-! ## Consumer checks -/

section TyI
open QRD8 ImbrieModel.SLPolar QFEcFrzChk

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **Type I's consumer check from the leaves with clock-indexed constants.** `sampHP_of_eng` with
`QFEcFrz.Eng` replaced by `QFEcPassW.EngLeavesW` (extra: `Wa`, `Wz`, `hε1`, `hus`, `hWz`). -/
theorem sampHP_of_leavesW (n : ℕ) (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (βF : coords e → ℝ)
    {W ε us Ct : ℝ} {φ : coords e → Fin L → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    (Wa Wz : (coords e → ℝ) → (coords e → ℝ) → ℕ → ℝ)
    (hWz : ∀ x y, (x ∈ D ∧ ∃ u : ℝ, 0 < u ∧ y = dil S u x ∧ y ∈ D) → ∀ j, Wz x y j ≤ W)
    (heng : QFEcPassW.EngLeavesW (QPFRow.rowI F par' γ L e n r) cn
      (fun x y => x ∈ D ∧ ∃ u : ℝ, 0 < u ∧ y = dil S u x ∧ y ∈ D) S
      (fun x => piM F par' γ L e r.1 T Rx cn x x) Wa Wz W ε us φ)
    (hsec : HPSecEnv F par' γ L e r.1 T D S Rx cn m W ε us Ct φ βF) :
    SampHP F par' γ L e r.1 T D S Rx cn m βF :=
  sampHP_of_eng n r T D S Rx cn m βF hW hε
    (eng_of_leavesW' (QPFRow.rowI F par' γ L e n r) hε hε1 hus hWz heng) hsec

end TyI

section Geo
open QPFRow QPFRowRad QFEgNeed QFEcFrzChk

variable {ρ : FormalRow}

/-- **Geo's consumer check (W6) from the leaves with clock-indexed constants.** -/
theorem frozenGR_of_leavesW {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {βL βS : ρ.κ → ℝ} (hsep : SepAll rt Pr) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    (Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ)
    (hWz : ∀ x y, Pr x y → ∀ j, Wz x y j ≤ Wc)
    (heng : QFEcPassW.EngLeavesW ρ rt.cn Pr S (baseFr rt) Wa Wz Wc ε us φ)
    (hread : LeadSecL rt Pr lead S Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) Wc ε us φ) βL βS) :
    FrozenGR rt Pr lead S (fun k => βL k + βS k) :=
  frozenGR_of_eng hsep (eng_of_leavesW' ρ hε hε1 hus hWz heng) hread

end Geo

end QFEcLedMono
