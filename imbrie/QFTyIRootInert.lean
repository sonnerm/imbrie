import imbrie.QFTyIRoot
import imbrie.QRS5ZAsm
import imbrie.QRS5Cons
import imbrie.QRS5PAsm
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRS5PRow
import imbrie.QRS5Step
import imbrie.QRS5Zone
import imbrie.QUGCbStmt
import imbrie.QUGCeZone
import imbrie.QUO2aRun
import imbrie.SLPolar

/-! # QFTyIRootInert · ring inertness (QRS5Z) at `F3g` (QA workflow, W4-root, Task B)

Log: `imbrie/QF_TYI_Root_log.md`. New file; nothing existing is edited.

Ports to `F3g Crec P q` of the F3-only chain that D8's consumers read `hres` through
(`QRS5Z.ringInertHP_F3`, `QRS5Z.ringInertEnd_qStarR`):
`QRS5Cons.ringInertHP_F3` (zone-relative form), `QRS5P.{zoneInTR_F3, ringInertHP_F3'}`,
`QRS5Z.{provResid_F3, zoneInTR_F3, ringInertHP_F3}`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset
open ImbrieModel PX.PW

namespace QFTyIRootInert

open QUO2aRun QRS5 QRS5P QRS5Z
open QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeZone
open ImbrieModel.SLPolar

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-! ## 1. Clock facts, count, positivity at `F3g` -/

theorem clockStmt_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    QPDRO1.ClockStmt (QXFinal3.F3g Crec P q) γ :=
  ⟨le_rfl, fun _ i => QPConstEx.aT_pos i⟩

theorem aR_pos_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (e : CD.Key) (y : coords e → ℝ)
    (k : ℕ) : 0 < aR (QXFinal3.F3g Crec P q) γ e y k :=
  QPConstEx.aT_pos k

theorem count_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (e : CD.Key) (x : coords e → ℝ) :
    CountOK (QXFinal3.F3g Crec P q) γ e x := by
  have h : 7 * (3 * ∑ k ∈ Finset.Ico 2 (jOf (QXFinal3.F3g Crec P q).par e + 2), QPConstEx.aT k) ≤
      51 * QPConstEx.aT (jOf (QXFinal3.F3g Crec P q).par e + 1) :=
    QUGCbBudget.chain_le_aT 2 (jOf (QXFinal3.F3g Crec P q).par e + 1)
  unfold CountOK
  rw [rho_eq_of_mono _ _ _ x (QFTyIRoot.mono_F3g (Crec := Crec) P q γ e x)]
  unfold aR
  show 3 * ∑ k ∈ Finset.Ico 2 (jOf (QXFinal3.F3g Crec P q).par e + 2), QPConstEx.aT k +
      3 * QPConstEx.aT (jOf (QXFinal3.F3g Crec P q).par e + 1) ≤
    12 * QPConstEx.aT (jOf (QXFinal3.F3g Crec P q).par e + 1)
  omega

/-! ## 2. QRS5Cons at `F3g` (zone-relative hypotheses) -/

theorem ringInertHP_zone_F3g (P : DisorderLaw) (q : QXFinal3.Par) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
    {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3g Crec P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ZoneInTR (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x) (Rx (dil S u x))
        (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T Rx cn x (dil S u x)) cn) :
    QPD8b.RingInertHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D S Rx cn m₁ :=
  ringInertHP_of_zoneR (clockStmt_F3g P q γ) hne T D hD S Rx cn m₁
    (fun y _ => count_F3g P q γ e y) (fun y _ => aR_pos_F3g P q γ e y _) hTT hloc hz

/-! ## 3. QRS5P at `F3g` (`ProvResid`) -/

theorem zoneInTR_resid_F3g (P : DisorderLaw) (q : QXFinal3.Par) {par'' : I1FRun.Params} {γ' : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ') {L' : ℕ} {e' : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par'' γ' L' e' n r).Nonempty) {y : coords e' → ℝ}
    (hy : y ∈ Dr'' (QXFinal3.F3g Crec P q) par'' γ' L' e' n r) {R1 R2 : Prov L'} {cn : TabMode}
    (P1 : ProvResid (QXFinal3.F3g Crec P q) par'' γ' L' e' r.1 y R1 cn)
    (P2 : ProvResid (QXFinal3.F3g Crec P q) par'' γ' L' e' r.1 y R2 cn) :
    ZoneInTR (QXFinal3.F3g Crec P q) par'' γ' L' e' r.1 y R1 R2 cn :=
  zoneInTR_of_resid (rowReg (QUDRFin.legal_F3g P q hγ) hne hy) P1 P2

theorem ringInertHP_resid_F3g (P : DisorderLaw) (q : QXFinal3.Par) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
    {e : CD.Key} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3g Crec P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hres : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ProvResid (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x) (Rx (dil S u x)) cn ∧
      ProvResid (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x)
        (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T Rx cn x (dil S u x)) cn) :
    QPD8b.RingInertHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D S Rx cn m₁ :=
  ringInertHP_zone_F3g P q hne T D hD S Rx cn m₁ hTT hloc fun x hx u hu hux =>
    zoneInTR_resid_F3g P q hγ hne (hD hux) (hres x hx u hu hux).1 (hres x hx u hu hux).2

/-! ## 4. QRS5Z at `F3g` (`ProvIn`) -/

theorem provResid_F3g (P : DisorderLaw) (q : QXFinal3.Par) {par'' : I1FRun.Params} {γ' : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ') {L' : ℕ} {e' : CD.Key} {n : ℕ} {r' : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par'' γ' L' e' n r').Nonempty) {y' : coords e' → ℝ}
    (hy : y' ∈ Dr'' (QXFinal3.F3g Crec P q) par'' γ' L' e' n r') {R' : Prov L'} {cn' : TabMode}
    (P1 : ProvIn (QXFinal3.F3g Crec P q) par'' γ' L' e' r'.1 y' R' cn') :
    ProvResid (QXFinal3.F3g Crec P q) par'' γ' L' e' r'.1 y' R' cn' := by
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hne
  exact provResid_of_in hW (rowReg (QUDRFin.legal_F3g P q hγ) hne hy) P1

theorem zoneInTR_F3g (P : DisorderLaw) (q : QXFinal3.Par) {par'' : I1FRun.Params} {γ' : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ') {L' : ℕ} {e' : CD.Key} {n : ℕ} {r' : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par'' γ' L' e' n r').Nonempty) {y' : coords e' → ℝ}
    (hy : y' ∈ Dr'' (QXFinal3.F3g Crec P q) par'' γ' L' e' n r') {R1 R2 : Prov L'} {cn' : TabMode}
    (P1 : ProvIn (QXFinal3.F3g Crec P q) par'' γ' L' e' r'.1 y' R1 cn')
    (P2 : ProvIn (QXFinal3.F3g Crec P q) par'' γ' L' e' r'.1 y' R2 cn') :
    ZoneInTR (QXFinal3.F3g Crec P q) par'' γ' L' e' r'.1 y' R1 R2 cn' :=
  zoneInTR_resid_F3g P q hγ hne hy (provResid_F3g P q hγ hne hy P1) (provResid_F3g P q hγ hne hy P2)

theorem ringInertHP_F3g (P : DisorderLaw) (q : QXFinal3.Par) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
    {e : CD.Key} (hγ : (QXFinal3.F3g Crec P q).InRange γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3g Crec P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hres : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x) (Rx (dil S u x)) cn ∧
      ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x)
        (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T Rx cn x (dil S u x)) cn) :
    QPD8b.RingInertHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D S Rx cn m₁ :=
  ringInertHP_resid_F3g P q hγ hne T D hD S Rx cn m₁ hTT hloc fun x hx u hu hux =>
    ⟨provResid_F3g P q hγ hne (hD hux) (hres x hx u hu hux).1,
      provResid_F3g P q hγ hne (hD hux) (hres x hx u hu hux).2⟩

end QFTyIRootInert
