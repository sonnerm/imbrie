import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QFTyIAudit1S5
import imbrie.QPD8bRad
import imbrie.QPDRSplit
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRS4C
import imbrie.QRS5Step
import imbrie.QRS5Zone
import imbrie.QUCoreRow
import imbrie.QUGCbStmt
import imbrie.QUO2aRun

/-! # QFTyICore · the core row (`QRS4C.coreRowRad_F3_S4`) at `F3g Crec P q` (QA workflow, typeI round 2, W-F)

Log: `imbrie/QF_TYI_Core_log.md`. New file; nothing existing is edited. No new mathematics: ports of the F3-only
chain `QRRT.{ringInertTR_F3Z, ringInertTR_F3, coreRowRad_F3'}`, `QRR4F.coreRowRad_F3`,
`QRRR.coreRowRad_F3''`, `QRS4C.coreRowRad_F3_S4` to the family `QXFinal3.F3g Crec P q` (every `F3 P q` replaced
by `F3g Crec P q`; the `F3`-specific lemmas replaced by their `F3g` siblings of `QFTyIRootInert`/`QUDRFin`), and
the instance at `q = qStar`, own provider, tables off, with `hres` and `hloc` discharged.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX.PW PX.RS

namespace QFTyICore

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-! ## 1. `RingInertTR` at `F3g` (port of `QRRT.ringInertTR_F3Z`, `ringInertTR_F3`) -/

section Ring
open I1OpStep I1OpRun QUO2aRun QRS5
open QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt
open ImbrieModel.SLPolar
variable {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **`QRR4F.RingInertTR` at `F3g` from `ZoneInTR`** of the pairs (port of `QRRT.ringInertTR_F3Z`). -/
theorem ringInertTR_F3Zg (P : DisorderLaw) (q : QXFinal3.Par) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) {k : ℕ}
    (hk : k < jOf (QXFinal3.F3g Crec P q).par e) (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    (hmeet : (chg (L := L) r.1 ∩ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2).Nonempty)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3g Crec P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ZoneInTR (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x) (Rx (dil S u x))
        (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T Rx cn x (dil S u x)) cn) :
    QRR4F.RingInertTR (QXFinal3.F3g Crec P q) par' γ L e r.1 T D S Rx cn τ₀ m₁ :=
  QRRT.ringInertTR_of_zoneR (QFTyIRootInert.clockStmt_F3g P q γ) hne T D hD S Rx cn m₁ hk τ₀ hmeet
    (fun y _ => QFTyIRootInert.count_F3g P q γ e y) (fun y _ => QFTyIRootInert.aR_pos_F3g P q γ e y _)
    hTT hloc hz

/-- **`QRR4F.RingInertTR` at `F3g` from `QRS5Z.ProvIn`** of the pair of providers at the points of `D`
(port of `QRRT.ringInertTR_F3`). -/
theorem ringInertTR_F3g (P : DisorderLaw) (q : QXFinal3.Par) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    {n : ℕ} {r : RowKey''} (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty)
    (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) {k : ℕ}
    (hk : k < jOf (QXFinal3.F3g Crec P q).par e) (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    (hmeet : (chg (L := L) r.1 ∩ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2).Nonempty)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3g Crec P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hres : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x) (Rx (dil S u x)) cn ∧
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x)
        (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T Rx cn x (dil S u x)) cn) :
    QRR4F.RingInertTR (QXFinal3.F3g Crec P q) par' γ L e r.1 T D S Rx cn τ₀ m₁ :=
  ringInertTR_F3Zg P q hne T D hD S Rx cn m₁ hk τ₀ hmeet hTT hloc fun x hx u hu hux =>
    QFTyIRootInert.zoneInTR_F3g P q hγ hne (hD hux) (hres x hx u hu hux).1 (hres x hx u hu hux).2

end Ring

/-! ## 2. `QRR4F.coreRowRad_F3` at `F3g` (through the generic `coreRowRad_slices`) -/

section Slices
open QPT1Def
open QPT1Price QPRLT1 QPDR QPRLK ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QUCore QPD8b QRD8
variable {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey}

/-- **`QRR4F.coreRowRad_F3` at `F3g`**: `QRR4F.coreRowRad_slices` at `F := F3g Crec P q`. -/
def coreRowRad_F3g {P : DisorderLaw} {q : QXFinal3.Par} {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P q) γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) (m₁ : (coords e → ℝ) → ℕ) (βF β₁ β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N : Bix → coords e → ℝ} {ρ : Type*} (J : Finset ρ) (ι : ρ → Type)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (a : ∀ j, ι j) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hF : ∀ x ∈ D, Fx x = FeR (QXFinal3.F3g Crec P q) par' γ L e r (Rx x) cn x)
    (hlam : ∀ x ∈ D, eigΛ M.K M.ia M.ib x =
      lamD (QXFinal3.F3g Crec P q) par' γ L e r (Rx x) cn x k τ₀)
    (hring : RingInertHP (QXFinal3.F3g Crec P q) par' γ L e r T D M.S Rx cn m₁)
    (hfro : FrozenHP (QXFinal3.F3g Crec P q) par' γ L e r T D M.S Rx cn m₁ βF)
    (hinv : ItemInvHP (QXFinal3.F3g Crec P q) par' γ L e r T D M.S Rx cn W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : EndHP D M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hringT : QRR4F.RingInertTR (QXFinal3.F3g Crec P q) par' γ L e r T D M.S Rx cn τ₀ m₁)
    (hrep : QRR4F.ReadRep (QXFinal3.F3g Crec P q) par' γ L e r T D M.S Rx cn τ₀ m₁ β₂ J ι a)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P q).P γ).ε ^ ((QXFinal3.F3g Crec P q).bp.κB * M.m)) :
    QCPair.CoreRowRad (QXFinal3.F3g Crec P q) γ e n D Fx :=
  QRR4F.coreRowRad_slices M Fx T Rx cn τ₀ m₁ βF β₁ β₂ J ι a hW hε hF hlam hring hfro hinv hd hend hprod hclos
    hringT hrep β_nonneg budget

end Slices

/-! ## 3. `QRRT.coreRowRad_F3'` at `F3g` -/

section Prime
open I1OpStep I1OpRun QUO2aRun QRS5
open QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt
open ImbrieModel.SLPolar
variable {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **`QRRT.coreRowRad_F3'` at `F3g`**: `hring` (`QFTyIRootInert.ringInertHP_F3g`) and `hringT`
(`ringInertTR_F3g`) discharged from `ProvIn` of the pair. -/
def coreRowRad_F3'g {P : DisorderLaw} {q : QXFinal3.Par} {n : ℕ} {r : RowKey''} {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P q) γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m₁ : (coords e → ℝ) → ℕ) (βF β₁ β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N : Bix → coords e → ℝ} {ρ : Type*} (J : Finset ρ) (ι : ρ → Type)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (a : ∀ j, ι j) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty)
    (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r)
    (hk : k < jOf (QXFinal3.F3g Crec P q).par e)
    (hmeet : (chg (L := L) r.1 ∩ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2).Nonempty)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3g Crec P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hres : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil M.S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil M.S u x) (Rx (dil M.S u x)) cn ∧
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil M.S u x)
        (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T Rx cn x (dil M.S u x)) cn)
    (hF : ∀ x ∈ D, Fx x = FeR (QXFinal3.F3g Crec P q) par' γ L e r.1 (Rx x) cn x)
    (hlam : ∀ x ∈ D, QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P q) par' γ L e r.1 (Rx x) cn x k τ₀)
    (hfro : QRD8.FrozenHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn m₁ βF)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP D M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hrep : QRR4F.ReadRep (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn τ₀ m₁ β₂ J ι a)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P q).P γ).ε ^ ((QXFinal3.F3g Crec P q).bp.κB * M.m)) :
    QCPair.CoreRowRad (QXFinal3.F3g Crec P q) γ e n D Fx :=
  coreRowRad_F3g M Fx T Rx cn τ₀ m₁ βF β₁ β₂ J ι a hW hε hF hlam
    (QFTyIRootInert.ringInertHP_F3g P q hγ hne T D hD M.S Rx cn m₁ hTT hloc hres) hfro hinv hd hend hprod hclos
    (ringInertTR_F3g P q hγ hne T D hD M.S Rx cn m₁ hk τ₀ hmeet hTT hloc hres) hrep β_nonneg budget

end Prime

/-! ## 4. `QRRR.coreRowRad_F3''` at `F3g` -/

section Frames
open QPT1Def
open QPT1Price QPRLT1 QPDR QPRLK ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QUCore QPD8b QRD8
open QUGCbStmt QRS5
variable {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **`QRRR.coreRowRad_F3''` at `F3g`**: `coreRowRad_F3'g` with `ReadRep` discharged by the frame route
(`QRRR.readRep_of_frames`, generic in `F`) and `hmeet` derived (`QRRR.hmeet_of_huv`, generic). -/
def coreRowRad_F3''g {P : DisorderLaw} {q : QXFinal3.Par} {n : ℕ} {r : RowKey''} {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P q) γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m₁ : (coords e → ℝ) → ℕ) (βF β₁ βFT β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty)
    (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r)
    (hk : k < jOf (QXFinal3.F3g Crec P q).par e)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3g Crec P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hres : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil M.S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil M.S u x) (Rx (dil M.S u x)) cn ∧
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil M.S u x)
        (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T Rx cn x (dil M.S u x)) cn)
    (hF : ∀ x ∈ D, Fx x = FeR (QXFinal3.F3g Crec P q) par' γ L e r.1 (Rx x) cn x)
    (hlam : ∀ x ∈ D, QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P q) par' γ L e r.1 (Rx x) cn x k τ₀)
    (hfro : QRD8.FrozenHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn m₁ βF)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP D M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hfroT : QRRR.FrozenTR (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn τ₀ m₁ βFT)
    (hlamS : QRRR.LamSensHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn τ₀ I d wL)
    (hwL : ∀ b ∈ I, 0 ≤ wL b)
    (hprod₂ : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S,
      (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c)
    (hclos₂ : ∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P q).P γ).ε ^ ((QXFinal3.F3g Crec P q).bp.κB * M.m)) :
    QCPair.CoreRowRad (QXFinal3.F3g Crec P q) γ e n D Fx :=
  coreRowRad_F3'g M Fx T Rx cn τ₀ m₁ βF β₁ β₂ {()} (fun _ : Unit => Unit) (fun _ => ()) hW hε hγ hne hD
    hk (QRRR.hmeet_of_huv τ₀ huv hBS huv') hTT hloc hres hF hlam hfro hinv hd hend hprod hclos
    (QRRR.readRep_of_frames T D M.S Rx cn τ₀ m₁ βFT β₂ hW hε hfroT hinv hlamS hwL hd hend hprod₂ hclos₂)
    β_nonneg budget

end Frames

/-! ## 5. `QRS4C.coreRowRad_F3_S4` at `F3g` -/

section S4
open QPT1Def
open QPT1Price QPRLT1 QPDR QPRLK ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QUCore QPD8b QRD8
open QUGCbStmt QRS5
variable {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **`QRS4C.coreRowRad_F3_S4` at `F3g Crec P q`**: `coreRowRad_F3''g` at the constant floor `m`, with
`FrozenHP`, `FrozenTR` replaced by the leaves `SampHP`, `SampTR` (`QRS4C.frozenHP_of_samp`,
`QRS4C.frozenTR_of_samp` are generic in `F`). Every other input is `coreRowRad_F3''g`'s, unchanged. -/
def coreRowRad_F3g_S4 {P : DisorderLaw} {q : QXFinal3.Par} {n : ℕ} {r : RowKey''} {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P q) γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m : ℕ) (βF β₁ βFT β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty)
    (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r)
    (hk : k < jOf (QXFinal3.F3g Crec P q).par e)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3g Crec P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hres : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil M.S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil M.S u x) (Rx (dil M.S u x)) cn ∧
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil M.S u x)
        (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T Rx cn x (dil M.S u x)) cn)
    (hF : ∀ x ∈ D, Fx x = FeR (QXFinal3.F3g Crec P q) par' γ L e r.1 (Rx x) cn x)
    (hlam : ∀ x ∈ D, QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P q) par' γ L e r.1 (Rx x) cn x k τ₀)
    (hHP : QRS4C.SampHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn m βF)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP D M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hTR : QRS4C.SampTR (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn τ₀ m βFT)
    (hlamS : QRRR.LamSensHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn τ₀ I d wL)
    (hwL : ∀ b ∈ I, 0 ≤ wL b)
    (hprod₂ : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S,
      (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c)
    (hclos₂ : ∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P q).P γ).ε ^ ((QXFinal3.F3g Crec P q).bp.κB * M.m)) :
    QCPair.CoreRowRad (QXFinal3.F3g Crec P q) γ e n D Fx :=
  coreRowRad_F3''g M Fx T Rx cn τ₀ (fun _ => m) βF β₁ βFT β₂ hW hε hγ hne hD hk huv hBS huv' hTT hloc
    hres hF hlam (QRS4C.frozenHP_of_samp T D M.S Rx cn m βF hHP) hinv hd hend hprod hclos
    (QRS4C.frozenTR_of_samp T D M.S Rx cn τ₀ m βFT hTR) hlamS hwL hprod₂ hclos₂ β_nonneg budget

end S4

/-! ## 6. The own provider at `q = qStar`, `hres` and `hloc` discharged -/

section Own
open QPT1Def
open QPT1Price QPRLT1 QPDR QPRLK ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QUCore QPD8b QRD8
open QUGCbStmt QRS5
variable {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **`coreRowRad_F3g_S4` at `q = qStar`, `Rx := ownAt`, `cn := fun _ _ => false`**, with `hres` discharged by
`QFTyIAudit1S5.hres_D8_F3g_closed` and `hloc` by `QRS5.ownProv_local`. The remaining inputs are the open core-row
leaves (`hHP`, `hTR`, `hlamS`, `hinv`, `hend`, the arithmetic of `hprod`/`hclos`/`budget`, `hF`, `hlam`, the
static core facts `huv`, `hBS`, `huv'`, `hk`) and the consumer's choices (`M`, `T`, `hTT`, `D`). -/
def coreRowRad_F3g_own {P : DisorderLaw} {n : ℕ} {r : RowKey''} {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P QUConst.qStar) γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (T : Bix → Prop) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m : ℕ) (βF β₁ βFT β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hne : (rowBase'' (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e n r).Nonempty)
    (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e n r)
    (hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q'))
    (hF : ∀ x ∈ D, Fx x = FeR (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x)
    (hlam : ∀ x ∈ D, QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k τ₀)
    (hHP : QRS4C.SampHP (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1 T D M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) m βF)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1 T D M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP D M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hTR : QRS4C.SampTR (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1 T D M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ m βFT)
    (hlamS : QRRR.LamSensHP (QXFinal3.F3g Crec P QUConst.qStar) par' γ L e r.1 T D M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ I d wL)
    (hwL : ∀ b ∈ I, 0 ≤ wL b)
    (hprod₂ : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S,
      (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c)
    (hclos₂ : ∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^
        ((QXFinal3.F3g Crec P QUConst.qStar).bp.κB * M.m)) :
    QCPair.CoreRowRad (QXFinal3.F3g Crec P QUConst.qStar) γ e n D Fx :=
  coreRowRad_F3g_S4 M Fx T (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ m
    βF β₁ βFT β₂ hW hε hγ hne hD hk huv hBS huv' hTT
    (fun _ _ => ⟨_, QRS5.ownProv_local _ _, fun _ _ _ _ => rfl⟩)
    (QFTyIAudit1S5.hres_D8_F3g_closed P hγ hne hD M.S T hTT)
    hF hlam hHP hinv hd hend hprod hclos hTR hlamS hwL hprod₂ hclos₂ β_nonneg budget

end Own

/-! ## 7. Consumer check: the right disjunct of `QFTyITop.RadDLeaf` -/

section Consumer
open QPT1Def
open QPT1Price QPRLT1 QPDR QPRLK ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QUCore QPD8b QRD8
open QUGCbStmt QRS5

/-- **Consumer check.** From the inputs of `coreRowRad_F3g_own` at `par' = qStar.par1`, `D := DStar`,
`Fx := Fr''`, the right disjunct of the body of `QFTyITop.RadDLeaf Crec P`. (`hne` is obtained from the
nonemptiness of `rowBaseC''` by `QPD4.rowBaseC_sub`; `hD := QCDom.dStar_sub`.) -/
theorem coreDisjunct_of_own {P : DisorderLaw} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hneC : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))
    (T : Bix → Prop) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m : ℕ) (βF β₁ βFT β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hTT : ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q'))
    (hF : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x =
        FeR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x)
    (hlam : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k τ₀)
    (hHP : QRS4C.SampHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) m βF)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hTR : QRS4C.SampTR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ m βFT)
    (hlamS : QRRR.LamSensHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ I d wL)
    (hwL : ∀ b ∈ I, 0 ≤ wL b)
    (hprod₂ : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c)
    (hclos₂ : ∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^
        ((QXFinal3.F3g Crec P QUConst.qStar).bp.κB * M.m)) :
    Nonempty (QCPair.CoreRowRad (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) :=
  ⟨coreRowRad_F3g_own M (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) T τ₀ m
    βF β₁ βFT β₂ hW hε hγ
    (hneC.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)) (QCDom.dStar_sub _ _ _ _ _ _ _) hk huv hBS huv' hTT hF hlam hHP hinv hd
    hend hprod hclos hTR hlamS hwL hprod₂ hclos₂ β_nonneg budget⟩

end Consumer

end QFTyICore
