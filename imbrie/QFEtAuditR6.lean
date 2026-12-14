import imbrie.QFEtAuditR5
import imbrie.QFEtBase
import imbrie.QFEtFrmR
import imbrie.QFEtZone
import imbrie.QFEtHpL
import imbrie.QFEtM4
import imbrie.QFEtTst

/-! # QFEtAuditR6 · round six, audit of the `engtyi` lead (Opus): consumer checks

QA workflow, lead `engtyi`, round six, audit call. New file; nothing existing is edited. Log:
`imbrie/QF_ET_log_r6.md`. Every theorem here COMPOSES results of this round's workers with their consumer, the row
statement of record `QFEtR6Frz.CoreDisjunctR6Stmt` (proved as `QFEtZone.coreDisjunct_R6`).

1. `locRun_dStar`: the run-level hypotheses of the own run on `D*`, from Type I's strip need (as in every
   `F3g` statement of the track).
2. The closed halves at the argument forms of the row statement:
   - `coreSepSupp_arg`: `CoreSepSupp` at `S' := clip L S₀` from its dilated half `CoreSepY` (base half
     `QFEtBase.coreSepX`);
   - `atomSuppOn_arg`: the zone-form atom-support field from its dilated half (base half `QFEtBase.atomSuppX`);
   - `hpInv_arg`: `HPInv` from `HPInvLoc` and the zone form at the dilated row state (`QFEtHpL.hpInvRed`);
   - `ringTC_of_at`: `RingTC` from `RingAt` (`QFEtFrmR.ringLocOfAt`, then `QFEtAuditR5.ringTC_arg`);
   - `htest_of_strip`: the `htest` input of `QFEtM4.coreM4Out_F3g` from the row's label hypotheses
     (`QFEtTst.coreTested_of`), with an `example` checking that `coreM4Out_F3g` accepts it.
   - `CoreTestedSStmt` / `coreTestedS` (D-ET12): the truth check `CoreTestedStmt` in the form of record, with
     the strip need as hypothesis; it holds.
3. `CoreRowInR6` / `coreRow_of_inR6` / `radDLeaf_of_R6`: the inputs of the core row after round six, bundled, with
   the block `M` PRODUCED by `QFEtR6Frz.CoreM4Out` (D-ET11) instead of given with `hlam`; `QFTyITop.RadDLeaf`
   follows from Type I's strip need and, at every canonical later-clock row, `FreeRowRad` or `CoreRowInR6`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPEvents QPObs QPT1Def

namespace QFEtAuditR6
open QPT1Price QPRLT1 QPDR QPDRA QPDRAe QPRLK QPDRA2 ImbrieModel.SLPolar QUO2aRun QUO2a I1OpStep
  I1OpRun I1WRun QUCore QPD8b I1RLDefs QUNear QUNv QRD8 I1ZDefs I1QRel QRS4C I1YDefs
open QXFinal3 QUGCbStmt QRS5

section Args
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw}

/-- **`LocRunHyp` of the own run on `D*`** from the strip [Lean]. -/
theorem locRun_dStar (hs : QFTyIR3.StripNeedC Crec P) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty) :
    ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QUGCdRun.LocRunHyp (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        ((QXFinal3.F3g Crec P QUConst.qStar).D L) x :=
  fun x hx => QFTyIDr.locRunOfOp (Crec := Crec) P (QFTyIDr.opOnDr (Crec := Crec) P hs) γ hγ L e n r hne x
    (QCDom.dStar_sub _ _ _ _ _ _ _ hx)

/-- **`CoreSepSupp` at the row statement's form, `S' := clip L S₀`, from its dilated half** [Lean]: the base
half is `QFEtBase.coreSepX` (on `Dr''`, restricted to `D*`). -/
theorem coreSepSupp_arg (hs : QFTyIR3.StripNeedC Crec P) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (T : Bix → Prop) (S : Finset (coords e)) {k : ℕ}
    (hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e) (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    (hY : QFEtR6Frz.CoreSepY (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀
      (clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)) :
    QFEtR5Frz.CoreSepSupp (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀
      (clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2) :=
  QFEtR6Frz.coreSepSupp_of _ _ γ L e r.1
    (fun x hx => QFEtBase.coreSepX Crec P hs γ hγ L e n r hne T (QUO2aRun.modeOf T) hk τ₀ x
      (QCDom.dStar_sub _ _ _ _ _ _ _ hx)) hY

/-- **The zone-form atom-support field of the row statement from its dilated half** [Lean]: at `z = x` it is
`QFEtBase.atomSuppX` (full `AtomSupp`, weakened by `atomSuppOn_of_atomSupp`). -/
theorem atomSuppOn_arg (hs : QFTyIR3.StripNeedC Crec P) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (T : Bix → Prop) (S : Finset (coords e)) {k : ℕ}
    (hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e) (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    (hY : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ,
      0 < u → dil S u x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      QFEtR6Frz.AtomSuppOn (QCRem.zR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (frzProv (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) x x))
        (QUO2aRun.modeOf T) (dil S u x) k).st (clip L (tB τ₀))) :
    ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ,
      0 < u → dil S u x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      ∀ z : coords e → ℝ, (z = x ∨ z = dil S u x) →
      QFEtR6Frz.AtomSuppOn (QCRem.zR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (frzProv (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) x x))
        (QUO2aRun.modeOf T) z k).st (clip L (tB τ₀)) := by
  intro x hx u hu hux z hz
  rcases hz with h | h
  · rw [h]
    exact QFEtR6Frz.atomSuppOn_of_atomSupp
      (QFEtBase.atomSuppX Crec P hs γ hγ L e n r hne T (QUO2aRun.modeOf T) hk x
        (QCDom.dStar_sub _ _ _ _ _ _ _ hx)) _
  · rw [h]
    exact hY x hx u hu hux

/-- **`RingTC` at the row statement's form from the ring-state facts `RingAt`** [Lean]. -/
theorem ringTC_of_at (hs : QFTyIR3.StripNeedC Crec P) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (T : Bix → Prop) (S : Finset (coords e))
    (hat : QFEtR6Frz.RingAt (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S) :
    QFEtR5Frz.RingTC (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
      (QUO2aRun.modeOf T) :=
  QFEtAuditR5.ringTC_arg T S
    (QFEtFrmR.ringLocOfAt _ _ γ L e r.1 T _ S (locRun_dStar hs hγ hne) hat)

/-- **The `htest` input of `QFEtM4.coreM4Out_F3g` from the strip and the row's label hypotheses** [Lean]
(`QFEtTst.coreTested_of`; these are the row statement's `huv`, `huv'`, `hlast`). -/
theorem htest_of_strip (hs : QFTyIR3.StripNeedC Crec P) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {k : ℕ} (hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e) (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hlast : ∀ k', k < k' → k' < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
      ∀ b' ∈ birthsAt (decH r.1.1) k', Disjoint (clip L (tB τ₀)) (clip L b'.2.1)) :
    ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QUGCbStmt.Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 x k (QFEtM4.qOf r τ₀) :=
  fun x hx => QFEtTst.coreTested_of Crec P hs hγ hne hk τ₀ huv huv' hlast x hx

/-- Consumer check: `htest_of_strip` is accepted by `QFEtM4.coreM4Out_F3g` at its `htest` argument (the
application elaborates; the remaining arguments are the residuals of D-ET11). -/
example (hs : QFTyIR3.StripNeedC Crec P) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {k : ℕ} (hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e) (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hlast : ∀ k', k < k' → k' < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
      ∀ b' ∈ birthsAt (decH r.1.1) k', Disjoint (clip L (tB τ₀)) (clip L b'.2.1))
    (ω₀ : Disorder) (hB : (RS.clip L (QFEtM4.qOf r τ₀).2.1).Nonempty) : True := by
  have _h := QFEtM4.coreM4Out_F3g Crec P γ L e n r k τ₀ ω₀ hB
    (htest_of_strip hs hγ hne hk τ₀ huv huv' hlast)
  trivial

end Args

/-! ## Re-freeze of the truth check `CoreTestedStmt` (D-ET12) -/

section Tst
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **`CoreTestedStmt` in the form of record** (D-ET12): with Type I's strip need as hypothesis, like every
`F3g` statement of the track (`CoreSepXF3gStmt`, `AtomSuppXF3gStmt`, `HPInvRedStmt`). -/
def CoreTestedSStmt (P : DisorderLaw) : Prop :=
  QFTyIR3.StripNeedC Crec P → QFEtR6Frz.CoreTestedStmt Crec P

/-- **`CoreTestedSStmt` holds** [Lean]: `QFEtTst.coreTested_of`. -/
theorem coreTestedS (P : DisorderLaw) : CoreTestedSStmt Crec P :=
  QFEtTst.coreTested_of Crec P

end Tst

/-! ## The core row after round six, with the block produced by `CoreM4Out` -/

/-- **The inputs of the core row after round six, bundled.** Against `QFEtAuditR5.CoreRowInR5`:
- `M` and `hlam` are replaced by the column set `S` and `hM4 : CoreM4Out … S` (D-ET11; the budget's exponent is
  then `F.par.a (k + 1)`);
- `S'`, `hQ`, `hS` are gone (`S' := clip L S₀`);
- `hsep` is replaced by its dilated half `hsepY` (D-ET8; base half `QFEtBase.coreSepX`);
- `hsupp` is replaced by its dilated half `hsuppY` in the zone form (D-ET9; base half `QFEtBase.atomSuppX`);
- `hinvHP` is replaced by the own-run inventory `hinvLoc` and the zone form at the dilated row state `hrowY`
  (D-ET10; `QFEtHpL.hpInvRed`);
- `hring` is replaced by the ring-state facts `hringAt` (`QFEtFrmR.ringLocOfAt`).
Every other field is `CoreRowInR5`'s, with `M.S` replaced by `S`. -/
structure CoreRowInR6 (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (n : ℕ) (r : RowKey'') where
  S : Finset (coords e)
  T : Bix → Prop
  k : ℕ
  τ₀ : TIx L (birthsAt (decH r.1.1) k)
  βF : coords e → ℝ
  β₁ : coords e → ℝ
  βT : coords e → ℝ
  βFT : coords e → ℝ
  β₂ : coords e → ℝ
  W : ℝ
  ε : ℝ
  us : ℝ
  Pf : Bix → ℕ
  φ : Bix → Fin L → ℝ
  I : Finset Bix
  d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ
  Me : Bix → (coords e → ℝ) → coords e → ℝ
  N : Bix → coords e → ℝ
  N₂ : Bix → coords e → ℝ
  wL : Bix → ℝ
  We : ℝ
  εe : ℝ
  ue : ℝ
  A : ℝ
  C : ℝ
  φe : coords e → Fin L → ℝ
  hM4 : QFEtR6Frz.CoreM4Out (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r τ₀
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
  hW : 0 ≤ W
  hε : 0 ≤ ε
  hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e
  huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i
  hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2
  huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2
  hTT : ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
    ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q')
  hT0 : T (k, (birthsAt (decH r.1.1) k).get τ₀.1)
  hWe : 0 ≤ We
  hεe : 0 ≤ εe
  hεe1 : εe ≤ 1
  hue : 0 ≤ ue
  heng : QFEtEng.EngTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) We εe ue φe
  hA : 0 ≤ A
  hC : 0 ≤ C
  hq : C * εe ^ ue < 1
  hinvLoc : QFEtR6Frz.HPInvLoc (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) τ₀
    (((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2)) A C
  hrowY : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ, 0 < u →
    dil S u x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
    QFEtR6Frz.AtomSuppOn (stF (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
      (QUO2aRun.modeOf T) (dil S u x) (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) x x)) (clip L (tB τ₀))
  harHP : ∀ c ∈ S, 2 * We * A * (C * εe ^ ue) ^ (((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2)) /
    (1 - C * εe ^ ue) ≤ βF c
  hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) W ε us Pf φ I d
  hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b
  hend : QRD8.EndHP (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S I d Me
  hprod : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
    ∀ c ∈ S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c
  hclos : ∀ c ∈ S, βF c + ∑ b ∈ I, N b c ≤ β₁ c
  hlast : ∀ k', k < k' → k' < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
    ∀ b' ∈ birthsAt (decH r.1.1) k', Disjoint (clip L (tB τ₀)) (clip L b'.2.1)
  hsepY : QFEtR6Frz.CoreSepY (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀
    (clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
  hsuppY : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ,
    0 < u → dil S u x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
    QFEtR6Frz.AtomSuppOn (QCRem.zR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
      (frzProv (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) x x))
      (QUO2aRun.modeOf T) (dil S u x) k).st (clip L (tB τ₀))
  hread : QFEtEng.ReaderLedg (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀ We εe ue φe βT
  hβT : ∀ c ∈ S, βT c ≤ βFT c
  hringAt : QFEtR6Frz.RingAt (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
  hlamS : QRRR.LamSensHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀ I d wL
  hwL : ∀ b ∈ I, 0 ≤ wL b
  hprod₂ : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
    ∀ c ∈ S, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c
  hclos₂ : ∀ c ∈ S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c
  β_nonneg : ∀ c ∈ S, 0 ≤ β₁ c + β₂ c
  budget : ∑ c ∈ S, (β₁ c + β₂ c) ≤
    1 / 5 * ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^
      ((QXFinal3.F3g Crec P QUConst.qStar).bp.κB *
        (((QXFinal3.F3g Crec P QUConst.qStar).par.a (k + 1) : ℕ) : ℝ))

/-- **The core-row disjunct at one row from the round-six inputs** [Lean]: `M` from `hM4`, then
`QFEtZone.coreDisjunct_R6` with the closed halves of this round. -/
theorem coreRow_of_inR6 {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ} {L : ℕ}
    {e : CD.Key} {n : ℕ} {r : RowKey''} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hne : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hs : QFTyIR3.StripNeedC Crec P) (h : CoreRowInR6 Crec P γ L e n r) :
    Nonempty (QCPair.CoreRowRad (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) := by
  obtain ⟨M, hMS, hMm, hlam⟩ := h.hM4
  have e' := hMS.symm
  have hbud : ∑ c ∈ M.S, (h.β₁ c + h.β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^
        ((QXFinal3.F3g Crec P QUConst.qStar).bp.κB * M.m) := by
    rw [hMS, hMm]
    exact h.budget
  exact QFEtZone.coreDisjunct_R6 Crec P hγ hne hs M h.T h.τ₀ h.βF h.β₁ h.βT h.βFT h.β₂ h.hW h.hε h.hk h.huv
    h.hBS h.huv' h.hTT h.hT0 hlam h.hWe h.hεe h.hεe1 h.hue (e' ▸ h.heng) h.hA h.hC h.hq
    (QFEtHpL.hpInvRed Crec P hs hγ hne h.T M.S _ h.A h.C h.τ₀ h.huv h.hinvLoc (e' ▸ h.hrowY))
    (e' ▸ h.harHP) (e' ▸ h.hinv) h.hd (e' ▸ h.hend) (e' ▸ h.hprod) (e' ▸ h.hclos) h.hlast h.hBS
    (Finset.Subset.refl _)
    (QFEtAuditR6.coreSepSupp_arg hs hγ hne h.T M.S h.hk h.τ₀ (e' ▸ h.hsepY))
    (QFEtAuditR6.atomSuppOn_arg hs hγ hne h.T M.S h.hk h.τ₀ (e' ▸ h.hsuppY))
    (e' ▸ h.hread) (e' ▸ h.hβT)
    (QFEtAuditR6.ringTC_of_at hs hγ hne h.T M.S (e' ▸ h.hringAt))
    (e' ▸ h.hlamS) h.hwL (e' ▸ h.hprod₂) (e' ▸ h.hclos₂) (e' ▸ h.β_nonneg) hbud

/-- **`QFTyITop.RadDLeaf` from Type I's strip need and, at every canonical later-clock row, `FreeRowRad` or the
round-six inputs** [Lean]. Consumer check of this round's closures and of D-ET11 (the block `M` produced by
`CoreM4Out`). -/
theorem radDLeaf_of_R6 (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
    (hs : QFTyIR3.StripNeedC Crec P)
    (hrow : ∀ γ, (QXFinal3.F3g Crec P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
      (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3g Crec P QUConst.qStar).par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e
          (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
          (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
        Nonempty (CoreRowInR6 Crec P γ L e n r)) :
    QFTyITop.RadDLeaf Crec P := by
  intro γ hγ L e n r hne hj
  rcases hrow γ hγ L e n r hne hj with h | h
  · exact Or.inl h
  · obtain ⟨h'⟩ := h
    exact Or.inr (coreRow_of_inR6 hγ hne hs h')

end QFEtAuditR6

#print axioms QFEtAuditR6.locRun_dStar
#print axioms QFEtAuditR6.coreSepSupp_arg
#print axioms QFEtAuditR6.atomSuppOn_arg
#print axioms QFEtAuditR6.ringTC_of_at
#print axioms QFEtAuditR6.htest_of_strip
#print axioms QFEtAuditR6.coreTestedS
#print axioms QFEtAuditR6.coreRow_of_inR6
#print axioms QFEtAuditR6.radDLeaf_of_R6
