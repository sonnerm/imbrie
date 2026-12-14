import imbrie.QFEtCons
import imbrie.QFEtMode
import imbrie.QFEtProvM
import imbrie.QFEtRing
import imbrie.QFEtRdr
import imbrie.SLPolar
import imbrie.QUO2aRun
import imbrie.QRD8Route
import imbrie.QPRLKey
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.I1OpStep
import imbrie.QUGCbStmt
import imbrie.ext.Definitions
import imbrie.RSDefs
import imbrie.I1OpRun

/-! # QFEtAuditR5 · round five, audit of the `engtyi` lead (Opus): consumer checks

QA workflow, lead `engtyi`, round five, audit call. New file; nothing existing is edited. Log:
`imbrie/QF_ET_log_r5.md`. Every theorem here COMPOSES results of this round's workers with their consumers.

1. `coreDisjunct_R5`: the frozen row statement `QFEtR5Frz.CoreDisjunctR5Stmt` with NO statement hypothesis: the
   mode statements (`QFEtMode`), `hres` at `modeOf T` (`QFEtProvM`) and the consumer step (`QFEtCons`) composed.
2. `ringTC_arg`, `readerLedg_arg`: the two reductions of this round (`QFEtRing.RingLoc`, `QFEtRdr.ReaderSupp`) at
   the exact argument forms that `CoreDisjunctR5Stmt` consumes (`F3g`, `qStar.par1`, `r.1`, `D*`, own provider,
   `modeOf T`).
3. `CoreRowInR5` / `radDLeaf_of_R5`: the inputs of `CoreDisjunctR5Stmt` at one row, bundled; `QFTyITop.RadDLeaf`
   follows from Type I's strip need and, at every canonical later-clock row, `FreeRowRad` or `CoreRowInR5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open MBL ImbrieModel PX.RS

namespace QFEtAuditR5
open QPT1Price QPRLT1 QPRLK ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QRD8
open QUGCbStmt

/-! ## 1. The row statement, composed -/

/-- **`QFEtR5Frz.CoreDisjunctR5Stmt`, with no statement hypothesis** [Lean]: `QFEtCons.coreDisjunct_R5_of` from
`QFEtMode.ownModeF3g` and `QFEtProvM.hresMode_of` (itself from `QFEtMode.modeEq` and `ownModeF3g`). -/
theorem coreDisjunct_R5 (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) :
    QFEtR5Frz.CoreDisjunctR5Stmt Crec P :=
  QFEtCons.coreDisjunct_R5_of Crec P (QFEtMode.ownModeF3g Crec P)
    (QFEtProvM.hresMode_of Crec P QFEtMode.modeEq (QFEtMode.ownModeF3g Crec P))

/-! ## 2. The two reductions at the argument forms of the row statement -/

section Args
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw}

/-- **`RingTC` at the form `CoreDisjunctR5Stmt` consumes, from `QFEtRing.RingLoc`** [Lean] (the rule of `F3g` is
`D_full` by `rfl`). -/
theorem ringTC_arg {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (T : Bix → Prop) (S : Finset (coords e))
    (hloc : QFEtRing.RingLoc (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S) :
    QFEtR5Frz.RingTC (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
      (QUO2aRun.modeOf T) :=
  QFEtRing.ringTC_of_loc rfl hloc

/-- **`ReaderLedg` at the form `CoreDisjunctR5Stmt` consumes, from `QFEtRdr.ReaderSupp`, at `βT = 0`** [Lean]
(then the closure `βT ≤ βFT` is `0 ≤ βFT`). -/
theorem readerLedg_arg {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (T : Bix → Prop)
    (S : Finset (coords e)) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (We εe ue : ℝ)
    (φe : coords e → Fin L → ℝ)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hsupp : QFEtRdr.ReaderSupp (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀) :
    QFEtEng.ReaderLedg (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀ We εe ue φe (fun _ => 0) :=
  QFEtRdr.readerLedg_of_supp r.1 T _ S _ _ τ₀ We εe ue φe (fun _ => 0) huv hsupp (fun _ _ => le_rfl)

end Args

/-! ## 3. Consumer check into `QFTyITop.RadDLeaf` -/

/-- **The inputs of `QFEtR5Frz.CoreDisjunctR5Stmt` at one row, bundled** (field names as in
`QFEtCons.coreDisjunct_R5_of`). The types are copied from the frozen statement; `radDLeaf_of_R5` below checks
that they are exactly its inputs. -/
structure CoreRowInR5 (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (n : ℕ) (r : RowKey'') where
  M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P QUConst.qStar) γ e n
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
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
  S' : Finset (Fin L)
  hW : 0 ≤ W
  hε : 0 ≤ ε
  hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e
  huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i
  hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2
  huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2
  hTT : ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
    ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q')
  hT0 : T (k, (birthsAt (decH r.1.1) k).get τ₀.1)
  hlam : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
    QPDR.eigΛ M.K M.ia M.ib x =
    QUCore.lamD (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k τ₀
  hWe : 0 ≤ We
  hεe : 0 ≤ εe
  hεe1 : εe ≤ 1
  hue : 0 ≤ ue
  heng : QFEtEng.EngTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) We εe ue φe
  hA : 0 ≤ A
  hC : 0 ≤ C
  hq : C * εe ^ ue < 1
  hinvHP : QFEtStmt.HPInv (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T)
    (((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2)) A C
  harHP : ∀ c ∈ M.S, 2 * We * A * (C * εe ^ ue) ^ (((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2)) /
    (1 - C * εe ^ ue) ≤ βF c
  hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) W ε us Pf φ I d
  hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b
  hend : QRD8.EndHP (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S I d Me
  hprod : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
    ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c
  hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c
  hlast : ∀ k', k < k' → k' < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
    ∀ b' ∈ birthsAt (decH r.1.1) k', Disjoint (clip L (tB τ₀)) (clip L b'.2.1)
  hQ : clip L (tB τ₀) ⊆ S'
  hS : S' ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2
  hsep : QFEtR5Frz.CoreSepSupp (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀ S'
  hsupp : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ,
    0 < u → dil M.S u x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
    ∀ z : coords e → ℝ, (z = x ∨ z = dil M.S u x) →
    QUT1Ref.AtomSupp (QCRem.zR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
      (frzProv (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) x x))
      (QUO2aRun.modeOf T) z k).st
  hread : QFEtEng.ReaderLedg (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀ We εe ue φe βT
  hβT : ∀ c ∈ M.S, βT c ≤ βFT c
  hring : QFEtR5Frz.RingTC (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
    (QUO2aRun.modeOf T)
  hlamS : QRRR.LamSensHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
    (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
    (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀ I d wL
  hwL : ∀ b ∈ I, 0 ≤ wL b
  hprod₂ : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
    ∀ c ∈ M.S, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c
  hclos₂ : ∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c
  β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c
  budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
    1 / 5 * ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^
      ((QXFinal3.F3g Crec P QUConst.qStar).bp.κB * M.m)

/-- **The core-row disjunct at one row from the bundled inputs** [Lean]. -/
theorem coreRow_of_in {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ} {L : ℕ} {e : CD.Key}
    {n : ℕ} {r : RowKey''} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hne : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hs : QFTyIR3.StripNeedC Crec P) (h : CoreRowInR5 Crec P γ L e n r) :
    Nonempty (QCPair.CoreRowRad (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) :=
  coreDisjunct_R5 Crec P hγ hne hs h.M h.T h.τ₀ h.βF h.β₁ h.βT h.βFT h.β₂ h.hW h.hε h.hk h.huv h.hBS h.huv'
    h.hTT h.hT0 h.hlam h.hWe h.hεe h.hεe1 h.hue h.heng h.hA h.hC h.hq h.hinvHP h.harHP h.hinv h.hd h.hend
    h.hprod h.hclos h.hlast h.hQ h.hS h.hsep h.hsupp h.hread h.hβT h.hring h.hlamS h.hwL h.hprod₂ h.hclos₂
    h.β_nonneg h.budget

/-- **`QFTyITop.RadDLeaf` from Type I's strip need and, at every canonical later-clock row, `FreeRowRad` or the
bundled core-row inputs** [Lean]. This is the consumer check of `CoreDisjunctR5Stmt`: its conclusion is the
right disjunct of `RadDLeaf`'s body, at the same arguments. -/
theorem radDLeaf_of_R5 (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
    (hs : QFTyIR3.StripNeedC Crec P)
    (hrow : ∀ γ, (QXFinal3.F3g Crec P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
      (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3g Crec P QUConst.qStar).par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e
          (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
          (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
        Nonempty (CoreRowInR5 Crec P γ L e n r)) :
    QFTyITop.RadDLeaf Crec P := by
  intro γ hγ L e n r hne hj
  rcases hrow γ hγ L e n r hne hj with h | h
  · exact Or.inl h
  · obtain ⟨h'⟩ := h
    exact Or.inr (coreRow_of_in hγ hne hs h')

end QFEtAuditR5

#print axioms QFEtAuditR5.coreDisjunct_R5
#print axioms QFEtAuditR5.ringTC_arg
#print axioms QFEtAuditR5.readerLedg_arg
#print axioms QFEtAuditR5.coreRow_of_in
#print axioms QFEtAuditR5.radDLeaf_of_R5
