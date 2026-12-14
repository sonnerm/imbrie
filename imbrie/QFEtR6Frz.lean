import imbrie.QFEtRing

/-! # QFEtR6Frz · round six, Type I end of the two-sample engine (Opus lead): re-freezes of the dilated-sample
fields and the statements handed to the workers

QA workflow, lead `engtyi` (Opus), round six (second cycle of the Opus lead). New file; nothing existing is
edited. Plan memo: `imbrie/QF_ET_plan_r6.md`. Every `…Stmt` below is a `Prop`-valued DEFINITION (a statement
handed to a worker, type-checked here, NOT proved here). Proved here: `coreSepSupp_of`, `atomSuppOn_of_atomSupp`,
`atomSuppOn_of_zinv`, `atomSuppOn_mono`, `collarClosed_boxCoords`.

**What changes against `QFEtR5Frz`.**
1. (D-ET8) `CoreSepSupp` is split into its base half `CoreSepX` (a statement about the own run at `x`, provable
   from `LocRunHyp`) and its dilated half `CoreSepY` (`coreSepSupp_of`). The base half is handed out at the
   support set `S' := clip L S₀` of the core's triple (the new cell, `I1TAdm.cellS_of`).
2. (D-ET9) The dilated-sample `AtomSupp` field of the row statement is WEAKENED to the zone form
   `AtomSuppOn X (clip L B₀)`: inside the core's block every atom acts only on the sites of its booking. Its
   only consumer is `QFEtBlind.lowBlind_row'` (via `QUCore.tri_base`, `QUCore.unassigned_blind`), which needs
   no more. It follows from `AtomSupp` (`atomSuppOn_of_atomSupp`) and from the zone invariant `QUSv.ZInv Z`
   with `clip L B₀ ⊆ Z` (`atomSuppOn_of_zinv`), the form in which `QRS5Z.ProvIn` / `QUZ.ZC` (the zone producers
   `engcore` is probing for `frzProv p`, its task `QFEcZt`) deliver supports. Row statement of record:
   `CoreDisjunctR6Stmt` (worker `QFEtZone`).
3. (D-ET10) `HPInv` is reduced to a statement about the OWN run at `x` only, `HPInvLoc` (per grade, the high
   positive atoms whose booking meets the core's block), plus `AtomSuppOn` at the final state of the
   dilated sample (`HPInvRedStmt`, worker `QFEtHpL`).
4. (D-ET11) `hlam` is not an independent leaf: `QUCore.coreM4_of_birthRun` and `QUCore.coreM4_lamD` (existing,
   P8) produce `M` with `eigΛ M.K = lamD` from the residuals of `QUDRBirth.BirthRun.toBlock` at
   `S = boxCoords e (boxS …)` (W9 `SpecHomN`, `N_hom`, `norm`, `herm`, `hrad`, `hG`, `m_le`, and the birth box
   inside `resBox e`). `CoreM4Out` is the form the row statement consumes (worker `QFEtM4`); the boxCoords
   column sets are collar-closed (`collarClosed_boxCoords`, D-ET2). The truth of the box clause at a core of
   any clock `k < jOf` (`CoreTestedStmt`, worker `QFEtTst`) is a truth check: `QUCore.core_not_ring_last`
   proves it only at the last clock.
5. `RingLoc` is reduced to the two ring-STATE facts `RingAt` (its (i) and (iii)); the frame clause (ii) follows
   from (iii) and (BL) of the own run at `x` (`RingLocOfAtStmt`, worker `QFEtFrmR`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPEvents QPObs QPT1Def

namespace QFEtR6Frz
open QPT1Price QPRLT1 QPDR QPDRA QPDRAe QPRLK QPDRA2 ImbrieModel.SLPolar QUO2aRun QUO2a I1OpStep
  I1OpRun I1WRun QUCore QPD8b I1RLDefs QUNear QUNv QRD8 I1ZDefs I1QRel QRS4C I1YDefs

/-! ## 1. The split of `CoreSepSupp` (D-ET8) -/

section Split
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- The two facts of `QFEtCore.coreDefCanon` at ONE sample `z` of the pair with base `x`: (BS) of the core's
clock and the support of the core's birth matrix in `S'`, in the all-frozen copy at the frames `π x x`. -/
def CoreSepAt (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) (S' : Finset (Fin L)) (x z : coords e → ℝ) : Prop :=
  I1VFrame.BirthSep (F.Pr γ (ofBox e z))
      (QCRem.zR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z k)
      (regC F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z k)
      (birthsAt (decH r.1) k) ∧
    MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e z))
      (QCRem.zR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z k) (tC τ₀) (tB τ₀))

/-- **The base half** (`z = x`): a statement about the own run at `x` (`QFEtOff.zR_frz_own`). -/
def CoreSepX (T : Bix → Prop) (D : Set (coords e → ℝ)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode)
    {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (S' : Finset (Fin L)) : Prop :=
  ∀ x ∈ D, CoreSepAt F par' γ L e r T Rx cn τ₀ S' x x

/-- **The dilated half** (`z = dil S u x`): a statement about the all-frozen copy at `y` (open; the zone
producers of `engcore`'s `QFEcZt` are the expected source). -/
def CoreSepY (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (S' : Finset (Fin L)) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → CoreSepAt F par' γ L e r T Rx cn τ₀ S' x (dil S u x)

/-- **`CoreSepSupp` from its two halves** [Lean]. -/
theorem coreSepSupp_of {T : Bix → Prop} {D : Set (coords e → ℝ)} {S : Finset (coords e)}
    {Rx : (coords e → ℝ) → Prov L} {cn : TabMode} {k : ℕ} {τ₀ : TIx L (birthsAt (decH r.1) k)}
    {S' : Finset (Fin L)} (hX : CoreSepX F par' γ L e r T D Rx cn τ₀ S')
    (hY : CoreSepY F par' γ L e r T D S Rx cn τ₀ S') :
    QFEtR5Frz.CoreSepSupp F par' γ L e r T D S Rx cn τ₀ S' := by
  intro x hx u hu hux z hz
  rcases hz with h | h
  · rw [h]
    exact hX x hx
  · rw [h]
    exact hY x hx u hu hux

end Split

/-! ## 2. The zone form of the atom supports (D-ET9) -/

section Zone
variable {L : ℕ}

/-- **Inside `B` every atom acts only on the sites of its booking.** Weaker than `QUT1Ref.AtomSupp` (which is
the case `B = univ`); it is what the blindness of an unassigned atom (`QUCore.unassigned_blind`) reads when
the labels agree off `B`. -/
def AtomSuppOn (X : State L) (B : Finset (Fin L)) : Prop :=
  ∀ j, MFI.SupportedOn (X.part.phys (X.atom j).book ∪ Bᶜ) (X.atom j).op

/-- `AtomSupp` gives the zone form at every `B` [Lean]. -/
theorem atomSuppOn_of_atomSupp {X : State L} (h : QUT1Ref.AtomSupp X) (B : Finset (Fin L)) :
    AtomSuppOn X B :=
  fun j => (h j).mono Finset.subset_union_left

/-- **The zone invariant gives the zone form** at every `B` inside the zone [Lean]. -/
theorem atomSuppOn_of_zinv {X : State L} {Z B : Finset (Fin L)} (h : QUSv.ZInv Z X) (hB : B ⊆ Z) :
    AtomSuppOn X B :=
  fun j => (h.atom j).mono (Finset.union_subset_union (subset_refl _) (Finset.compl_subset_compl.2 hB))

/-- The zone form is weaker for a smaller `B` [Lean]. -/
theorem atomSuppOn_mono {X : State L} {B B' : Finset (Fin L)} (h : AtomSuppOn X B) (hB : B' ⊆ B) :
    AtomSuppOn X B' :=
  fun j => (h j).mono (Finset.union_subset_union (subset_refl _) (Finset.compl_subset_compl.2 hB))

end Zone

/-! ## 3. The base halves at `F3g` (worker `QFEtBase`) -/

section Base
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **STATEMENT (worker `QFEtBase`, part (a)): the base half of `CoreSepSupp` on `Dr''`**, every table mode,
at the support set `S' := clip L S₀` of the core's triple `(C₀, B₀, S₀)`. (Expected proof: `QFEtOff.zR_frz_own`
and `QFEtMode.ownModeF3g` reduce to the own run at `x` at tables off (`QUP3.ZAy`, `QPD7.Rj`); (BS) is
`QRRA.own_sep_loc`; the support is the second clause of (BL), `QPD7.own_supp_loc`, with the new cell equal to
`clip L S₀` by `I1TAdm.cellS_of` (`ClockLoc.reg`, `ClockLoc.cells`); `LocRunHyp` from
`QFTyIDr.locRunOfOp P (QFTyIDr.opOnDr P hs)`.) -/
def CoreSepXF3gStmt (P : DisorderLaw) : Prop :=
  QFTyIR3.StripNeedC Crec P →
  ∀ γ, (QXFinal3.F3g Crec P QUConst.qStar).InRange γ → ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey''),
    (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    ∀ (T : Bix → Prop) (cn : TabMode) {k : ℕ}, k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
    ∀ τ₀ : TIx L (birthsAt (decH r.1.1) k),
      CoreSepX (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
        (Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) cn τ₀
        (clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)

/-- **STATEMENT (worker `QFEtBase`, part (b)): `AtomSupp` of the core clock's post-pass state at the base
sample**, on `Dr''`, every table mode. (Expected proof: as (a) down to `wPassC` of the local run at clock `k`;
then `QUGCdRun.h1_wRunC` gives `SP2.RunSC` and `QUDRSupp.TabSupp` at clock `k`; `SP2.primOK_TC` (as in
`QPD7.pass_loc`), `SP2.sinv_cpassC`, `QUDRSupp.tabSupp_cpassC`, `QUDRSupp.atomSupp_of`.) -/
def AtomSuppXF3gStmt (P : DisorderLaw) : Prop :=
  QFTyIR3.StripNeedC Crec P →
  ∀ γ, (QXFinal3.F3g Crec P QUConst.qStar).InRange γ → ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey''),
    (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    ∀ (T : Bix → Prop) (cn : TabMode) {k : ℕ}, k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
    ∀ x ∈ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QUT1Ref.AtomSupp (QCRem.zR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (frzProv (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) cn x x)) cn x k).st

/-- **STATEMENT (worker `QFEtBase`, part (c)): `AtomSupp` of the ROW's state (clock `jOf`) at the base sample**,
on `Dr''`, every table mode. (Expected proof: the all-frozen copy at `x` is the own copy (`QFEtOff.zR_frz_own`'s
argument at clock `jOf`), `ownModeF3g` at `N = jOf`, `runR_own`, then `QUGCdRun.h1_local` at `jOf`
(`H1State.atomSupp`).) -/
def AtomSuppXFinF3gStmt (P : DisorderLaw) : Prop :=
  QFTyIR3.StripNeedC Crec P →
  ∀ γ, (QXFinal3.F3g Crec P QUConst.qStar).InRange γ → ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey''),
    (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    ∀ (T : Bix → Prop) (cn : TabMode),
    ∀ x ∈ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QUT1Ref.AtomSupp (stF (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 cn x
        (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) cn x x))

end Base

/-! ## 4. `RingLoc` from the two ring-state facts (worker `QFEtFrmR`) -/

section Ring
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **The ring-STATE facts of `QFEtRing.RingLoc`**: its clause (i) ((BS) at the post-pass state of the
ring-frozen copy at `y`) and its clause (iii) (the birth matrix of every birth of `T` supported on its new
cell), verbatim; clause (ii) (frame locality) is dropped. -/
def RingAt (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e)) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ j, j < jOf F.par e →
    I1VFrame.BirthSep (WT F par' γ (ofBox e (dil S u x))).P
        (FC.wPassC par' (WT F par' γ (ofBox e (dil S u x)))
          (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
            (fun _ _ => false) (dil S u x) j))
        (QUP3.regAt (WT F par' γ (ofBox e (dil S u x))) (birthsAt (decH r.1) j)
          (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
            (fun _ _ => false) (dil S u x) j))
        (birthsAt (decH r.1) j) ∧
    ∀ τ : TIx L (birthsAt (decH r.1) j), T (j, (birthsAt (decH r.1) j).get τ.1) →
      MFI.SupportedOn
        ((sPart L (QUP3.regAt (WT F par' γ (ofBox e (dil S u x))) (birthsAt (decH r.1) j)
          (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
            (fun _ _ => false) (dil S u x) j))).cell
          (sCell (QUP3.regAt (WT F par' γ (ofBox e (dil S u x))) (birthsAt (decH r.1) j)
            (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
              (fun _ _ => false) (dil S u x) j)) (birthsAt (decH r.1) j) τ))
        (birthOp (WT F par' γ (ofBox e (dil S u x))).P
          (FC.wPassC par' (WT F par' γ (ofBox e (dil S u x)))
            (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
              (fun _ _ => false) (dil S u x) j)) (tC τ) (tB τ))

end Ring

/-- **STATEMENT (worker `QFEtFrmR`): `RingLoc` from `RingAt` and `LocRunHyp` at the base points.** The frame
clause (ii) at a birth NOT in `T`: the rotation is the own rotation of `x`'s run (`ringFrz` unfolds to
`framesR (ownAt x) off x`), supported on its new cell by (BL) of the own run at `x` (`QPD7.own_supp_loc`,
`I1VFrame.sRot_supp`; the pattern of `QFEtOff.frmLoc_own`), and the register is the same in every copy
(`QFEtOff.regC_point`). At a birth IN `T`: the rotation is `sRot` of the ring state (`ownAt y`), supported on
the new cell by `I1VFrame.sRot_supp` from `RingAt`'s clause (iii) and `clip L B ⊆ cell` ((BL) at `x`, first
clause, through `regC_point`). -/
def RingLocOfAtStmt : Prop :=
  ∀ (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (S : Finset (coords e)),
    (∀ x ∈ D, QUGCdRun.LocRunHyp F par' γ L e r (F.D L) x) →
    RingAt F par' γ L e r T D S → QFEtRing.RingLoc F par' γ L e r T D S

/-! ## 5. The zone form in the consumer (D-ET9; worker `QFEtZone`) -/

/-- **STATEMENT (worker `QFEtZone`, part (a)): `QFEtBlind.lowBlind_row'` with `AtomSupp` replaced by the zone
form at the core's block.** (Expected proof: zone versions of `QUCore.unassigned_blind` (a support site of the
atom is a booking site, as before, or lies off `clip L B`, where the labels agree), `QUCore.tri_base`,
`QUCore.tri_row`, then `QFEtBlind.lowBlind_of_tri` and `QFEtBlind.floor_indep` as in `lowBlind_row'`.) -/
def LowBlindOnStmt : Prop :=
  ∀ (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ)
    {k : ℕ}, k < jOf F.par e → ∀ τ₀ : TIx L (birthsAt (decH r.1) k),
    (∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i) →
    (∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ z : coords e → ℝ, (z = x ∨ z = dil S u x) →
      AtomSuppOn (QCRem.zR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z k).st
        (clip L (tB τ₀))) →
    Monotone (F.P γ).a → (F.P γ).a (k + 2) = m →
    QFEtEng.LowBlind F par' γ L e r T D S Rx cn m

section Consumer
open QXFinal3 QUGCbStmt QRS5
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **STATEMENT (row of record after D-ET9; worker `QFEtZone`, part (b)): `QFEtR5Frz.CoreDisjunctR5Stmt` with
the `AtomSupp` field replaced by `AtomSuppOn … (clip L (tB τ₀))`** at both samples. Every other input is
verbatim. It implies `CoreDisjunctR5Stmt` (`atomSuppOn_of_atomSupp`). (Expected proof: `QFEtCons.coreDisjunct_R5_of`'s
proof with `QFEtBlind.lowBlind_row'` replaced by `LowBlindOnStmt`'s, composed as in
`QFEtAuditR5.coreDisjunct_R5`.) -/
def CoreDisjunctR6Stmt (P : DisorderLaw) : Prop :=
  ∀ {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''},
    (QXFinal3.F3g Crec P QUConst.qStar).InRange γ →
    (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    QFTyIR3.StripNeedC Crec P →
    ∀ (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P QUConst.qStar) γ e n
        (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))
      (T : Bix → Prop) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (βF β₁ βT βFT β₂ : coords e → ℝ)
      {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
      {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
      {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} {We εe ue A C : ℝ} {φe : coords e → Fin L → ℝ}
      {S' : Finset (Fin L)},
    0 ≤ W → 0 ≤ ε →
    k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
    (∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i) →
    clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2 →
    (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2 →
    (∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q')) →
    -- (D-ET1) the core's birth is written canonically
    T (k, (birthsAt (decH r.1.1) k).get τ₀.1) →
    -- `hlam` at tables off (unchanged; supplied by `CoreM4Out`, D-ET11)
    (∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k τ₀) →
    -- the frozen engine at `modeOf T`
    0 ≤ We → 0 ≤ εe → εe ≤ 1 → 0 ≤ ue →
    QFEtEng.EngTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) We εe ue φe →
    -- the high positive half
    0 ≤ A → 0 ≤ C → C * εe ^ ue < 1 →
    QFEtStmt.HPInv (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T)
      (((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2)) A C →
    (∀ c ∈ M.S, 2 * We * A * (C * εe ^ ue) ^ (((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2)) /
      (1 - C * εe ^ ue) ≤ βF c) →
    QRD8.ItemInvHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) W ε us Pf φ I d →
    (∀ x y, ∀ b ∈ I, 0 ≤ d x y b) →
    QRD8.EndHP (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S I d Me →
    (∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c) →
    (∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c) →
    -- the table half
    (∀ k', k < k' → k' < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
      ∀ b' ∈ birthsAt (decH r.1.1) k', Disjoint (clip L (tB τ₀)) (clip L b'.2.1)) →
    clip L (tB τ₀) ⊆ S' → S' ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2 →
    QFEtR5Frz.CoreSepSupp (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀ S' →
    -- (D-ET9) the zone form of the atom supports of the core clock's post-pass state
    (∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ,
      0 < u → dil M.S u x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      ∀ z : coords e → ℝ, (z = x ∨ z = dil M.S u x) →
      AtomSuppOn (QCRem.zR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (frzProv (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) x x))
        (QUO2aRun.modeOf T) z k).st (clip L (tB τ₀))) →
    QFEtEng.ReaderLedg (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀ We εe ue φe βT →
    (∀ c ∈ M.S, βT c ≤ βFT c) →
    -- (D-ET1) the ring half of `hres` at `modeOf T`
    QFEtR5Frz.RingTC (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (QUO2aRun.modeOf T) →
    -- the core's eigenvalue difference between the two frame tuples (S2), the products, the closure
    QRRR.LamSensHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀ I d wL →
    (∀ b ∈ I, 0 ≤ wL b) →
    (∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c) →
    (∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c) →
    (∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c) →
    ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^
        ((QXFinal3.F3g Crec P QUConst.qStar).bp.κB * M.m) →
    Nonempty (QCPair.CoreRowRad (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))

end Consumer

/-! ## 6. `HPInv` from an inventory of the own run (D-ET10; worker `QFEtHpL`) -/

section Inv
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **LEAF (D-ET10): the per-grade inventory of the OWN run at `x`** (tables off, the row's clock): for every
grade `p`, the weights of the high positive atoms of grade `p` whose booking meets the core's block sum to at
most `A · C^p`. A statement about one run (no second sample, no frames). -/
def HPInvLoc (D : Set (coords e → ℝ)) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ) (A C : ℝ) :
    Prop :=
  ∀ x ∈ D, ∀ p : ℕ,
    ∑ j ∈ Finset.univ.filter (fun j =>
        (QUCore.HighPos (runR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x (jOf F.par e)).Y.st m j ∧
          ((runR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x (jOf F.par e)).Y.st.part.phys
            ((runR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x (jOf F.par e)).Y.st.atom j).book ∩
              clip L (tB τ₀)).Nonempty) ∧
        ((runR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x (jOf F.par e)).Y.st.atom j).grade = p),
      |((runR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x (jOf F.par e)).Y.st.atom j).weight| ≤
        A * C ^ p

end Inv

section InvF3g
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **STATEMENT (worker `QFEtHpL`): `HPInv` at `modeOf T` from the own-run inventory `HPInvLoc` and the zone
form of the atom supports at the row's state of the DILATED sample.** (Expected proof: an atom that is not
blind at `x` acts inside `clip L B₀` (`AtomSupp` of the row's state at `x`: `AtomSuppXFinF3gStmt`'s argument,
or `QUGCdRun.h1_local`), so its booking meets `clip L B₀` (`QUCore.dd_eq_zero_of_supp`); an atom not blind at
`y` gives the same through `AtomSuppOn` at `y` and `E.ea_book` (`LocIso`); so the filter of `HPInv` is inside
the filter of `HPInvLoc`, at the row's state of `x`, which is the own run's (`zR_frz_own`'s argument at `jOf`,
`ownModeF3g`).) -/
def HPInvRedStmt (P : DisorderLaw) : Prop :=
  QFTyIR3.StripNeedC Crec P →
  ∀ {γ : ℝ}, (QXFinal3.F3g Crec P QUConst.qStar).InRange γ → ∀ {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''},
    (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    ∀ (T : Bix → Prop) (S : Finset (coords e)) (m : ℕ) (A C : ℝ) {k : ℕ}
      (τ₀ : TIx L (birthsAt (decH r.1.1) k)),
    (∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i) →
    HPInvLoc (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) τ₀ m A C →
    (∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ, 0 < u →
      dil S u x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      AtomSuppOn (stF (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 (QUO2aRun.modeOf T)
        (dil S u x) (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) x x)) (clip L (tB τ₀))) →
    QFEtStmt.HPInv (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) m A C

end InvF3g

/-! ## 7. The `CoreM4` supply (D-ET11; worker `QFEtM4`) and the truth check of its box clause (worker
`QFEtTst`) -/

section M4
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')

/-- **The form in which the row statement consumes the `CoreM4` supply**: a block `M` on `D` with columns `S`,
exponent `F.par.a (k + 1)` (the box case of `QFEtR5Frz.floor_ge_box`) and `eigΛ M.K = lamD` of the own run at
tables off (the field `hlam` of `CoreDisjunctR6Stmt`). -/
def CoreM4Out {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) : Prop :=
  ∃ M : QUDRBirth.CoreM4 F γ e n D, M.S = S ∧ M.m = F.par.a (k + 1) ∧
    ∀ x ∈ D, QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD F par' γ L e r.1 (ownAt F γ L e x) (fun _ _ => false) x k τ₀

end M4

/-- **The column sets `boxCoords e Q` are collar-closed** (D-ET2) [Lean]: membership depends on the site
only. -/
theorem collarClosed_boxCoords (e : CD.Key) (Q : Birth.Geometry.Ival) :
    QFEtR5Frz.CollarClosed e (QPDRP9.boxCoords e Q) := by
  rintro ⟨c, hc, hlo⟩ c' hc'
  unfold QPDRP9.boxCoords at hc ⊢
  rw [Finset.mem_filter] at hc ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [hc', ← hlo]
  exact hc.2

section Tst
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **STATEMENT (truth check, worker `QFEtTst`): the core of a core row is a TESTED birth at every point of
`D*`** (its birth box lies in `resBox e`), at every clock `k < jOf`, given the row's label structure
(`huv`, `huv'`) and `hlast`. At the last clock (`jOf = k + 1`) this is `QUCore.core_not_ring_last` /
`QUGCbBase.ringCell_disjoint_chg` (with the new cell holding a changed site). If it FAILS at an earlier clock,
the core-row route has no gap test at such rows (`QUDRBirth.BirthRun.box`, `QUDRBirth.gapOK_of_Dr`) and the
failure is a result. -/
def CoreTestedStmt (P : DisorderLaw) : Prop :=
  ∀ {γ : ℝ}, (QXFinal3.F3g Crec P QUConst.qStar).InRange γ → ∀ {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''},
    (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    ∀ {k : ℕ}, k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
    ∀ τ₀ : TIx L (birthsAt (decH r.1.1) k),
    (∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i) →
    (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2 →
    (∀ k', k < k' → k' < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
      ∀ b' ∈ birthsAt (decH r.1.1) k', Disjoint (clip L (tB τ₀)) (clip L b'.2.1)) →
    ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QUGCbStmt.Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 x k ((birthsAt (decH r.1.1) k).get τ₀.1)

end Tst

end QFEtR6Frz
