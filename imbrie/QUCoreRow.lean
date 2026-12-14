import imbrie.QUCoreStep
import imbrie.QCPers
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRSplit
import imbrie.QPRLKey
import imbrie.QPDRA2Ext
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun

/-! # QUCoreRow · the core rows: persistence of the core's table, the remainder as the read of the other
atoms, exactness at the last clock

Round of 2026-12-07 night, worker `QUCore` (`UP_BRIEF2.md`). Log: `QU_CORE_log.md`. Built on the second
reviewer's `QCRem` (`Lam`, `PsiRt`, `FrozenCorePsiStmt`, `SensPsiStmt`) and `QCTab`.

At a row `r`, in the run copy `runR … R cn` at `x` (any provider `R`, any table modes), for a birth `τ₀` of
the history clock `k` (`τ₀ : TIx L (birthsAt (decH r.1) k)`, triple `(C, B, S)`) whose new table is the
canonical table of its assigned sum (`htab₀`: `htab_of_cn` when it is written canonically; the identity (S3)
when it is `T A T*` for a diagonalising `T`):

* `gC`: the step datum of clock `k` of the copy; **`runR_succ_st`**: the state at clock `k + 1` is its output.
* Persistence of the core's table is the second reviewer's `QCPers.hpers_of_last_sep` (not re-proved here).
* `feR_eq_tab_add`: if an atom of the row's state is a canonical table, the row value is `tabΛ` of that table
  plus the read `dd` of the other atoms (arbitrary labels).
* `lamD`: `QCRem.lamR za − QCRem.lamR zb` at the datum `datOf (k, (C, B, S)) u v` (`lam_eq_lamD`: `QCRem.Lam`
  is `lamD` at the provider of `Φ`); `lamD_eq_tabΛ` (under the support of the birth matrix).
* **`feR_sub_lam_core`**, **`psi_eq_rest_core`** (`QCTab.psi_eq_rest` with `hpers` from `QCPers` and without
  its label hypotheses): under (BS) at the core's step and the support of the birth matrix on `S'`,
  `clip L B ⊆ S' ⊆ clip L S`, labels equal on `S'` off the block: `Φ − Λ = Σ_{j ≠ j₀} dd (atom j)`.
* **Last clock** (`jOf = k + 1`): `feR_last`, **`feR_sub_lam_last`**, **`psi_last`** (`Φ − Λ` is the remainder
  `stepRest` of that ONE step: the unassigned atoms of the post-pass state and the other tables of the clock;
  no pass, no gate and no later frame in between), `stepRest_last_frames` (it does not read the frames of the
  last clock), **`feR_eq_lam_last`** (blind remainder: the row value IS the eigenvalue difference),
  `hat_of_supp`, and for the ACTUAL local run **`fe_eq_lam_last`** (`Fe x = λ_za − λ_zb` of the core's birth
  matrix: no frame route at all).
* The statements: **`lateCoreBox_of_eq`** (`QUFin.LateCoreBoxStmt` at ANY constants from an M4 block with
  `Fe = eigΛ M.K` on `Dr''`), **`lateCoreBox_of_exact`** (the same through a route: P3b, the gauge clause and
  `Ψ(y, π y y) = 0`), `frozenCorePsi_of_exact`, `sensPsi_of_exact` (`QCRem.FrozenCorePsiStmt` with `N = 0`,
  `QCRem.SensPsiStmt` with `J = 0` from `Ψ = 0` at the frames `π x x`, `π x y`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QUCore
open QPT1Price QPRLT1 QPDR QPRLK QPDRA2 ImbrieModel.SLPolar QUO2aRun QUO2a I1OpStep
  I1OpRun I1WRun

/-! ## 1. The step of a clock of the copy at a row -/

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- The register after the commits of clock `k` of the copy. -/
abbrev regC (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (k : ℕ) : PP.Reg :=
  cc (commitBs (cfg (WT F par' γ (ofBox e x)).par (runR F par' γ L e r R cn x k).Y.st.k)
    (runR F par' γ L e r R cn x k).F (birthsAt (decH r.1) k))

/-- **The step datum of clock `k` of the copy** (on the post-pass state `QCRem.zR`). -/
abbrev gC (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (k : ℕ) :
    GData (QCRem.zR F par' γ L e r R cn x k) :=
  stepDataT (WT F par' γ (ofBox e x)).P (QCRem.zR F par' γ L e r R cn x k)
    (regC F par' γ L e r R cn x k) (birthsAt (decH r.1) k)
    (fun i => R k ((birthsAt (decH r.1) k).get i) (QCRem.zR F par' γ L e r R cn x k))

/-- **The state of the copy at clock `k + 1` is the output of the step datum of clock `k`.** -/
theorem runR_succ_st (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (k : ℕ) :
    (runR F par' γ L e r R cn x (k + 1)).Y.st =
      outStR (gC F par' γ L e r R cn x k) (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) :=
  rfl

/-! ## 2. The table hypothesis, and the row value as a table term plus the other atoms -/

/-- The table hypothesis of a birth of clock `k` from its canonical mode (`QCTab.outAtom_canon`). -/
theorem htab_of_cn (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true) :
    (outAtom (gC F par' γ L e r R cn x k) (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1))
      (.inr τ₀)).op =
      canonTab (clip L (tB τ₀)) ((gC F par' γ L e r R cn x k).Atab τ₀) :=
  QCTab.outAtom_canon _ _ _ _ _ _ τ₀ h₀

/-- **The row value is the table term of a canonical atom plus the read of the other atoms**
(arbitrary labels; `QCTab.eref_diff_split`). -/
theorem feR_eq_tab_add (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {Q : Finset (Fin L)}
    {K : Op L} (j₀ : (runR F par' γ L e r R cn x (jOf F.par e)).Y.st.aIdx)
    (h1 : ((runR F par' γ L e r R cn x (jOf F.par e)).Y.st.atom j₀).op = canonTab Q K) :
    FeR F par' γ L e r R cn x =
      tabΛ Q K (labL r.2.2.1) (labL r.2.2.2) +
        ∑ j ∈ Finset.univ.erase j₀,
          dd ((runR F par' γ L e r R cn x (jOf F.par e)).Y.st.atom j).op (labL r.2.2.1)
            (labL r.2.2.2) := by
  unfold FeR
  rw [QCTab.eref_diff_split _ j₀, h1]
  rfl

/-! ## 3. The row value minus the core's eigenvalue difference -/

/-- **`Λ` of a provider run**, at the datum of the birth `τ₀` of clock `k` and the row's labels: the
difference `QCRem.lamR za − QCRem.lamR zb`. -/
def lamD (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (k : ℕ)
    (τ₀ : TIx L (birthsAt (decH r.1) k)) : ℝ :=
  QCRem.lamR F par' γ L e r
      (datOf (k, (birthsAt (decH r.1) k).get τ₀.1) (labL r.2.2.1) (labL r.2.2.2)) R cn x
      (datOf (k, (birthsAt (decH r.1) k).get τ₀.1) (labL r.2.2.1) (labL r.2.2.2)).za -
    QCRem.lamR F par' γ L e r
      (datOf (k, (birthsAt (decH r.1) k).get τ₀.1) (labL r.2.2.1) (labL r.2.2.2)) R cn x
      (datOf (k, (birthsAt (decH r.1) k).get τ₀.1) (labL r.2.2.1) (labL r.2.2.2)).zb

/-- `QCRem.Lam` at the datum `datOf` is `lamD` of the provider of `Φ`. -/
theorem lam_eq_lamD (T : Bix → Prop) (cn : TabMode) (y : coords e → ℝ) (p : Bix → Frm L) (k : ℕ)
    (τ₀ : TIx L (birthsAt (decH r.1) k)) :
    QCRem.Lam F par' γ L e r
        (datOf (k, (birthsAt (decH r.1) k).get τ₀.1) (labL r.2.2.1) (labL r.2.2.2)) T cn y p =
      lamD F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y k τ₀ := rfl

/-- **The core's eigenvalue difference is the table term of its birth matrix**, when the birth matrix is
supported on `S'`, `clip L B ⊆ S' ⊆ clip L S`, and the row's labels agree on `S'` off the block. -/
theorem lamD_eq_tabΛ (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i ∈ S', i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i) :
    lamD F par' γ L e r R cn x k τ₀ =
      tabΛ (clip L (tB τ₀)) (birthOp (F.Pr γ (ofBox e x))
        (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀)) (labL r.2.2.1) (labL r.2.2.2) := by
  rw [tabΛ_eq_lam hK hQ hS huv]
  rfl

/-- **The row value minus the core's eigenvalue difference is the read of the other atoms of the row's
state**, for a birth `τ₀` of a clock `k < jOf` written canonically whose block no later birth meets
(`QCPers.hpers_of_last_sep`: the table persists), under (BS) at its step and the support of its birth
matrix. -/
theorem feR_sub_lam_core (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r R cn x k)
      (regC F par' γ L e r R cn x k) (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i ∈ S', i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i) :
    ∃ j₀, FeR F par' γ L e r R cn x - lamD F par' γ L e r R cn x k τ₀ =
      ∑ j ∈ Finset.univ.erase j₀,
        dd ((runR F par' γ L e r R cn x (jOf F.par e)).Y.st.atom j).op (labL r.2.2.1)
          (labL r.2.2.2) := by
  obtain ⟨j₀, hop⟩ := QCPers.hpers_of_last_sep F par' γ L e r
    (datOf (k, (birthsAt (decH r.1) k).get τ₀.1) (labL r.2.2.1) (labL r.2.2.2)) R cn x τ₀ rfl h₀ hk
    hs hlast
  have hop' : ((runR F par' γ L e r R cn x (jOf F.par e)).Y.st.atom j₀).op =
      canonTab (clip L (tB τ₀)) (birthOp (F.Pr γ (ofBox e x))
        (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀)) := hop
  refine ⟨j₀, ?_⟩
  rw [feR_eq_tab_add F par' γ L e r R cn x j₀ hop',
    lamD_eq_tabΛ F par' γ L e r R cn x τ₀ hK hQ hS huv]
  ring

/-- **`Ψ = Φ − Λ` is the read of the other atoms of the row's state** (`QCTab.psi_eq_rest` with `hpers`
proved and without the hypotheses that the labels vanish off the guard): `feR_sub_lam_core` at the provider
of `Φ`, canonical mode at the core. -/
theorem psi_eq_rest_core (T : Bix → Prop) (cn : TabMode) (y : coords e → ℝ) (p : Bix → Frm L)
    {k : ℕ} (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e y))
      (QCRem.zR F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y k)
      (regC F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y k)
      (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e y))
      (QCRem.zR F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i ∈ S', i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i) :
    ∃ j₀, Phi F par' γ L e r T cn y p -
        QCRem.Lam F par' γ L e r
          (datOf (k, (birthsAt (decH r.1) k).get τ₀.1) (labL r.2.2.1) (labL r.2.2.2)) T cn y p =
      ∑ j ∈ Finset.univ.erase j₀,
        dd ((runR F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y
          (jOf F.par e)).Y.st.atom j).op (labL r.2.2.1) (labL r.2.2.2) := by
  rw [lam_eq_lamD]
  exact feR_sub_lam_core F par' γ L e r _ cn y hk τ₀ h₀ hlast hs hK hQ hS huv

/-! ## 4. The last clock: one step, an explicit remainder -/

/-- **The row value at a last-clock core** (`jOf = k + 1`): the table term of the canonical table of `τ₀`
plus the remainder of that one step. No pass, no gate, no later frame enters. -/
theorem feR_last (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (hM : jOf F.par e = k + 1) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (htab₀ : (outAtom (gC F par' γ L e r R cn x k)
        (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) (.inr τ₀)).op =
      canonTab (clip L (tB τ₀)) ((gC F par' γ L e r R cn x k).Atab τ₀)) :
    FeR F par' γ L e r R cn x =
      tabΛ (clip L (tB τ₀)) ((gC F par' γ L e r R cn x k).Atab τ₀) (labL r.2.2.1) (labL r.2.2.2) +
        stepRest (gC F par' γ L e r R cn x k) (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) τ₀
          (labL r.2.2.1) (labL r.2.2.2) := by
  have h1 : (runR F par' γ L e r R cn x (jOf F.par e)).Y.st =
      outStR (gC F par' γ L e r R cn x k) (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) :=
    (congrArg (fun N => (runR F par' γ L e r R cn x N).Y.st) hM).trans
      (runR_succ_st F par' γ L e r R cn x k)
  have h2 := erefDiff_core (gC F par' γ L e r R cn x k)
    (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) (labL r.2.2.1) (labL r.2.2.2) τ₀ htab₀
  exact (congrArg (fun X : State L => Weak.eref X (labL r.2.2.1) - Weak.eref X (labL r.2.2.2))
    h1).trans h2

/-- **The row value minus the core's eigenvalue difference, at a last-clock core, is the remainder of the
last step** (the unassigned atoms of the post-pass state and the other tables of the clock). -/
theorem feR_sub_lam_last (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (hM : jOf F.par e = k + 1) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (htab₀ : (outAtom (gC F par' γ L e r R cn x k)
        (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) (.inr τ₀)).op =
      canonTab (clip L (tB τ₀)) ((gC F par' γ L e r R cn x k).Atab τ₀))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r R cn x k)
      (regC F par' γ L e r R cn x k) (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i ∈ S', i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i) :
    FeR F par' γ L e r R cn x - lamD F par' γ L e r R cn x k τ₀ =
      stepRest (gC F par' γ L e r R cn x k) (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) τ₀
        (labL r.2.2.1) (labL r.2.2.2) := by
  have hA : (gC F par' γ L e r R cn x k).Atab τ₀ =
      birthOp (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀) :=
    QCPers.atabT_eq _ _ _ _ (F.D L) _ hs τ₀
  rw [feR_last F par' γ L e r R cn x hM τ₀ htab₀, hA,
    lamD_eq_tabΛ F par' γ L e r R cn x τ₀ hK hQ hS huv]
  ring

/-- **Exactness at a last-clock core**: with a blind remainder (every unassigned atom of the post-pass
state and every other table of the clock reads the two labels equally), the row value IS the core's
eigenvalue difference. -/
theorem feR_eq_lam_last (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (hM : jOf F.par e = k + 1) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (htab₀ : (outAtom (gC F par' γ L e r R cn x k)
        (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) (.inr τ₀)).op =
      canonTab (clip L (tB τ₀)) ((gC F par' γ L e r R cn x k).Atab τ₀))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r R cn x k)
      (regC F par' γ L e r R cn x k) (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r R cn x k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i ∈ S', i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hat : ∀ j, (gC F par' γ L e r R cn x k).asgA j = none →
      dd ((QCRem.zR F par' γ L e r R cn x k).inter.st.atom j).op (labL r.2.2.1) (labL r.2.2.2) = 0)
    (htab : ∀ τ, τ ≠ τ₀ →
      dd (outAtom (gC F par' γ L e r R cn x k)
        (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) (.inr τ)).op (labL r.2.2.1)
        (labL r.2.2.2) = 0) :
    FeR F par' γ L e r R cn x = lamD F par' γ L e r R cn x k τ₀ := by
  have h := feR_sub_lam_last F par' γ L e r R cn x hM τ₀ htab₀ hs hK hQ hS huv
  have hz := stepRest_eq_zero (gC F par' γ L e r R cn x k)
    (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) (labL r.2.2.1) (labL r.2.2.2) τ₀ hat htab
  rw [hz] at h
  linarith

/-- **`Ψ = Φ − Λ` at a last-clock core is the remainder of the last step.** -/
theorem psi_last (T : Bix → Prop) (cn : TabMode) (y : coords e → ℝ) (p : Bix → Frm L) {k : ℕ}
    (hM : jOf F.par e = k + 1) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true)
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e y))
      (QCRem.zR F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y k)
      (regC F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y k)
      (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e y))
      (QCRem.zR F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i ∈ S', i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i) :
    Phi F par' γ L e r T cn y p -
        QCRem.Lam F par' γ L e r
          (datOf (k, (birthsAt (decH r.1) k).get τ₀.1) (labL r.2.2.1) (labL r.2.2.2)) T cn y p =
      stepRest (gC F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y k)
        (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) τ₀ (labL r.2.2.1) (labL r.2.2.2) := by
  rw [lam_eq_lamD]
  exact feR_sub_lam_last F par' γ L e r _ cn y hM τ₀ (htab_of_cn F par' γ L e r _ cn y τ₀ h₀)
    hs hK hQ hS huv

/-- **At a last-clock core the remainder does not read the frames of the last clock** when the other
tables of the clock are canonical: `stepRest` of the copy's step datum is the same for any two providers
that give the same post-pass state at clock `k` (`stepRest_frames`). In particular the frame of the core
itself never enters `Ψ` there. -/
theorem stepRest_last_frames (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (k : ℕ)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (t' : Fin (birthsAt (decH r.1) k).length → Matrix.unitaryGroup (Config L) ℂ)
    (hcn : ∀ τ : TIx L (birthsAt (decH r.1) k), τ ≠ τ₀ →
      cn k ((birthsAt (decH r.1) k).get τ.1) = true) :
    stepRest (gC F par' γ L e r R cn x k) (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) τ₀
        (labL r.2.2.1) (labL r.2.2.2) =
      stepRest (stepDataT (WT F par' γ (ofBox e x)).P (QCRem.zR F par' γ L e r R cn x k)
          (regC F par' γ L e r R cn x k) (birthsAt (decH r.1) k) t')
        (fun τ => cn k ((birthsAt (decH r.1) k).get τ.1)) τ₀ (labL r.2.2.1) (labL r.2.2.2) :=
  stepRest_frames _ _ _ _ _ t' _ τ₀ _ _ hcn

/-- **Blindness of the unassigned atoms from supports**: if the post-pass state satisfies `AtomSupp`, the
labels agree off the block of `τ₀`, and every unassigned old table is blind, then every unassigned atom of
the step is blind. -/
theorem hat_of_supp (R : Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (hsupp : QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r R cn x k).st)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hold : ∀ j, ((QCRem.zR F par' γ L e r R cn x k).st.atom j).IsTable →
      (gC F par' γ L e r R cn x k).asgA j = none →
      dd ((QCRem.zR F par' γ L e r R cn x k).st.atom j).op (labL r.2.2.1) (labL r.2.2.2) = 0) :
    ∀ j, (gC F par' γ L e r R cn x k).asgA j = none →
      dd ((QCRem.zR F par' γ L e r R cn x k).inter.st.atom j).op (labL r.2.2.1) (labL r.2.2.2) = 0 := by
  intro j hj
  by_cases ht : ((QCRem.zR F par' γ L e r R cn x k).st.atom j).IsTable
  · exact hold j ht hj
  · exact unassigned_blind _ hsupp (tB τ₀) j ht ((asgA_none_iff _ _ _ _ _ j).1 hj τ₀) huv

/-! ## 5. The actual local run at a last-clock core: `Fe` IS the core's eigenvalue difference -/

/-- **The frame-free identity.** At a point `x`, for the ACTUAL local run (the run's own rotations and
tables), if the core is born at the last clock before the row's (`jOf = k + 1`), its table `T K T*` is the
canonical table of its assigned sum ((S3): `QUO2aRun.conj_canonTab` for `D_full`), (BS) holds at that step,
the birth matrix is supported on `S'` (`clip L B ⊆ S' ⊆ clip L S`, labels equal on `S'` off the block), and
the remainder of the step is blind, then
`Fe x = λ_za(K_B(x)) − λ_zb(K_B(x))` (`QCRem.lamR` at the run's own provider: `QCRem.lamR_own` identifies it
with the eigenvalues of `QUDRBirth.birthSlice`). -/
theorem fe_eq_lam_last (x : coords e → ℝ) {k : ℕ} (hM : jOf F.par e = k + 1)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (htab₀ : (outAtom (gC F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x k)
        (fun _ => false) (.inr τ₀)).op =
      canonTab (clip L (tB τ₀))
        ((gC F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x k).Atab τ₀))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x k)
      (regC F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x k) (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i ∈ S', i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hat : ∀ j, (gC F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x k).asgA j = none →
      dd ((QCRem.zR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x k).inter.st.atom j).op
        (labL r.2.2.1) (labL r.2.2.2) = 0)
    (htab : ∀ τ, τ ≠ τ₀ →
      dd (outAtom (gC F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x k)
        (fun _ => false) (.inr τ)).op (labL r.2.2.1) (labL r.2.2.2) = 0) :
    QUT1Ref.Fe F par' γ L e r x =
      lamD F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x k τ₀ := by
  rw [← FeR_own]
  exact feR_eq_lam_last F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x hM τ₀ htab₀ hs hK
    hQ hS huv hat htab

end Row

/-! ## 5. The statements from exactness -/

section Exact
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The late core statement where the row value is the block's eigenvalue difference**, at ANY
constants: an M4 block with the card-or-box conjunct and `Fe = eigΛ M.K M.ia M.ib` on `Dr''`. The pair bound
holds with rate `0`; no frame, no budget. -/
theorem lateCoreBox_of_eq {C : I1BRun.Consts} {dstar CQ : ℝ}
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      (∀ d : Fin L, ¬ QPDRL.ChangedFree F par' γ L e n r d) →
      ∃ M : QUDRBirth.CoreM4 F γ e n (Dr'' F par' γ L e n r),
        ((1 ≤ M.m ∧ (M.S.card : ℝ) ≤ CQ * M.m) ∨
          ∃ (ω : Disorder) (k : ℕ) (SB : PP.Iv), M.m = F.par.a (k + 1) ∧
            (SB.len : ℝ) ≤ F.par.G * F.par.a (k + 1) ∧
            M.S ⊆ QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) SB)) ∧
        ∀ y ∈ Dr'' F par' γ L e n r, QUT1Ref.Fe F par' γ L e r.1 y = eigΛ M.K M.ia M.ib y) :
    QUFin.LateCoreBoxStmt F par' γ C dstar CQ := by
  intro L e n r hr h0 hno
  obtain ⟨M, hcb, hz⟩ := h L e n r hr h0 hno
  refine ⟨M, hcb, ?_⟩
  intro x hx y hy _
  show |(QUT1Ref.Fe F par' γ L e r.1 y - eigΛ M.K M.ia M.ib y) -
      (QUT1Ref.Fe F par' γ L e r.1 x - eigΛ M.K M.ia M.ib x)| ≤ _
  have e0 : (QUT1Ref.Fe F par' γ L e r.1 y - eigΛ M.K M.ia M.ib y) -
      (QUT1Ref.Fe F par' γ L e r.1 x - eigΛ M.K M.ia M.ib x) = 0 := by
    rw [hz x hx, hz y hy]
    ring
  rw [e0, abs_zero]
  unfold rho
  exact Finset.sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg C.hbt.1 _)) (abs_nonneg _)

/-- **The late core statement from exactness**, at ANY constants: P3b, an M4 block with the card-or-box
conjunct and the gauge clause at the base point, and `Ψ(y, π y y) = 0` on `Dr''` (the row value of the
gauge run IS the core's table term). Then `Fe = eigΛ M.K` on `Dr''` and the pair bound holds with rate `0`:
no P5, P6, P7, no closure and no budget enter. -/
theorem lateCoreBox_of_exact {Rt : Route F} {Cd : QCRem.CoreFam} {C : I1BRun.Consts}
    {dstar CQ : ℝ} (hg : GaugeStmt F par' γ Rt)
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      (∀ d : Fin L, ¬ QPDRL.ChangedFree F par' γ L e n r d) →
      ∃ M : QUDRBirth.CoreM4 F γ e n (Dr'' F par' γ L e n r),
        ((1 ≤ M.m ∧ (M.S.card : ℝ) ≤ CQ * M.m) ∨
          ∃ (ω : Disorder) (k : ℕ) (SB : PP.Iv), M.m = F.par.a (k + 1) ∧
            (SB.len : ℝ) ≤ F.par.G * F.par.a (k + 1) ∧
            M.S ⊆ QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) SB)) ∧
        ∀ y ∈ Dr'' F par' γ L e n r,
          QCRem.LamRt F par' γ Rt Cd L e n r y (piRt F par' γ Rt L e n r y y) =
              eigΛ M.K M.ia M.ib y ∧
            QCRem.PsiRt F par' γ Rt Cd L e n r y (piRt F par' γ Rt L e n r y y) = 0) :
    QUFin.LateCoreBoxStmt F par' γ C dstar CQ := by
  refine lateCoreBox_of_eq fun L e n r hr h0 hno => ?_
  obtain ⟨M, hcb, hz⟩ := h L e n r hr h0 hno
  refine ⟨M, hcb, fun y hy => ?_⟩
  obtain ⟨h2, h3⟩ := hz y hy
  have h4 : PhiRt F par' γ Rt L e r y (piRt F par' γ Rt L e n r y y) -
      QCRem.LamRt F par' γ Rt Cd L e n r y (piRt F par' γ Rt L e n r y y) = 0 := h3
  rw [based hg hr h0 hy hy, ← h2]
  linarith

/-- **`QCRem.FrozenCorePsiStmt` with zero sums from exactness at the base frames**: the datum in `bix`,
an M4 block with the card-or-box conjunct and the gauge clause, and `Ψ(y, π x x) = 0` on `Dr''`. -/
theorem frozenCorePsi_of_exact {Rt : Route F} {Cd : QCRem.CoreFam} {C : I1BRun.Consts}
    {dstar CQ : ℝ}
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      (∀ d : Fin L, ¬ QPDRL.ChangedFree F par' γ L e n r d) →
      ((Cd L e n r).k, (Cd L e n r).q) ∈ QUGCaRoot.bix F e r ∧
      ∃ M : QUDRBirth.CoreM4 F γ e n (Dr'' F par' γ L e n r),
        ((1 ≤ M.m ∧ (M.S.card : ℝ) ≤ CQ * M.m) ∨
          ∃ (ω : Disorder) (k : ℕ) (SB : PP.Iv), M.m = F.par.a (k + 1) ∧
            (SB.len : ℝ) ≤ F.par.G * F.par.a (k + 1) ∧
            M.S ⊆ QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) SB)) ∧
        (∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
          QCRem.LamRt F par' γ Rt Cd L e n r y (piRt F par' γ Rt L e n r x y) =
            eigΛ M.K M.ia M.ib y) ∧
        ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
          QCRem.PsiRt F par' γ Rt Cd L e n r y (piRt F par' γ Rt L e n r x x) = 0) :
    QCRem.FrozenCorePsiStmt F par' γ Rt Cd C dstar CQ (fun _ _ _ _ _ _ => 0) := by
  intro L e n r hr h0 hno
  obtain ⟨hb, M, hcb, hlam, hz⟩ := h L e n r hr h0 hno
  refine ⟨hb, M, hcb, hlam, fun x hx y hy _ => ?_, fun c _ => ?_⟩
  · rw [hz x hx y hy, hz x hx x hx, sub_self, abs_zero]
    unfold rho
    exact Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg C.hbt.1 _)) (abs_nonneg _)
  · show (∑ _b ∈ Ix F Rt L e r, (0 : ℝ)) ≤ _
    rw [Finset.sum_const_zero]
    exact Real.rpow_nonneg C.hbt.1 _

/-- **`QCRem.SensPsiStmt` with zero weights from exactness** at the frames `π x y` and `π x x`. -/
theorem sensPsi_of_exact {Rt : Route F} {Cd : QCRem.CoreFam}
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      (∀ d : Fin L, ¬ QPDRL.ChangedFree F par' γ L e n r d) →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
        QCRem.PsiRt F par' γ Rt Cd L e n r y (piRt F par' γ Rt L e n r x y) = 0 ∧
          QCRem.PsiRt F par' γ Rt Cd L e n r y (piRt F par' γ Rt L e n r x x) = 0) :
    QCRem.SensPsiStmt F par' γ Rt Cd (fun _ _ _ _ _ _ => 0) := by
  intro L e n r hr h0 hno
  refine ⟨fun _ _ _ _ => le_rfl, fun _ x hx y hy _ => ?_⟩
  obtain ⟨h1, h2⟩ := h L e n r hr h0 hno x hx y hy
  rw [h1, h2, sub_self, abs_zero]
  exact Finset.sum_nonneg fun b _ => by simp

end Exact

end QUCore
