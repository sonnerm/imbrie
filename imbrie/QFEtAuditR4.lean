import imbrie.QFEcStart
import imbrie.QFEtStart
import imbrie.QFEtOff
import imbrie.QFEtHp
import imbrie.QFEtCore
import imbrie.QFEtBlind
import imbrie.QFEcAuditR4
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRS4C
import imbrie.QRS4CInv
import imbrie.QUGCbStmt
import imbrie.QUNvRun
import imbrie.QUO2aRun

/-! # QFEtAuditR4 · round four, Type I end of the two-sample engine: the lead's audit (consumer checks)

QA workflow, lead `engtyi` (Fable), audit call of round four. New file; nothing existing is edited. Every
theorem here COMPOSES results of the workers with their consumers; none closes a leaf by itself. Log:
`imbrie/QF_ET_log_r4.md`.

**§1. The start into the leaves of record of the engine** (`QFEcAuditR4.EngInM`, lead `engcore`, decision
D-EC1). `start_of_pref`: the worker's reduction of the start gives `QFEcFrz.Start` at ANY ledger (the start has
no table), in particular at `QFEcPassW.ledCW`. `prefTwoG_diag`: the named hypothesis holds on the diagonal (non-vacuity). `PassM`: the pass part of `EngInM` as a `Prop` of one two-run.
`engInM_of`: repackaging. **`engLeavesM_F3g_of_pref`**: at an `F3g` Type I row, per radial pair of `D ⊆ Dr''`:
constants below `Wt`, a plan whose start budget is `(1 + σp.a, σp.o, σp.p)`, the named two-point hypothesis
`QFEtStart.PrefTwo` at `Wa 0 ≥ 1` and `PassM` give `QFEcAuditR4.EngLeavesM` (`OK`, `StepBase`, `AsgFin` are
theorems there). `engTy_of_leavesM`: `EngLeavesM` gives the frozen statement `QFEtEng.EngTy` at `Wt`.

**§2. The high positive half.** `sampHP_of_leavesM_inv`: `QRS4C.SampHP` from `EngLeavesM` and the inventory
`QFEtStmt.HPInv` (W3 arithmetic `QFEtHp.hpSec`).

**§3. The table half at tables off.** `needTRd_off`: `QFEtEng.NeedTRd` from the frozen engine, `OffAt` at both
samples, the free-scale leaf `QFEtOff.BirthScaleDefect`, `AtomSupp` of the post-pass state of the core's clock
at both samples, a monotone schedule, the floor `m = a_{k+2}` and the reader ledger `QFEtEng.ReaderLedg`
(through `QFEtCore.coreAtS_of`, `QFEtOff.coreDefect_of_scale`, `QFEtBlind.lowBlind_row'`,
`QFEtEng.trSecL_of_reader`). `frozenTR_off`: the consumer's `QRRR.FrozenTR`.

**§4. The row of record.** `mono_F3g` (the schedule of `F3g` is monotone). **`coreDisjunct_R4`**: the
core-row disjunct of `QFTyITop.RadDLeaf` (tables off, own provider, `D*`, `F3g`) at the floor `a_{k+2}` from
ONE frozen engine `EngTy` and the open leaves of this round: `HPInv`, `OffAt` at both samples,
`BirthScaleDefect`, `AtomSupp` at both samples, `ReaderLedg`; every other input is
`QFTyIAudit3.coreDisjunct_R3`'s, verbatim.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.RS QPRun

namespace QFEtAuditR4
open QPT1Price QPRLT1 QPRLK ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QUNv QRD8 QRS4C

/-! ## 1. The start into the leaves of record of the engine -/

section Start
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **The start leaf at any ledger** from the worker's reduction (`QFEtStart.startTy_of_pref`): the canonical
start has no table atom, so the ledger is not read (`QFEcStart.inv_ledger_irrel`). -/
theorem start_of_pref (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) {W ε us : ℝ}
    {S : Finset (coords e)} {φ : coords e → Fin L → ℝ} {σp : Sec} {x y : coords e → ℝ}
    (hW : 1 ≤ W) (hε : 0 ≤ ε) (hoff : ∀ k, k ∉ S → x k = y k)
    (hφ : ∀ c ∈ S, ∀ b : Fin L ⊕ Fin (L + 1), c.1 = QFEtStart.bareC b → ∃ i ∈ bareSites b, φ c i ≤ 0)
    (hpref : QFEtStart.PrefTwo F γ L e r W ε us S φ σp x y)
    (Λ : QFEcFrz.TLedg (frzTwo F par' γ L e r cn p x y) (coords e)) :
    QFEcFrz.Start (frzTwo F par' γ L e r cn p x y) W ε us S φ (fun k => |x k - y k|)
      ⟨1 + σp.a, σp.o, σp.p⟩ Λ := by
  obtain ⟨e0, h0⟩ := QFEtStart.startTy_of_pref F par' γ L e r cn p hW hε hoff hφ hpref
  refine ⟨e0, (QFEcStart.inv_ledger_irrel S φ _ _ (fun j => ?_) _ _ e0).1 h0⟩
  exact QFEtStart.start_not_table (PX.RT.withRq F.bp (F.P γ) (ofBox e x) 0) (F.n γ) (maskL e r)
    (ofBox e x) 0 L (F.plus L) j

end Start

/-- **Truth probe (equal samples): the named hypothesis `QFEtStart.PrefTwoG` holds on the diagonal** with zero
coefficients and zero sectors (non-vacuity only; it does not test the two-point bound). -/
theorem prefTwoG_diag (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (L : ℕ) {W ε us : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) : QFEtStart.PrefTwoG P n μ ω ω o L W ε us S φ dv ⟨0, 0, 0⟩ := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => le_rfl,
    fun _ _ => le_rfl, fun i => ?_, fun i => ?_, fun q => ?_,
    fun _ _ _ => QPS2.env_nonneg hW hε _ _ _ _, fun _ _ _ => QPS2.env_nonneg hW hε _ _ _ _,
    fun _ _ _ => QPS2.env_nonneg hW hε _ _ _ _, fun _ _ s => ?_, fun _ _ s => ?_, fun _ _ s => ?_⟩
  · rw [sub_self, norm_zero]
    exact Finset.sum_nonneg fun _ _ => by rw [zero_mul]
  · rw [sub_self, norm_zero]
    exact Finset.sum_nonneg fun _ _ => by rw [zero_mul]
  · rw [sub_self, norm_zero]
    exact Finset.sum_nonneg fun _ _ => by rw [zero_mul]
  · exact le_of_eq Finset.sum_const_zero
  · exact le_of_eq Finset.sum_const_zero
  · exact le_of_eq Finset.sum_const_zero

section Leaves
variable {L : ℕ}

/-- **The pass part of `QFEcAuditR4.EngInM`** for one two-run: at every clock `j < N`, under the engine's
conclusion below `j` and equal registers at `j`, the named moduli `QFEcMod.Mod` of the pass (lead `engcore`'s
leaf; OPEN). -/
def PassM (T : TwoRun L) (N : ℕ) (Wa Wz : ℕ → ℝ) (ε us : ℝ) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) : Prop :=
  ∀ (ok : T.OK N) (j : ℕ) (hj : j < N),
    QFEcPassW.EngOutW T j Wa Wz ε us S φ dv pl (QFEcPassW.ledCW T Wz ε us φ) →
    (T.rB j).F = (T.rA j).F →
    ∃ W1 θ Γ : ℝ, QFEcMod.Mod T.hm (ok.okA j hj) (ok.okB j hj) (ok.neA j hj) (ok.neB j hj)
      (T.πA j) (T.πB j) (Wa j) W1 (Wz j) ε us θ Γ S φ dv (pl.σ j) (pl.σP j)
      (QFEcPassW.ledAW T Wz ε us φ j)

/-- Repackaging: the fields of `QFEcAuditR4.EngInM`. -/
theorem engInM_of {T : TwoRun L} {N : ℕ} {Wa Wz : ℕ → ℝ} {ε us : ℝ} {κ : Type} {S : Finset κ}
    {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {pl : SPlan} (ok : T.OK N) (har : pl.Step N)
    (hWs : ∀ j, j < N → 0 ≤ Wz j ∧ Wz j ≤ Wa (j + 1))
    (hst : QFEcFrz.Start T (Wa 0) ε us S φ dv (pl.σ 0) (QFEcPassW.ledCW T Wz ε us φ))
    (hp : PassM T N Wa Wz ε us S φ dv pl)
    (hf : ∀ j, j < N → QFEcFrz.StepBase T j ∧
      QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)) :
    QFEcAuditR4.EngInM T N Wa Wz ε us S φ dv pl :=
  ⟨ok, har, hWs, hst, fun j hj => hp ok j hj, hf⟩

end Leaves

section LeavesF3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The leaves of record of the engine (`QFEcAuditR4.EngLeavesM`) at an `F3g` Type I row**, from what is
open per radial pair of `D ⊆ Dr''`: constants `Wa j`, `Wz j ≤ Wt` with `0 ≤ Wz j ≤ Wa (j+1)` and `1 ≤ Wa 0`,
the named two-point hypothesis `QFEtStart.PrefTwo` on the prefix terms at `Wa 0` and `σp`, a plan with start
budget `(1 + σp.a, σp.o, σp.p)` and its step arithmetic, and the pass moduli `PassM`. `OK` is
`QFTyIFacts.frzTwo_ok_F3g`, `StepBase` is `QFEtEng.stepBase_frzTwo`, `AsgFin` is `QFEcFrzAsg.asgFin_frzTwo`
(on Astra's `fibre_finite`). -/
theorem engLeavesM_F3g_of_pref {P : DisorderLaw} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)}
    (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (T : Bix → Prop) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode)
    (Wa Wz : (coords e → ℝ) → (coords e → ℝ) → ℕ → ℝ) {Wt ε us : ℝ} (φ : coords e → Fin L → ℝ)
    (σp : Sec) (hε : 0 ≤ ε)
    (hφ : ∀ c ∈ S, ∀ b : Fin L ⊕ Fin (L + 1), c.1 = QFEtStart.bareC b → ∃ i ∈ bareSites b, φ c i ≤ 0)
    (hleaf : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      (∀ j, j ≤ jOf (QXFinal3.F3g Crec P QUConst.qStar).par e → Wa x (dil S u x) j ≤ Wt) ∧
      (∀ j, j < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e → Wz x (dil S u x) j ≤ Wt) ∧
      1 ≤ Wa x (dil S u x) 0 ∧
      QFEtStart.PrefTwo (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 (Wa x (dil S u x) 0) ε us S φ σp
        x (dil S u x) ∧
      ∃ pl : SPlan, pl.σ 0 = ⟨1 + σp.a, σp.o, σp.p⟩ ∧
        pl.Step (jOf (QXFinal3.F3g Crec P QUConst.qStar).par e) ∧
        (∀ j, j < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
          0 ≤ Wz x (dil S u x) j ∧ Wz x (dil S u x) j ≤ Wa x (dil S u x) (j + 1)) ∧
        PassM (frzTwo (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 cn
            (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T Rx cn x x)
            x (dil S u x))
          (jOf (QXFinal3.F3g Crec P QUConst.qStar).par e) (Wa x (dil S u x)) (Wz x (dil S u x)) ε us S φ
          (fun k => |x k - dil S u x k|) pl) :
    QFEcAuditR4.EngLeavesM
      (QPFRow.rowI (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) cn
      (QFEtEng.PrD D S) S
      (fun x => piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T Rx cn x x)
      Wa Wz Wt ε us φ := by
  rintro x y ⟨hx, u, hu, rfl, hux⟩
  obtain ⟨hWa, hWz, hW0, hpref, pl, hσ0, har, hWs, hp⟩ := hleaf x hx u hu hux
  have hst := start_of_pref (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 cn
    (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T Rx cn x x) hW0 hε
    (fun k hk => by simp [dil, hk]) hφ hpref
    (QFEcPassW.ledCW (frzTwo (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 cn
      (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T Rx cn x x) x (dil S u x))
      (Wz x (dil S u x)) ε us φ)
  rw [← hσ0] at hst
  exact ⟨hWa, hWz, pl, engInM_of (QFTyIFacts.frzTwo_ok_F3g hγ hne (hD hx) (hD hux) cn _) har hWs hst hp
    fun j _ => ⟨QFEtEng.stepBase_frzTwo n r cn _ x _ j,
      QFEcFrzAsg.asgFin_frzTwo (QUDRFin.legal_F3g P QUConst.qStar hγ) cn _ x _ j⟩⟩

end LeavesF3g

section Ends
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **The frozen statement at a Type I row from the leaves of record** (`QFEcAuditR4.eng_of_leavesM`). -/
theorem engTy_of_leavesM (n : ℕ) (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode)
    (Wa Wz : (coords e → ℝ) → (coords e → ℝ) → ℕ → ℝ) {Wt ε us : ℝ} {φ : coords e → Fin L → ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    (h : QFEcAuditR4.EngLeavesM (QPFRow.rowI F par' γ L e n r) cn (QFEtEng.PrD D S) S
      (fun x => piM F par' γ L e r.1 T Rx cn x x) Wa Wz Wt ε us φ) :
    QFEtEng.EngTy F par' γ L e n r T D S Rx cn Wt ε us φ :=
  QFEcAuditR4.eng_of_leavesM hε hε1 hus h

/-! ## 2. The high positive half -/

/-- **`SampHP` from the leaves of record of the engine and the per-grade inventory `HPInv`** (W3 arithmetic
`QFEtHp.hpSec`; `QFEcFrzChk.sampHP_of_eng`). -/
theorem sampHP_of_leavesM_inv (n : ℕ) (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (βF : coords e → ℝ)
    (Wa Wz : (coords e → ℝ) → (coords e → ℝ) → ℕ → ℝ)
    {W ε us A C : ℝ} {φ : coords e → Fin L → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hus : 0 ≤ us) (hA : 0 ≤ A) (hC : 0 ≤ C) (hq : C * ε ^ us < 1)
    (heng : QFEcAuditR4.EngLeavesM (QPFRow.rowI F par' γ L e n r) cn (QFEtEng.PrD D S) S
      (fun x => piM F par' γ L e r.1 T Rx cn x x) Wa Wz W ε us φ)
    (hinv : QFEtStmt.HPInv F par' γ L e r.1 T D S Rx cn m A C)
    (har : ∀ c ∈ S, 2 * W * A * (C * ε ^ us) ^ m / (1 - C * ε ^ us) ≤ βF c) :
    QRS4C.SampHP F par' γ L e r.1 T D S Rx cn m βF :=
  QFEtHp.sampHP_of_eng_inv n r T D S Rx cn m βF hW hε hε1 hus hA hC hq
    (engTy_of_leavesM n r T D S Rx cn Wa Wz hε hε1 hus heng) hinv har

/-! ## 3. The table half at tables off -/

/-- **The table need (defect form) at tables off, own provider**, from the frozen engine and the open leaves
of the round: `OffAt` at both samples of every pair, the free-scale leaf `BirthScaleDefect` (rate `b`),
`AtomSupp` of the post-pass state of the core's clock at both samples, a monotone schedule, and the reader
ledger (rate `βT`), at the floor `a_{k+2}`. -/
theorem needTRd_off (n : ℕ) (r : RowKey'') (hD : QPGauge.Canon (F.D L)) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (S : Finset (coords e)) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    {W ε us : ℝ} {φ : coords e → Fin L → ℝ} {b βT βFT : coords e → ℝ}
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b' ∈ birthsAt (decH r.1.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b'.2.1))
    {S' : Finset (Fin L)} (hQ : clip L (tB τ₀) ⊆ S')
    (hS : S' ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hx : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QFEtOff.OffAt F par' γ L e r.1 (piM F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x x)
        (fun _ _ => false) x τ₀ S')
    (hy : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QFEtOff.OffAt F par' γ L e r.1 (piM F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x x)
        (fun _ _ => false) (dil S u x) τ₀ S')
    (hsc : QFEtOff.BirthScaleDefect F par' γ L e r.1 T D S (fun _ _ => false) τ₀ b)
    (hsupp : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ z : coords e → ℝ, (z = x ∨ z = dil S u x) →
      QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r.1
        (frzProv (piM F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x x))
        (fun _ _ => false) z k).st)
    (hmono : Monotone (F.P γ).a)
    (heng : QFEtEng.EngTy F par' γ L e n r T D S (ownAt F γ L e) (fun _ _ => false) W ε us φ)
    (hread : QFEtEng.ReaderLedg F par' γ L e r.1 T D S (ownAt F γ L e) (fun _ _ => false) τ₀
      W ε us φ βT)
    (hsum : ∀ c ∈ S, 4 * b c + βT c ≤ βFT c) :
    QFEtEng.NeedTRd F par' γ L e r.1 T D S (ownAt F γ L e) (fun _ _ => false) τ₀
      ((F.P γ).a (k + 2)) βFT :=
  QFEtEng.needTRd_of_eng n r T D S _ _ τ₀ _ heng
    (QFEtCore.coreAtS_of r.1 T D S _ _ hk τ₀ hlast)
    (QFEtOff.coreDefect_of_scale F par' γ L e r.1 hD T D S _ hk τ₀ rfl hlast hQ hS huv hx hy hsc)
    (QFEtEng.trSecL_of_reader r.1 T D S _ _ τ₀ _
      (QFEtBlind.lowBlind_row' r.1 T D S _ _ _ hk τ₀ huv hsupp hmono rfl) hread)
    hsum

/-- **The consumer's `FrozenTR` at tables off** (constant floor `a_{k+2}`), from the same inputs. -/
theorem frozenTR_off (n : ℕ) (r : RowKey'') (hD : QPGauge.Canon (F.D L)) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (S : Finset (coords e)) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    {W ε us : ℝ} {φ : coords e → Fin L → ℝ} {b βT βFT : coords e → ℝ}
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b' ∈ birthsAt (decH r.1.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b'.2.1))
    {S' : Finset (Fin L)} (hQ : clip L (tB τ₀) ⊆ S')
    (hS : S' ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hx : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QFEtOff.OffAt F par' γ L e r.1 (piM F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x x)
        (fun _ _ => false) x τ₀ S')
    (hy : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QFEtOff.OffAt F par' γ L e r.1 (piM F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x x)
        (fun _ _ => false) (dil S u x) τ₀ S')
    (hsc : QFEtOff.BirthScaleDefect F par' γ L e r.1 T D S (fun _ _ => false) τ₀ b)
    (hsupp : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ z : coords e → ℝ, (z = x ∨ z = dil S u x) →
      QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r.1
        (frzProv (piM F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x x))
        (fun _ _ => false) z k).st)
    (hmono : Monotone (F.P γ).a)
    (heng : QFEtEng.EngTy F par' γ L e n r T D S (ownAt F γ L e) (fun _ _ => false) W ε us φ)
    (hread : QFEtEng.ReaderLedg F par' γ L e r.1 T D S (ownAt F γ L e) (fun _ _ => false) τ₀
      W ε us φ βT)
    (hsum : ∀ c ∈ S, 4 * b c + βT c ≤ βFT c) :
    QRRR.FrozenTR F par' γ L e r.1 T D S (ownAt F γ L e) (fun _ _ => false) τ₀
      (fun _ => (F.P γ).a (k + 2)) βFT :=
  QFEtEng.frozenTR_of_needD T D S _ _ τ₀ _ βFT
    (needTRd_off n r hD T D S hk τ₀ hlast hQ hS huv hx hy hsc hsupp hmono heng hread hsum)

end Ends

/-! ## 4. The row of record -/

section Core
open QUGCbStmt
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The schedule of `F3g` is monotone** (`P.Valid.a_mono` of the legal run). -/
theorem mono_F3g {P : DisorderLaw} {γ : ℝ} (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) :
    Monotone ((QXFinal3.F3g Crec P QUConst.qStar).P γ).a :=
  (QUDRFin.legal_F3g P QUConst.qStar hγ).valid.a_mono.monotone

/-- **THE ROW OF RECORD AFTER ROUND FOUR (tables off, own provider, `D*`, `F3g`, floor `a_{k+2}`).**
The core-row disjunct of `QFTyITop.RadDLeaf` from ONE frozen engine `EngTy` (constants `We εe ue`, profile
`φe`) and the open leaves of this round:
* `hinvHP : QFEtStmt.HPInv … A C` with `hq`, `harHP` (the high positive half);
* `hx`, `hy : QFEtOff.OffAt` at both samples, `hsc : QFEtOff.BirthScaleDefect … b`,
  `hsupp : AtomSupp` of the post-pass state of the core's clock at both samples,
  `hread : QFEtEng.ReaderLedg … βT`, `hsum : 4 b + βT ≤ βFT` (the table half).
Every other input is `QFTyIAudit3.coreDisjunct_R3`'s, verbatim (with `m := a_{k+2}`). -/
theorem coreDisjunct_R4 {P : DisorderLaw} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hneC : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hs : QFTyIR3.StripNeedC Crec P)
    (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))
    (T : Bix → Prop) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (βF β₁ b βT βFT β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hTT : ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q'))
    (hlam : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k τ₀)
    -- the frozen engine (one statement for both halves)
    {We εe ue A C : ℝ} {φe : coords e → Fin L → ℝ} (hWe : 0 ≤ We) (hεe : 0 ≤ εe) (hεe1 : εe ≤ 1)
    (hue : 0 ≤ ue)
    (heng : QFEtEng.EngTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) We εe ue φe)
    -- the high positive half: the inventory
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hq : C * εe ^ ue < 1)
    (hinvHP : QFEtStmt.HPInv (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false)
      (((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2)) A C)
    (harHP : ∀ c ∈ M.S, 2 * We * A * (C * εe ^ ue) ^ (((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2)) /
      (1 - C * εe ^ ue) ≤ βF c)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    -- the table half: the open leaves of the round
    (hlast : ∀ k', k < k' → k' < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
      ∀ b' ∈ birthsAt (decH r.1.1) k', Disjoint (clip L (tB τ₀)) (clip L b'.2.1))
    {S' : Finset (Fin L)} (hQ : clip L (tB τ₀) ⊆ S')
    (hS : S' ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (hx : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ,
      0 < u → dil M.S u x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      QFEtOff.OffAt (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) x x)
        (fun _ _ => false) x τ₀ S')
    (hy : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ,
      0 < u → dil M.S u x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      QFEtOff.OffAt (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) x x)
        (fun _ _ => false) (dil M.S u x) τ₀ S')
    (hsc : QFEtOff.BirthScaleDefect (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (fun _ _ => false) τ₀ b)
    (hsupp : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ,
      0 < u → dil M.S u x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      ∀ z : coords e → ℝ, (z = x ∨ z = dil M.S u x) →
      QUT1Ref.AtomSupp (QCRem.zR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (frzProv (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) x x))
        (fun _ _ => false) z k).st)
    (hread : QFEtEng.ReaderLedg (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ We εe ue φe βT)
    (hsum : ∀ c ∈ M.S, 4 * b c + βT c ≤ βFT c)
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
  QFEtEng.coreDisjunct_R3_eng hγ hneC hs M T τ₀ (((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2))
    βF β₁ (fun c => 4 * b c) βT βFT β₂ hW hε hk huv hBS huv' hTT hlam hWe hεe heng
    (QFEtHp.hpSec _ _ γ L e r.1 T _ M.S _ _ _ We εe ue 0 A C φe βF hWe hεe hεe1 hue hA hC hq hinvHP
      harHP)
    hinv hd hend hprod hclos heng
    (QFEtCore.coreAtS_of r.1 T _ M.S _ _ hk τ₀ hlast)
    (QFEtOff.coreDefect_of_scale _ _ γ L e r.1 (QFEtOff.canon_F3g Crec P QUConst.qStar L) T _ M.S _ hk τ₀
      rfl hlast hQ hS huv hx hy hsc)
    (QFEtEng.trSecL_of_reader r.1 T _ M.S _ _ τ₀ _
      (QFEtBlind.lowBlind_row' r.1 T _ M.S _ _ _ hk τ₀ huv hsupp (mono_F3g hγ) rfl) hread)
    hsum hlamS hwL hprod₂ hclos₂ β_nonneg budget

end Core

end QFEtAuditR4
