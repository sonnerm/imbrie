import imbrie.QUZjGate
import imbrie.QULiRun
import imbrie.QUZcWit
import imbrie.QUZiIv
import imbrie.QUZiPass
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QLRun
import imbrie.QUZcClock

/-! # QUZjIv · `iv (k+1)` at a row witness in zone form, and the joint induction (block `QUZj`, items 4, 5)

Log `imbrie/QU_ZJ_log.md` §§4, 5.

* `zinv_fWp`: the witness's formal state after the pass carries the zone invariant at every zone (exact:
  QULe's `suppF_gpassF`);
* **`iv_rowZ`** (item 4): `iv (k+1)` from `iv k` at a row witness, QUZi's `ivStepZ` at the row:
  the witness's clock (`QULi.WClock`, exact), the LOCAL clock in zone form (`LClockZ`: `PassCZ`,
  `InterOK`s, `StepRestZ` with `AsgStZ` and `ZInv` of both local intermediate states), the window, the
  margin. The RLV step is `QUZ.C.stepSt2Z_rlvT1`;
* **`ivmidZ_row`** (item 5, generic shape): QULi's `ivmid_row2` with the local clocks in zone form. Order
  `pass k → mid k → clock k → iv (k+1)`; the local pass and the rest of the local clock are producers
  (`hlp`, `hlr`) fed with the induction state below `k`, exactly as in QULi. Output: `iv` at every clock
  `≤ j + 1`, `mid` and the local zone clocks below `j + 1`; with the witness's clocks this is
  `QUZ.C.TwoRunsZ`-ready (`twoRunsZ_row`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1WRun QPRun QPT1Def QPT1Price QPRLT1
  QLRun QUZ

variable {L : ℕ} {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The witness's formal state after the pass of clock `k` carries the zone invariant at every zone.** -/
theorem zinv_fWp {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ)
    (Z : Finset (Fin L)) :
    QUSv.ZInv Z (I1JPass.gpassF (F.Pr γ ω) (QULi.fW F γ L ω μ H k)).st := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, hS, hP, -⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  have h1 := (QULe.suppF_run hA hS hP (GF.startM_fstartY hY 0 L (F.plus L))
    (GF.startS_fstartY hY 0 L (F.plus L)) k).1
  have h2 := QULe.suppF_gpassF (WT F par' γ ω).P h1
  exact QUSv.ZInv.of_exact h2.s h2.ts Z

/-- **Item 4: `iv (k+1)` at a row witness in zone form** (`ivStepZ` at the row witness; the local clock is
`LClockZ`, the witness side is exact). -/
theorem iv_rowZ {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {K Km Zy Zf Zq Zq' : ℕ → Finset (Fin L)} (hKQ : ∀ k, Km k ⊆ clip L (Qiv e)) (hmK : ∀ k, Km k ⊆ K k)
    (hKm : ∀ k, K (k + 1) ⊆ Km k) {k : ℕ} (hk : k < j + 1)
    (hmg : QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hw : QULi.WClock F par' γ L ω μ H K Km k) (hl : LClockZ F par' γ L e r ω K Km Zy Zf Zq Zq' k)
    (hrq : QULi.RqAt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (Km k) (K k) (QULi.fW F γ L ω μ H k)
      (QULi.fL F γ L e r ω k))
    (hiv : LocEq (K k) (QULi.fW F γ L ω μ H k) (QULi.fL F γ L e r ω k)) :
    LocEq (K (k + 1)) (QULi.fW F γ L ω μ H (k + 1)) (QULi.fL F γ L e r ω (k + 1)) :=
  ivStepZ (P := F.Pr γ ω) (P' := F.Pr γ (QPLR.wL e ω)) (D := F.D L) (a := (FPar.ofReg F.par).a)
    (Z0 := FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
    (Z0' := FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
    (x0 := CC.empty) (H := H) (H' := decH r.1) (Q := Qiv e) K Km k (hKQ k) (hmK k) (hKm k)
    (fun _ hK' => QULi.trips_nearN (QULi.hist_wit hW) hk hK')
    (QULi.cellsN (QULi.hist_wit hW) _ _ (by omega)) (QULi.a0_wit hW) (QULi.a0_loc hW)
    (QULi.sameMeta_Pr F γ ω (QPLR.wL e ω))
    ⟨hw.interF, hl.interF⟩ ⟨hw.pass.nearF, hl.pass.nearF⟩
    ⟨QULi.sameVal_Pr F γ ω (QPLR.wL e ω), zinv_fW hL hW k Finset.univ, hl.pass.val.z',
      Finset.subset_univ _, hl.pass.val.hK', hw.pass.val.clos', hl.pass.val.clos', hrq⟩
    (QUZ.C.stepSt2Z_rlvT1 hW hk hmg (zinv_fWp hL hW k Finset.univ) hl.rest.z' (Finset.subset_univ _)
      hl.rest.hV' (QUZ.C.AsgStZ.of_R hw.st') hl.rest.st') hiv

/-- The local pass in zone form at clock `k` (the field `pass` of `LClockZ`). -/
abbrev LPassZ (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (K Km Zy Zf : ℕ → Finset (Fin L)) (k : ℕ) : Prop :=
  QUZ.C.PassCZ par' (WT F par' γ (QPLR.wL e ω)) (K k) (Km k) (Zy k) (Zf k)
    (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k)
    (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k)

/-- **Item 5 (generic shape): the joint strong induction in zone form** (QULi's `ivmid_row2` with
`LClockZ`, `PassCZ`, `mid_passZ`, `iv_rowZ`): order `pass k → mid k → clock k → iv (k+1)`. -/
theorem ivmidZ_row {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {K Km Zy Zf Zq Zq' : ℕ → Finset (Fin L)} (hKQ : ∀ k, Km k ⊆ clip L (Qiv e)) (hmK : ∀ k, Km k ⊆ K k)
    (hKm : ∀ k, K (k + 1) ⊆ Km k)
    (hmg : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hw : ∀ k < j + 1, QULi.WClock F par' γ L ω μ H K Km k)
    (hlp : ∀ k < j + 1, (∀ k' < k, LClockZ F par' γ L e r ω K Km Zy Zf Zq Zq' k') →
      (∀ k' ≤ k, LocEq (K k') (QULi.fW F γ L ω μ H k') (QULi.fL F γ L e r ω k')) →
      (∀ k' < k, LocEq (Km k') (I1JPass.gpassF (F.Pr γ ω) (QULi.fW F γ L ω μ H k'))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (QULi.fL F γ L e r ω k'))) →
      LPassZ F par' γ L e r ω K Km Zy Zf k)
    (hlr : ∀ k < j + 1, (∀ k' < k, LClockZ F par' γ L e r ω K Km Zy Zf Zq Zq' k') →
      LPassZ F par' γ L e r ω K Km Zy Zf k →
      (∀ k' ≤ k, LocEq (K k') (QULi.fW F γ L ω μ H k') (QULi.fL F γ L e r ω k')) →
      (∀ k' ≤ k, LocEq (Km k') (I1JPass.gpassF (F.Pr γ ω) (QULi.fW F γ L ω μ H k'))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (QULi.fL F γ L e r ω k'))) →
      LClockZ F par' γ L e r ω K Km Zy Zf Zq Zq' k)
    (hrq : ∀ k < j + 1, QULi.RqAt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (Km k) (K k)
      (QULi.fW F γ L ω μ H k) (QULi.fL F γ L e r ω k))
    (h0 : LocEq (K 0) (QULi.fW F γ L ω μ H 0) (QULi.fL F γ L e r ω 0)) :
    (∀ k ≤ j + 1, LocEq (K k) (QULi.fW F γ L ω μ H k) (QULi.fL F γ L e r ω k)) ∧
      (∀ k < j + 1, LocEq (Km k) (I1JPass.gpassF (F.Pr γ ω) (QULi.fW F γ L ω μ H k))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (QULi.fL F γ L e r ω k))) ∧
      (∀ k < j + 1, LClockZ F par' γ L e r ω K Km Zy Zf Zq Zq' k) := by
  have key : ∀ n, n ≤ j + 1 →
      (∀ k ≤ n, LocEq (K k) (QULi.fW F γ L ω μ H k) (QULi.fL F γ L e r ω k)) ∧
      (∀ k < n, LocEq (Km k) (I1JPass.gpassF (F.Pr γ ω) (QULi.fW F γ L ω μ H k))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (QULi.fL F γ L e r ω k))) ∧
      (∀ k < n, LClockZ F par' γ L e r ω K Km Zy Zf Zq Zq' k) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun k hk => ?_, fun k hk => absurd hk (Nat.not_lt_zero _),
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      obtain rfl : k = 0 := by omega
      exact h0
    | succ n ih =>
      intro hn
      obtain ⟨hiv, hmid, hlc⟩ := ih (by omega)
      have hn' : n < j + 1 := by omega
      have lpn := hlp n hn' hlc hiv hmid
      have midn := mid_passZ hL hW hmK (hw n hn').pass lpn (hrq n hn') (hiv n le_rfl)
      have hmid' : ∀ k ≤ n, LocEq (Km k) (I1JPass.gpassF (F.Pr γ ω) (QULi.fW F γ L ω μ H k))
          (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (QULi.fL F γ L e r ω k)) := by
        intro k hk
        rcases Nat.lt_or_ge k n with h | h
        · exact hmid k h
        · obtain rfl : k = n := by omega
          exact midn
      have lcn := hlr n hn' hlc lpn hiv hmid'
      have ivn := iv_rowZ hL hW hKQ hmK hKm hn' (hmg n hn') (hw n hn') lcn (hrq n hn') (hiv n le_rfl)
      refine ⟨fun k hk => ?_, fun k hk => hmid' k (by omega), fun k hk => ?_⟩
      · rcases Nat.lt_or_ge k (n + 1) with h | h
        · exact hiv k (by omega)
        · obtain rfl : k = n + 1 := by omega
          exact ivn
      · rcases Nat.lt_or_ge k n with h | h
        · exact hlc k h
        · obtain rfl : k = n := by omega
          exact lcn
  exact key (j + 1) le_rfl

end QUZi
