import imbrie.QRD4OChain
import imbrie.QPCyl
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QPD4Wit
import imbrie.QCCert
import imbrie.QCDom
import imbrie.QCIso

/-! # QRD4OCons · the consumers of `prin`/`tests` restated at witnesses of `rowBase''` rows

`QCCert.mem_window_of` reads `Pr.ex`, `Pr.val`, `tests` only at the witnesses of a `rowBase''` row; every consumer
of it (`rowCert_first`, `rowsLate_of_radC`, `mem_dStar_of_witnessC`, `rowsLate_dStarC`, `QRD4.rows_of_lateC`,
`QRD4.rowsLateC_qStar`) is restated with `PrinG` and `TestsG` in place of `PrinLocT1''` and the all-`RowWit`
`tests`; the bodies are the originals. See `QR_D4O_log.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPCyl QPRun QPT1Def

namespace QRD4O
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QPD4 QCCert QCDom QCIso

/-- **The birth tests of the local run at witnesses of `rowBase''` rows** (`QPRLVGate.tests_of`'s conclusion). -/
def TestsG (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
    (j : ℕ), RowWit F par' γ L e r ω H μ j → GoodG F par' γ L e r ω →
    BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e

section Generic
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **`QCCert.mem_window_of` from `PrinG` and `TestsG`.** -/
theorem mem_window_ofG (Pr : PrinG F par' γ) (tests : TestsG F par' γ)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {ω : Disorder}
    (hω : ω ∈ rowBase'' F par' γ L e n r) :
    QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} := by
  have hgood : GoodG F par' γ L e r.1 ω := ⟨n, r, rfl, hω⟩
  obtain ⟨hu, H, μ, hA, hμ, hB, j, hj, hk, hm, i, hi, hg, hlo, hhi, hbk, u, v, -, hoff, hlt, hu1,
    hv1⟩ := hω
  have hW : RowWit F par' γ L e r.1 ω H μ j := ⟨hu, hA, hμ, hB, hj, hk, hm⟩
  have hP : IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i :=
    ⟨hi, hg, hlo, hhi⟩
  obtain ⟨i', hi', hph⟩ := Pr.ex L e n r.1 ω H μ j hW hgood i hP
  have hval := Pr.val L e n r.1 ω H μ j hW hgood i hP u v hoff hu1 hv1 i' hi' hph
  have hi'' : IsPrin'' F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
      (runL F par' γ L e r.1 (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
      (runL F par' γ L e r.1 (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F r.2 i' := by
    refine ⟨hi', ?_⟩
    rw [← hbk]
    unfold bookZ
    rw [hph]
  have hbe := blockEq_ofBox e ω
  have hD : QPT2Moment.sample (coords e) ω ∈ Dr'' F par' γ L e n r := by
    refine ⟨⟨fun y hy => ?_, fun y hy => ?_, tests L e r.1 ω H μ j hW hgood⟩, ⟨i', hi''⟩⟩
    · obtain ⟨e1, e2, e3⟩ := hbe y hy
      have hU := unitBox_blockUnit hu y
      exact ⟨e1 ▸ hU.1, e2 ▸ hU.2.1, e3 ▸ hU.2.2⟩
    · obtain ⟨-, e2, -⟩ := hbe y (resBox_subset_box e hy)
      rw [← e2, ← hm]
      have hμ' : PX.SB.mask (F.n γ) ω = μ := hμ
      simp only [maskQ, Finset.mem_filter, hy, true_and, ← hμ', PX.SB.mask,
        Birth.Stage.hardMask, decide_eq_true_eq]
  refine ⟨hD, ?_⟩
  rw [Fr''_eq_dL hi'', hval, sub_zero]
  exact hlt.le

/-- **`QCCert.rowCert_first` from `PrinG`, `TestsG`.** -/
theorem rowCert_firstG (K : T1Consts) (hK : K.η0 = 1 / 5) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm) (Pr : PrinG F par' γ)
    (tests : TestsG F par' γ)
    (hpre : QPDRL.FirstStmt F par' γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (meas : MeasurableSet
      {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (hr : (rowBase'' F par' γ L e n r).Nonempty) (h0 : jOf F.par e = 0) :
    Nonempty (RowCert (coords e) (rowEv'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) := by
  obtain ⟨R⟩ := firstRow_ae hpre hr h0
  exact QCPair.rowCert_of_free K hK hε0 hε1 hκ hq (Dr'' F par' γ L e n r)
    (fun ω hω => mem_window_ofG Pr tests hω) meas
    (QCPair.FreeRowPair.toRad (QPDRA2.FreeRowAe.toPair R (Dr''_sub F par' γ L e n r))
      (Dr''_sub F par' γ L e n r))

/-- **`QPD4.rowsLate_of_radC` from `PrinG`, `TestsG`.** -/
theorem rowsLate_of_radCG (K : T1Consts) (hK : K.η0 = 1 / 5) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm) (Pr : PrinG F par' γ)
    (tests : TestsG F par' γ)
    (D : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → Set (coords e → ℝ))
    (hwit : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → ∀ ω ∈ rowBaseC'' F par' γ L e n r,
      QPT2Moment.sample (coords e) ω ∈ D L e n r)
    (meas : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → MeasurableSet
      {x | x ∈ D L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (rad : ∀ L e n (r : RowKey''), (rowBaseC'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e (D L e n r) (Fr'' F par' γ L e n r)) ∨
        Nonempty (QCPair.CoreRowRad F γ e n (D L e n r) (Fr'' F par' γ L e n r))) :
    ∀ L e n (r : RowKey''), (rowBaseC'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) := by
  intro L e n r hr h0
  have hwin : ∀ ω ∈ rowBaseC'' F par' γ L e n r, QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ D L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} :=
    fun ω hω => ⟨hwit L e n r h0 ω hω,
      (mem_window_ofG Pr tests (rowBaseC_sub F par' γ L e n r hω)).2⟩
  rcases rad L e n r hr h0 with ⟨⟨R⟩⟩ | ⟨⟨R⟩⟩
  · exact rowCert_of_freeC K hK hε0 hε1 hκ hq _ hwin (meas L e n r h0) R
  · exact rowCert_of_coreC K hK hε0 hε1 _ hwin (meas L e n r h0) R

end Generic

section Wit
variable {F : RuleFam} {par' : I1FRun.Params} {γ C0 θ0 β' : ℝ} {Kc : Count.Consts}

/-- **`QPD4.mem_dStar_of_witnessC` from `PrinG`, `TestsG`.** -/
theorem mem_dStar_of_witnessCG (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (Pr : PrinG F par' γ) (tests : TestsG F par' γ)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (hW : WitAgreeC F par' γ L e n r) {ω : Disorder}
    (hω : ω ∈ rowBaseC'' F par' γ L e n r) :
    QPT2Moment.sample (coords e) ω ∈ QCDom.DStar F par' γ L e n r := by
  refine ⟨(mem_window_ofG Pr tests (rowBaseC_sub F par' γ L e n r hω)).1, fun k hk => ?_⟩
  obtain ⟨j, hsub, hkk, hag⟩ := hW.agree ω hω k hk
  have hu : AJGood.UnitBox ω := hω.1
  exact isoAt_of_agree hkk (liveAll_zR F par' γ L e r.1 _ _ _ k)
    (QCWit.isoAt_param (P := F.Pr γ ω) rfl ((isoAt_canon h hA hu L j).mono hsub)) hag

/-- **`QPD4.rowsLate_dStarC` from `PrinG`, `TestsG`.** -/
theorem rowsLate_dStarCG (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (K : T1Consts) (hK : K.η0 = 1 / 5)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm)
    (Pr : PrinG F par' γ) (tests : TestsG F par' γ)
    (hW : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → WitAgreeC F par' γ L e n r)
    (meas : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → MeasurableSet
      {x | x ∈ QCDom.DStar F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (rad : ∀ L e n (r : RowKey''), (rowBaseC'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e (QCDom.DStar F par' γ L e n r) (Fr'' F par' γ L e n r)) ∨
        Nonempty (QCPair.CoreRowRad F γ e n (QCDom.DStar F par' γ L e n r)
          (Fr'' F par' γ L e n r))) :
    ∀ L e n (r : RowKey''), (rowBaseC'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) :=
  rowsLate_of_radCG K hK hε0 hε1 hκ hq Pr tests (fun L e n r => QCDom.DStar F par' γ L e n r)
    (fun L e n r h0 _ hω => mem_dStar_of_witnessCG h hA Pr tests (hW L e n r h0) hω) meas rad

end Wit

end QRD4O
