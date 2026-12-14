import imbrie.QPD4Wit
import imbrie.QPCyl
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QPRLKRow
import imbrie.QCIso

/-! # QPD4Price · D4 repair, price chain on the canonical row base (rows, `D*`, later-clock certificates)

REPAIR (labelled; nothing existing is changed). Copies, with `rowBase''` replaced by `rowBaseC''`:

* `rowEvC''` (= `cylHull (box e) (rowBaseC'' …)`), `mem_window_ofC` (from `QCCert.mem_window_of` and
  `rowBaseC_sub`);
* `rowCert_of_freeC`, `rowCert_of_coreC` (`QCPair.rowCert_of_free/core`: their CONCLUSION and window
  hypothesis name `rowBase''`/`rowEv''`, so they do not apply as they stand; the copies are the same proof);
* `rowsLate_of_radC` (`QCCert.rowsLate_of_rad`);
* `mem_dStar_of_witnessC` (`QCDom.mem_dStar_of_witness`, with `WitAgreeC`), `hwin_dStarC`, `rowsLate_dStarC`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open MeasureTheory
open ImbrieModel PX QPCyl QPRun QPT1Def

namespace QPD4
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QCIso

/-- **REPAIR. The canonical row event.** -/
def rowEvC'' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : Set Disorder :=
  cylHull (CD.box e) (rowBaseC'' F par' γ L e n r)

theorem rowEvC_sub (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : rowEvC'' F par' γ L e n r ⊆ rowEv'' F par' γ L e n r :=
  cylHull_subset (cylHull_depOn _ _) ((rowBaseC_sub F par' γ L e n r).trans (subset_cylHull _ _))

section Generic
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **Canonical witnesses lie in the local window over `Dr''`** (`QCCert.mem_window_of`). -/
theorem mem_window_ofC (Pr : PrinLocT1'' F par' γ)
    (tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {ω : Disorder}
    (hω : ω ∈ rowBaseC'' F par' γ L e n r) :
    QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} :=
  QCCert.mem_window_of Pr tests (rowBaseC_sub F par' γ L e n r hω)

/-- **Certificate of a pure-core canonical row on `D`** (`QCPair.rowCert_of_core`). -/
theorem rowCert_of_coreC (K : T1Consts) (hK : K.η0 = 1 / 5) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (D : Set (coords e → ℝ))
    (hwin : ∀ ω ∈ rowBaseC'' F par' γ L e n r, QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ D ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (meas : MeasurableSet {x | x ∈ D ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (R : QCPair.CoreRowRad F γ e n D (Fr'' F par' γ L e n r)) :
    Nonempty (RowCert (coords e) (rowEvC'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) := by
  refine ⟨⟨R.S, R.S_ne, D, Fr'' F par' γ L e n r, R.expands_slope K hK hε0 hε1, meas, ?_⟩⟩
  rintro ω' ⟨ω, hω, hbe⟩
  have hw := hwin ω hω
  rw [sample_congr hbe] at hw
  exact hw

/-- **Certificate of a free-label canonical row on `D`** (`QCPair.rowCert_of_free`). -/
theorem rowCert_of_freeC (K : T1Consts) (hK : K.η0 = 1 / 5) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (D : Set (coords e → ℝ))
    (hwin : ∀ ω ∈ rowBaseC'' F par' γ L e n r, QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ D ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (meas : MeasurableSet {x | x ∈ D ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (R : QCPair.FreeRowRad e D (Fr'' F par' γ L e n r)) :
    Nonempty (RowCert (coords e) (rowEvC'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) := by
  refine ⟨⟨{R.k₀}, Finset.singleton_nonempty _, D, Fr'' F par' γ L e n r,
    R.expands_slope K hK hε0 hε1 hκ hq, meas, ?_⟩⟩
  rintro ω' ⟨ω, hω, hbe⟩
  have hw := hwin ω hω
  rw [sample_congr hbe] at hw
  exact hw

/-- **Later-clock certificates of canonical rows from radial row data on arbitrary domains**
(`QCCert.rowsLate_of_rad`; the witnesses are the canonical ones). -/
theorem rowsLate_of_radC (K : T1Consts) (hK : K.η0 = 1 / 5) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm) (Pr : PrinLocT1'' F par' γ)
    (tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e)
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
    fun ω hω => ⟨hwit L e n r h0 ω hω, (mem_window_ofC Pr tests hω).2⟩
  rcases rad L e n r hr h0 with ⟨⟨R⟩⟩ | ⟨⟨R⟩⟩
  · exact rowCert_of_freeC K hK hε0 hε1 hκ hq _ hwin (meas L e n r h0) R
  · exact rowCert_of_coreC K hK hε0 hε1 _ hwin (meas L e n r h0) R

end Generic

section Wit
variable {F : RuleFam} {par' : I1FRun.Params} {γ C0 θ0 β' : ℝ} {Kc : Count.Consts}

/-- **The coordinates of every canonical witness lie in `D*`** (`QCDom.mem_dStar_of_witness`). -/
theorem mem_dStar_of_witnessC (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (Pr : PrinLocT1'' F par' γ)
    (tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (hW : WitAgreeC F par' γ L e n r) {ω : Disorder}
    (hω : ω ∈ rowBaseC'' F par' γ L e n r) :
    QPT2Moment.sample (coords e) ω ∈ QCDom.DStar F par' γ L e n r := by
  refine ⟨(mem_window_ofC Pr tests hω).1, fun k hk => ?_⟩
  obtain ⟨j, hsub, hkk, hag⟩ := hW.agree ω hω k hk
  have hu : AJGood.UnitBox ω := hω.1
  exact isoAt_of_agree hkk (liveAll_zR F par' γ L e r.1 _ _ _ k)
    (QCWit.isoAt_param (P := F.Pr γ ω) rfl ((isoAt_canon h hA hu L j).mono hsub)) hag

/-- **Canonical witnesses lie in the window over `D*`** (`QCDom.hwin_dStar`). -/
theorem hwin_dStarC (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (Pr : PrinLocT1'' F par' γ)
    (tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (hW : WitAgreeC F par' γ L e n r) :
    ∀ ω ∈ rowBaseC'' F par' γ L e n r, QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ QCDom.DStar F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} :=
  fun _ hω => ⟨mem_dStar_of_witnessC h hA Pr tests hW hω, (mem_window_ofC Pr tests hω).2⟩

/-- **Later-clock certificates of canonical rows on `D*`** (`QCDom.rowsLate_dStar`). -/
theorem rowsLate_dStarC (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (K : T1Consts) (hK : K.η0 = 1 / 5)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm)
    (Pr : PrinLocT1'' F par' γ)
    (tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e)
    (hW : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → WitAgreeC F par' γ L e n r)
    (meas : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → MeasurableSet
      {x | x ∈ QCDom.DStar F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (rad : ∀ L e n (r : RowKey''), (rowBaseC'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e (QCDom.DStar F par' γ L e n r) (Fr'' F par' γ L e n r)) ∨
        Nonempty (QCPair.CoreRowRad F γ e n (QCDom.DStar F par' γ L e n r)
          (Fr'' F par' γ L e n r))) :
    ∀ L e n (r : RowKey''), (rowBaseC'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) :=
  rowsLate_of_radC K hK hε0 hε1 hκ hq Pr tests (fun L e n r => QCDom.DStar F par' γ L e n r)
    (fun L e n r h0 _ hω => mem_dStar_of_witnessC h hA Pr tests (hW L e n r h0) hω) meas rad

end Wit

end QPD4
