import imbrie.QPRun
import imbrie.QPRaise
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QPRLKRow
import imbrie.I1OpRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QCRem
import imbrie.QCIso
import imbrie.QCWit
import imbrie.QCCert

/-! # QCDom · the row domain `D*` (task T3, route C form): isolation of the own run at the tested births

* `testedAt F γ L e r k`: the tested births (`QUO2a.Tst`: box inside `Q`) of the local history at clock `k`.
* `zOwn … x k`: the state of the OWN local run at the input `x` after the completed pass of clock `k`
  (`QCRem.zR` at the run's own provider and tables; it is `QUDRBirth.zL` by `QUO2aRun.runR_own`).
* **`DStar F par' γ L e n r`**: the points `x` of `Dr''` such that, for every clock `k < jOf`, the own run at
  `x` has ISOLATION at the tested births of clock `k` (`QCIso.IsoAt`: a nonzero pending record of grade
  `< b_K` whose extent meets the guard of a tested birth `(C, B, S)` has a live origin with `I_o ⊆ clip L C`).
  A pointwise condition on `x`; the key and the catalogue are unchanged. `dStar_sub`: `D* ⊆ Dr''`.
* `WitAgree F par' γ L e n r` (ONE structure, the witness-side hypothesis root locality has to supply): for
  every witness `ω` of the row and every clock `k < jOf` there is a stage `j` of the canonical run at `ω` such
  that the tested births of clock `k` are births of its log, the two states are at the same PX clock, and
  `QCIso.PendAgree` holds between `passZ F γ ω L j` and the own local state at the coordinates of `ω`.
* **`mem_dStar_of_witness`**: under `LegalRunHyp`, `G + C_org ≤ A`, `PrinLocT1''`, the tests and `WitAgree`,
  the coordinates of every witness lie in `D*` (`QCIso.isoAt_canon`, `isoAt_of_agree`, `liveAll_zR`).
  **`hwin_dStar`**: they lie in the window over `D*`.
* **`rowsLate_dStar`**: the later-clock certificates (`QCCert.rowsLate_of_rad` at `D := D*`) from `WitAgree`,
  radial row data on `D*`, and the measurability of the window over `D*`.

THE MEASURABILITY HYPOTHESIS `meas` (not proved here). Route: by `QCIsoSk`, grade, liveness, origin interval
and extent of a pending record are skeleton data; with a chart of `x ↦ zOwn … x k` (`QUMRun.GChart`: one
reference state, skeleton isomorphisms, countable pending index type, entries `EMeas`), the condition
`IsoAt` at `x` reads: for every reference index `q` in the (fixed, countable) set of those with grade `< b`,
extent meeting a tested guard and NOT (live with `I_o ⊆ clip L C`): `op_q(x) = 0`. So
`D* = Dr'' ∩ ⋂_k ⋂_q {x | op_{σ_x q}(x) = 0}`, a countable intersection of measurable sets, and the window
over `D*` is the window over `Dr''` (measurable at `qStar`: `QPMRStar.meas_qStar`) intersected with it.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPRaise QPT1Def

namespace QCDom
open QPT1Price QPT1PriceRow QPRLT1 QPRLK I1OpRun QUO2aRun QUO2a QCRem QCIso

section Dom
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')

/-- The tested births of the local history at clock `k`. -/
def testedAt (k : ℕ) : List Trip :=
  (birthsAt (decH r.1.1) k).filter fun b => decide (Tst F γ L e r.1 (k, b))

/-- The state of the own local run at `x` after the completed pass of clock `k`. -/
abbrev zOwn (x : coords e → ℝ) (k : ℕ) : GState L :=
  zR F par' γ L e r.1 (ownAt F γ L e x) (fun _ _ => false) x k

/-- **The domain `D*`**: points of `Dr''` whose own local run has isolation at the tested births of every
clock before the row's. -/
def DStar : Set (coords e → ℝ) :=
  {x | x ∈ Dr'' F par' γ L e n r ∧ ∀ k, k < jOf F.par e →
    IsoAt (F.Pr γ (ofBox e x)) (zOwn F par' γ L e r x k) (testedAt F γ L e r k)}

theorem dStar_sub : DStar F par' γ L e n r ⊆ Dr'' F par' γ L e n r := fun _ hx => hx.1

/-- **Agreement at witnesses** (to be supplied by root locality): at every witness and every clock before the
row's, the tested births are births of the canonical log of some stage, at the same PX clock, and the
pending records of the own local run that matter are pending records of the canonical pass state. -/
structure WitAgree : Prop where
  agree : ∀ ω ∈ rowBase'' F par' γ L e n r, ∀ k, k < jOf F.par e → ∃ j,
    (∀ b ∈ testedAt F γ L e r k, b ∈ births (F.logAt γ ω L (j + 1))) ∧
    (zOwn F par' γ L e r (QPT2Moment.sample (coords e) ω) k).st.k = (passZ F γ ω L j).st.k ∧
    PendAgree (F.Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))) (passZ F γ ω L j)
      (zOwn F par' γ L e r (QPT2Moment.sample (coords e) ω) k) (testedAt F γ L e r k)

end Dom

section Wit
variable {F : RuleFam} {par' : I1FRun.Params} {γ C0 θ0 β' : ℝ} {Kc : Count.Consts}

/-- **The coordinates of every witness lie in `D*`.** -/
theorem mem_dStar_of_witness (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (Pr : PrinLocT1'' F par' γ)
    (tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (hW : WitAgree F par' γ L e n r) {ω : Disorder}
    (hω : ω ∈ rowBase'' F par' γ L e n r) :
    QPT2Moment.sample (coords e) ω ∈ DStar F par' γ L e n r := by
  refine ⟨(QCCert.mem_window_of Pr tests hω).1, fun k hk => ?_⟩
  obtain ⟨j, hsub, hkk, hag⟩ := hW.agree ω hω k hk
  have hu : AJGood.UnitBox ω := hω.1
  exact isoAt_of_agree hkk (liveAll_zR F par' γ L e r.1 _ _ _ k)
    (QCWit.isoAt_param (P := F.Pr γ ω) rfl ((isoAt_canon h hA hu L j).mono hsub)) hag

/-- **The witnesses lie in the window over `D*`.** -/
theorem hwin_dStar (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (Pr : PrinLocT1'' F par' γ)
    (tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (hW : WitAgree F par' γ L e n r) :
    ∀ ω ∈ rowBase'' F par' γ L e n r, QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ DStar F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} :=
  fun _ hω => ⟨mem_dStar_of_witness h hA Pr tests hW hω, (QCCert.mem_window_of Pr tests hω).2⟩

/-- **The later-clock certificates on `D*`**: from agreement at witnesses, radial row data on `D*`, and the
measurability of the window over `D*`. -/
theorem rowsLate_dStar (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' Kc)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (K : T1Consts) (hK : K.η0 = 1 / 5)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm)
    (Pr : PrinLocT1'' F par' γ)
    (tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e)
    (hW : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → WitAgree F par' γ L e n r)
    (meas : ∀ L e n (r : RowKey''), jOf F.par e ≠ 0 → MeasurableSet
      {x | x ∈ DStar F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (rad : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e (DStar F par' γ L e n r) (Fr'' F par' γ L e n r)) ∨
        Nonempty (QCPair.CoreRowRad F γ e n (DStar F par' γ L e n r) (Fr'' F par' γ L e n r))) :
    ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEv'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) :=
  QCCert.rowsLate_of_rad K hK hε0 hε1 hκ hq Pr tests (fun L e n r => DStar F par' γ L e n r)
    (fun L e n r h0 _ hω => mem_dStar_of_witness h hA Pr tests (hW L e n r h0) hω) meas rad

end Wit

end QCDom
