import imbrie.QPDRA2
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPDRSplit
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPRLKRow

/-! # QCPair · the Type I row certificate from a TWO-POINT radial bound on an ARBITRARY domain

Question: is the pair bound (`QPDRA2.PairLip` on `Dr''`, the field `dr`) consumed at pairs of witnesses only,
or at every point of `Dr''`? The chain on the tree is

  `PairLip` on `Dr''` → McShane extension (`QPDRA2.ext`) → `CoreRowAe` → `QPDR.DRRow` (radial increments of the
  extension on the whole product domain) → `SLRadial.Expands S (Dr'' …) (Fr'' …) (slopeI …)` → `RowCert` →
  `QPT1PriceRow.law_le_of_cert`.

The last two links read much less than the first ones produce:

* `QPT1PriceRow.RowCert T E t s` has the domain `D` and the function `F` as FREE fields, with `exp :
  SLRadial.Expands S D F s`, `meas : MeasurableSet {x | x ∈ D ∧ |F x − 0| ≤ t}` and `sub : E ⊆ sample ⁻¹'
  {x | x ∈ D ∧ |F x − 0| ≤ t}`. `T1Hyp''.row` asks for `Nonempty (RowCert …)`: it does not name `Dr''`.
* `SLRadial.Expands S D F s` is a statement about two points `x`, `dil S u x` BOTH in `D`.
* `SLRadial.expands_of_split` proves it from a homogeneous leading part with a gap on `D` and a two-point
  bound of the remainder on such pairs: no extension, no derivative, no point outside `D`.

Here that shortcut is made explicit for the rows of the catalogue, on an arbitrary domain `D`:

* `CoreRowRad F γ e n D Fx`: `QPDRA2.CoreRowPair` with the pairwise bound replaced by `rad`: for `x` and
  `dil S u x` in `D`, the remainder `Fx − eigΛ K ia ib` moves by at most `(Σ_{c∈S} β_c |x_c|) |u − 1|`.
  `FreeRowRad`: the free-label analogue (`S = {k₀}`, rate `2/5`).
* `CoreRowRad.expands`, `FreeRowRad.expands`: `SLRadial.Expands` on `D` at `(1 − 1/5) ε^{κ_B m}`, resp.
  `(1 − 1/5)·2`; `expands_slope`: at `slopeI F K γ n` when `K.η0 = 1/5`.
* `CoreRowPair.toRad`, `FreeRowPair.toRad`: the pairwise forms give the radial forms (a radial pair of points
  of `D ⊆ Prod Ar` is line-connected: `QPDRA.Ar_ray`). So everything that proves `PairLip` on a domain feeds
  this file on the same domain.
* **`rowCert_of_core`, `rowCert_of_free`**: `RowCert (coords e) (rowEv'' …) (tI …) (slopeI …)` from radial row
  data on ANY domain `D` such that (i) the witnesses of the row lie in the window over `D` (`hwin`) and (ii)
  the window over `D` is measurable (`meas`). `hwin_of_RL`: (i) from upstream's `mem_window''` and "the
  witnesses lie in `D`".
* **`t1Hyp''_of_certs`**: `T1Hyp''` from one certificate per row (the constructor of `t1Hyp''` with the field
  `row` supplied directly).

So: the analysis never needs a non-witness point. The pair bound is needed exactly on a set `D` that contains
the box coordinates of the witnesses and has a measurable window; the only reason not to take the set of
witness coordinates itself is `meas` (a projection of `rowBase''`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QCPair
open QPT1Price QPT1PriceRow QPRLT1 QPDR QPDRA QPRLK ImbrieModel.SLPolar QPDRA2

/-! ## 1. Radial row data on an arbitrary domain -/

section Rows
variable (F : RuleFam) (γ : ℝ) (e : CD.Key) (n : ℕ) (r : RowKey) (D : Set (coords e → ℝ))
  (Fx : (coords e → ℝ) → ℝ)

/-- **A pure-core row, two-point radial form on `D`**: `QPDRA2.CoreRowPair` with `pair` replaced by the
bound of the remainder between `x` and `dil S u x`, both in `D`. -/
structure CoreRowRad where
  S : Finset (coords e)
  S_ne : S.Nonempty
  m : ℕ
  m_le : F.bp.κB * m ≤ F.bp.κB * n / F.par.qm
  d : ℕ
  K : (coords e → ℝ) → Matrix (Fin d) (Fin d) ℂ
  K_herm : ∀ x, (K x).IsHermitian
  K_hom : ∀ x, ∀ u : ℝ, 0 < u → K (dil S u x) = (u : ℂ) • K x
  ia : Fin d
  ib : Fin d
  N : (coords e → ℝ) → ℝ
  N_nonneg : ∀ x ∈ D, 0 ≤ N x
  norm : ∀ x ∈ D, ∀ k ∈ S, |x k| ≤ N x
  test : ∀ x ∈ D, 0 < N x → (F.P γ).ε ^ (F.bp.κB * m) ≤ |eigΛ K ia ib (dil S (N x)⁻¹ x)|
  β : coords e → ℝ
  β_nonneg : ∀ c ∈ S, 0 ≤ β c
  budget : ∑ c ∈ S, β c ≤ 1 / 5 * (F.P γ).ε ^ (F.bp.κB * m)
  /-- **the two-point radial bound of the remainder** -/
  rad : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    |(Fx (dil S u x) - eigΛ K ia ib (dil S u x)) - (Fx x - eigΛ K ia ib x)| ≤
      (∑ c ∈ S, β c * |x c|) * |u - 1|

/-- **A free-label row, two-point radial form on `D`.** -/
structure FreeRowRad where
  k₀ : coords e
  a : ℝ
  a_abs : |a| = 2
  rad : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil {k₀} u x ∈ D →
    |(Fx (dil {k₀} u x) - a * dil {k₀} u x k₀) - (Fx x - a * x k₀)| ≤ 2 / 5 * |x k₀| * |u - 1|

end Rows

section Exp
variable {F : RuleFam} {γ : ℝ} {e : CD.Key} {n : ℕ} {r : RowKey} {D : Set (coords e → ℝ)}
  {Fx : (coords e → ℝ) → ℝ}

/-- **The expansion of a pure-core radial row on its domain**, rate `(1 − 1/5) ε^{κ_B m}`. -/
theorem CoreRowRad.expands (R : CoreRowRad F γ e n D Fx) (hε : 0 ≤ (F.P γ).ε) :
    SLRadial.Expands R.S D Fx ((1 - 1 / 5) * (F.P γ).ε ^ (F.bp.κB * R.m)) := by
  refine SLRadial.expands_of_split R.S D Fx (eigΛ R.K R.ia R.ib) R.N
    (fun x _ u hu _ => hom_eig R.S R.K R.K_herm R.K_hom R.ia R.ib x u hu)
    (gap_of_normalized R.S _ _ _ _
      (fun x u hu => hom_eig R.S R.K R.K_herm R.K_hom R.ia R.ib x u hu) R.N_nonneg R.test)
    R.norm (Real.rpow_nonneg hε _) (by norm_num) ?_
  intro x hx u hu hux
  refine (R.rad x hx u hu hux).trans ?_
  have h1 : ∑ c ∈ R.S, R.β c * |x c| ≤ (∑ c ∈ R.S, R.β c) * R.N x := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left (R.norm x hx c hc) (R.β_nonneg c hc)
  have h2 : (∑ c ∈ R.S, R.β c) * R.N x ≤ 1 / 5 * (F.P γ).ε ^ (F.bp.κB * R.m) * R.N x :=
    mul_le_mul_of_nonneg_right R.budget (R.N_nonneg x hx)
  calc (∑ c ∈ R.S, R.β c * |x c|) * |u - 1|
      ≤ (1 / 5 * (F.P γ).ε ^ (F.bp.κB * R.m) * R.N x) * |u - 1| :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (abs_nonneg _)
    _ = 1 / 5 * (F.P γ).ε ^ (F.bp.κB * R.m) * |u - 1| * R.N x := by ring

/-- The same at the Type I slope `slopeI F K γ n`, for `K.η0 = 1/5`. -/
theorem CoreRowRad.expands_slope (R : CoreRowRad F γ e n D Fx) (K : T1Consts)
    (hK : K.η0 = 1 / 5) (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) :
    SLRadial.Expands R.S D Fx (slopeI F K γ n) := by
  refine Expands.mono (R.expands hε0.le) ?_
  unfold slopeI
  rw [hK]
  exact mul_le_mul_of_nonneg_left (gap_core F γ n hε0 hε1 R.m_le) (by norm_num)

/-- **The expansion of a free-label radial row on its domain**, rate `(1 − 1/5) · 2`. -/
theorem FreeRowRad.expands (R : FreeRowRad e D Fx) :
    SLRadial.Expands {R.k₀} D Fx ((1 - 1 / 5) * 2) := by
  refine SLRadial.expands_of_split {R.k₀} D Fx (fun x => R.a * x R.k₀) (fun x => |x R.k₀|)
    (fun x _ u _ _ => ?_) (fun x _ => ?_) (fun x _ k hk => ?_) (by norm_num) (by norm_num) ?_
  · show R.a * dil {R.k₀} u x R.k₀ = u * (R.a * x R.k₀)
    simp only [dil, Finset.mem_singleton, ite_true]
    ring
  · rw [abs_mul, R.a_abs]
  · rw [Finset.mem_singleton.1 hk]
  · intro x hx u hu hux
    refine (R.rad x hx u hu hux).trans (le_of_eq ?_)
    ring

/-- The same at the Type I slope, for `K.η0 = 1/5`. -/
theorem FreeRowRad.expands_slope (R : FreeRowRad e D Fx) (K : T1Consts)
    (hK : K.η0 = 1 / 5) (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB)
    (hq : 0 < F.par.qm) : SLRadial.Expands {R.k₀} D Fx (slopeI F K γ n) := by
  refine Expands.mono R.expands ?_
  unfold slopeI
  rw [hK]
  exact mul_le_mul_of_nonneg_left (gap_free F γ n hε0 hε1 hκ hq) (by norm_num)

/-- A radial pair of points of `D ⊆ Prod Ar` is line-connected along `S`. -/
theorem rel_dil (S : Finset (coords e)) (hD : D ⊆ Prod (Ar (F.n γ).τ0 e r)) {x : coords e → ℝ}
    (hx : x ∈ D) {u : ℝ} (hu : 0 < u) (hux : dil S u x ∈ D) :
    Rel (Ar (F.n γ).τ0 e r) S x (dil S u x) := by
  refine ⟨fun k hk => by simp [dil, hk], fun c hc => ?_⟩
  have h1 := hD hx c
  have h2 := hD hux c
  have e1 : dil S u x c = u * x c := by simp [dil, hc]
  rw [e1] at h2 ⊢
  exact Ar_ray _ e r c (x c) h1 u hu h2

/-- **The pairwise core row gives the radial core row** on the same domain. -/
def CoreRowPair.toRad (R : CoreRowPair F γ e n r D Fx) (hD : D ⊆ Prod (Ar (F.n γ).τ0 e r)) :
    CoreRowRad F γ e n D Fx where
  S := R.S
  S_ne := R.S_ne
  m := R.m
  m_le := R.m_le
  d := R.d
  K := R.K
  K_herm := R.K_herm
  K_hom := R.K_hom
  ia := R.ia
  ib := R.ib
  N := R.N
  N_nonneg := R.N_nonneg
  norm := R.norm
  test := R.test
  β := R.β
  β_nonneg := R.β_nonneg
  budget := R.budget
  rad := by
    intro x hx u hu hux
    have h := R.pair x hx (dil R.S u x) hux (rel_dil R.S hD hx hu hux)
    refine h.trans (le_of_eq ?_)
    unfold rho
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    have e1 : dil R.S u x c = u * x c := by simp [dil, hc]
    have e2 : x c - u * x c = -((u - 1) * x c) := by ring
    rw [e1, e2, abs_neg, abs_mul]
    ring

/-- **The pairwise free row gives the radial free row** on the same domain. -/
def FreeRowPair.toRad (R : FreeRowPair F γ e r D Fx) (hD : D ⊆ Prod (Ar (F.n γ).τ0 e r)) :
    FreeRowRad e D Fx where
  k₀ := R.k₀
  a := R.a
  a_abs := R.a_abs
  rad := by
    intro x hx u hu hux
    have h := R.pair x hx (dil {R.k₀} u x) hux (rel_dil {R.k₀} hD hx hu hux)
    refine h.trans (le_of_eq ?_)
    unfold rho
    rw [Finset.sum_singleton]
    have e1 : dil {R.k₀} u x R.k₀ = u * x R.k₀ := by simp [dil]
    have e2 : x R.k₀ - u * x R.k₀ = -((u - 1) * x R.k₀) := by ring
    rw [e1, e2, abs_neg, abs_mul]
    ring

end Exp

/-! ## 2. The row certificate on an arbitrary domain -/

section Cert
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- The witnesses lie in the window over `D`, from RL (`mem_window''`) and "the witnesses lie in `D`". -/
theorem hwin_of_RL (hRL : RLT1Hyp'' F par' γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (D : Set (coords e → ℝ))
    (hwit : ∀ ω ∈ rowBase'' F par' γ L e n r, QPT2Moment.sample (coords e) ω ∈ D) :
    ∀ ω ∈ rowBase'' F par' γ L e n r, QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ D ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} :=
  fun ω hω => ⟨hwit ω hω, (mem_window'' hRL hω).2⟩

/-- **The certificate of a pure-core row on an arbitrary domain `D`**: witnesses in the window over `D`,
measurable window, two-point radial data on `D`. -/
theorem rowCert_of_core (K : T1Consts) (hK : K.η0 = 1 / 5) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (D : Set (coords e → ℝ))
    (hwin : ∀ ω ∈ rowBase'' F par' γ L e n r, QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ D ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (meas : MeasurableSet {x | x ∈ D ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (R : CoreRowRad F γ e n D (Fr'' F par' γ L e n r)) :
    Nonempty (RowCert (coords e) (rowEv'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) := by
  refine ⟨⟨R.S, R.S_ne, D, Fr'' F par' γ L e n r, R.expands_slope K hK hε0 hε1, meas, ?_⟩⟩
  rintro ω' ⟨ω, hω, hbe⟩
  have hw := hwin ω hω
  rw [sample_congr hbe] at hw
  exact hw

/-- **The certificate of a free-label row on an arbitrary domain `D`.** -/
theorem rowCert_of_free (K : T1Consts) (hK : K.η0 = 1 / 5) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (D : Set (coords e → ℝ))
    (hwin : ∀ ω ∈ rowBase'' F par' γ L e n r, QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ D ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (meas : MeasurableSet {x | x ∈ D ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (R : FreeRowRad e D (Fr'' F par' γ L e n r)) :
    Nonempty (RowCert (coords e) (rowEv'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) := by
  refine ⟨⟨{R.k₀}, Finset.singleton_nonempty _, D, Fr'' F par' γ L e n r,
    R.expands_slope K hK hε0 hε1 hκ hq, meas, ?_⟩⟩
  rintro ω' ⟨ω, hω, hbe⟩
  have hw := hwin ω hω
  rw [sample_congr hbe] at hw
  exact hw

/-- **`T1Hyp''` from one certificate per row** (`QPRLK.t1Hyp''` with the field `row` given directly: no
`DRT1Hyp''` on `Dr''`, no `meas''` on `Dr''`). -/
theorem t1Hyp''_of_certs {P : DisorderLaw} {C θ0 β' : ℝ} {Kc : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed)
    (K : T1Consts) (hK : K.Cseed = (Cseed : ℝ)) (hη : K.η0 < 1)
    (sched : ∀ m, (F.P γ).a m = F.par.a m) (hCd : 0 ≤ F.Cdim)
    (rows : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
      Nonempty (RowCert (coords e) (rowEv'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n))) :
    T1Hyp'' P F par' γ K :=
  ⟨sched, h.valid.ε_pos, hCd, hη, QPRLBox.grade_ge F par' γ,
    QPRLBox.box_le h hR1 hS par' K hK, rows⟩

end Cert

end QCPair
