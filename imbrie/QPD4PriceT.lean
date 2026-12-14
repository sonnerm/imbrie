import imbrie.QPD4Price
import imbrie.QPCyl
import imbrie.QPRun
import imbrie.QPObs
import imbrie.QPLadder
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLKey

/-! # QPD4PriceT · D4 repair: the Type I price of `typeIC`, and the `SeedPrices` instance

REPAIR (labelled; nothing existing is changed).

**Shortcut (a) does not remove the port.** `QPRLK.typeI_price''` is conditional on `T1Hyp''`, whose field
`row` asks a `RowCert` at EVERY witnessed row of `rowBase''`, including the non-canonical witnesses that
the repair is about (`QP_D4_log.md` §2). `typeIC_sub` would give the price of `typeIC` from that theorem,
but only under the certificates the repair wants to avoid. So this file is the port: the same inputs with
`row` asked only on `rowBaseC''`.

* `T1HypC''`: `T1Hyp''` with `grade_ge`, `box_le` on `baseIC` and `row` on `rowBaseC''`/`rowEvC''`.
* `t1HypC''_of_certs` (`QCPair.t1Hyp''_of_certs`): `grade_ge`, `box_le` come from `QPRLBox` through
  `baseIC_sub`.
* `typeIC_subset_rowsC''` (`QPRLK.typeI_subset_rows''`), **`typeIC_price`** (`QPRLK.typeI_price''`) at the
  same rate `rI'' P F K γ`.
* **`seedPricesC`**: the `SeedPrices` instance with `typeI := typeIC`, `typeI_cover := typeIC_cover`,
  `typeI_local := cylHull_depOn`, `typeI_price := typeIC_price`, `rI := rI'' P F K γ`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MeasureTheory
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPObs QPLadder QPT1Def

namespace QPD4
open QPT1Price QPT1PriceRow QPRLK

/-- **REPAIR. The inputs of the Type I price on the canonical catalogue** (`QPRLK.T1Hyp''`; `row` asked at
canonical witnesses only). -/
structure T1HypC'' (P : DisorderLaw) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (K : T1Consts) :
    Prop where
  sched : ∀ m, (F.P γ).a m = F.par.a m
  eps_pos : 0 < (F.P γ).ε
  Cdim_nonneg : 0 ≤ F.Cdim
  η0_lt : K.η0 < 1
  grade_ge : ∀ L e n, (baseIC F par' γ L e n).Nonempty → CD.scale e ≤ n
  box_le : ∀ L e n, (baseIC F par' γ L e n).Nonempty →
    ((CD.hi e - CD.lo e : ℤ) : ℝ) ≤ K.Cseed * n
  row : ∀ L e n (r : RowKey''), (rowBaseC'' F par' γ L e n r).Nonempty →
    Nonempty (RowCert (coords e) (rowEvC'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n))

section Build
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **`T1HypC''` from one certificate per canonical row** (`QCPair.t1Hyp''_of_certs`). -/
theorem t1HypC''_of_certs {P : DisorderLaw} {C θ0 β' : ℝ} {Kc : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) (hτ : 0 < F.bp.τ0)
    (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed)
    (K : T1Consts) (hK : K.Cseed = (Cseed : ℝ)) (hη : K.η0 < 1)
    (sched : ∀ m, (F.P γ).a m = F.par.a m) (hCd : 0 ≤ F.Cdim)
    (rows : ∀ L e n (r : RowKey''), (rowBaseC'' F par' γ L e n r).Nonempty →
      Nonempty (RowCert (coords e) (rowEvC'' F par' γ L e n r) (tI F γ n) (slopeI F K γ n))) :
    T1HypC'' P F par' γ K :=
  ⟨sched, h.valid.ε_pos, hCd, hη,
    fun L e n ⟨ω, hω⟩ => QPRLBox.grade_ge F par' γ L e n ⟨ω, baseIC_sub h hτ hϑ L e n hω⟩,
    fun L e n ⟨ω, hω⟩ => QPRLBox.box_le h hR1 hS par' K hK L e n ⟨ω, baseIC_sub h hτ hϑ L e n hω⟩,
    rows⟩

/-- **The canonical Type I cover with the canonical rows** (`QPRLK.typeI_subset_rows''`). -/
theorem typeIC_subset_rowsC'' {C θ0 β' : ℝ} {Kc : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) (hτ : 0 < F.bp.τ0)
    (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) (L : ℕ) (e : CD.Key) (n : ℕ) :
    typeIC F par' γ L e n ⊆ ⋃ r ∈ keys'' F e, rowEvC'' F par' γ L e n r := by
  apply cylHull_subset
  · exact DepOn.iUnion fun r => DepOn.iUnion fun _ => cylHull_depOn _ _
  · refine (baseIC_subset_rowsC'' h hτ hϑ L e n).trans ?_
    exact Set.biUnion_mono subset_rfl fun r _ => subset_cylHull _ _

/-- **The Type I price of the canonical event** (`QPRLK.typeI_price''`), at the same rate `r_I''`. -/
theorem typeIC_price {P : DisorderLaw} {C θ0 β' : ℝ} {Kc : Count.Consts} {K : T1Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) (hτ : 0 < F.bp.τ0)
    (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) (hT : T1HypC'' P F par' γ K) :
    ∀ L e n, law P (typeIC F par' γ L e n) ≤ ENNReal.ofReal (rI'' P F K γ ^ n) := by
  intro L e n
  by_cases hne : (baseIC F par' γ L e n).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp only [typeIC, hne, QPPrice.cylHull_empty, measure_empty, zero_le]
  obtain ⟨ω0, hω0⟩ := hne
  have hsc := hT.grade_ge L e n ⟨ω0, hω0⟩
  have hbox := hT.box_le L e n ⟨ω0, hω0⟩
  have hlo := lo_lt_hi_of_mem_baseI (baseIC_sub h hτ hϑ L e n hω0)
  obtain ⟨-, j, hj, -⟩ := hω0
  have hj' : F.par.a (j + 1) = CD.scale e := (hT.sched _).symm.trans hj
  have hJ := jOf_eq hj'
  have hn : 1 ≤ n := le_trans (F.par.a_pos _) (hj' ▸ hsc)
  have hsc' : (F.par.a (jOf F.par e + 1) : ℝ) ≤ n := by rw [hJ, hj']; exact_mod_cast hsc
  have hslope : 0 < slopeI F K γ n :=
    mul_pos (by linarith [hT.η0_lt]) (Real.rpow_pos_of_pos hT.eps_pos _)
  set q := ((coords e).card * (2 * (P.densityBound : ℝ)) ^ (coords e).card *
    (2 * tI F γ n / slopeI F K γ n))
  have hrow : ∀ r ∈ keys'' F e, law P (rowEvC'' F par' γ L e n r) ≤ ENNReal.ofReal q := by
    intro r _
    by_cases hb : (rowBaseC'' F par' γ L e n r).Nonempty
    · obtain ⟨c⟩ := hT.row L e n r hb
      exact law_le_of_cert P hslope c
    · rw [Set.not_nonempty_iff_eq_empty] at hb
      simp only [rowEvC'', hb, QPPrice.cylHull_empty, measure_empty, zero_le]
  have hcount := card_keys_le'' F K e hn hlo hbox hsc'
  have hq := rowPrice_le P F K γ e hn hT.Cdim_nonneg hT.η0_lt hT.eps_pos hbox
    (by linarith)
  calc law P (typeIC F par' γ L e n) ≤ law P (⋃ r ∈ keys'' F e, rowEvC'' F par' γ L e n r) :=
        measure_mono (typeIC_subset_rowsC'' h hτ hϑ L e n)
    _ ≤ ENNReal.ofReal ((keys'' F e).card * q) := QPPrice.law_finUnion_le _ _ hrow
    _ ≤ ENNReal.ofReal (rI'' P F K γ ^ n) := by
        apply ENNReal.ofReal_le_ofReal
        have hεp : 0 ≤ (F.P γ).ε ^ (etaI F γ * n) := (Real.rpow_pos_of_pos hT.eps_pos _).le
        have hq0 : 0 ≤ q := by
          have ht : 0 ≤ tI F γ n := by
            unfold tI PX.Params.δ
            exact mul_nonneg (by positivity) (Real.rpow_pos_of_pos hT.eps_pos _).le
          positivity
        calc ((keys'' F e).card : ℝ) * q
            ≤ Real.exp (EK'' F K * n) * (Real.exp (Eq P F K * n) * (F.P γ).ε ^ (etaI F γ * n)) := by
              gcongr
          _ = rI'' P F K γ ^ n := by
              unfold rI'' EI''
              rw [mul_pow, ← Real.rpow_mul_natCast hT.eps_pos.le, ← Real.exp_nat_mul,
                ← mul_assoc, ← Real.exp_add]
              congr 2; ring

end Build

/-! ## The `SeedPrices` instance -/

section Seed
variable {P : DisorderLaw} {F : RuleFam} {γ lam : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- **REPAIR. `SeedPrices` with `typeI := typeIC`**, `rI := rI'' P F K γ`. The fields that do not mention
the Type I event (`pre`, `typeII`, `rII`, their locality, covers, prices, `rII_nonneg`, `rII_le`) are
arguments; the Type I fields are `cylHull_depOn`, `typeIC_cover` (needs `QPT1Cover.BoxBound`),
`rI''_nonneg`, `rI''_le` (the band cut on `ε`), `typeIC_price` (needs `T1HypC''`); `band` is asked for
`rI'' P F K γ` (arguments, as in `QXFinal.seedPrices`). -/
def seedPricesC (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) (hτ : 0 < F.bp.τ0)
    (par' : I1FRun.Params) (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) {Cseed : ℕ}
    (hB : QPT1Cover.BoxBound F γ Cseed) (K : T1Consts) (hT : T1HypC'' P F par' γ K)
    (hrI : rI'' P F K γ ≤ 1 / 2)
    (pre : ℕ → CD.Key → Set Disorder) (typeII : ℕ → CD.Key → ℕ → Set Disorder) (rII : ℝ)
    (pre_local : ∀ L e, DepOn (pre L e) (CD.box e))
    (typeII_local : ∀ L e n, DepOn (typeII L e n) (CD.box e))
    (pre_cover : ∀ L e, preObs F γ L e ⊆ pre L e)
    (typeII_cover : ∀ L e, capObs F γ L e ⊆ ⋃ n : ℕ, typeII L e (CD.scale e + n))
    (pre_price : ∀ L e, law P (pre L e) ≤ ENNReal.ofReal (Real.exp (-lam * CD.scale e) / 3))
    (rII_nonneg : 0 ≤ rII) (rII_le : rII ≤ 1 / 2)
    (typeII_price : ∀ L e n, law P (typeII L e n) ≤ ENNReal.ofReal (rII ^ n))
    (band : ∀ a : ℕ, 1 ≤ a → 2 * rI'' P F K γ ^ a + 2 * rII ^ a ≤ Real.exp (-lam * a) / 3) :
    SeedPrices P F γ lam where
  pre := pre
  typeI := typeIC F par' γ
  typeII := typeII
  rI := rI'' P F K γ
  rII := rII
  pre_local := pre_local
  typeI_local := fun _ _ _ => cylHull_depOn _ _
  typeII_local := typeII_local
  pre_cover := pre_cover
  typeI_cover := typeIC_cover hL hτ par' hϑ hB
  typeII_cover := typeII_cover
  pre_price := pre_price
  rI_nonneg := rI''_nonneg P F K γ hT.eps_pos
  rII_nonneg := rII_nonneg
  rI_le := hrI
  rII_le := rII_le
  typeI_price := typeIC_price hL hτ hϑ hT
  typeII_price := typeII_price
  band := band

end Seed

end QPD4
