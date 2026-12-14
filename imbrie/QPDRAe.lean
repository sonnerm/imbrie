import imbrie.QPRLKRow
import imbrie.QPT1Price
import imbrie.QPDRSplit
import imbrie.QPDRARow

/-! # QPDRAe · the field `dr` (`QPRLK.DRT1Hyp''`) by the almost-everywhere route (package DRAE)

Log: `QP_DRAE_log.md`. Inputs: DR2 (`QPDRA*`, `QP_DR2_log.md`), RL3 (`QPRLKRow`).

**What the consumer of `DRT1Hyp''` reads** (log §1). `t1Hyp''_of → t1Hyp'' → row'' ← hexp''_of_DR`:
only `SLRadial.Expands S Dr'' Fr'' (slopeI …)` (a difference inequality between two points of `Dr''`
on one dilation ray), consumed by `RowCert.exp → law_le_of_cert → SLRadial.slice_le`. `DRT1Hyp''.split`
produces it through `QPDR.DRRow`, whose only regularity field is `lip : RadLip` (radial coordinate
increments of the remainder on the product domain), and `RadLip` follows from `QPDRA.LineReg`
(Lipschitz on segments + `|∂_c G| ≤ β_c` **almost everywhere** on each coordinate line). No derivative
at a point is read anywhere in this chain. The pointwise model `I1BRun.Run` enters only through the
`pres` fields of DR2's row data (`QPRLK.FreeRowOn.pres`, `CoreRowOn.pres`: `PresFree`, `Pres70`), and
those are read only through `deriv_le_of_presFree`, `deriv_le_of_pres70`, i.e. as the bound on
`|deriv|`.

**The frozen replacement.** `FreeRowAe`, `CoreRowAe`, `DRT1HypAe`: DR2's row data with `pres`
replaced by the a.e. derivative bound it was used for (`der`), and, for a core, the per-coordinate
rates `β` with their budget `Σ_S β ≤ ε^{κ_B m}/5` as fields (DR2's constants `C`, `d_*`, `C_Q`, the card
bound and the cut `eDR` are needed only to *produce* the budget from `Pres70`).

**Bridges (proved).** `DRT1HypAe.toDR : DRT1HypAe → DRT1Hyp''` (drop-in for the field `dr`);
`Ar_open` (each section of the product domain is open up to a null set); `dil_one`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open MeasureTheory Set
open ImbrieModel ImbrieModel.SLPolar

namespace QPDRAe
open QPT1Price QPDR QPDRA QPRLK

/-! ## 1. The frozen a.e. row data -/

section Rows
variable (F : QPRun.RuleFam) (γ : ℝ) (e : CD.Key) (n : ℕ) (r : RowKey) (D : Set (coords e → ℝ))
  (Fx : (coords e → ℝ) → ℝ)

/-- **A free-label row, a.e. form** (CP2-P (4.1), DR (8.3)). DR2's `QPRLK.FreeRowOn` with the
presentation `pres` (a `Run` a.e.) replaced by the bound it is used for: on every coordinate line of
the field `h_j = x_{k₀}` through the product domain, the remainder `Ft − a x_{k₀}` has derivative at
most `2/5 = η₀ |a|` at almost every point of the section. -/
structure FreeRowAe where
  k₀ : coords e
  a : ℝ
  Ft : (coords e → ℝ) → ℝ
  a_abs : |a| = 2
  /-- **M3**: one function on the product domain, equal to the row function on `D` -/
  ext : ∀ x ∈ D, Fx x = Ft x
  /-- **M2**: Lipschitz on every segment of the section -/
  lip : ∀ z ∈ Prod (Ar (F.n γ).τ0 e r), ∀ s t : ℝ, uIcc s t ⊆ Ar (F.n γ).τ0 e r k₀ →
    ∃ K : ℝ≥0, LipschitzOnWith K (fun u => Ft (Function.update z k₀ u) - a * u) (uIcc s t)
  /-- **DR (8.3) a.e.** (from W7 at a.e. point: `2b̃/(1 − b̃) ≤ 2/5`) -/
  der : ∀ z ∈ Prod (Ar (F.n γ).τ0 e r), ∀ᵐ s, s ∈ Ar (F.n γ).τ0 e r k₀ →
    |deriv (fun u => Ft (Function.update z k₀ u) - a * u) s| ≤ 2 / 5

/-- **A pure-core row, a.e. form** (DR §10, CP2-P (4.4)–(4.5)). DR2's `QPRLK.CoreRowOn` with `pres`
replaced by the a.e. bound `|∂_c (Ft − Λ)| ≤ β_c` on every coordinate line, and the DR (10.2)–(10.3)
budget `Σ_S β ≤ ε^{κ_B m}/5` as a field (so `m ≥ 1`, `|S| ≤ C_Q m` and DR2's constants are not
needed here; `CoreRowOn.toAe` produces them). -/
structure CoreRowAe where
  S : Finset (coords e)
  S_ne : S.Nonempty
  m : ℕ
  m_le : F.bp.κB * m ≤ F.bp.κB * n / F.par.qm
  /-- **M3** -/
  Ft : (coords e → ℝ) → ℝ
  ext : ∀ x ∈ D, Fx x = Ft x
  /-- **M4**: the birth matrix, Hermitian and homogeneous of degree one in `S`; only its
  eigenvalues (sorted, `SmoothGate.lam`) are read, no eigenvector -/
  d : ℕ
  K : (coords e → ℝ) → Matrix (Fin d) (Fin d) ℂ
  K_herm : ∀ x, (K x).IsHermitian
  K_hom : ∀ x, ∀ u : ℝ, 0 < u → K (dil S u x) = (u : ℂ) • K x
  ia : Fin d
  ib : Fin d
  N : (coords e → ℝ) → ℝ
  N_nonneg : ∀ x ∈ D, 0 ≤ N x
  norm : ∀ x ∈ D, ∀ k ∈ S, |x k| ≤ N x
  /-- **M4**: the normalized birth-gap test (CP2-P (4.4)) -/
  test : ∀ x ∈ D, 0 < N x → (F.P γ).ε ^ (F.bp.κB * m) ≤ |eigΛ K ia ib (dil S (N x)⁻¹ x)|
  /-- the coordinate rates of the remainder and their budget (DR (10.1)–(10.3), `η₀ = 1/5`) -/
  β : coords e → ℝ
  β_nonneg : ∀ c ∈ S, 0 ≤ β c
  budget : ∑ c ∈ S, β c ≤ 1 / 5 * (F.P γ).ε ^ (F.bp.κB * m)
  /-- **M2** -/
  lip : ∀ z ∈ Prod (Ar (F.n γ).τ0 e r), ∀ c ∈ S, ∀ s t : ℝ, uIcc s t ⊆ Ar (F.n γ).τ0 e r c →
    ∃ K' : ℝ≥0, LipschitzOnWith K'
      (fun u => Ft (Function.update z c u) - eigΛ K ia ib (Function.update z c u)) (uIcc s t)
  /-- **DR (10.1) a.e.** (from W8 (70′) at a.e. point) -/
  der : ∀ z ∈ Prod (Ar (F.n γ).τ0 e r), ∀ c ∈ S, ∀ᵐ s, s ∈ Ar (F.n γ).τ0 e r c →
    |deriv (fun u => Ft (Function.update z c u) - eigΛ K ia ib (Function.update z c u)) s| ≤ β c

end Rows

/-- **The a.e. replacement of `QPRLK.DRT1Hyp''`**: at every witnessed new row, free-label or
pure-core a.e. row data on `Dr''` for `Fr''`. -/
structure DRT1HypAe (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  rows : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
    Nonempty (FreeRowAe F γ e r.1 (Dr'' F par' γ L e n r) (Fr'' F par' γ L e n r)) ∨
      Nonempty (CoreRowAe F γ e n r.1 (Dr'' F par' γ L e n r) (Fr'' F par' γ L e n r))

/-- **Non-vacuity of `FreeRowAe`**: the bare row function `2 x_{k₀}` (remainder `0`) has a.e.
free-label data on any domain. -/
def freeRowAe_witness (F : QPRun.RuleFam) (γ : ℝ) (e : CD.Key) (r : RowKey) (D : Set (coords e → ℝ))
    (k₀ : coords e) : FreeRowAe F γ e r D (fun x => 2 * x k₀) where
  k₀ := k₀
  a := 2
  Ft := fun x => 2 * x k₀
  a_abs := by norm_num
  ext := fun _ _ => rfl
  lip := fun z _ s t _ => ⟨0, by
    have h : (fun u => 2 * Function.update z k₀ u k₀ - 2 * u) = fun _ => (0 : ℝ) := by
      funext u; simp
    simp only [h]
    exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  der := fun z _ => by
    have h : (fun u => 2 * Function.update z k₀ u k₀ - 2 * u) = fun _ => (0 : ℝ) := by
      funext u; simp
    refine Filter.Eventually.of_forall fun s _ => ?_
    simp only [h, deriv_const, abs_zero]
    norm_num

/-! ## 2. The bridge `DRT1HypAe → DRT1Hyp''` -/

section Bridge
variable {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {n : ℕ} {r : RowKey} {D : Set (coords e → ℝ)}
  {Fx : (coords e → ℝ) → ℝ}

/-- DR (8.3) for an a.e. free-label row: a `DRRow` with gap `2`, `η₀ = 1/5`. -/
def FreeRowAe.toDRRow (R : FreeRowAe F γ e r D Fx) (hD : D ⊆ Prod (Ar (F.n γ).τ0 e r)) :
    DRRow {R.k₀} D R.Ft 2 (1 / 5) := by
  have hA := DRRow.freeLabel R.k₀ D R.Ft R.a (1 / 5) (Ar (F.n γ).τ0 e r) hD (fun _ => 2 / 5)
    (by norm_num) (by norm_num) ?lip ?bud
  · rw [R.a_abs] at hA; exact hA
  case lip =>
    refine radLip_of_lineReg ⟨fun c _ => Ar_ray _ e r c, ?_, ?_⟩
    · intro z hz c hc s t hst
      rw [Finset.mem_singleton.mp hc] at hst ⊢
      obtain ⟨K, hK⟩ := R.lip z hz s t hst
      refine ⟨K, ?_⟩
      convert hK using 1
      funext u
      simp
    · intro z hz c hc
      rw [Finset.mem_singleton.mp hc]
      have heq : (fun u => R.Ft (Function.update z R.k₀ u) -
          R.a * Function.update z R.k₀ u R.k₀) =
          fun u => R.Ft (Function.update z R.k₀ u) - R.a * u := by
        funext u; simp
      rw [heq]
      exact R.der z hz
  case bud =>
    rw [R.a_abs]; norm_num

/-- DR (10.4) for an a.e. pure-core row: a `DRRow` with gap `ε^{κ_B m}`, `η₀ = 1/5`. -/
def CoreRowAe.toDRRow (R : CoreRowAe F γ e n r D Fx) (hD : D ⊆ Prod (Ar (F.n γ).τ0 e r))
    (hε : 0 ≤ (F.P γ).ε) :
    DRRow R.S D R.Ft ((F.P γ).ε ^ (F.bp.κB * R.m)) (1 / 5) :=
  DRRow.ofLine (Ar (F.n γ).τ0 e r) hD (eigΛ R.K R.ia R.ib) R.N R.β
    (fun x _ u hu _ => hom_eig R.S R.K R.K_herm R.K_hom R.ia R.ib x u hu)
    (gap_of_normalized R.S _ _ _ _
      (fun x u hu => hom_eig R.S R.K R.K_herm R.K_hom R.ia R.ib x u hu) R.N_nonneg R.test)
    R.norm R.N_nonneg (Real.rpow_nonneg hε _) (by norm_num) R.β_nonneg
    ⟨fun c _ => Ar_ray _ e r c, fun z hz c hc s t hst => R.lip z hz c hc s t hst, R.der⟩
    R.budget

end Bridge

/-- **The bridge**: `DRT1HypAe` gives `DRT1Hyp''` at `η₀ = 1/5` (the field `Remaining3.dr`), from
`0 < ε ≤ 1`, `κ_B ≥ 0`, `q_- > 0` only (no run constant, no cut). -/
theorem DRT1HypAe.toDR {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} (h : DRT1HypAe F par' γ)
    (K : T1Consts) (hK : K.η0 = 1 / 5) (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1)
    (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm) : DRT1Hyp'' F par' γ K := by
  refine ⟨by rw [hK]; norm_num, fun L e n r hr => ?_⟩
  rcases h.rows L e n r hr with h | h
  · obtain ⟨R⟩ := h
    refine ⟨{R.k₀}, Finset.singleton_nonempty _, 2, R.Ft, R.ext, ?_,
      QPDR.gap_free F γ n hε0 hε1 hκ hq⟩
    rw [hK]
    exact ⟨R.toDRRow (Dr''_sub F par' γ L e n r)⟩
  · obtain ⟨R⟩ := h
    refine ⟨R.S, R.S_ne, _, R.Ft, R.ext, ?_, QPDR.gap_core F γ n hε0 hε1 R.m_le⟩
    rw [hK]
    exact ⟨R.toDRRow (Dr''_sub F par' γ L e n r) hε0.le⟩

/-- **Each section of the product domain is open up to a null set** (its interior misses at most
`±τ₀`, `±1`). -/
theorem Ar_open (τ : ℝ) (e : CD.Key) (r : RowKey) (k : coords e) :
    ∃ U : Set ℝ, IsOpen U ∧ U ⊆ Ar τ e r k ∧ ∀ᵐ s, s ∈ Ar τ e r k → s ∈ U := by
  have hfin : volume ({τ, -τ, 1, -1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  have hB : ∀ᵐ s : ℝ, |s| ≠ τ ∧ |s| ≠ 1 := by
    refine measure_mono_null (fun s hs => ?_) hfin
    have hs' : |s| = τ ∨ |s| = 1 := by
      by_contra hc
      exact hs ⟨fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr h2)⟩
    rcases hs' with h | h
    · rcases eq_or_eq_neg_of_abs_eq h with h' | h' <;> simp [h']
    · rcases eq_or_eq_neg_of_abs_eq h with h' | h' <;> simp [h']
  unfold Ar
  split_ifs
  · refine ⟨{s | τ < |s| ∧ |s| < 1}, (isOpen_lt continuous_const continuous_abs).inter
      (isOpen_lt continuous_abs continuous_const), fun s hs => ⟨hs.1.le, hs.2.le⟩, ?_⟩
    filter_upwards [hB] with s hs hmem
    exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hs.1), lt_of_le_of_ne hmem.2 hs.2⟩
  · refine ⟨{s | |s| < τ ∧ |s| < 1}, (isOpen_lt continuous_abs continuous_const).inter
      (isOpen_lt continuous_abs continuous_const), fun s hs => ⟨hs.1, hs.2.le⟩, ?_⟩
    filter_upwards [hB] with s hs hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hs.2⟩
  · refine ⟨{s | |s| < 1}, isOpen_lt continuous_abs continuous_const, fun s (hs : |s| < 1) => (hs.le : |s| ≤ 1), ?_⟩
    filter_upwards [hB] with s hs hmem
    exact lt_of_le_of_ne hmem hs.2

theorem dil_one {κ : Type*} [DecidableEq κ] (S : Finset κ) (x : κ → ℝ) : dil S 1 x = x := by
  funext k; by_cases h : k ∈ S <;> simp [dil, h]

end QPDRAe
