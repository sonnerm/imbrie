import imbrie.Model
import imbrie.ext.bounded_mbl.Quasi

/-!
# The quasi-polynomial approximate target for Imbrie's chain

`ImbrieModel.QAStatement` has the spatial tail weight `exp(κ log²(1+r))`,
matched to the exceptional probabilities `exp(-c log² r)` in (1.5) of
arXiv:1403.7837. It follows from `PAStatement`.
-/

noncomputable section
open MBL MeasureTheory

namespace ImbrieModel

/-- Working approximate localization target with quasi-polynomial tail weight. -/
def QAStatement (P : DisorderLaw) : Prop :=
  ∀ ν C : ℝ, 0 < ν → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, |γ| ≤ γ₀ →
    LLA P γ ν C → IsQLAIOMLocalized (law P) (hamiltonian γ)

/-- At a single order the same frame witnesses the extensive error bound and
the spatial tail law, with the specified (externally fixed) tail constants. -/
def ScaleApproximation (P : DisorderLaw) (γ t c κ K : ℝ) (k : ℕ) : Prop :=
  ∀ (o : ℤ) (L : ℕ),
    ∃ U : Disorder → Matrix.unitaryGroup (Config L) ℂ,
      (∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
        opNorm (Imbrie.inEigenbasis (U ω) (boxHam γ ω o L) - D) ≤
          (L:ℝ) * Real.exp (-c*t*k)) ∧
      ∀ (i : Fin L) (M : ℝ), 0 < M →
        law P {ω | ∃ a r, M < quasiWeight κ r * tail (U ω) i a r} ≤
          ENNReal.ofReal (K*M^(-(1:ℝ)))

/-- Fable's corrected finite-depth milestone (§20). The rate and both spatial
constants precede the choice of coupling, order, origin, and box size. -/
def UniformFiniteScaleStatement (P : DisorderLaw) : Prop :=
  ∃ c κ K T : ℝ, 0 < c ∧ 0 < κ ∧ 0 < K ∧ 0 < T ∧
    ∃ last : ℝ → ℕ, Filter.Tendsto last Filter.atTop Filter.atTop ∧
      ∀ γ t : ℝ, T ≤ t → |γ| = Real.exp (-t) →
        ∀ k : ℕ, 1 ≤ k → k ≤ last t → ScaleApproximation P γ t c κ K k

/-- The logarithm-squared target at small coupling, with one frame for the
almost-sure extensive error and the spatial law. -/
def LogSquaredStatement (P : DisorderLaw) : Prop :=
  ∃ c κ K T : ℝ, 0 < c ∧ 0 < κ ∧ 0 < K ∧ 0 < T ∧
    ∀ γ t : ℝ, T ≤ t → |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
      ∃ U : Disorder → Matrix.unitaryGroup (Config L) ℂ,
        (∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
          opNorm (Imbrie.inEigenbasis (U ω) (boxHam γ ω o L) - D) ≤
            (L:ℝ) * Real.exp (-c*t^2)) ∧
        ∀ (i : Fin L) (M : ℝ), 0 < M →
          law P {ω | ∃ a r, M < quasiWeight κ r * tail (U ω) i a r} ≤
            ENNReal.ofReal (K/M)

/-- The same logarithm-squared approximation frame also conserves the
dressed Pauli z-spin at each site, with a probability bound uniform in volume. -/
def LogSquaredLocalStatement (P : DisorderLaw) : Prop :=
  ∃ c κ K T : ℝ, 0 < c ∧ 0 < κ ∧ 0 < K ∧ 0 < T ∧
    ∀ γ t : ℝ, T ≤ t → |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
      ∃ U : Disorder → Matrix.unitaryGroup (Config L) ℂ,
        (∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
          opNorm (Imbrie.inEigenbasis (U ω) (boxHam γ ω o L) - D) ≤
            (L:ℝ) * Real.exp (-c*t^2)) ∧
        ∀ (i : Fin L) (M : ℝ), 0 < M →
          law P {ω | M * Real.exp (-c*t^2) <
            opNorm (boxHam γ ω o L * lbit (U ω) i 2 -
              lbit (U ω) i 2 * boxHam γ ω o L)} ≤ ENNReal.ofReal (K/M) ∧
          law P {ω | ∃ a r, M < quasiWeight κ r * tail (U ω) i a r} ≤
            ENNReal.ofReal (K/M)

/-- Prethermal localization with one frame for the box error, conservation,
spatial tails, closeness to bare z-spins, and evolution at all real times. -/
def PrethermalLocalizationStatement (P : DisorderLaw) : Prop :=
  ∃ c κ K T : ℝ, 0 < c ∧ 0 < κ ∧ 0 < K ∧ 0 < T ∧
    ∀ γ t : ℝ, T ≤ t → |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
      ∃ U : Disorder → Matrix.unitaryGroup (Config L) ℂ,
        (∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
          opNorm (Imbrie.inEigenbasis (U ω) (boxHam γ ω o L) - D) ≤
            (L:ℝ) * Real.exp (-c*t^2)) ∧
        ∀ i : Fin L,
          law P {ω | Real.exp (-t/32) <
            opNorm (lbit (U ω) i 2 - siteOp i (pauli 2))} ≤
            ENNReal.ofReal (Real.exp (-t/32)) ∧
          ∀ M : ℝ, 0 < M →
            law P {ω | M * Real.exp (-c*t^2) <
              opNorm (boxHam γ ω o L * lbit (U ω) i 2 -
                lbit (U ω) i 2 * boxHam γ ω o L)} ≤ ENNReal.ofReal (K/M) ∧
            law P {ω | ∃ a r, M < quasiWeight κ r * tail (U ω) i a r} ≤
              ENNReal.ofReal (K/M) ∧
            law P {ω | ∃ s : ℝ, |s| * (M * Real.exp (-c*t^2)) <
              opNorm (evolve (boxHam γ ω o L) s (lbit (U ω) i 2) -
                lbit (U ω) i 2)} ≤ ENNReal.ofReal (K/M)

/-- Fable §26.1 asks for a logarithm-cubed box error and commutator scale,
with the same spatial tail law and with no limited-level-attraction premise. -/
def LogCubedLocalStatement (P : DisorderLaw) : Prop :=
  ∃ c κ K T : ℝ, 0 < c ∧ 0 < κ ∧ 0 < K ∧ 0 < T ∧
    ∀ γ t : ℝ, T ≤ t → |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
      ∃ U : Disorder → Matrix.unitaryGroup (Config L) ℂ,
        (∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
          opNorm (Imbrie.inEigenbasis (U ω) (boxHam γ ω o L) - D) ≤
            (L:ℝ) * Real.exp (-c*t^3)) ∧
        ∀ (i : Fin L) (M : ℝ), 0 < M →
          law P {ω | M * Real.exp (-c*t^3) <
            opNorm (boxHam γ ω o L * lbit (U ω) i 2 -
              lbit (U ω) i 2 * boxHam γ ω o L)} ≤ ENNReal.ofReal (K/M) ∧
          law P {ω | ∃ a r, M < quasiWeight κ r * tail (U ω) i a r} ≤
            ENNReal.ofReal (K/M)

/-- At logarithms at least one, the cubic rate gives the squared rate
with the original frames and spatial constants. -/
theorem LogCubedLocalStatement.toLogSquaredLocalStatement {P : DisorderLaw}
    (h : LogCubedLocalStatement P) : LogSquaredLocalStatement P := by
  obtain ⟨c, κ, K, T, hc, hκ, hK, hT, frames⟩ := h
  refine ⟨c, κ, K, max T 1, hc, hκ, hK, hT.trans_le (le_max_left ..), ?_⟩
  intro γ t ht hγ o L
  have ht₁ : 1 ≤ t := (le_max_right ..).trans ht
  have power : t^2 ≤ t^3 := by
    calc
      t^2 = t^2 * 1 := (mul_one _).symm
      _ ≤ t^2 * t := mul_le_mul_of_nonneg_left ht₁ (sq_nonneg t)
      _ = t^3 := (pow_succ _ _).symm
  have rate : Real.exp (-c*t^3) ≤ Real.exp (-c*t^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left power (neg_nonpos.mpr hc.le))
  obtain ⟨U, box, localLaw⟩ := frames γ t ((le_max_left ..).trans ht) hγ o L
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [box] with ω hω
    obtain ⟨D, diag, err⟩ := hω
    exact ⟨D, diag, err.trans (mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg _))⟩
  · intro i M hM
    obtain ⟨comm, spatial⟩ := localLaw i M hM
    refine ⟨(measure_mono ?_).trans comm, spatial⟩
    intro ω hω
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left rate hM.le) hω

/-- Discarding the per-site conservation clause retains the extensive
approximation and the spatial law for the same frame. -/
theorem LogSquaredLocalStatement.toLogSquaredStatement {P : DisorderLaw}
    (h : LogSquaredLocalStatement P) : LogSquaredStatement P := by
  obtain ⟨c, κ, K, T, hc, hκ, hK, hT, frames⟩ := h
  refine ⟨c, κ, K, T, hc, hκ, hK, hT, ?_⟩
  intro γ t ht hγ o L
  obtain ⟨U, extensive, localLaw⟩ := frames γ t ht hγ o L
  exact ⟨U, extensive, fun i M hM => (localLaw i M hM).2⟩

/-- A uniform finite-scale schedule with eventual linear depth yields the
logarithm-squared error. Rounding up selects a positive order and preserves
the full linear lower bound. -/
theorem logSquaredStatement_of_linear_schedule {P : DisorderLaw} {c κ K T d : ℝ}
    (hc : 0 < c) (hκ : 0 < κ) (hK : 0 < K) (hT : 0 < T) (hd : 0 < d)
    (last : ℝ → ℕ) (linear : ∀ᶠ t : ℝ in Filter.atTop, d*t ≤ (last t:ℝ))
    (run : ∀ γ t : ℝ, T ≤ t → |γ| = Real.exp (-t) →
      ∀ k : ℕ, 1 ≤ k → k ≤ last t → ScaleApproximation P γ t c κ K k) :
    LogSquaredStatement P := by
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp linear
  refine ⟨c*d,κ,K,max T T₀,mul_pos hc hd,hκ,hK,hT.trans_le (le_max_left ..),?_⟩
  intro γ t warm size o L
  have ht : T ≤ t := (le_max_left ..).trans warm
  have htd : 0 < d*t := mul_pos hd (hT.trans_le ht)
  let k := ⌈d*t⌉₊
  have hk : 1 ≤ k := Nat.lt_ceil.mpr (by simpa using htd)
  have cap : k ≤ last t := Nat.ceil_le.mpr (hT₀ t ((le_max_right ..).trans warm))
  obtain ⟨U, error, spatial⟩ := run γ t ht size k hk cap o L
  refine ⟨U,?_,?_⟩
  · filter_upwards [error] with ω hw
    obtain ⟨D,diag,err⟩ := hw
    refine ⟨D,diag,err.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))⟩
    have order := mul_le_mul_of_nonneg_left (Nat.le_ceil (d*t)) (mul_nonneg hc.le (hT.trans_le ht).le)
    nlinarith only [order]
  · intro i M hM
    simpa only [Real.rpow_neg_one, div_eq_mul_inv] using spatial i M hM

/-- The weaker per-order property lets the tail constants depend on the
requested error and is fulfilled by the deterministic separator construction. -/
def NonuniformScaleApproximation (P : DisorderLaw) (γ t c : ℝ) (k : ℕ) : Prop :=
  ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ScaleApproximation P γ t c κ K k

theorem qaStatement_of_paStatement {P : DisorderLaw} (h : PAStatement P) : QAStatement P := by
  intro ν C hν
  obtain ⟨γ₀, hγ₀, run⟩ := h ν C hν
  refine ⟨γ₀, hγ₀, fun γ hγ lla => ?_⟩
  obtain ⟨β, loc⟩ := run γ hγ lla
  exact loc.isQLAIOMLocalized

end ImbrieModel
