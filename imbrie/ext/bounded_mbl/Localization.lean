import imbrie.ext.bounded_mbl.GapCover
import imbrie.ext.weak_link.Locality

/-! # From physical gap hulls and exterior l-bit decay to ensemble PLIOM -/

open MBL MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

/-- The tails of a dressing decay at every radius outside the corresponding padded physical gap hull. -/
def DecayOutsideGapHulls (J Δ ν C κ A c : ℝ) (ω : Disorder) {L : ℕ}
    (V : Matrix.unitaryGroup (Config L) ℂ) (β : ℝ := collarExponent κ) : Prop :=
  ∀ (i : Fin L) (a : Fin 3) (r : ℕ),
    ω ∉ BondHistory.collaredHull (gapCover J Δ (historyGap ν C)) κ i.val r →
      tail V i a r ≤ A * Real.exp (-c * (r : ℝ)^β)

/-- Exterior decay at any positive exponent up to the hull exponent suffices
at that same exponent, with probability exponent one. -/
theorem LLA.pliom_of_exterior_exponent {J Δ ν C κ A c p : ℝ} (h : LLA J Δ ν C)
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hA : 0 ≤ A) (hc : 0 < c)
    (hp : 0 < p) (hpc : p ≤ collarExponent κ)
    (U : (L : ℕ) → Disorder → Matrix.unitaryGroup (Config L) ℂ)
    (hcons : ∀ L, ∀ᵐ ω ∂law, ∀ i : Fin L, Commute (hamiltonian J Δ L ω) (lbit (U L ω) i 2))
    (hdec : ∀ L, ∀ᵐ ω ∂law, DecayOutsideGapHulls J Δ ν C κ A c ω (U L ω) p) :
    IsPLIOMLocalized law (hamiltonian J Δ) p := by
  classical
  let b := min c (Real.log 2/3)
  have hb : 0 < b := lt_min hc (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  let ξ := (1/b)^(1/p)
  have hξ : 0 < ξ := Real.rpow_pos_of_pos (by positivity) _
  have scale (r : ℕ) : ((r : ℝ)/ξ)^p = b*(r : ℝ)^p := by
    rw [Real.div_rpow (Nat.cast_nonneg _) hξ.le]
    dsimp only [ξ]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1/b), one_div_mul_cancel hp.ne', Real.rpow_one]
    field_simp
  let K := max 2 A
  refine ⟨{ ξ := ξ, K := K, α := 1, β := p, ξ_pos := hξ, α_pos := one_pos,
            β_pos := hp, β_le_one := hpc.trans (collarExponent_le_one hκ), U := U, conserved := hcons, tail_bound := ?_ }, rfl⟩
  intro L i M hM
  simp only [scale, Real.rpow_neg_one, ← div_eq_mul_inv]
  by_cases hsmall : M ≤ K
  · exact (measure_mono (Set.subset_univ _)).trans (by
      rw [measure_univ, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_div hM).mpr hsmall))
  let threshold (r : ℕ) := M < Real.exp (b*(r : ℝ)^p) * 2
  by_cases hex : ∃ r, threshold r
  · let n := Nat.find hex
    have hn : threshold n := Nat.find_spec hex
    have hsub : {ω | ∃ (a : Fin 3) (r : ℕ), M < Real.exp (b*(r : ℝ)^p) * tail (U L ω) i a r}
        ≤ᵐ[law] BondHistory.collaredHull (gapCover J Δ (historyGap ν C)) κ i.val n := by
      filter_upwards [hdec L] with ω hω
      rintro ⟨a,r,hr⟩
      have hnr : n ≤ r := Nat.find_min' hex (hr.trans_le (mul_le_mul_of_nonneg_left
        (WeakLink.tail_le_two ..) (Real.exp_pos _).le))
      have hbad : ω ∈ BondHistory.collaredHull (gapCover J Δ (historyGap ν C)) κ i.val r := by
        by_contra hgood
        have hdec' := hω i a r hgood
        have hw : Real.exp (b*(r : ℝ)^p) * tail (U L ω) i a r ≤ A := by
          calc
            _ ≤ Real.exp (b*(r : ℝ)^p) * (A * Real.exp (-c*(r : ℝ)^p)) :=
              mul_le_mul_of_nonneg_left hdec' (Real.exp_pos _).le
            _ = A * Real.exp ((b-c)*(r : ℝ)^p) := by
              rw [show (b-c)*(r : ℝ)^p = b*(r : ℝ)^p + -c*(r : ℝ)^p by ring, Real.exp_add]
              ring
            _ ≤ A * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (min_le_left ..)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))) hA
            _ = A := mul_one _
        exact hsmall ((hr.trans_le hw).le.trans (le_max_right ..))
      obtain ⟨t,o,ht,ho,hi,hs,hbonds⟩ := hbad
      exact ⟨t,o,ht,ho,hi,hnr.trans hs,hbonds⟩
    refine (measure_mono_ae hsub).trans ((h.law_collaredHistoryGapHull_le hν hκ hκ1 _ _).trans ?_)
    let N := ⌈((n : ℝ)/3)^collarExponent κ⌉₊
    have radius : (n : ℝ)^p ≤ (n : ℝ)^collarExponent κ := by
      cases n with
      | zero => simp [Real.zero_rpow hp.ne',Real.zero_rpow (collarExponent_pos hκ).ne']
      | succ n => exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) hpc
    have scaled : (n : ℝ)^p / 3 ≤ (N : ℝ) := by
      apply le_trans _ (Nat.le_ceil _)
      rw [Real.div_rpow (Nat.cast_nonneg n) (by norm_num : 0 ≤ (3:ℝ))]
      exact (div_le_div_of_nonneg_right radius (by norm_num)).trans (div_le_div_of_nonneg_left
        (by positivity) (by positivity) (Real.rpow_le_self_of_one_le (by norm_num) (collarExponent_le_one hκ)))
    have hweight : Real.exp (b*(n : ℝ)^p) ≤ (2 : ℝ)^N := by
      calc
        _ ≤ Real.exp ((N : ℝ)*Real.log 2) := Real.exp_le_exp.mpr (by
          rw [mul_comm (N : ℝ)]
          have low := mul_le_mul_of_nonneg_right (min_le_right c (Real.log 2/3)) (Real.rpow_nonneg (Nat.cast_nonneg n) p)
          have up := mul_le_mul_of_nonneg_left scaled (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
          dsimp only [b]; linarith only [low,up])
        _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hratio : (2 : ℝ)⁻¹^N ≤ K / M := by
      rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) hM, one_mul]
      change M < Real.exp (b*(n : ℝ)^p) * 2 at hn
      exact hn.le.trans ((mul_le_mul hweight (le_max_left 2 A) (by norm_num) (by positivity)).trans_eq (mul_comm ..))
    simpa [N, ENNReal.inv_pow] using ENNReal.ofReal_le_ofReal hratio
  · refine (measure_mono (t := ∅) ?_).trans (by simp)
    rintro ω ⟨a,r,hr⟩
    exact hex ⟨r, hr.trans_le (mul_le_mul_of_nonneg_left (WeakLink.tail_le_two ..) (Real.exp_pos _).le)⟩

/-- Specialization at the geometric exponent of the hulls. -/
theorem LLA.pliom_of_decayOutsideGapHulls {J Δ ν C κ A c : ℝ} (h : LLA J Δ ν C)
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hA : 0 ≤ A) (hc : 0 < c)
    (U : (L : ℕ) → Disorder → Matrix.unitaryGroup (Config L) ℂ)
    (hcons : ∀ L, ∀ᵐ ω ∂law, ∀ i : Fin L, Commute (hamiltonian J Δ L ω) (lbit (U L ω) i 2))
    (hdec : ∀ L, ∀ᵐ ω ∂law, DecayOutsideGapHulls J Δ ν C κ A c ω (U L ω)) :
    IsPLIOMLocalized law (hamiltonian J Δ) (collarExponent κ) := by
  exact h.pliom_of_exterior_exponent hν hκ hκ1 hA hc (collarExponent_pos hκ) le_rfl U hcons hdec

/-- It suffices to produce one exact box basis per length and realization on a
full-measure event, with common exterior decay constants. The statement allows
the basis to depend on the box and requires the same basis at every site and radius. -/
theorem pStatement_of_exterior_box_bases
    (boxes : ∀ Δ ν C : ℝ, 0 < ν → ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, |J| ≤ J₀ →
      LLA J Δ ν C → ∃ κ A c : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧ 0 ≤ A ∧ 0 < c ∧
        ∀ L, ∀ᵐ ω ∂law, ∃ V : Matrix.unitaryGroup (Config L) ℂ,
          ((V : Op L) * hamiltonian J Δ L ω * star (V : Op L)).IsDiag ∧
          DecayOutsideGapHulls J Δ ν C κ A c ω V) : PStatement := by
  classical
  intro Δ ν C hν
  obtain ⟨J₀, hJ₀, small⟩ := boxes Δ ν C hν
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ hlla
  obtain ⟨κ, A, c, hκ, hκ1, hA, hc, hex⟩ := small J hJ hlla
  let Good (L : ℕ) (ω : Disorder) (V : Matrix.unitaryGroup (Config L) ℂ) :=
    ((V : Op L) * hamiltonian J Δ L ω * star (V : Op L)).IsDiag ∧
      DecayOutsideGapHulls J Δ ν C κ A c ω V
  let U (L : ℕ) (ω : Disorder) : Matrix.unitaryGroup (Config L) ℂ :=
    if h : ∃ V, Good L ω V then h.choose else 1
  have hgood (L : ℕ) : ∀ᵐ ω ∂law, Good L ω (U L ω) := by
    filter_upwards [hex L] with ω h
    change ∃ V, Good L ω V at h
    simpa only [U, dite_eq_left h] using h.choose_spec
  refine ⟨collarExponent κ, hlla.pliom_of_decayOutsideGapHulls hν hκ hκ1 hA hc U ?_ ?_⟩
  · intro L
    exact (hgood L).mono fun ω hw i => Anderson.commute_lbit_of_diagonal (U L ω) _ hw.1 i
  · exact fun L => (hgood L).mono fun _ hw => hw.2

end BoundedMBL
