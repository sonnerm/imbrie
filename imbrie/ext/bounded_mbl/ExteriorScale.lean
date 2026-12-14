import imbrie.ext.relations.EnsembleToSample
import imbrie.ext.bounded_mbl.InitialScale
import imbrie.ext.bounded_mbl.Localization

/-! # Initial exterior decay in actual XXZ boxes -/

open MBL Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

private theorem exists_solid_history (κ : ℝ) (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ t : BinaryTree ℕ, BondHistory.Fits κ t ∧ BondHistory.span t = n+1 ∧
      ∀ o, BondHistory.bonds t o = Finset.Ico o (o+(n+1)) := by
  induction n with
  | zero => exact ⟨.nil, trivial, rfl, by simp [BondHistory.bonds]⟩
  | succ n ih =>
    obtain ⟨t,ht,hs,hb⟩ := ih
    refine ⟨.node 0 t .nil, ⟨ht,trivial, by simpa only [Nat.cast_zero] using mul_nonneg hκ (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩, by simp [BondHistory.span,hs], ?_⟩
    intro o
    simp only [BondHistory.bonds, hb, hs, Nat.add_zero, Finset.union_singleton]
    ext x
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega

/-- A single failed physical box covers every site of the box at every radius
up to its length. Its unit leaves merge with zero gaps. -/
theorem mem_largeHull_of_not_boxSep {J Δ κ : ℝ} {δ : ℕ → ℝ} {ω : Disorder} {o L : ℕ}
    (hκ : 0 ≤ κ) (hbad : ¬ BoxSep J Δ ω o L (δ L)) (i : Fin L) {r : ℕ} (hr : r ≤ L) :
    ω ∈ BondHistory.largeHull (gapCover J Δ δ) κ (o+i.val) r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (by have := i.isLt; omega : 0 < L))
  obtain ⟨t,ht,hs,hb⟩ := exists_solid_history κ hκ n
  refine ⟨t,o,ht,by omega,by omega,hs ▸ hr,?_⟩
  rw [hb]
  refine ⟨{o}, Finset.singleton_subset_iff.mpr (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩),
    fun _ => n+1, by simp, by simp, by simp, ?_⟩
  simpa using hbad

/-- A positive hopping threshold for the finite starting length `N`. -/
def startingHopping (ν C : ℝ) (N : ℕ) : ℝ :=
  historyGap ν C N / (64*((N : ℝ)+1)*2^N)

theorem startingHopping_pos (ν C : ℝ) (N : ℕ) : 0 < startingHopping ν C N := by
  unfold startingHopping historyGap
  positivity

theorem historyGap_antitone {ν : ℝ} (hν : 0 < ν) (C : ℝ) : Antitone (historyGap ν C) := by
  intro m n hmn
  unfold historyGap
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact pow_le_pow_of_le_one (by positivity) (by
    rw [div_le_one (by positivity)]; linarith [abs_nonneg C]) hmn

/-- Below the starting hopping threshold, every physical interval of length
at most `N` has an exact basis with exponential exterior tails, simultaneously
at all sites, axes and radii. The constants in the tail estimate are independent of `N`. -/
theorem exterior_basis_at_starting_scale {J Δ ν C κ : ℝ} {N L : ℕ}
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hJ : |J| ≤ startingHopping ν C N) (hL : L ≤ N)
    (ω : Disorder) (o : ℕ) :
    ∃ V : unitaryGroup (Config L) ℂ,
      ((V : Op L) * boxHam J Δ ω o L * star (V : Op L)).IsDiag ∧
      ∀ (i : Fin L) (a : Fin 3) (r : ℕ),
        ω ∉ BondHistory.largeHull (gapCover J Δ (historyGap ν C)) κ (o+i.val) r →
        tail V i a r ≤ (2 : ℝ)⁻¹ ^ r := by
  let δ := historyGap ν C L
  have hd : 0 < δ := by dsimp [δ, historyGap]; positivity
  by_cases hsep : BoxSep J Δ ω o L δ
  · let η := ((L-1 : ℕ) : ℝ) * (2*|J|)
    have he : 0 ≤ η := by dsimp [η]; positivity
    have hN : |J| * (64*((N : ℝ)+1)*2^N) ≤ historyGap ν C N :=
      (le_div_iff₀ (by positivity)).mp hJ
    have hbound : 32*η*2^L ≤ δ := by
      refine le_trans ?_ (hN.trans (historyGap_antitone hν C hL))
      have hm : ((L-1 : ℕ) : ℝ) ≤ (N:ℝ)+1 := by
        exact_mod_cast (by omega : L-1 ≤ N+1)
      calc
        _ = |J| * (64*((L-1 : ℕ) : ℝ)*2^L) := by dsimp [η]; ring
        _ ≤ _ := by gcongr; norm_num
    have h32 : 32*η ≤ δ := le_trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) hbound
    obtain ⟨V,⟨d,hV⟩,hn⟩ := hsep.nearIdentity_uniform hd (η := η) le_rfl (by linarith)
    refine ⟨V,hV ▸ isDiag_diagonal d,?_⟩
    intro i a r _
    by_cases hr : L ≤ r
    · rw [MBL.tail_eq_zero _ _ _ hr]; positivity
    have ht := WeakLink.tail_le_tail_add V 1 i a r
    rw [tail_one, zero_add] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
    refine le_trans ?_ (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) (not_le.mp hr).le)
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    rw [show 4*(8*η/δ)*2^L = (32*η*2^L)/δ by ring, div_le_one hd]
    exact hbound
  · let H := boxHam_isHermitian J Δ ω o L
    refine ⟨star H.eigenvectorUnitary, ?_, ?_⟩
    · have eq := H.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at eq
      rw [Unitary.coe_star, star_star, eq]
      exact isDiag_diagonal _
    · intro i a r hgood
      have hr : L ≤ r := by
        by_contra! hlt
        exact hgood (mem_largeHull_of_not_boxSep hκ hsep i hlt.le)
      rw [MBL.tail_eq_zero _ _ _ hr]; positivity

/-- The finite-length version of the exterior-basis premise in the PLIOM
reduction, with common constants for every length through `N`. -/
theorem decayOutsideGapHulls_at_starting_scale {J Δ ν C κ : ℝ} {N L : ℕ}
    (hν : 0 < ν) (hκ : 0 ≤ κ) (hJ : |J| ≤ startingHopping ν C N) (hL : L ≤ N)
    (ω : Disorder) :
    ∃ V : unitaryGroup (Config L) ℂ,
      ((V : Op L) * hamiltonian J Δ L ω * star (V : Op L)).IsDiag ∧
        DecayOutsideGapHulls J Δ ν C κ 1 (Real.log 2) ω V := by
  obtain ⟨V,hd,ht⟩ := exterior_basis_at_starting_scale (Δ := Δ) hν hκ hJ hL ω 0
  refine ⟨V, by rwa [hamiltonian_eq_boxHam], ?_⟩
  intro i a r hr
  refine (ht i a r (by
    intro raw
    apply hr
    exact BondHistory.largeHull_subset_collaredHull _ _ _ _ (by simpa using raw))).trans ?_
  rw [one_mul, inv_pow, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_neg]
  simp only [Real.log_exp]
  apply Real.exp_le_exp.mpr
  have hp : (r : ℝ)^collarExponent κ ≤ r := by
    rcases r with _ | n
    · simp [Real.zero_rpow (collarExponent_pos hκ).ne']
    · exact Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ n+1)) (collarExponent_le_one hκ)
  nlinarith [mul_le_mul_of_nonneg_left hp (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]

end BoundedMBL
