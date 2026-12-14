import imbrie.ext.bounded_mbl.SecondIslandLaw
import imbrie.ext.bounded_mbl.GapRepair
import imbrie.ext.bounded_mbl.ExteriorScale

/-! # Exact physical box bases after both sweeps and the island rotations -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

/-- The island frame transfers a physical parent gap to its dressed energies
and admits one exact repair controlling every site's Pauli tails. -/
theorem BoxSep.repair_second_islands {J Δ δ γ g : ℝ} {ω : Disorder} {o L : ℕ}
    (hbox : BoxSep J Δ ω o L g) (hg : 0 < g) (hδ : 0 < δ) (hγ : 0 < γ)
    (hJ : |J| ≤ secondHopping δ γ) (hrepair : 4*(L*secondError J δ γ) ≤ g) :
    let η := L*secondError J δ γ
    let c := guardPartition (Finset.univ \ secondGood J Δ ω o L δ γ) 81
    ∃ (W V : unitaryGroup (Config L) ℂ) (e : Config L → ℝ),
      ‖inEigenbasis W (boxHam J Δ ω o L) - diagonal (fun s => (e s : ℂ))‖ ≤ η ∧
      (∀ s t, s ≠ t → g-2*η ≤ |e s-e t|) ∧
      (inEigenbasis V (boxHam J Δ ω o L)).IsDiag ∧ ‖(V : Op L)-(W : Op L)‖ ≤ 8*η/g ∧
      ∀ i r, HeavyTail.blockSites c (c.index i) ⊆ ball i r →
        ∀ a n, r+2629 ≤ n → tail V i a n ≤ 32*η/g := by
  classical
  obtain ⟨W,D,R,he,hd,hh,hr,hs⟩ := physical_second_island_form (Δ := Δ) hδ hγ hJ ω o L
  let e (s : Config L) := (D s s).re
  have hdiag : diagonal (fun s => (e s : ℂ)) = D :=
    (congrArg diagonal (funext fun s => hh.coe_re_apply_self s)).trans hd.diagonal_diag
  have rem : ‖inEigenbasis W (boxHam J Δ ω o L) - diagonal (fun s => (e s : ℂ))‖ ≤ L*secondError J δ γ := by
    rw [hdiag,he,add_sub_cancel_left]
    exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun k _ => (hr k).2.1).trans_eq (by simp [nsmul_eq_mul]))
  obtain ⟨V,hV,hnear⟩ := hbox.correct_basis_uniform hg hrepair W e rem
  refine ⟨W,V,e,rem,?_,hV,hnear,?_⟩
  · apply hbox.gap_of_residual hg hrepair (star (W : Op L))
    · rw [← star_eq_conjTranspose,star_star]
      exact Unitary.coe_mul_star_self W
    · have heq : boxHam J Δ ω o L * star (W : Op L) - star (W : Op L) * diagonal (fun s => (e s : ℂ)) =
          star (W : Op L) * (inEigenbasis W (boxHam J Δ ω o L) - diagonal (fun s => (e s : ℂ))) := by
        rw [mul_sub,inEigenbasis]
        simp only [← Matrix.mul_assoc,Unitary.coe_star_mul_self,one_mul]
      rwa [heq,← Unitary.coe_star,CStarRing.norm_coe_unitary_mul]
  · intro i r hb a n hn
    have hsup := ((hs i r hb).1 a).mono (show ball i (r+2629) ⊆ ball i n from
      ball_subset_ball (by rwa [Nat.dist_self,zero_add]))
    have ht := WeakLink.tail_le_tail_add V W i a n
    rw [tail_zero_of_supported hsup,zero_add] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_left hnear (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))

/-- An exact eigenbasis on every sample. At a given site only the parent
gap and that site's own island radius enter the exceptional probability. -/
theorem LLA.exact_second_island_tails {J Δ ν C g : ℝ} (lla : LLA J Δ ν C) (hν : 0 < ν)
    (hg : 0 < g) (hJ : |J| ≤ secondHopping (secondHistoryGap ν C) (secondHistoryGap ν C))
    (o L : ℕ) (hrepair : 4*(L*secondError J (secondHistoryGap ν C) (secondHistoryGap ν C)) ≤ g) :
    let d := secondHistoryGap ν C
    ∃ V : Disorder → unitaryGroup (Config L) ℂ,
      (∀ ω, (inEigenbasis (V ω) (boxHam J Δ ω o L)).IsDiag) ∧
      ∀ i m, law {ω | ∃ a n, 163*m+2629 ≤ n ∧ 32*(L*secondError J d d)/g < tail (V ω) i a n} ≤
        ENNReal.ofReal (g^ν*C^L) + 2*(ENNReal.ofReal (163/512))^m := by
  classical
  let d := secondHistoryGap ν C
  have hd : 0 < d := by dsimp [d,secondHistoryGap]; positivity
  let c ω := guardPartition (Finset.univ \ secondGood J Δ ω o L d d) 81
  have chooseV (ω : Disorder) : ∃ V : unitaryGroup (Config L) ℂ,
      (inEigenbasis V (boxHam J Δ ω o L)).IsDiag ∧
      (BoxSep J Δ ω o L g → ∀ i r, HeavyTail.blockSites (c ω) ((c ω).index i) ⊆ ball i r →
        ∀ a n, r+2629 ≤ n → tail V i a n ≤ 32*(L*secondError J d d)/g) := by
    by_cases h : BoxSep J Δ ω o L g
    · obtain ⟨_,V,_,_,_,hV,_,ht⟩ := h.repair_second_islands hg hd hd hJ hrepair
      exact ⟨V,hV,fun _ => ht⟩
    · let hH := boxHam_isHermitian J Δ ω o L
      refine ⟨star hH.eigenvectorUnitary,?_,fun hp => (h hp).elim⟩
      have he := hH.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at he
      rw [inEigenbasis,Unitary.coe_star,star_star,he]
      exact isDiag_diagonal _
  choose V he ht using chooseV
  refine ⟨V,he,?_⟩
  intro i m
  refine (measure_mono (t := {ω | ¬ BoxSep J Δ ω o L g} ∪
    {ω | ¬ HeavyTail.blockSites (c ω) ((c ω).index i) ⊆ ball i (163*m)}) ?_).trans
    ((measure_union_le ..).trans (add_le_add (lla o L g hg) (lla.law_secondIsland_radius hν o L i m)))
  rintro ω ⟨a,n,hn,hbad⟩
  by_cases hp : BoxSep J Δ ω o L g
  · exact Or.inr fun hb => hbad.not_ge (ht ω hp i (163*m) hb a n hn)
  · exact Or.inl hp

/-- Quartic remainder coefficient of the two physical sweeps at equal thresholds. -/
def quarticCoefficient (d : ℝ) : ℝ := 420*(8*2^49/d)*(1536/d)^2

/-- A single quartic test at length N gives an exact interacting spin frame
at every length through N, with geometric Pauli tails outside a random radius.
Both decay rates and the radius offset are independent of N. -/
theorem LLA.quartic_stopping_tails {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0 < ν)
    (hJ : |J| ≤ secondHopping (secondHistoryGap ν C) (secondHistoryGap ν C))
    {N L : ℕ} (hL : L ≤ N) (o : ℕ)
    (budget : 32*((N:ℝ)+1)*(quarticCoefficient (secondHistoryGap ν C)*|J|^4)*2^N ≤
      historyGap ν C N) :
    ∃ V : Disorder → unitaryGroup (Config L) ℂ,
      (∀ ω, (inEigenbasis (V ω) (boxHam J Δ ω o L)).IsDiag) ∧
      ∀ i m, law {ω | ∃ a n, 163*m+2629 ≤ n ∧ (1/2:ℝ)^n < tail (V ω) i a n} ≤
        3*(ENNReal.ofReal (1/2))^m := by
  let d := secondHistoryGap ν C
  let g := historyGap ν C L
  let B := quarticCoefficient d * |J|^4
  have hd : 0 < d := by dsimp [d,secondHistoryGap]; positivity
  have hg : 0 < g := by dsimp [g,historyGap]; positivity
  have hB : 0 ≤ B := by dsimp [B,quarticCoefficient]; positivity
  have quartic : secondError J d d ≤ B := secondError_le_fourth hd hd hJ
  have volume : (L:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast (by omega : L ≤ N+1)
  have cap : 32*((L:ℝ)*B)*2^L ≤ g := calc
    _ ≤ 32*((N:ℝ)+1)*B*2^N := by
      rw [← mul_assoc (32:ℝ)]
      gcongr
      norm_num
    _ ≤ historyGap ν C N := budget
    _ ≤ g := historyGap_antitone hν C hL
  have rem : (L:ℝ)*secondError J d d ≤ (L:ℝ)*B := mul_le_mul_of_nonneg_left quartic (by positivity)
  have base : 32*((L:ℝ)*B) ≤ 32*((L:ℝ)*B)*2^L :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have repair : 4*((L:ℝ)*secondError J d d) ≤ g := by
    linarith [base.trans cap, show 0 ≤ (L:ℝ)*B by positivity]
  have floorBound : 32*((L:ℝ)*secondError J d d)/g ≤ (1/2:ℝ)^L := by
    rw [one_div,inv_pow, inv_eq_one_div,div_le_div_iff₀ hg (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rem (by norm_num)) (by positivity)).trans cap
  obtain ⟨V,diag,tails⟩ := lla.exact_second_island_tails hν hg hJ o L repair
  refine ⟨V,diag,?_⟩
  intro i m
  by_cases hm : m ≤ L
  · refine (measure_mono (t := {ω | ∃ a n, 163*m+2629 ≤ n ∧
        32*((L:ℝ)*secondError J d d)/g < tail (V ω) i a n}) ?_).trans ((tails i m).trans ?_)
    · rintro ω ⟨a,n,hn,bad⟩
      by_cases long : L ≤ n
      · rw [MBL.tail_eq_zero _ _ _ long] at bad
        exact (not_lt_of_ge (by positivity) bad).elim
      · exact ⟨a,n,hn,(floorBound.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.le_of_not_ge long))).trans_lt bad⟩
    · let q := ENNReal.ofReal (1/2)
      have qle : q ≤ 1 := by dsimp [q]; norm_num
      have parent : ENNReal.ofReal (g^ν*C^L) ≤ q^m :=
        (historyGap_rate_of_le hν C (le_refl L)).trans
          ((pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by norm_num : (1:ℝ)/128 ≤ 1/2)) L).trans
            (pow_le_pow_right_of_le_one' qle hm))
      have island := pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by norm_num : (163:ℝ)/512 ≤ 1/2)) m
      exact (add_le_add parent (mul_le_mul_right island 2)).trans_eq (by dsimp [q]; ring)
  · have empty : {ω | ∃ a n, 163*m+2629 ≤ n ∧ (1/2:ℝ)^n < tail (V ω) i a n} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨a,n,hn,bad⟩
      rw [MBL.tail_eq_zero _ _ _ (by omega : L ≤ n)] at bad
      exact (not_lt_of_ge (by positivity) bad)
    rw [empty,measure_empty]
    exact zero_le

end BoundedMBL
