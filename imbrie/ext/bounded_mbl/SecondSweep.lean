import imbrie.ext.bounded_mbl.ResidualWindow

/-! # A second physical sweep away from retained hoppings -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- A radius-25 gate is clear of the retained hoppings and its physical
window passes the new gap test. -/
def secondGood (J Δ : ℝ) (ω : Disorder) (o L : ℕ) (δ γ : ℝ) : Finset (Fin L) :=
  open Classical in Finset.univ.filter fun j =>
    (∀ k ∈ ball j 26, k.val+1 < L → k ∈ goodHoppings J Δ ω o L δ) ∧
      BoxSep J Δ ω (o+residualStart j 24) (residualLength j 24) γ

def secondAngle (J δ γ : ℝ) : ℝ := 4*2^49*sweepError J δ/(γ-200*|J|)

def secondError (J δ γ : ℝ) : ℝ := 420*secondAngle J δ γ*sweepError J δ

private theorem fixed_of_commute (S : unitaryGroup (Config L) ℂ) {X : Op L}
    (hc : Commute (S : Op L) X) : inEigenbasis S X = X := by
  rw [inEigenbasis,hc.eq,Matrix.mul_assoc,show (S : Op L)*star (S : Op L) = 1 from
    Unitary.coe_mul_star_self S,mul_one]

theorem far_balls {j k : Fin L} {r d : ℕ} (hk : k ∉ ball j (d+r)) :
    Disjoint (ball j d) (ball k r) := by
  apply disjoint_ball
  simp [ball] at hk
  unfold Nat.dist
  omega

/-- A diagonalizing rotation with diagonal overlap at least one half changes
each diagonal energy by at most twice the perturbation norm. -/
theorem shift_norm {A E D : Op L} (S : unitaryGroup (Config L) ℂ)
    (hA : A.IsDiag) (hd : D.IsDiag) (he : D = inEigenbasis S (A+E))
    (hn : ‖(S : Op L)-1‖ ≤ 1/2) : ‖D-A‖ ≤ 2*‖E‖ := by
  have hinter : (S : Op L)*(A+E) = D*(S : Op L) := by
    rw [he,inEigenbasis,Matrix.mul_assoc ((S : Op L)*(A+E)),Unitary.coe_star_mul_self,mul_one]
  rw [← (hd.sub hA).diagonal_diag,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro s
  have hu : 1/2 ≤ ‖(S : Op L) s s‖ := by
    have h := (entry_le_norm ((S : Op L)-1) s s).trans hn
    simp only [Matrix.sub_apply,Matrix.one_apply_eq] at h
    have ht := norm_sub_norm_le (1 : ℂ) ((S : Op L) s s)
    rw [norm_one,norm_sub_rev] at ht
    linarith
  rw [mul_add,← hA.diagonal_diag,← hd.diagonal_diag] at hinter
  have h := congrFun (congrFun hinter s) s
  simp only [Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diag] at h
  have heq : (D s s-A s s)*(S : Op L) s s = ((S : Op L)*E) s s := by linear_combination -h
  have hb := (entry_le_norm ((S : Op L)*E) s s).trans_eq (CStarRing.norm_coe_unitary_mul ..)
  rw [← heq,norm_mul] at hb
  change ‖D s s-A s s‖ ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg (D s s-A s s))]

theorem rotate_sum {d r : ℕ} {j : Fin L} (S : unitaryGroup (Config L) ℂ)
    (hs : MFI.SupportedOn (ball j d) (S : Op L)) {u B : ℝ} (hn : ‖(S : Op L)-1‖ ≤ u)
    (T : Finset (Fin L)) (X : Fin L → Op L) (hx : ∀ k, MFI.SupportedOn (ball k r) (X k))
    (hB : 0 ≤ B) (hv : ∀ k, ‖X k‖ ≤ 2*B) :
    let change := inEigenbasis S (∑ k ∈ T, X k) - ∑ k ∈ T, X k
    MFI.SupportedOn (ball j (d+2*r)) change ∧ ‖change‖ ≤ (4*(2*(d+r)+1) : ℕ)*u*B := by
  let Y (k : Fin L) := inEigenbasis S (X k) - X k
  have he : inEigenbasis S (∑ k ∈ T, X k) - ∑ k ∈ T, X k = ∑ k ∈ T, Y k := by
    simp only [Y,inEigenbasis,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  dsimp only
  rw [he]
  refine ⟨fun i hi P => Commute.sum_right _ _ _ fun k _ => supported_difference hs (hx k) i hi P,?_⟩
  have hu := (norm_nonneg _).trans hn
  have bound (k : Fin L) : ‖Y k‖ ≤ 4*u*B := by
    refine (norm_conj_sub_le S (X k)).trans ?_
    calc
      _ ≤ 2*u*(2*B) := by gcongr; exact hv k
      _ = _ := by ring
  have far (k : Fin L) (_ : k ∈ Finset.univ) (hk : k ∉ ball j (d+r)) : ‖Y k‖ = 0 := by
    have hd : Disjoint (ball j d) (ball k r) := far_balls hk
    simp [Y,fixed_of_commute S (commute_supported_disjoint hs (hx k) hd)]
  calc
    _ ≤ ∑ k ∈ T, ‖Y k‖ := norm_sum_le ..
    _ ≤ ∑ k, ‖Y k‖ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ = ∑ k ∈ ball j (d+r), ‖Y k‖ := (Finset.sum_subset (Finset.subset_univ _) far).symm
    _ ≤ (2*(d+r)+1 : ℕ)*(4*u*B) := sum_local_norm_le Y j (d+r) (by positivity) bound
    _ = _ := by push_cast; ring

def replaceTerms (E D : Fin L → Op L) (T : Finset (Fin L)) (k : Fin L) :=
  if k ∈ T then E k else D k

theorem replace_step {d r : ℕ} {A H : Op L} (E D : Fin L → Op L) {u B : ℝ}
    (hB : 0 ≤ B) (hsupp : ∀ k, MFI.SupportedOn (ball k r) (E k) ∧ MFI.SupportedOn (ball k r) (D k))
    (hnorm : ∀ k, ‖E k‖ ≤ B ∧ ‖D k‖ ≤ 2*B)
    (T : Finset (Fin L)) (j : Fin L) (hj : j ∈ T) (S : unitaryGroup (Config L) ℂ)
    (hs : MFI.SupportedOn (ball j d) (S : Op L)) (hn : ‖(S : Op L)-1‖ ≤ u)
    (hgate : inEigenbasis S (A+E j) = A+D j) (hH : Commute (S : Op L) H) :
    let K (t : Finset (Fin L)) := A+H+∑ k, replaceTerms E D t k
    MFI.SupportedOn (ball j (d+2*r)) (inEigenbasis S (K T)-K (T.erase j)) ∧
      ‖inEigenbasis S (K T)-K (T.erase j)‖ ≤ (4*(2*(d+r)+1) : ℕ)*u*B := by
  let X := replaceTerms E D T
  let Z := ∑ k ∈ Finset.univ.erase j, X k
  have split (t : Finset (Fin L)) :
      A+H+∑ k, replaceTerms E D t k =
      (A+replaceTerms E D t j)+H+∑ k ∈ Finset.univ.erase j, replaceTerms E D t k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]; abel
  have same : ∑ k ∈ Finset.univ.erase j, replaceTerms E D (T.erase j) k = Z := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [X,replaceTerms,Finset.ne_of_mem_erase hk]
  dsimp only
  rw [split T,split (T.erase j),same]
  change MFI.SupportedOn _ (inEigenbasis S ((A+replaceTerms E D T j)+H+Z)-
    ((A+replaceTerms E D (T.erase j) j)+H+Z)) ∧ _
  have he : inEigenbasis S ((A+replaceTerms E D T j)+H+Z)-((A+replaceTerms E D (T.erase j) j)+H+Z) =
      inEigenbasis S Z-Z := by
    have add (X Y : Op L) : inEigenbasis S (X+Y) = inEigenbasis S X+inEigenbasis S Y := by
      simp only [inEigenbasis,mul_add,add_mul]
    simp only [replaceTerms,hj,Finset.notMem_erase,ite_true,ite_false]
    rw [add,add,hgate,fixed_of_commute S hH]
    abel
  change _ ∧ ‖inEigenbasis S ((A+replaceTerms E D T j)+H+Z)-((A+replaceTerms E D (T.erase j) j)+H+Z)‖ ≤ _
  rw [he]
  apply rotate_sum S hs hn (Finset.univ.erase j) X _ hB
  · intro k; dsimp [X,replaceTerms]; split_ifs
    · exact (hnorm k).1.trans (by linarith)
    · exact (hnorm k).2
  · intro k; dsimp [X,replaceTerms]; split_ifs
    · exact (hsupp k).1
    · exact (hsupp k).2

/-- On each passing window the quadratic first-sweep term is replaced by a
diagonal shift. The new Hermitian errors are quartic at fixed gap thresholds. -/
theorem physical_second_sweep {J Δ δ γ : ℝ} (hδ : 0 < δ) (hsmall : 76*|J| ≤ δ)
    (hγ : 0 < γ) (hwindow : 400*|J| ≤ γ) (hpert : 8*sweepError J δ ≤ γ-200*|J|)
    (hangle : secondAngle J δ γ ≤ 1/2) (ω : Disorder) (o L : ℕ) :
    let G := goodHoppings J Δ ω o L δ
    let P := secondGood J Δ ω o L δ γ
    ∃ (W : unitaryGroup (Config L) ℂ) (D : Op L) (E R : Fin L → Op L),
      inEigenbasis W (boxHam J Δ ω o L) = D + (∑ k ∈ Finset.univ \ G, cutBond J 0 k) +
        (∑ k ∈ Finset.univ \ P, E k) + ∑ k, R k ∧ D.IsDiag ∧
      (∃ d : Fin L → Op L, D = boxHam 0 Δ ω o L + ∑ k ∈ P, d k ∧
        ∀ k, MFI.SupportedOn (ball k 27) (d k) ∧ (d k).IsDiag ∧ (d k).IsHermitian ∧ ‖d k‖ ≤ 2*sweepError J δ) ∧
      (∀ i Q, MFI.SupportedOn (ball i 2629) (inEigenbasis W (siteOp i Q))) ∧
      (∀ k, MFI.SupportedOn (ball k 24) (E k) ∧ ‖E k‖ ≤ sweepError J δ ∧ (E k).IsHermitian) ∧
      ∀ k, MFI.SupportedOn (ball k 2629) (R k) ∧ ‖R k‖ ≤ secondError J δ γ ∧
        (R k).IsHermitian ∧ (k ∉ P → R k = 0) := by
  classical
  let B := sweepError J δ
  let u := secondAngle J δ γ
  let A := boxHam 0 Δ ω o L
  let G := goodHoppings J Δ ω o L δ
  let P := secondGood J Δ ω o L δ γ
  let H := ∑ k ∈ Finset.univ \ G, cutBond J 0 k
  have hA : A.IsDiag := by rw [show A = _ from boxHam_zero_diagonal ..]; exact isDiag_diagonal _
  have hb : 0 ≤ B := by dsimp [B,sweepError]; positivity [show 0 < δ-12*|J| by linarith [abs_nonneg J]]
  have hu : 0 ≤ u := by dsimp only [u,secondAngle]; positivity [show 0 < γ-200*|J| by linarith [abs_nonneg J]]
  obtain ⟨U,E,hU,hsite,hE⟩ := physical_first_sweep_local (Δ := Δ) hδ hsmall ω o L
  have gate (j : Fin L) (hj : j ∈ P) : ∃ S : unitaryGroup (Config L) ℂ,
      MFI.SupportedOn (ball j 25) (S : Op L) ∧ (inEigenbasis S (A+E j)).IsDiag ∧ ‖(S : Op L)-1‖ ≤ u := by
    have hlen : residualLength j 24 ≤ 51 := by unfold residualLength residualStart; omega
    have hhop : (residualLength j 24-1 : ℕ)*(2*|J|) ≤ 100*|J| := by
      have h := mul_le_mul_of_nonneg_right (show ((residualLength j 24-1 : ℕ):ℝ) ≤ 50 by exact_mod_cast (by omega : residualLength j 24-1 ≤ 50)) (show 0 ≤ 2*|J| by positivity)
      linarith
    simpa only [A,u,secondAngle,show (2:ℝ)*(100*|J|) = 200*|J| by ring] using
      (Finset.mem_filter.mp hj).2.2.rotate_supported j hγ hhop (by linarith)
        (hE j).1 (hE j).2.2.1 (hE j).2.1 (by linarith)
  let S (j : Fin L) := if h : j ∈ P then (gate j h).choose else 1
  let D (j : Fin L) := if j ∈ P then inEigenbasis (S j) (A+E j)-A else 0
  have spec (j : Fin L) (hj : j ∈ P) := (gate j hj).choose_spec
  have propS (j : Fin L) (hj : j ∈ P) : MFI.SupportedOn (ball j 25) (S j : Op L) ∧
      (inEigenbasis (S j) (A+E j)).IsDiag ∧ ‖(S j : Op L)-1‖ ≤ u := by simpa [S,hj] using spec j hj
  have data (j : Fin L) : MFI.SupportedOn (ball j 27) (D j) ∧ (D j).IsDiag ∧ (D j).IsHermitian ∧ ‖D j‖ ≤ 2*B := by
    by_cases hj : j ∈ P
    · obtain ⟨hs,hd,hn⟩ := propS j hj
      simp only [D,hj,ite_true]
      refine ⟨?_,hd.sub hA,(isHermitian_inEigenbasis ((boxHam_isHermitian ..).add (hE j).2.2.1)).sub (boxHam_isHermitian ..),
        (shift_norm (S j) hA hd rfl (hn.trans hangle)).trans (by linarith [(hE j).2.1])⟩
      have he : inEigenbasis (S j) (A+E j)-A =
          (inEigenbasis (S j) A-A)+inEigenbasis (S j) (E j) := by simp only [inEigenbasis,mul_add,add_mul]; abel
      rw [he]
      have ha := partialHam_difference hs (0:ℝ) Δ ω o ∅
      have ha' : MFI.SupportedOn (ball j 27) (inEigenbasis (S j) A-A) := by simpa [partialHam,A] using ha
      have hinner : ball j 24 ⊆ ball j 27 := ball_subset_ball (by rw [Nat.dist_self]; decide)
      exact fun k hk Q => (ha' k hk Q).add_right (supported_conjugate hs ((hE j).1.mono hinner)
        (Or.inl (ball_subset_ball (by rw [Nat.dist_self]; decide))) k hk Q)
    · simp only [D,hj,ite_false,norm_zero]
      exact ⟨fun _ _ _ => Commute.zero_right _,isDiag_zero,Matrix.isHermitian_zero,by positivity⟩
  let K (t : Finset (Fin L)) := A+H+∑ k, replaceTerms E D t k
  have hK (t) : (K t).IsHermitian := by
    apply (partialHam_isHermitian J Δ ω o (Finset.univ \ G)).add
    unfold IsHermitian
    rw [conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [replaceTerms]; split_ifs
    · exact (hE k).2.2.1.eq
    · exact (data k).2.2.1.eq
  have start : SweepRemainder (boxHam J Δ ω o L) K Finset.univ (fun k => ball k 79) (420*u*B) := by
    refine ⟨U,fun _ => 0,?_,fun i Q => (hsite i Q).mono (ball_subset_ball (by rw [Nat.dist_self]; decide)),?_⟩
    · simpa [K,replaceTerms,partialHam,A,H,G] using hU
    · intro k
      exact ⟨fun _ _ _ => Commute.zero_right _,by rw [norm_zero]; positivity,isHermitian_zero,fun _ => rfl⟩
  obtain ⟨W,R,he,hW,hr⟩ := sweep_local P 25 79 (420*u*B) hK start (by
    intro j hj t ht
    obtain ⟨hs,hd,hn⟩ := propS j hj
    refine ⟨S j,hs,?_⟩
    apply (replace_step (d := 25) (r := 27) (A := A) (H := H) E D hb (fun k => ⟨(hE k).1.mono (ball_subset_ball (by rw [Nat.dist_self]; decide)),(data k).1⟩)
      (fun k => ⟨(hE k).2.1,(data k).2.2.2⟩) t j ht _ hs hn (by simp [D,hj]))
    apply Commute.sum_right
    intro k hk
    by_cases hphys : k.val+1 < L
    · have hfar : k ∉ ball j 26 := fun hk' => (Finset.mem_sdiff.mp hk).2 ((Finset.mem_filter.mp hj).2.1 k hk' hphys)
      exact commute_supported_disjoint hs (supported_cut k J 0) (far_balls hfar)
    · simp [cutBond,hphys])
  let diag := A+∑ k ∈ P, D k
  refine ⟨W,diag,E,R,?_,hA.add ?_,⟨D,rfl,data⟩,hW,fun k => ⟨(hE k).1,(hE k).2.1,(hE k).2.2.1⟩,
    fun k => ⟨(hr k).1,(hr k).2.1,(hr k).2.2.1,fun hk => (hr k).2.2.2 (by simpa using hk)⟩⟩
  · rw [he]
    have split : ∑ k, replaceTerms E D (Finset.univ \ P) k = (∑ k ∈ Finset.univ \ P, E k)+∑ k ∈ P, D k := by
      rw [← Finset.sum_sdiff (Finset.subset_univ P)]
      congr 1 <;> apply Finset.sum_congr rfl
      · intro k hk; simp [replaceTerms,hk]
      · intro k hk; simp [replaceTerms,hk]
    dsimp only [K,diag]
    rw [split]; abel
  · intro s t hst
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k _ => (data k).2.1 hst

end BoundedMBL
