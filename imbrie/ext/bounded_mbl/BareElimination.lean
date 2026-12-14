import imbrie.ext.bounded_mbl.PhysicalElimination

/-! # The weighted elimination on the physical random-field XXZ chain -/

open MBL Matrix NormedSpace MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace BoundedMBL
namespace Interaction

variable {L : ℕ}

/-- The bare XX and YY hopping on each bond, indexed also at the right
endpoint where it is zero. -/
def hopping (J : ℝ) (L : ℕ) : Interaction L (Fin L) where
  region k := ball k 1
  term k := cutBond J 0 k
  supported k := by simpa only [localize_cutBond] using MFI.supportedOn_localize (ball k 1) (cutBond J 0 k)

theorem hopping_bounded (J : ℝ) (L : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (hopping J L).Bounded W (6*Real.exp (W*3)*|J|) := by
  let V := hopping J L
  intro i
  have term (k : Fin L) : V.weight W k ≤ Real.exp (W*3)*(2*|J|) := by
    have size : ((ball k 1).card : ℝ) ≤ 3 := by exact_mod_cast MFI.card_ball_le k 1
    simpa only [weight,V,hopping] using mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left size hW))
      (by simpa using norm_cutBond_le J 0 k : ‖cutBond J 0 k‖ ≤ 2*|J|) (norm_nonneg _) (Real.exp_pos _).le
  change (∑ k, if i ∈ ball k 1 then V.weight W k else 0) ≤ _
  rw [← Finset.sum_filter]
  have eq : Finset.univ.filter (fun k : Fin L => i ∈ ball k 1)=ball i 1 := by ext k; simp [ball,and_comm]
  rw [eq]
  have sz : ((ball i 1).card : ℝ) ≤ 3 := by exact_mod_cast MFI.card_ball_le i 1
  calc
    _ ≤ ∑ _k ∈ ball i 1,Real.exp (W*3)*(2*|J|) := Finset.sum_le_sum fun k _ => term k
    _ = (ball i 1).card*(Real.exp (W*3)*(2*|J|)) := by simp [nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right sz (by positivity)).trans_eq (by ring)

theorem bare_real_diagonal (Δ : ℝ) (ω : Disorder) (o L : ℕ) : (physical 0 Δ ω o L).RealDiagonal := by
  intro k
  let A := (physical 0 Δ ω o L).term k
  have herm : A.IsHermitian :=
    (isHermitian_real_smul _ (isHermitian_siteOp_pauli k 2)).add (cutBond_isHermitian ..)
  have diag : A.IsDiag := by
    dsimp [A,physical,cutBond]
    split_ifs <;> simp only [zero_smul,zero_add,zz,Anderson.siteOp_pauli_two,diagonal_mul_diagonal]
    all_goals intro s t ne; simp [Matrix.diagonal_apply_ne _ ne]
  exact diag.diagonal_diag.symm.trans (congrArg diagonal (funext fun s => (herm.coe_re_apply_self s).symm))

end Interaction

/-- Each retained physical hopping is attached to a failed comparison
interval of length at most thirteen. -/
def retainedBare (J Δ : ℝ) (ω : Disorder) (o L : ℕ) (g : ℝ) : Interaction L (Fin L) :=
  open Classical in (Interaction.hopping J L).select fun x => ¬ passingCore J Δ ω o id (fun _ => 5) (fun _ => g) x

/-- The constants correspond to input weight one, intermediate weight one
half, output weight one quarter and a four-site spectator collar. -/
def bareLieFactor : ℝ := 16*Real.exp 1*(144*Real.exp 8)

/-- Lie-series factor at spatial weight `W` before the four-site collar. -/
def bareLieFactorAt (W : ℝ) : ℝ := 16*Real.exp 1*(144*Real.exp (W*8))/W

/-- For a common volume-independent hopping interval the exact transformed
XXZ Hamiltonian is its bare diagonal plus the failed hoppings plus a finite
interval interaction of quadratic weighted strength. -/
theorem physical_bare_elimination_at_weight {W : ℝ} (hW : 0 < W) (J Δ : ℝ) (ω : Disorder) (o L : ℕ) {g : ℝ} (hg : 0 < g)
    (small : (2*(bareLieFactorAt W)+176)*(6*Real.exp (W*3)*|J|) ≤ g) :
    let b := 6*Real.exp (W*3)*|J|
    ∃ (A : Interaction L (Fin L)) (U : unitaryGroup (Config L) ℂ)
      (R : Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
      (U : Op L)=exp A.total ∧ star A.total = -A.total ∧ A.Intervals ∧ A.Bounded W (144*Real.exp (W*8)*b/g) ∧
      inEigenbasis U (boxHam J Δ ω o L) =
        boxHam 0 Δ ω o L+(retainedBare J Δ ω o L g).total+R.total ∧
      R.Intervals ∧ R.Bounded (W/4) (4*(bareLieFactorAt W)*b^2/g) := by
  classical
  let b := 6*Real.exp (W*3)*|J|
  let D := Interaction.physical 0 Δ ω o L
  let V := Interaction.hopping J L
  let a := 144*Real.exp (W*8)*b/g
  let q := (bareLieFactorAt W)*b/g
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hK : 0 ≤ (bareLieFactorAt W) := by unfold bareLieFactorAt; positivity
  have ratio : q ≤ 1/2 := by
    apply (div_le_iff₀ hg).mpr
    change (2*(bareLieFactorAt W)+176)*b ≤ g at small
    linarith only [small,hb]
  have margin : 176*b ≤ g := by
    change (2*(bareLieFactorAt W)+176)*b ≤ g at small
    linarith [mul_nonneg hK hb]
  have ne : (0:ℝ) < g/8 := by positivity
  have dt : (D.long 4).Bounded W 0 := by
    intro i
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro k _
    have len : (D.region k).card < 4 := by
      exact lt_of_le_of_lt (MFI.card_ball_le k 1) (by decide : 2*1+1<4)
    simp [Interaction.long,Interaction.select,Interaction.weight,Nat.not_le.mpr len]
  have form : inEigenbasis (1 : unitaryGroup (Config L) ℂ) (boxHam J Δ ω o L) = D.total+V.total := by
    change (1 : Op L)*boxHam J Δ ω o L*star (1 : Op L) = _
    rw [one_mul,star_one,mul_one]
    exact boxHam_eq_zero_add_hopping J Δ ω o
  have pull (x : Fin L) (X : Op L) (hs : MFI.SupportedOn (ball x (1+4)) X) (_hz : X*X=0) :
      let Y := (Unitary.conjStarAlgAut ℂ (Op L) (1 : unitaryGroup (Config L) ℂ)).symm X
      let H := boxHam J Δ ω o L
      ∃ Z, MFI.SupportedOn (ball x 5) Z ∧ ‖Z-Y‖ ≤ 0*‖Y‖ ∧ ‖H*(Z-Y)-(Z-Y)*H‖ ≤ 0*‖Y‖ := by
    have eq : (Unitary.conjStarAlgAut ℂ (Op L) (1 : unitaryGroup (Config L) ℂ)).symm X = X := by
      change star (1 : Op L)*X*1=X
      simp
    dsimp only
    rw [eq]
    exact ⟨X,hs,by simp,by simp⟩
  have am : ((2/(g/8))*Real.exp (W*(2*(4:ℕ))))*((2*4+1 : ℕ)*b) = a := by dsimp [a]; norm_num; ring
  have qm : 4*Real.exp 1*a/(W/2-W/4) = q := by
    dsimp [a,q,bareLieFactorAt]; rw [show W/2-W/4=W/4 by ring]; ring
  have run := Interaction.physical_elimination D V (Interaction.bare_real_diagonal Δ ω o L)
    (Interaction.intervals_of_balls id (fun _ => 1) (fun _ => rfl)) id (fun _ => 1) (fun _ => 5) 4
    (fun _ => rfl) (fun x => cutBond_isHermitian J 0 x) (fun x => funext (cutBond_zero_diag J x))
    (ν := W/4) (μ := W/2) (σ := W) (by positivity) (by linarith) (by linarith) hb le_rfl ne dt
    (Interaction.hopping_bounded J L hW.le) J Δ ω o 1 form (fun _ => g) (fun _ => 0) (fun _ => 0)
    (fun _ => hg) (fun _ => le_rfl) pull (fun x _ _ => by
      have card : ((ball x (1+4)).card : ℝ) ≤ 11 := by exact_mod_cast MFI.card_ball_le x (1+4)
      simp only [id_eq,add_zero,sub_zero,zero_mul,Real.sqrt_zero,mul_one,mul_zero]
      linarith only [margin,mul_le_mul_of_nonneg_right card hb])
  dsimp only at run
  rw [am,qm] at run
  obtain ⟨A,U,R,eq,skew,ai,ab,form',ri,rb⟩ := run (by linarith)
  refine ⟨A,U,R,eq,skew,ai,ab,by rw [mul_one] at form'; exact form',ri,?_⟩
  intro i
  refine (rb i).trans ?_
  simp only [mul_zero,zero_div,add_zero]
  apply (div_le_iff₀ (show 0 < 1-q by linarith)).mpr
  have eqb : 4*(bareLieFactorAt W)*b^2/g = 4*b*q := by dsimp [q]; ring
  rw [eqb]
  nlinarith only [mul_nonneg (mul_nonneg hb (by dsimp [q]; positivity : 0 ≤ q)) (sub_nonneg.mpr ratio)]

/-- For a common volume-independent hopping interval the exact transformed
XXZ Hamiltonian is its bare diagonal plus the failed hoppings plus a finite
interval interaction of quadratic weighted strength. -/
theorem physical_bare_elimination (J Δ : ℝ) (ω : Disorder) (o L : ℕ) {g : ℝ} (hg : 0 < g)
    (small : (2*bareLieFactor+176)*(6*Real.exp 3*|J|) ≤ g) :
    let b := 6*Real.exp 3*|J|
    ∃ (A : Interaction L (Fin L)) (U : unitaryGroup (Config L) ℂ)
      (R : Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
      (U : Op L)=exp A.total ∧ star A.total = -A.total ∧ A.Intervals ∧ A.Bounded 1 (144*Real.exp 8*b/g) ∧
      inEigenbasis U (boxHam J Δ ω o L) =
        boxHam 0 Δ ω o L+(retainedBare J Δ ω o L g).total+R.total ∧
      R.Intervals ∧ R.Bounded (1/4) (4*bareLieFactor*b^2/g) := by
  have factor : bareLieFactorAt 1=bareLieFactor := by simp [bareLieFactorAt,bareLieFactor]
  simpa only [one_mul,factor] using physical_bare_elimination_at_weight (W := 1) (by norm_num)
    J Δ ω o L hg (by simpa only [one_mul,factor] using small)

/-- For any requested spatial weight and generator budget a positive hopping
interval works at every length. The budget and weight can be chosen after
fixing the exponential cost of the LLA gap tests. -/
theorem physical_bare_start {W η g : ℝ} (hW : 0 < W) (hη : 0 < η) (hg : 0 < g) :
    ∃ J₀ K : ℝ, 0 < J₀ ∧ 0 < K ∧ ∀ J Δ : ℝ, |J| ≤ J₀ → ∀ ω o L,
      ∃ (A : Interaction L (Fin L)) (U : unitaryGroup (Config L) ℂ)
        (R : Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
        (U : Op L)=exp A.total ∧ star A.total = -A.total ∧ A.Intervals ∧ A.Bounded W η ∧
        inEigenbasis U (boxHam J Δ ω o L) =
          boxHam 0 Δ ω o L+(retainedBare J Δ ω o L g).total+R.total ∧
        R.Intervals ∧ R.Bounded (W/4) (K*|J|^2) := by
  let b := 6*Real.exp (W*3)
  let H := 144*Real.exp (W*8)
  let Q := bareLieFactorAt W
  have hb : 0 < b := by dsimp [b]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hQ : 0 < Q := by dsimp [Q,bareLieFactorAt]; positivity
  refine ⟨min (g/((2*Q+176)*b)) (η*g/(H*b)),4*Q*b^2/g,lt_min (by positivity) (by positivity),by positivity,?_⟩
  intro J Δ hop ω o L
  have small := (le_div_iff₀ (show 0 < (2*Q+176)*b by positivity)).mp (hop.trans (min_le_left ..))
  have cost := (le_div_iff₀ (mul_pos hH hb)).mp (hop.trans (min_le_right ..))
  obtain ⟨A,U,R,eq,sk,ints,hA,form,ri,hR⟩ := physical_bare_elimination_at_weight hW J Δ ω o L hg
    (show (2*Q+176)*(b*|J|) ≤ g by linarith only [small])
  refine ⟨A,U,R,eq,sk,ints,fun i => (hA i).trans ?_,form,ri,fun i => (hR i).trans_eq ?_⟩
  · apply (div_le_iff₀ hg).mpr
    change H*(b*|J|) ≤ η*g
    linarith only [cost]
  · change 4*Q*(b*|J|)^2/g = 4*Q*b^2/g*|J|^2
    ring

/-- LLA bounds the chance that any retained initial term meets a specified site. -/
theorem LLA.law_retained_bare {J Δ ν C g : ℝ} (lla : LLA J Δ ν C) (hg : 0 < g)
    (o L : ℕ) (i : Fin L) :
    law {ω | ∃ x, i ∈ ball x 1 ∧ (retainedBare J Δ ω o L g).term x ≠ 0} ≤
      3*ENNReal.ofReal (g^ν*(1+|C|)^13) := by
  classical
  let I := Finset.univ.filter (fun x : Fin L => i ∈ ball x 1)
  have sub : {ω | ∃ x, i ∈ ball x 1 ∧ (retainedBare J Δ ω o L g).term x ≠ 0} ⊆
      {ω | ∃ x, i ∈ ball x 1 ∧ cutBond J 0 x ≠ 0 ∧ ¬ passingCore J Δ ω o id (fun _ => 5) (fun _ => g) x} := by
    rintro ω ⟨x,hit,nz⟩
    by_cases pass : passingCore J Δ ω o id (fun _ => 5) (fun _ => g) x
    · exact (nz (by simp [retainedBare,Interaction.select,pass])).elim
    · exact ⟨x,hit,by simpa [retainedBare,Interaction.select,Interaction.hopping,pass] using nz,pass⟩
  refine ((measure_mono sub).trans (lla.law_retained_core o id (fun _ => 1) (fun _ => 5) (fun _ => g)
    (fun _ => hg) (fun _ x => cutBond J 0 x) i)).trans ?_
  have counts : I=ball i 1 := by ext x; simp [I,ball,and_comm]
  have cap (x : Fin L) : C^(residualLength x 5) ≤ (1+|C|)^13 := by
    have size : residualLength x 5 ≤ 13 := by unfold residualLength residualStart; omega
    calc
      _ ≤ |C|^(residualLength x 5) := by simpa only [abs_pow] using le_abs_self (C^(residualLength x 5))
      _ ≤ (1+|C|)^(residualLength x 5) := by gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg C]) size
  change (∑ x ∈ I, _) ≤ _
  refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (g^ν*(1+|C|)^13))
    (fun x _ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cap x) (Real.rpow_nonneg hg.le _)))).trans ?_
  rw [counts,Finset.sum_const,nsmul_eq_mul]
  gcongr
  exact_mod_cast MFI.card_ball_le i 1

end BoundedMBL
