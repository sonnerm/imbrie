import imbrie.FirstQuadraticRemainder
import imbrie.FirstRemainderTrial
import imbrie.FiniteScaleGapTest

/-! # The actual quadratic trial before singleton repair -/

noncomputable section
open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale Interaction
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.QuadraticTrial
open FrozenSector FiniteScaleHull

variable {L : ℕ}

def gapFloor (t : ℝ) : ℝ := Real.exp (-t/100)

/-- Use the same fixed disorder chunk for every transition at this center. -/
def passes (t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) : Prop :=
  chunk o i.val 4 ω ∉ gapTest 4 (gapFloor t)

theorem passes_iff (t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    passes t o ω i ↔ chunk o i.val 4 ω ∉ gapTest 4 (gapFloor t) := Iff.rfl

/-- Passing the enclosing chunk controls all bare gaps supported on the
radius-one source, with any common exterior spins. -/
theorem gap_of_pass (t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L)
    (pass : passes t o ω i) (s u : Config L) (ne : s ≠ u)
    (agree : ∀ j ∉ ball i 1, s j = u j) :
    gapFloor t < |bareEnergy ω o s-bareEnergy ω o u| := by
  let S := ball i 1
  have inside : i ∈ S := by simp [S,ball]
  let a := S.min' ⟨i,inside⟩
  let b := S.max' ⟨i,inside⟩
  have ma : a ∈ S := S.min'_mem _
  have mb : b ∈ S := S.max'_mem _
  have shape : S = Finset.Icc a b := by
    apply Finset.Subset.antisymm
    · exact fun j hj => Finset.mem_Icc.mpr ⟨S.min'_le j hj,S.le_max' j hj⟩
    · intro j hj
      obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hj
      change a.val ≤ j.val at lo
      change j.val ≤ b.val at up
      simp only [S,ball,Finset.mem_filter,Finset.mem_univ,true_and] at ma mb ⊢
      omega
  have card : S.card = b.val+1-a.val := by rw [shape,Fin.card_Icc]
  have order : a.val ≤ b.val := S.min'_le _ mb
  have end_lt := b.isLt
  let I : Interval L S.card := ⟨a.val,by omega⟩
  have start : I.start = a.val := rfl
  have finish : I.start+S.card = b.val+1 := by omega
  have memb (j : Fin L) : j ∈ S ↔ I.start ≤ j.val ∧ j.val < I.start+S.card := by
    rw [finish,start,shape,Finset.mem_Icc]
    change (a.val ≤ j.val ∧ j.val ≤ b.val) ↔ _
    omega
  let S₀ : Config S.card := fun j => s (I.site j)
  let U₀ : Config S.card := fun j => u (I.site j)
  have fill (v : Config L) (same : ∀ j ∉ S, s j = v j) :
      I.fill s (fun j => v (I.site j)) = v := by
    funext j
    by_cases hit : I.start ≤ j.val ∧ j.val < I.start+S.card
    · have idx : I.site ⟨j.val-I.start,by omega⟩ = j := Fin.ext (by
        change I.start+(j.val-I.start) = j.val
        omega)
      simp only [Interval.fill,dite_eq_left hit,idx]
    · simp only [Interval.fill,dite_eq_right hit]
      exact same j (mt (memb j).mp hit)
  have hs : I.fill s S₀ = s := fill s (fun _ _ => rfl)
  have hu : I.fill s U₀ = u := fill u agree
  have diff : S₀ ≠ U₀ := fun eq => ne (hs.symm.trans ((congrArg (I.fill s) eq).trans hu))
  apply lt_of_not_ge
  intro small
  apply pass
  apply gapTest_of_frozen I s S₀ U₀ diff o ω i.val 4
  · simp only [S,ball,Finset.mem_filter,Finset.mem_univ,true_and] at ma
    omega
  · simp only [S,ball,Finset.mem_filter,Finset.mem_univ,true_and] at mb
    omega
  · rwa [hs,hu]

/-- Actual grouped quadratic bank before any paid rotations. -/
abbrev bank (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :=
  FirstField.quadraticBank γ (Real.exp (-t/20)) o ω L

def diagonalBank (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) : Interaction L (Fin L) :=
  (bank γ t o ω L).diagPart

def accepted (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) : Interaction L (Fin L) :=
  (bank γ t o ω L).offPart.select (passes t o ω)

def deferred (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) : Interaction L (Fin L) :=
  (bank γ t o ω L).offPart.select (fun i => ¬ passes t o ω i)

theorem accepted_term (γ t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    (accepted γ t o ω L).term i =
      if passes t o ω i then (bank γ t o ω L).offPart.term i else 0 := rfl

theorem deferred_term (γ t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    (deferred γ t o ω L).term i =
      if ¬ passes t o ω i then (bank γ t o ω L).offPart.term i else 0 := rfl

theorem accepted_region (γ t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    (accepted γ t o ω L).region i = ball i 1 := rfl

theorem deferred_region (γ t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    (deferred γ t o ω L).region i = ball i 1 := rfl

theorem quadratic_split (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    (bank γ t o ω L).total =
      (diagonalBank γ t o ω L).total+(accepted γ t o ω L).total+(deferred γ t o ω L).total := by
  have split := Interaction.select_complement (bank γ t o ω L).offPart (passes t o ω)
  change (bank γ t o ω L).offPart.total =
    (accepted γ t o ω L).total + (deferred γ t o ω L).total at split
  have diag := (bank γ t o ω L).diagPart_total
  have off := (bank γ t o ω L).offPart_total
  change _ = (bank γ t o ω L).diagPart.total + _ + _
  rw [add_assoc, ← split, diag, off]
  abel

private theorem entry_agree {S : Region L} {A : Op L} (loc : MFI.SupportedOn S A)
    {s u : Config L} (h : A s u ≠ 0) : ∀ j ∉ S, s j = u j := by
  intro i hi
  by_contra ne
  exact h (HeavyTail.apply_eq_zero_of_commute_z _ i (loc i hi (pauli 2)).symm s u ne)

private theorem ball_one_two {i j : Fin L} (near : j ∈ ball i 1) :
    ball j 1 ⊆ ball i 2 := by
  intro k hk
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near hk ⊢
  omega

/-- The bare generator is literally supported in the radius-two collar
because its denominators read only the nearest-neighbour environment. -/
def generator (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) : Interaction L (Fin L) where
  region i := ball i 2
  term i := swGenerator (bareEnergy ω o) ((accepted γ t o ω L).term i)
  supported i := by
    let V := (accepted γ t o ω L).term i
    have someSupport : MFI.SupportedOn (ball i 1) V := (accepted γ t o ω L).supported i
    have eq : swGenerator (bareEnergy ω o) V =
        swGenerator (fun s => bareEnergy ω o (splice (ball i 2) s 0)) V := by
      ext s u
      by_cases zero : V s u = 0
      · simp [swGenerator,zero]
      · simp only [swGenerator,Matrix.of_apply,
          FirstRemainderTrial.bare_gap_local ω o (ball i 1) (ball i 2)
            (fun _ hj => ball_one_two hj) s u (entry_agree someSupport zero)]
    change MFI.SupportedOn (ball i 2) (swGenerator (bareEnergy ω o) V)
    rw [eq]
    exact swGenerator_frozen_support _ _ (someSupport.mono (MFI.ball_subset_succ i 1))

theorem generator_term (γ t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    (generator γ t o ω L).term i = swGenerator (bareEnergy ω o) ((accepted γ t o ω L).term i) :=
  rfl

theorem generator_region (γ t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    (generator γ t o ω L).region i = ball i 2 := rfl

theorem diagonal_total (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    (diagonalBank γ t o ω L).total =
      diagonal (fun s => ((diagonalBank γ t o ω L).energy s : ℂ)) :=
  RealDiagonal.total_eq ((bank γ t o ω L).diagPart_real)

theorem accepted_hermitian (γ t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    ((accepted γ t o ω L).term i).IsHermitian := by
  rw [accepted_term]
  by_cases h : passes t o ω i
  · rw [ite_eq_left h]
    change ((bank γ t o ω L).term i - realDiag ((bank γ t o ω L).term i)).IsHermitian
    apply (FirstField.quadraticBank_hermitian γ (Real.exp (-t/20)) o ω i).sub
    exact isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)
  · simp [h]

theorem accepted_diag_zero (γ t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) (s : Config L) :
    (accepted γ t o ω L).term i s s = 0 := by
  rw [accepted_term]
  by_cases h : passes t o ω i
  · rw [ite_eq_left h]
    change ((bank γ t o ω L).term i - realDiag ((bank γ t o ω L).term i)) s s = 0
    rw [realDiag, Matrix.sub_apply, diagonal_apply_eq, sub_eq_zero]
    exact ((FirstField.quadraticBank_hermitian γ (Real.exp (-t/20)) o ω i).coe_re_apply_self s).symm
  · simp [h]

private def sector (i : Fin L) (s : Config L) : {j : Fin L // j ∉ ball i 1} → Fin 2 :=
  fun j => s j.val

private theorem sector_agree (i : Fin L) (s u : Config L) (h : sector i s = sector i u) :
    ∀ j ∉ ball i 1, s j = u j := fun j hj => congrFun h ⟨j,hj⟩

private theorem sector_supported (γ t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L)
    (s u : Config L) (h : sector i s ≠ sector i u) :
    (accepted γ t o ω L).term i s u = 0 := by
  by_contra ne
  exact h (funext fun j => entry_agree ((accepted γ t o ω L).supported i) ne j.val j.property)

theorem generator_term_norm (γ t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    ‖(generator γ t o ω L).term i‖ ≤ (2/gapFloor t)*‖(accepted γ t o ω L).term i‖ := by
  rw [generator_term]
  by_cases pass : passes t o ω i
  · exact swGenerator_bound (sector i) _ _ (sector_supported γ t o ω i) (Real.exp_pos _)
      (fun s u ne same => (gap_of_pass t o ω i pass s u ne (sector_agree i s u same)).le)
  · rw [accepted_term,ite_eq_right pass]
    have eq : swGenerator (bareEnergy ω o) (0 : Op L) = 0 := by ext; simp [swGenerator]
    simp [eq]

theorem generator_term_skew (γ t : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    star ((generator γ t o ω L).term i) = -(generator γ t o ω L).term i :=
  swGenerator_skew _ (accepted_hermitian γ t o ω i)

theorem generator_skew (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    star ((generator γ t o ω L).total) = -(generator γ t o ω L).total := by
  simp only [Interaction.total,star_sum,generator_term_skew,Finset.sum_neg_distrib]

/-- The actual generators cancel the entire accepted quadratic off-diagonal
against the bare diagonal, including terms that flip more than one spin. -/
theorem cancel (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    (generator γ t o ω L).total * bareDiagonal ω o L -
      bareDiagonal ω o L * (generator γ t o ω L).total =
      -(accepted γ t o ω L).total := by
  unfold Interaction.total
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases pass : passes t o ω i
  · have h := swGenerator_cancel (sector i) (bareEnergy ω o) ((accepted γ t o ω L).term i)
      (sector_supported γ t o ω i) (Real.exp_pos _)
      (fun s u ne same => (gap_of_pass t o ω i pass s u ne (sector_agree i s u same)).le)
    have diag : ((accepted γ t o ω L).term i).diag = 0 := funext (accepted_diag_zero γ t o ω i)
    have d0 : diagonal (0 : Config L → ℂ) = 0 := by ext; simp
    simpa only [generator_term,bareDiagonal,diag,d0,zero_sub] using h
  · have zero : swGenerator (bareEnergy ω o) (0 : Op L) = 0 := by ext; simp [swGenerator]
    simp [generator_term,accepted_term,pass,zero]

theorem generator_intervals (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    (generator γ t o ω L).Intervals :=
  intervals_of_balls id (fun _ => 2) (fun _ => rfl)

theorem accepted_intervals (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    (accepted γ t o ω L).Intervals :=
  intervals_of_balls id (fun _ => 1) (fun _ => rfl)

theorem deferred_intervals (γ t : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    (deferred γ t o ω L).Intervals :=
  intervals_of_balls id (fun _ => 1) (fun _ => rfl)

theorem accepted_term_bound (γ t : ℝ) (size : |γ| = Real.exp (-t))
    (o : ℤ) (ω : Disorder) (amp : ∀ j, |transverse ω j| ≤ 1) (i : Fin L) :
    ‖(accepted γ t o ω L).term i‖ ≤ 30*Real.exp (-(39*t/20)) := by
  rw [accepted_term]
  by_cases pass : passes t o ω i
  · rw [ite_eq_left pass]
    let Q := (bank γ t o ω L).term i
    change ‖Q-realDiag Q‖ ≤ _
    have term := FirstField.quadraticBank_term_bound γ t size o ω amp i
    change ‖Q‖ ≤ _ at term
    exact (norm_sub_le ..).trans (by linarith only [norm_realDiag Q,term])
  · rw [ite_eq_right pass,norm_zero]
    positivity

theorem generator_term_bound (γ t : ℝ) (size : |γ| = Real.exp (-t))
    (o : ℤ) (ω : Disorder) (amp : ∀ j, |transverse ω j| ≤ 1) (i : Fin L) :
    ‖(generator γ t o ω L).term i‖ ≤ 60*Real.exp (-(97*t/50)) := by
  apply (generator_term_norm γ t o ω i).trans
  apply (mul_le_mul_of_nonneg_left (accepted_term_bound γ t size o ω amp i) (by unfold gapFloor; positivity)).trans_eq
  rw [gapFloor, div_eq_mul_inv, ← Real.exp_neg]
  rw [show (2*Real.exp (-(-t/100)))*(30*Real.exp (-(39*t/20))) =
      60*(Real.exp (-(-t/100))*Real.exp (-(39*t/20))) by ring, ← Real.exp_add]
  congr 2
  ring

private theorem bank_absorb (t : ℝ) (ht : 1000 ≤ t) :
    300*Real.exp 10*Real.exp (-(97*t/50)) ≤ Real.exp (-(3/2)*t) := by
  have room : (300:ℝ) ≤ Real.exp ((11/25:ℝ)*t-10) := by
    linarith only [Real.add_one_le_exp ((11/25:ℝ)*t-10),ht]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right room (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- All ordinary banks used by the direct perturbative sweep are bounded
at spatial weight two with a constant independent of volume. -/
theorem banks (γ t : ℝ) (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ) (ω : Disorder) (amp : ∀ j, |transverse ω j| ≤ 1) :
    (generator γ t o ω L).Bounded 2 (Real.exp (-(3/2)*t)) ∧
      (accepted γ t o ω L).Bounded 2 (Real.exp (-(3/2)*t)) ∧
      (bank γ t o ω L).Bounded 2 (Real.exp (-(3/2)*t)) := by
  have raw := FirstField.quadraticBank_bounded γ t size o L ω amp (μ := 2) (by norm_num)
  have off := bounded_select (passes t o ω) ((bank γ t o ω L).offPart_bound raw)
  have gen := FirstRotation.centered_bound (generator γ t o ω L) 2 (fun _ => rfl)
    (μ := 2) (by norm_num) (by positivity : 0 ≤ 60*Real.exp (-(97*t/50)))
    (generator_term_bound γ t size o ω amp)
  have expo : Real.exp (-(39*t/20)) ≤ Real.exp (-(97*t/50)) := Real.exp_le_exp.mpr (by linarith)
  have weight : Real.exp 6 ≤ Real.exp 10 := Real.exp_le_exp.mpr (by norm_num)
  have accept : 2*(45*Real.exp (3*2)*Real.exp (-(39*t/20))) ≤
      300*Real.exp 10*Real.exp (-(97*t/50)) := by
    norm_num
    calc
      _ = 90*Real.exp 6*Real.exp (-(39*t/20)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (by norm_num) weight (by positivity) (by norm_num))
        expo (by positivity) (by positivity)
  have gen_cost : ((2*2+1:ℕ):ℝ)*Real.exp (2*((2*2+1:ℕ):ℝ))*
      (60*Real.exp (-(97*t/50))) = 300*Real.exp 10*Real.exp (-(97*t/50)) := by
    norm_num
    ring
  refine ⟨fun i => (gen i).trans (gen_cost.le.trans (bank_absorb t ht)),
    fun i => (off i).trans (accept.trans (bank_absorb t ht)),fun i => (raw i).trans ?_⟩
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
    (accept.trans (bank_absorb t ht))

end ImbrieModel.Multiscale.QuadraticTrial
