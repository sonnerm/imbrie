import imbrie.RemainderTrial
import imbrie.FirstTrialWitness
import imbrie.InitialStep
import imbrie.ext.bounded_mbl.HermitianScale
import imbrie.OverlappingTrial

/-! # The complete short trial at the first physical scale -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FirstRemainderTrial

variable {L k : ℕ} {P : DisorderLaw} {γ t : ℝ} {o : ℤ} {p : Prices t}

private theorem norm_hermitian (A : Op L) : ‖(selfAdjointPart ℝ A : Op L)‖ ≤ ‖A‖ := by
  rw [selfAdjointPart_apply_coe,norm_smul]
  calc
    _ ≤ ‖(⅟2 : ℝ)‖*(‖A‖+‖star A‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le ..) (norm_nonneg _)
    _ = _ := by rw [norm_star]; norm_num; ring

/-- Normalize both interactions term by term in the same attained frame.
The exact Hamiltonian identity is obtained by taking Hermitian parts. -/
def hermitianClass (x : ScaleClass P γ t p o L k) : ScaleClass P γ t p o L k :=
  { x with
    pending := fun ω => (x.pending ω).hermitianPart
    remainder := fun ω => (x.remainder ω).hermitianPart
    form := by
      filter_upwards [x.form] with ω form
      have hH : IsSelfAdjoint (inEigenbasis (x.U ω) (boxHam γ ω o L)) :=
        (isHermitian_inEigenbasis (boxHam_isHermitian ..)).star_eq
      have hD : IsSelfAdjoint (diagonal (fun s => (x.energy ω s : ℂ))) :=
        (isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)).star_eq
      have eq := congrArg (fun A : Op L => (selfAdjointPart ℝ A : Op L)) form
      simp only [map_add, AddSubgroup.coe_add, hH.coe_selfAdjointPart_apply ℝ,
        hD.coe_selfAdjointPart_apply ℝ] at eq
      simpa only [Interaction.hermitianPart_total] using eq
    reserved := by
      filter_upwards [x.reserved] with ω cover
      exact fun j nz => cover j (fun h => nz (by simp [Interaction.hermitianPart,h]))
    residual := by
      filter_upwards [x.residual] with ω h
      refine ⟨h.1.hermitianPart, ?_⟩
      intro i
      refine (Finset.sum_le_sum fun j _ => ?_).trans (h.2 i)
      change (if atom (x.paid ω) i ∈ contracted (x.paid ω) ((x.remainder ω).region j) then
          Real.exp _ * ‖(selfAdjointPart ℝ ((x.remainder ω).term j) : Op L)‖ else 0) ≤ _
      split
      · exact mul_le_mul_of_nonneg_left (norm_hermitian _) (Real.exp_pos _).le
      · rfl }

private theorem include_pad (S : Region L) : S ⊆ pad 1 S := by
  intro i hi
  exact Finset.mem_biUnion.mpr ⟨i,hi,by simp [ball]⟩

private theorem collar_contains {S : Region L} {i : Fin L} (hi : i ∈ S) :
    ball i 1 ⊆ pad 1 S := fun _ hz => Finset.mem_biUnion.mpr ⟨i,hi,hz⟩

private theorem flip_splice {W : Region L} {i : Fin L} (hi : i ∈ W) (s : Config L) :
    splice W (flip s i) 0 = flip (splice W s 0) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [splice,hi]
  · simp [splice,flip_other _ h]

private theorem bare_single_gap_local (ω : Disorder) (o : ℤ) (W : Region L) (s : Config L)
    (i : Fin L) (contains : ball i 1 ⊆ W) :
    bareEnergy ω o s - bareEnergy ω o (flip s i) =
      bareEnergy ω o (splice W s 0) - bareEnergy ω o (splice W (flip s i) 0) := by
  have hi : i ∈ W := contains (by simp [ball])
  have center : splice (ball i 1) (splice W s 0) 0 = splice (ball i 1) s 0 := by
    funext j
    by_cases h : j ∈ ball i 1
    · simp [splice,h,contains h]
    · simp [splice,h]
  have one := bareEnergy_flip_sub_splice ω o (splice W s 0) 0 i
  rw [center,bareEnergy_flip_sub_splice] at one
  rw [flip_splice hi s]
  exact one

/-- A nearest-neighbour bare gap on arbitrarily many changed sites reads
only their one-site collar. The proof telescopes one actual flip at a time. -/
theorem bare_gap_local (ω : Disorder) (o : ℤ) (S W : Region L)
    (contains : ∀ i ∈ S, ball i 1 ⊆ W) (s u : Config L)
    (agree : ∀ i ∉ S, s i = u i) :
    bareEnergy ω o s - bareEnergy ω o u =
      bareEnergy ω o (splice W s 0) - bareEnergy ω o (splice W u 0) := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    have eq : s = u := funext fun j => agree j (by simp)
    simp [eq]
  | insert i S hi ih =>
    have sub j (hj : j ∈ S) := contains j (Finset.mem_insert_of_mem hj)
    by_cases eq : s i = u i
    · apply ih sub s
      intro j hj
      by_cases h : j = i
      · simpa [h] using eq
      · exact agree j (by simp [h,hj])
    · let z := flip s i
      have after : ∀ j ∉ S, z j = u j := by
        intro j hj
        by_cases h : j = i
        · subst j
          change flip s i i = u i
          rw [flip_same]
          generalize s i = a at eq ⊢
          generalize u i = b at eq ⊢
          fin_cases a <;> fin_cases b <;> simp_all
        · rw [show z j = s j from flip_other s h]
          exact agree j (by simp [h,hj])
      have first := bare_single_gap_local ω o W s i (contains i (Finset.mem_insert_self _ _))
      exact (by linarith only [first,ih sub z after])

private theorem first_gap_local (γ ε : ℝ) (o : ℤ) (ω : Disorder) (S : Region L)
    (clear : ∀ I ∈ firstCollarComponents ε o L ω, Disjoint (pad 1 S) I)
    (s u : Config L) (agree : ∀ i ∉ S, s i = u i) :
    firstInstalledEnergy γ ε o ω s - firstInstalledEnergy γ ε o ω u =
      firstInstalledEnergy γ ε o ω (splice (pad 1 S) s 0) -
        firstInstalledEnergy γ ε o ω (splice (pad 1 S) u 0) := by
  have good (i : Fin L) (hi : i ∈ S) : Clear (firstCollarComponents ε o L ω) i :=
    fun I hI h => Finset.disjoint_left.mp (clear I hI) (include_pad S hi) h
  have frozenAgree (i : Fin L) (hi : i ∉ S) :
      splice (pad 1 S) s 0 i = splice (pad 1 S) u 0 i := by
    by_cases h : i ∈ pad 1 S <;> simp [splice,h,agree i hi]
  rw [FirstField.firstInstalled_gap_eq_bare γ ε o ω S s u agree good,
    FirstField.firstInstalled_gap_eq_bare γ ε o ω S _ _ frozenAgree good]
  exact bare_gap_local ω o S (pad 1 S) (fun _ hi => collar_contains hi) s u agree

private theorem measurable_clear (ε : ℝ) (o : ℤ) (i : Fin L) :
    MeasurableSet {ω | Clear (firstCollarComponents ε o L ω) i} :=
  measurable_firstCollarComponents_property ε o L (fun B => Clear B i)

private theorem amplitude_room {t : ℝ} (ht : 1000 ≤ t) {n : ℕ} (hn : n ≤ 4) :
    Real.exp (-(9/8)*t) ≤ Real.exp (-(1/4)*t*n) * BufferedTrial.floor (1/100) t n := by
  have htn : 0 ≤ t := by linarith
  have nbound : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have rate : ((1/100+1/4:ℝ)*n+1/20) ≤ 9/8 := by linarith
  have factor : Real.exp (-(t/20)) ≤ 1/2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (t/20)]
  calc
    _ ≤ Real.exp (-((1/100+1/4:ℝ)*n)*t - t/20) := Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_right rate htn
      linarith)
    _ = Real.exp (-((1/100+1/4:ℝ)*n)*t)*Real.exp (-(t/20)) := by
      rw [← Real.exp_add,sub_eq_add_neg]
    _ ≤ Real.exp (-((1/100+1/4:ℝ)*n)*t)*(1/2) :=
      mul_le_mul_of_nonneg_left factor (Real.exp_pos _).le
    _ = _ := by
      rw [BufferedTrial.floor, ← mul_div_assoc (Real.exp (-(1/4:ℝ)*t*n)), ← Real.exp_add,
        show -(1/4:ℝ)*t*n+-(1/100:ℝ)*t*n = -((1/100+1/4:ℝ)*n)*t by ring]
      ring

/-- Every eligible off-diagonal transition in a short grouped first-scale
remainder is tested. The only enlargement is the nearest-neighbour collar. -/
def family (x : ScaleClass P γ t (firstPrices t (firstFrameFactor t)) o L 1)
    (energy : x.energy = firstInstalledEnergy γ (Real.exp (-t/20)) o)
    (paid : x.paid = firstCollarComponents (Real.exp (-t/20)) o L)
    (ht : 1000 ≤ t) (n : ℕ) (cutoff : n ≤ 4) :
    BufferedTrial.Family (hermitianClass x) (RemainderTrial.Label (RemainderTrial.shortSupports L n))
      (1/100) := by
  let y := hermitianClass x
  let ε := Real.exp (-t/20)
  let eligible := RemainderTrial.shortEligible y n (pad 1)
  have en : y.energy = firstInstalledEnergy γ ε o := energy
  have hull : y.paid = firstCollarComponents ε o L := paid
  apply RemainderTrial.ofGrouped y (1/100) (pad 1) include_pad (RemainderTrial.shortSupports L n)
    eligible (fun _ _ h => h.1) (fun _ _ h => h.2)
  · intro i
    rw [hull]
    exact measurable_clear ε o i
  · intro ω S _
    change ((x.remainder ω).hermitianPart.piece S).IsHermitian
    rw [Interaction.hermitianPart_piece]
    exact (selfAdjointPart ℝ _).property
  · intro ω S h s u agree
    rw [en]
    exact first_gap_local γ ε o ω S (fun I hI => h.2 I (hull ▸ hI)) s u agree
  · filter_upwards [y.residual] with ω bank S h
    have hs := (Finset.mem_filter.mp h.1).2
    have clear (I : Region L) (hI : I ∈ y.paid ω) : Disjoint S I :=
      Disjoint.mono_left (include_pad S) (h.2 I hI)
    have bankNorm := RemainderTrial.grouped_norm_le (y.remainder ω) (y.paid ω) S hs.1 clear bank.2
    have bound : Real.exp (-((firstPrices t (firstFrameFactor t)).κ 1 * t)*S.card) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hκ := (firstPrices t (firstFrameFactor t)).floor_pos.le.trans
        ((firstPrices t (firstFrameFactor t)).floor_le 1)
      have ht0 : 0 ≤ t := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hκ ht0)) (Nat.cast_nonneg _)
    refine bankNorm.trans ((mul_le_of_le_one_right (Real.exp_pos _).le bound).trans ?_)
    change (firstPrices t (firstFrameFactor t)).strength 1 ≤
      Real.exp (-(1/4)*t*S.card) * BufferedTrial.floor (1/100) t S.card
    have lhs : (firstPrices t (firstFrameFactor t)).strength 1 = Real.exp (-(9/8)*t) := by
      norm_num [firstPrices]
    rw [lhs]
    exact amplitude_room ht (hs.2.1.trans cutoff)

/-- Attain the physical first frame with a complete buffered family through
every short width at most four, uniformly over all translated boxes. -/
theorem attained_first_remainder_family (P : DisorderLaw) (γ t : ℝ)
    (ht : max 1000 (960*(P.densityBound:ℝ)) ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ) :
    let ε := Real.exp (-t/20)
    let p := firstPrices t (firstFrameFactor t)
    let seed := initialClass P γ t ((le_max_left _ _).trans ht) size o L
    ∃ x : ScaleClass P γ t p o L 1,
      x.energy = firstInstalledEnergy γ ε o ∧
      x.paid = firstCollarComponents ε o L ∧ x.active = x.paid ∧
      (∀ᵐ ω ∂law P, (x.U ω).val = firstRepairFrameValue γ t o ω L) ∧
      Nonempty (ScaleStep seed x) ∧
      ∀ n ≤ 4, Nonempty (BufferedTrial.Family x
        (RemainderTrial.Label (RemainderTrial.shortSupports L n)) (1/100)) := by
  obtain ⟨x,energy,paid,active,frame⟩ := attained_first_scale_with_frame P γ t ht size o L
  exact ⟨hermitianClass x, energy, paid, active, frame,
    first_transition_of_frame P γ t ht size o L (hermitianClass x) paid frame,
    fun n hn => ⟨family x energy paid ((le_max_left _ _).trans ht) n hn⟩⟩

variable (x : ScaleClass P γ t (firstPrices t (firstFrameFactor t)) o L 1)
  (energy : x.energy = firstInstalledEnergy γ (Real.exp (-t/20)) o)
  (paid : x.paid = firstCollarComponents (Real.exp (-t/20)) o L)
  (ht : 1000 ≤ t) (n : ℕ) (cutoff : n ≤ 4)

@[simp] theorem family_degree (j : RemainderTrial.Label (RemainderTrial.shortSupports L n)) :
    (family x energy paid ht n cutoff).degree j = j.1.val.card := rfl

@[simp] theorem family_window (j : RemainderTrial.Label (RemainderTrial.shortSupports L n)) :
    (family x energy paid ht n cutoff).W j = pad 1 j.1.val := rfl

@[simp] theorem family_pivot (j : RemainderTrial.Label (RemainderTrial.shortSupports L n)) :
    (family x energy paid ht n cutoff).pivot j = j.2.val := rfl

theorem family_source (ω : Disorder)
    (j : RemainderTrial.Label (RemainderTrial.shortSupports L n)) :
    (family x energy paid ht n cutoff).H ω j =
      if RemainderTrial.shortEligible (hermitianClass x) n (pad 1) ω j.1.val then
        RemainderTrial.channel j.1.val j.2 ((x.remainder ω).hermitianPart.bySupport.term j.1.val)
      else 0 := rfl

/-- The physical bare witnesses use the nearest-neighbour collar as a test
interval. They may be cropped to zero exterior spins without changing the gap. -/
def BareWindowWitness (t : ℝ) (o : ℤ) (n : ℕ) (ω : Disorder) (i : Fin L) : Prop :=
  ∃ I : Region L, i ∈ I ∧ I.card ≤ n+2 ∧
    (∀ j ∈ I, ∀ l ∈ I, Finset.Icc j l ⊆ I) ∧
    ∃ s u : Config L, s ≠ u ∧ (∀ j ∉ I, s j = 0 ∧ u j = 0) ∧
      |bareEnergy ω o s - bareEnergy ω o u| < Real.exp (-t/100)

private theorem deferred_bare_witness (ω : Disorder)
    (j : RemainderTrial.Label (RemainderTrial.shortSupports L n))
    (nz : ((family x energy paid ht n cutoff).deferred ω).term j ≠ 0)
    {i : Fin L} (hit : i ∈ (family x energy paid ht n cutoff).W j) :
    BareWindowWitness t o n ω i := by
  let F := family x energy paid ht n cutoff
  let S := j.1.val
  let I := pad 1 S
  let ε := Real.exp (-t/20)
  obtain ⟨s,u,h⟩ : ∃ s u, (F.deferred ω).term j s u ≠ 0 := by
    by_contra! no
    exact nz (Matrix.ext no)
  have input : F.H ω j s u ≠ 0 := by
    intro z
    exact h (by simp [BufferedTrial.Family.deferred,BufferedRatio.retained,BufferedRatio.passing,z])
  have eligible : RemainderTrial.shortEligible (hermitianClass x) n (pad 1) ω S := by
    by_contra no
    apply input
    dsimp only [F,S] at no ⊢
    rw [family_source, ite_eq_right no, Matrix.zero_apply]
  have raw : RemainderTrial.channel S j.2 ((x.remainder ω).hermitianPart.bySupport.term S) s u ≠ 0 := by
    change RemainderTrial.shortEligible (hermitianClass x) n (pad 1) ω j.1.val at eligible
    simpa only [F,family_source,ite_eq_left eligible] using input
  have moves :=  RemainderTrial.channel_changes S j.2 _ s u raw
  have ints := (Finset.mem_filter.mp j.1.property).2.2.2
  have width := (Finset.mem_filter.mp j.1.property).2.2.1
  have clear (l : Fin L) (hl : l ∈ S) : Clear (firstCollarComponents ε o L ω) l := by
    intro B hB mem
    have old : B ∈ (hermitianClass x).paid ω := by
      change B ∈ x.paid ω
      rw [paid]
      exact hB
    exact Finset.disjoint_left.mp (eligible.2 B old) (include_pad S hl) mem
  have small : |(hermitianClass x).energy ω s-(hermitianClass x).energy ω u| <
      2*BufferedTrial.floor (1/100) t S.card := by
    apply lt_of_not_ge
    intro far
    exact h (BufferedRatio.retained_zero (BufferedTrial.floor_pos ..) _ _ _ _ far)
  have bare : |bareEnergy ω o s-bareEnergy ω o u| < Real.exp (-t/100) := by
    change |x.energy ω s-x.energy ω u| < _ at small
    rw [energy, FirstField.firstInstalled_gap_eq_bare γ ε o ω S s u moves.2 clear,
      BufferedTrial.floor, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at small
    apply small.trans_le
    apply Real.exp_le_exp.mpr
    have le : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ⟨j.2.val,j.2.property⟩
    have product := mul_le_mul_of_nonneg_left le (show 0 ≤ t/100 by linarith)
    linarith
  refine ⟨I,hit,(pad_card ints 1).trans (Nat.add_le_add_right width 2),pad_interval ints 1,
    splice I s 0,splice I u 0,?_,?_,?_⟩
  · intro eq
    have ji : j.2.val ∈ I := include_pad S j.2.property
    exact moves.1 (by simpa [splice,ji] using congrFun eq j.2.val)
  · intro z hz
    simp [splice,hz]
  · rw [← bare_gap_local ω o S I (fun _ hz => collar_contains hz) s u moves.2]
    exact bare

/-- Every occupied site is either in an original resonant collar or in a
listed short interval carrying a bare-gap witness. No spectator bound or
gap estimate from the nonlinear remainder enters this inclusion. -/
theorem newPaid_bare_mask (ω : Disorder) (i : Fin L)
    (hit : i ∈ ((family x energy paid ht n cutoff).newPaid ω).biUnion id) :
    (∃ j : Fin L, i ∈ ball j 1 ∧ SiteResonant (Real.exp (-t/20)) ω (o+(j.val:ℤ))) ∨
      BareWindowWitness t o n ω i := by
  let F := family x energy paid ht n cutoff
  obtain ⟨I,hI,hi⟩ := Finset.mem_biUnion.mp hit
  have h : I ∈ (hermitianClass x).paid ω ∨
      ∃ j, (F.deferred ω).term j ≠ 0 ∧ F.W j = I := by
    simpa [F,BufferedTrial.Family.newPaid] using hI
  rcases h with old | ⟨j,nz,rfl⟩
  · left
    change I ∈ x.paid ω at old
    rw [paid] at old
    have mark := (mem_contiguousComponents.mp old).1.2.1 hi
    obtain ⟨_,j,res,near⟩ := Finset.mem_filter.mp mark
    exact ⟨j,near,res⟩
  · exact Or.inr (deferred_bare_witness x energy paid ht n cutoff ω j nz hi)

/-- Taking contiguous components retains exactly the same occupied sites,
so the witness also controls the actual closed paid mask. -/
theorem closedPaid_bare_mask (ω : Disorder) (i : Fin L)
    (hit : i ∈ ((family x energy paid ht n cutoff).closedPaid ω).biUnion id) :
    (∃ j : Fin L, i ∈ ball j 1 ∧ SiteResonant (Real.exp (-t/20)) ω (o+(j.val:ℤ))) ∨
      BareWindowWitness t o n ω i := by
  obtain ⟨I,hI,hi⟩ := Finset.mem_biUnion.mp hit
  exact newPaid_bare_mask x energy paid ht n cutoff ω i
    ((mem_contiguousComponents.mp hI).1.2.1 hi)

end ImbrieModel.Multiscale.FirstRemainderTrial
