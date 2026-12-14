import imbrie.QuadraticTrial

/-! # Bare-gap trial for a finite-range Hermitian interaction -/

noncomputable section

open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FiniteOrderTrial
open FrozenSector FiniteScaleHull

variable {L : ℕ} {ι : Type} [Fintype ι]

def center (S : Region L) : Option (Fin L) := if h : S.Nonempty then some (S.min' h) else none

def passes (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) (S : Region L) : Prop :=
  match center S with
  | none => True
  | some i => chunk o i.val (w+2) ω ∉ gapTest (w+2) g

theorem passes_of_nonempty (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) {S : Region L}
    (h : S.Nonempty) :
    passes w g o ω S ↔ chunk o (S.min' h).val (w+2) ω ∉ gapTest (w+2) g := by
  simp [passes,center,h]

private theorem shape {S : Region L} (h : S.Nonempty)
    (interval : ∀ i ∈ S, ∀ j ∈ S, Finset.Icc i j ⊆ S) :
    S = Finset.Icc (S.min' h) (S.max' h) := by
  apply Finset.Subset.antisymm
  · exact fun j hj => Finset.mem_Icc.mpr ⟨S.min'_le j hj,S.le_max' j hj⟩
  · exact interval _ (S.min'_mem _) _ (S.max'_mem _)

theorem in_center_ball {S : Region L} (h : S.Nonempty)
    (interval : ∀ i ∈ S, ∀ j ∈ S, Finset.Icc i j ⊆ S) {w : ℕ} (width : S.card ≤ w) :
    S ⊆ ball (S.min' h) w := by
  have hc : S.card = (S.max' h).val+1-(S.min' h).val := by
    conv_lhs => rw [shape h interval]
    rw [Fin.card_Icc]
  have ab : (S.min' h).val ≤ (S.max' h).val := S.min'_le _ (S.max'_mem _)
  intro j hj
  have aj : (S.min' h).val ≤ j.val := S.min'_le _ hj
  have jb : j.val ≤ (S.max' h).val := S.le_max' _ hj
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

/-- The scalar gap test on one chunk controls all transitions of a
declared interval whenever the two configurations agree on its complement. -/
theorem gap_of_pass (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) {S : Region L}
    (interval : ∀ i ∈ S, ∀ j ∈ S, Finset.Icc i j ⊆ S) (width : S.card ≤ w)
    (pass : passes w g o ω S) (s u : Config L) (ne : s ≠ u)
    (agree : ∀ j ∉ S, s j = u j) : g < |bareEnergy ω o s-bareEnergy ω o u| := by
  have h : S.Nonempty := by
    by_contra no
    have empty := Finset.not_nonempty_iff_eq_empty.mp no
    exact ne (funext fun j => agree j (by simp [empty]))
  let a := S.min' h
  let b := S.max' h
  have card : S.card = b.val+1-a.val := by
    conv_lhs => rw [shape h interval]
    rw [Fin.card_Icc]
  have order : a.val ≤ b.val := S.min'_le _ (S.max'_mem _)
  have end_lt := b.isLt
  let I : Interval L S.card := ⟨a.val,by omega⟩
  have start : I.start = a.val := rfl
  have finish : I.start+S.card = b.val+1 := by omega
  have memb (j : Fin L) : j ∈ S ↔ I.start ≤ j.val ∧ j.val < I.start+S.card := by
    rw [finish,start,shape h interval,Finset.mem_Icc]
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
  apply (passes_of_nonempty w g o ω h).mp pass
  apply gapTest_of_frozen I s S₀ U₀ diff o ω a.val (w+2)
  · omega
  · omega
  · rwa [hs,hu]

def accepted (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) (H : Interaction L ι) :=
  H.offPart.select (fun j => passes w g o ω (H.region j))

def deferred (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) (H : Interaction L ι) :=
  H.offPart.select (fun j => ¬passes w g o ω (H.region j))

theorem split (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) (H : Interaction L ι) :
    H.total = H.diagPart.total + (accepted w g o ω H).total + (deferred w g o ω H).total := by
  have sel := Interaction.select_complement H.offPart (fun j => passes w g o ω (H.region j))
  rw [add_assoc, show (accepted w g o ω H).total + (deferred w g o ω H).total =
    H.offPart.total from sel.symm, H.diagPart_total, H.offPart_total]
  abel

private theorem agrees {S : Region L} {X : Op L} (loc : MFI.SupportedOn S X)
    {s u : Config L} (nz : X s u ≠ 0) : ∀ j ∉ S, s j = u j := by
  intro j hj
  by_contra ne
  exact nz (HeavyTail.apply_eq_zero_of_commute_z _ j (loc j hj (pauli 2)).symm s u ne)

theorem generator_local {S : Region L} {X : Op L} (loc : MFI.SupportedOn S X)
    (o : ℤ) (ω : Disorder) :
    MFI.SupportedOn (pad 1 S) (swGenerator (bareEnergy ω o) X) := by
  have collar (i : Fin L) (hi : i ∈ S) : ball i 1 ⊆ pad 1 S :=
    fun j hj => Finset.mem_biUnion.mpr ⟨i,hi,hj⟩
  have eq : swGenerator (bareEnergy ω o) X =
      swGenerator (fun s => bareEnergy ω o (splice (pad 1 S) s 0)) X := by
    ext s u
    by_cases zero : X s u = 0
    · simp [swGenerator,zero]
    · simp only [swGenerator,Matrix.of_apply,
        FirstRemainderTrial.bare_gap_local ω o S (pad 1 S) collar s u (agrees loc zero)]
  rw [eq]
  exact swGenerator_frozen_support _ _ (loc.mono (fun j hj => collar j hj (by simp [ball])))

def generator (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) (H : Interaction L ι) :
    Interaction L ι where
  region j := pad 1 (H.region j)
  term j := swGenerator (bareEnergy ω o) ((accepted w g o ω H).term j)
  supported j := generator_local ((accepted w g o ω H).supported j) o ω

private theorem sw_zero (o : ℤ) (ω : Disorder) :
    swGenerator (bareEnergy (L:=L) ω o) 0 = 0 := by ext; simp [swGenerator]

omit [Fintype ι] in
private theorem accepted_live (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) (H : Interaction L ι)
    (j : ι) (nz : (accepted w g o ω H).term j ≠ 0) :
    H.term j ≠ 0 ∧ passes w g o ω (H.region j) := by
  constructor
  · intro zero
    exact nz (by simp [accepted,Interaction.select,Interaction.offPart,Interaction.difference,
      Interaction.diagPart,realDiag,zero])
  · by_contra fail
    exact nz (by simp [accepted,Interaction.select,fail])

omit [Fintype ι] in
private theorem off_hermitian {H : Interaction L ι} (j : ι) (h : (H.term j).IsHermitian) :
    (H.offPart.term j).IsHermitian := by
  apply h.sub
  exact isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)

omit [Fintype ι] in
theorem accepted_hermitian (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) {H : Interaction L ι}
    (h : ∀ j, (H.term j).IsHermitian) (j : ι) : ((accepted w g o ω H).term j).IsHermitian := by
  change (if passes w g o ω (H.region j) then H.offPart.term j else 0).IsHermitian
  split_ifs
  · exact off_hermitian j (h j)
  · exact isHermitian_zero

omit [Fintype ι] in
theorem deferred_hermitian (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) {H : Interaction L ι}
    (h : ∀ j, (H.term j).IsHermitian) (j : ι) : ((deferred w g o ω H).term j).IsHermitian := by
  change (if ¬passes w g o ω (H.region j) then H.offPart.term j else 0).IsHermitian
  split_ifs
  · exact isHermitian_zero
  · exact off_hermitian j (h j)

theorem generator_skew (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) {H : Interaction L ι}
    (h : ∀ j, (H.term j).IsHermitian) :
    star ((generator w g o ω H).total) = -(generator w g o ω H).total := by
  have skew (j : ι) : star ((generator w g o ω H).term j) = -(generator w g o ω H).term j :=
    swGenerator_skew _ (accepted_hermitian w g o ω h j)
  simp only [Interaction.total,star_sum,skew,Finset.sum_neg_distrib]

omit [Fintype ι] in
theorem accepted_intervals (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) {H : Interaction L ι}
    (h : H.Intervals) : (accepted w g o ω H).Intervals :=
  Interaction.intervals_select (H.part_intervals h).2 _

omit [Fintype ι] in
theorem deferred_intervals (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) {H : Interaction L ι}
    (h : H.Intervals) : (deferred w g o ω H).Intervals :=
  Interaction.intervals_select (H.part_intervals h).2 _

omit [Fintype ι] in
theorem generator_intervals (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) {H : Interaction L ι}
    (h : H.Intervals) : (generator w g o ω H).Intervals := by
  intro j nz
  have nzA : (accepted w g o ω H).term j ≠ 0 := by
    intro zero
    exact nz (by simp [generator,zero,sw_zero])
  exact pad_interval (accepted_intervals w g o ω h j nzA) 1

private def sector (S : Region L) (s : Config L) : {j : Fin L // j ∉ S} → Fin 2 :=
  fun j => s j.val

private theorem sector_agree (S : Region L) (s u : Config L) (h : sector S s = sector S u) :
    ∀ j ∉ S, s j = u j := fun j hj => congrFun h ⟨j,hj⟩

private theorem sector_supported {S : Region L} {X : Op L} (loc : MFI.SupportedOn S X)
    (s u : Config L) (h : sector S s ≠ sector S u) : X s u = 0 := by
  by_contra ne
  exact h (funext fun j => agrees loc ne j.val j.property)

omit [Fintype ι] in
theorem generator_term_norm (w : ℕ) (g : ℝ) (gpos : 0 < g) (o : ℤ) (ω : Disorder)
    {H : Interaction L ι} (intervals : H.Intervals)
    (width : ∀ j, H.term j ≠ 0 → (H.region j).card ≤ w) (j : ι) :
    ‖(generator w g o ω H).term j‖ ≤ (2/g)*‖(accepted w g o ω H).term j‖ := by
  let X := (accepted w g o ω H).term j
  change ‖swGenerator (bareEnergy ω o) X‖ ≤ 2/g*‖X‖
  by_cases zero : X = 0
  · simp [zero,sw_zero]
  · obtain ⟨nz,pass⟩ := accepted_live w g o ω H j zero
    exact swGenerator_bound (sector (H.region j)) _ _
      (sector_supported ((accepted w g o ω H).supported j)) gpos
      (fun s u ne same => (gap_of_pass w g o ω (intervals j nz) (width j nz)
        pass s u ne (sector_agree _ s u same)).le)

theorem cancel (w : ℕ) (g : ℝ) (gpos : 0 < g) (o : ℤ) (ω : Disorder)
    {H : Interaction L ι} (intervals : H.Intervals)
    (width : ∀ j, H.term j ≠ 0 → (H.region j).card ≤ w)
    (h : ∀ j, (H.term j).IsHermitian) :
    (generator w g o ω H).total * bareDiagonal ω o L -
      bareDiagonal ω o L * (generator w g o ω H).total = -(accepted w g o ω H).total := by
  unfold Interaction.total
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let X := (accepted w g o ω H).term j
  change swGenerator (bareEnergy ω o) X * _ - _ * swGenerator (bareEnergy ω o) X = -X
  by_cases zero : X = 0
  · simp [zero,sw_zero]
  obtain ⟨nz,pass⟩ := accepted_live w g o ω H j zero
  have d (s : Config L) : X s s = 0 := by
    change (if passes w g o ω (H.region j) then H.offPart.term j else 0) s s = 0
    rw [ite_eq_left pass]
    change (H.term j-realDiag (H.term j)) s s = 0
    rw [realDiag,Matrix.sub_apply,diagonal_apply_eq,sub_eq_zero]
    exact ((h j).coe_re_apply_self s).symm
  have diag : diagonal X.diag = 0 := by
    rw [show X.diag = 0 from funext d]
    ext s u
    simp [Matrix.diagonal]
  simpa only [bareDiagonal,diag,zero_sub] using
    swGenerator_cancel (sector (H.region j)) (bareEnergy ω o) X
      (sector_supported ((accepted w g o ω H).supported j)) gpos
      (fun s u ne same => (gap_of_pass w g o ω (intervals j nz) (width j nz)
        pass s u ne (sector_agree _ s u same)).le)

omit [Fintype ι] in
theorem deferred_mark (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder)
    {H : Interaction L ι} (intervals : H.Intervals)
    (width : ∀ j, H.term j ≠ 0 → (H.region j).card ≤ w)
    (j : ι) (nz : (deferred w g o ω H).term j ≠ 0) :
    ∃ i ∈ H.region j, H.region j ⊆ ball i w ∧
      chunk o i.val (w+2) ω ∈ gapTest (w+2) g := by
  have hn : H.term j ≠ 0 := by
    intro zero
    exact nz (by simp [deferred,Interaction.select,Interaction.offPart,Interaction.difference,
      Interaction.diagPart,realDiag,zero])
  have fail : ¬passes w g o ω (H.region j) := by
    intro pass
    exact nz (by simp [deferred,Interaction.select,pass])
  have hs : (H.region j).Nonempty := by
    by_contra no
    exact fail (by simp [passes,center,no])
  exact ⟨_, (H.region j).min'_mem hs, in_center_ball hs (intervals j hn) (width j hn),
    not_not.mp (mt (passes_of_nonempty w g o ω hs).mpr fail)⟩

omit [Fintype ι] in
private theorem selected_norm_le {H : Interaction L ι} (p : ι → Prop) [DecidablePred p] (j : ι) :
    ‖(H.offPart.select p).term j‖ ≤ 2*‖H.term j‖ := by
  change ‖if p j then H.offPart.term j else 0‖ ≤ _
  split_ifs
  · change ‖H.term j-realDiag (H.term j)‖ ≤ _
    exact (norm_sub_le ..).trans (by linarith only [norm_realDiag (H.term j)])
  · simp

private theorem width_bound {H : Interaction L ι} {w : ℕ} {μ m : ℝ} (hμ : 0 ≤ μ)
    (width : ∀ j, H.term j ≠ 0 → (H.region j).card ≤ w) (mass : H.Bounded 0 m) :
    H.Bounded μ (Real.exp (μ*w)*m) := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass i) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hit : i ∈ H.region j
  · by_cases z : H.term j = 0
    · simp [hit, Interaction.weight,z]
    · simp only [hit,ite_true,Interaction.weight,zero_mul,Real.exp_zero,one_mul]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by exact_mod_cast width j z) hμ)) (norm_nonneg _)
  · simp [hit]

/-- Accepted, deferred, and diagonal banks retain the input supports. -/
theorem source_weighted (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) {H : Interaction L ι}
    {μ m : ℝ} (raw : H.Bounded μ m) :
    (accepted w g o ω H).Bounded μ (2*m) ∧
    (deferred w g o ω H).Bounded μ (2*m) ∧
    H.diagPart.Bounded μ m := by
  refine ⟨Interaction.bounded_select _ (H.offPart_bound raw),
    Interaction.bounded_select _ (H.offPart_bound raw), fun i => ?_⟩
  apply le_trans _ (raw i)
  apply Finset.sum_le_sum
  intro j _
  change (if i ∈ H.region j then Real.exp (μ*(H.region j).card)*‖realDiag (H.term j)‖ else 0)
    ≤ (if i ∈ H.region j then Real.exp (μ*(H.region j).card)*‖H.term j‖ else 0)
  split_ifs
  · exact mul_le_mul_of_nonneg_left (norm_realDiag _) (Real.exp_pos _).le
  · exact le_rfl

/-- Accepted, deferred, and diagonal banks retain the input supports. -/
theorem source_bounds (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) {H : Interaction L ι}
    {μ m : ℝ} (hμ : 0 ≤ μ) (width : ∀ j, H.term j ≠ 0 → (H.region j).card ≤ w)
    (mass : H.Bounded 0 m) :
    (accepted w g o ω H).Bounded μ (2*(Real.exp (μ*w)*m)) ∧
    (deferred w g o ω H).Bounded μ (2*(Real.exp (μ*w)*m)) ∧
    H.diagPart.Bounded μ (Real.exp (μ*w)*m) :=
  source_weighted w g o ω (width_bound hμ width mass)

/-- At an existing spatial weight the only extra cost is the two boundary sites. -/
theorem generator_weighted (w : ℕ) (g : ℝ) (gpos : 0 < g) (o : ℤ) (ω : Disorder)
    {H : Interaction L ι} {μ m : ℝ} (hμ : 0 ≤ μ) (hm : 0 ≤ m)
    (intervals : H.Intervals) (width : ∀ j, H.term j ≠ 0 → (H.region j).card ≤ w)
    (mass : H.Bounded μ m) :
    (generator w g o ω H).Bounded μ (12*Real.exp (μ*2)*m/g) := by
  let A := generator w g o ω H
  let C := Real.exp (μ*2)*(4/g)
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  intro i
  have touch := Interaction.touch_sum mass (ball i 1)
  have three : ((ball i 1).card : ℝ) ≤ 3 := by exact_mod_cast MFI.card_ball_le i 1
  have priced : C*((ball i 1).card*m) ≤ 12*Real.exp (μ*2)*m/g := by
    calc
      _ ≤ C*(3*m) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right three hm) c0
      _ = _ := by unfold C; ring
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left touch c0).trans priced)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change (if i ∈ A.region j then A.weight μ j else 0) ≤ _
  by_cases hit : i ∈ A.region j
  · obtain ⟨k,hk,near⟩ := Finset.mem_biUnion.mp hit
    have meets : ¬Disjoint (ball i 1) (H.region j) :=
      Finset.not_disjoint_iff.mpr ⟨k, by simpa [ball,and_comm] using near,hk⟩
    simp only [hit,ite_true,meets,ite_false,Interaction.weight]
    by_cases z : H.term j = 0
    · have zero : (accepted w g o ω H).term j = 0 := by
        by_contra nz
        exact (accepted_live w g o ω H j nz).1 z
      simp [A,generator,zero,sw_zero,z]
    · have ws : (A.region j).card ≤ (H.region j).card + 2 := by
        change (pad 1 (H.region j)).card ≤ _
        simpa using pad_card (intervals j z) 1
      have weights : Real.exp (μ*(A.region j).card) ≤ Real.exp (μ*2)*Real.exp (μ*(H.region j).card) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h : ((A.region j).card:ℝ) ≤ (H.region j).card+2 := by exact_mod_cast ws
        nlinarith only [mul_le_mul_of_nonneg_left h hμ]
      have term := (generator_term_norm w g gpos o ω intervals width j).trans
        (mul_le_mul_of_nonneg_left
          (selected_norm_le (H:=H) (fun j => passes w g o ω (H.region j)) j) (by positivity))
      exact (mul_le_mul weights term (norm_nonneg _) (by positivity)).trans_eq (by unfold C; ring)
  · simp only [hit,ite_false]
    exact mul_nonneg c0 (by split_ifs <;> first | exact le_rfl | exact H.weight_nonneg ..)

/-- The generator reads at most one extra site at each end of a source
interval. Each observation site can therefore be charged to three input
sites at ordinary weight zero. -/
theorem generator_bound (w : ℕ) (g : ℝ) (gpos : 0 < g) (o : ℤ) (ω : Disorder)
    {H : Interaction L ι} {μ m : ℝ} (hμ : 0 ≤ μ) (hm : 0 ≤ m)
    (intervals : H.Intervals) (width : ∀ j, H.term j ≠ 0 → (H.region j).card ≤ w)
    (mass : H.Bounded 0 m) :
    (generator w g o ω H).Bounded μ (12*Real.exp (μ*(w+2))*m/g) := by
  have e : 12*Real.exp (μ*2)*(Real.exp (μ*w)*m)/g =
      12*Real.exp (μ*(w+2))*m/g := by
    rw [mul_add,Real.exp_add]
    ring
  rw [← e]
  exact generator_weighted w g gpos o ω hμ (mul_nonneg (Real.exp_pos _).le hm)
    intervals width (width_bound hμ width mass)

end ImbrieModel.Multiscale.FiniteOrderTrial
