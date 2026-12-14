import imbrie.FullVolumeGenerator
import imbrie.FullVolumeInverseReads
import imbrie.LogPowerState
import imbrie.FullVolumeInverseBound
import imbrie.FrozenEpochStep

/-! # Physical support, convergence, and mass of the joined inverse bank -/

noncomputable section
open MBL MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FullVolume

open FrozenEpoch Interaction FullVolumeInverse InstalledCollarGenerator

variable {L : ℕ} {ι : Type} [Fintype ι]

theorem support_flips {F : Region L} {V : Op L} (h : MFI.SupportedOn F V) : FlipsIn F V := by
  rintro s u ⟨i,hi,ne⟩
  exact HeavyTail.apply_eq_zero_of_commute_z V i (h i hi (pauli 2)).symm s u ne

private theorem pad_inc {F : Region L} {r d : ℕ} (le : r ≤ d) : pad r F ⊆ pad d F := by
  intro i hi
  obtain ⟨j,hj,near⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨j,hj,ball_subset_ball (by simpa using le) near⟩

theorem interval_touch_pad {S F : Region L} {r : ℕ}
    (ints : ∀ i ∈ S, ∀ j ∈ S, Finset.Icc i j ⊆ S)
    (size : S.card ≤ r) (hit : ¬ Disjoint S F) : S ⊆ pad r F := by
  obtain ⟨i,hi,hF⟩ := Finset.not_disjoint_iff.mp hit
  intro j hj
  have ij := Finset.card_le_card (ints i hi j hj)
  have ji := Finset.card_le_card (ints j hj i hi)
  rw [Fin.card_Icc] at ij ji
  refine Finset.mem_biUnion.mpr ⟨i,hF,?_⟩
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

omit [Fintype ι] in
private theorem select_real (D : Interaction L ι) (real : D.RealDiagonal)
    (p : ι → Prop) [DecidablePred p] : (D.select p).RealDiagonal := by
  intro j
  change (if p j then D.term j else 0) = _
  by_cases hit : p j
  · simpa only [Interaction.select,hit,ite_true] using real j
  · simp [Interaction.select,hit]

theorem farBank_real (D : Interaction L (Region L)) (real : D.RealDiagonal) (r : ℕ) (F : Region L) :
    (farBank D r F).RealDiagonal := by
  unfold farBank FullVolumeResponse.touching
  exact select_real (D.long r) (select_real D real (fun j => r ≤ (D.region j).card)) _

theorem farBank_mass_le (D : Interaction L (Region L)) (r : ℕ) (F : Region L)
    {μ v b : ℝ} (vle : v ≤ μ) (bd : D.Bounded μ b) :
    weightedMass (farBank D r F) v ≤ F.card*(Real.exp (-(μ-v)*r)*b) := by
  refine le_trans ?_ (Interaction.touch_sum (long_bounded vle bd r) F)
  unfold weightedMass Interaction.totalMass
  apply Finset.sum_le_sum
  intro j _
  by_cases dis : Disjoint F ((D.long r).region j)
  · simp [farBank,FullVolumeResponse.touching,Interaction.select,Interaction.weight,dis]
  · simp [farBank,FullVolumeResponse.touching,Interaction.select,Interaction.weight,dis]

theorem farBank_fit (D : Interaction L (Region L)) (ints : D.Intervals)
    {d : ℕ} (width : ∀ j, D.term j ≠ 0 → (D.region j).card ≤ d)
    (r : ℕ) (F : Region L) (j : Region L) (live : (farBank D r F).term j ≠ 0) :
    (farBank D r F).region j ⊆ pad d F := by
  have nonzero : D.term j ≠ 0 := by
    intro z
    apply live
    simp [farBank,FullVolumeResponse.touching,Interaction.select,Interaction.long,z]
  have hit : ¬ Disjoint F (D.region j) := by
    intro dis
    apply live
    change (if ¬ Disjoint F (D.region j) then (D.long r).term j else 0) = 0
    simp only [dis,not_true_eq_false,ite_false]
  exact interval_touch_pad (ints j nonzero) (width j nonzero) (fun d => hit d.symm)

theorem nearEnergy_frozen_gap (ω : Disorder) (o : ℤ) (D : Interaction L (Region L))
    (ints : D.Intervals) {r : ℕ} (hr : 2 ≤ r) {F : Region L} (s u : Config L)
    (same : ∀ i ∉ F, s i = u i) :
    nearEnergy ω o D r s-nearEnergy ω o D r u =
      frozenEnergy (pad r F) (nearEnergy ω o D r) s-frozenEnergy (pad r F) (nearEnergy ω o D r) u := by
  have bare := FirstRemainderTrial.bare_gap_local ω o F (pad r F)
    (fun i hi j hj => Finset.mem_biUnion.mpr
      ⟨i,hi,ball_subset_ball (by simpa using (show 1 ≤ r by omega)) hj⟩) s u same
  let E := D.short r
  let region (j : Region L) := if E.term j = 0 then ∅ else E.region j
  have near : LocalEnergyDifferences E.energy F (pad r F) := by
    apply local_differences_of_sum _ (fun j z => (E.term j z z).re) region (fun _ => rfl)
    · intro j a b agree
      by_cases z : E.term j = 0
      · simp [z]
      · exact E.diagonal_entry_congr j a b (by simpa only [region,ite_eq_right z] using agree)
    · intro j meet
      by_cases z : E.term j = 0
      · simp [region,z]
      simp only [region,ite_eq_right z] at meet ⊢
      have live : D.term j ≠ 0 := by intro hz; exact z (by simp [E,Interaction.short,Interaction.select,hz])
      have width : (D.region j).card ≤ r := by
        by_contra! big
        apply z
        simp [E,Interaction.short,Interaction.select,not_lt_of_ge big.le]
      exact interval_touch_pad (ints j live) width meet
  have localE := near s u same 0
  unfold nearEnergy frozenEnergy
  change E.energy s-E.energy u =
    E.energy (splice (pad r F) s 0)-E.energy (splice (pad r F) u 0) at localE
  linarith only [bare,localE]

/-- Diagonal terms outside the flip core cancel in the full gap. The
short diagonal bank can be frozen once on the near collar. -/
theorem near_far_gap (ω : Disorder) (o : ℤ) (D : Interaction L (Region L))
    (ints : D.Intervals) {r : ℕ} (hr : 2 ≤ r) {F : Region L} (s u : Config L)
    (same : ∀ i ∉ F, s i = u i) :
    bareEnergy ω o s+D.energy s-(bareEnergy ω o u+D.energy u) =
      (frozenEnergy (pad r F) (nearEnergy ω o D r) s+(farBank D r F).energy s)-
        (frozenEnergy (pad r F) (nearEnergy ω o D r) u+(farBank D r F).energy u) := by
  have short := nearEnergy_frozen_gap ω o D ints hr s u same
  have tail := FullVolumeResponse.touching_gap (D.long r) F same
  rw [D.split_energy r s,D.split_energy r u]
  unfold nearEnergy at short ⊢
  unfold farBank
  linarith only [short,tail]

theorem farBank_ratio (D : Interaction L (Region L)) (r W : ℕ) {F : Region L} (wide : F.card ≤ W)
    {μ v b g : ℝ} (vle : v ≤ μ) (hg : 0 < g) (bd : D.Bounded μ b) (b0 : 0 ≤ b)
    (small : 2*(4/g)*(W:ℝ)*Real.exp (-(μ-v)*r)*b ≤ 1/2) :
    2*(4/g)*weightedMass (farBank D r F) v ≤ 1/2 := by
  have mass := farBank_mass_le D r F vle bd
  have card : (F.card:ℝ) ≤ W := Nat.cast_le.mpr wide
  have room := mul_le_mul_of_nonneg_right card
    (mul_nonneg (Real.exp_pos (-(μ-v)*r)).le b0)
  exact (mul_le_mul_of_nonneg_left (mass.trans room) (by positivity)).trans
    (by convert small using 1; ring)

theorem near_sep_of_full (ω : Disorder) (o : ℤ) (D : Interaction L (Region L))
    (ints : D.Intervals) (diag : D.RealDiagonal) {r : ℕ} (hr : 2 ≤ r) {F : Region L}
    {v g : ℝ} (v0 : 0 ≤ v) (hg : 0 < g)
    (tail : 2*(4/g)*weightedMass (farBank D r F) v ≤ 1/2)
    (sep : Separated (fun s => bareEnergy ω o s+D.energy s) F g) :
    Separated (frozenEnergy (pad r F) (nearEnergy ω o D r)) F (g/2) := by
  let far := farBank D r F
  let near := frozenEnergy (pad r F) (nearEnergy ω o D r)
  have real : far.RealDiagonal := farBank_real D diag r F
  have tailGap : 2*weightedMass far v ≤ g/8 := by
    have h : (8*weightedMass far v)/g ≤ 1/2 := by convert tail using 1; ring
    have h := (div_le_iff₀ hg).mp h
    linarith only [h]
  intro s u diff same
  have full := sep s u diff same
  have gap := near_far_gap ω o D ints hr s u same
  have farbd := (far_gap_le far real v0 s u).trans tailGap
  change bareEnergy ω o s+D.energy s-(bareEnergy ω o u+D.energy u) = near s+far.energy s-(near u+far.energy u) at gap
  change g ≤ |bareEnergy ω o s+D.energy s-(bareEnergy ω o u+D.energy u)| at full
  rw [gap,show near s+far.energy s-(near u+far.energy u) =
    (near s-near u)+(far.energy s-far.energy u) by ring] at full
  change g/2 ≤ |near s-near u|
  linarith only [full,farbd,abs_add_le (near s-near u) (far.energy s-far.energy u),hg]

theorem selected_nonzero {e : Config L → ℝ} {g : ℝ} {d W : ℕ} {old : Region L}
    {X : Interaction L (Region L)} (idx : X.region = id) (herm : ∀ j, (X.term j).IsHermitian)
    {F : Region L} (live : (accepted e g d old (X.short W).offPart).term F ≠ 0) :
    Pass e g d old F ∧ F.card < W ∧ X.term F ≠ 0 ∧ F.Nonempty := by
  let Y := X.short W
  let V := accepted e g d old Y.offPart
  have hreg : V.region F = F := congrFun idx F
  have pass : Pass e g d old F := by
    by_contra failed
    apply live
    change (if Pass e g d old (X.region F) then Y.offPart.term F else 0) = 0
    have reg : X.region F = F := congrFun idx F
    rw [reg,ite_eq_right failed]
  have offLive : Y.offPart.term F ≠ 0 := fun z => live (by
    change (if Pass e g d old (X.region F) then Y.offPart.term F else 0) = 0
    simp [z])
  have nz : Y.term F ≠ 0 := fun z => offLive (by
    change Y.term F-realDiag (Y.term F) = 0
    simp [z,realDiag])
  have short : F.card < W := by
    by_contra h
    apply nz
    change (if (X.region F).card < W then X.term F else 0) = 0
    have reg : X.region F = F := congrFun idx F
    rw [reg,ite_eq_right h]
  have source : X.term F ≠ 0 := fun z => nz (by simp [Y,Interaction.short,Interaction.select,z])
  refine ⟨pass,short,source,?_⟩
  by_contra! empty
  apply live
  have hermY (j) : (Y.term j).IsHermitian := by
    change (if _ then X.term j else 0).IsHermitian
    split_ifs <;> first | exact herm j | exact isHermitian_zero
  have suppF : MFI.SupportedOn F (V.term F) := by simpa only [hreg] using V.supported F
  have flip : FlipsIn F (V.term F) := support_flips suppF
  have termEq : V.term F = Y.offPart.term F := by
    change (if Pass e g d old (X.region F) then Y.offPart.term F else 0) = _
    have reg : X.region F = F := congrFun idx F
    rw [reg,ite_eq_left pass]
  change V.term F = 0
  ext s u
  rw [Matrix.zero_apply]
  by_cases eq : s = u
  · subst u
    rw [termEq]
    exact off_zero Y hermY F s
  · obtain ⟨i,ne⟩ : ∃ i, s i ≠ u i := by
      by_contra! same
      exact eq (funext same)
    exact flip s u ⟨i,by simpa only [empty] using Finset.notMem_empty i,ne⟩

section State
variable {γ t A μ b v g loss : ℝ} {o : ℤ} {ω : Disorder} {d r radius W : ℕ}
  {marks old : Region L}

theorem core_pointwise (x : LogPower.State γ t o ω L A μ d r marks loss)
    (idx : x.X.region = id) (F : Region L) (hr : 2 ≤ radius)
    (v0 : 0 ≤ v) (vle : v ≤ μ) (hg : 0 < g) (bd : x.D.Bounded μ b) (b0 : 0 ≤ b)
    (small : 2*(4/g)*(W:ℝ)*Real.exp (-(μ-v)*radius)*b ≤ 1/2) :
    let e := x.energy
    let near := nearEnergy ω o x.D radius
    let V := accepted e g d old (x.X.short W).offPart
    let B := pad radius F
    let G := coreBank e near g d radius W old x.D x.X idx F
    G.total = swGenerator e (V.term F) ∧
      weightedMass G v ≤ Real.exp (v*B.card)*(8/g)*‖V.term F‖ := by
  intro e near V B G
  let far := farBank x.D radius F
  have vs : V.region F = F := congrFun idx F
  have suppF : MFI.SupportedOn F (V.term F) := by simpa only [vs] using V.supported F
  have flips : FlipsIn F (V.term F) := support_flips suppF
  have sup : MFI.SupportedOn B (V.term F) := suppF.mono
    (fun i hi => Finset.mem_biUnion.mpr ⟨i,hi,by simp [ball]⟩)
  change (bank far B near (V.term F) sup).total = _ ∧
    weightedMass (bank far B near (V.term F) sup) v ≤ _
  by_cases z : V.term F = 0
  · have terms := bank_term_eq_zero_of_source far B near sup z
    constructor
    · have rhs : swGenerator e (V.term F) = 0 := by ext; simp [z,swGenerator]
      rw [rhs]
      simp only [Interaction.total,terms,Finset.sum_const_zero]
    · have mass0 : weightedMass (bank far B near (V.term F) sup) v = 0 := by
        simp [weightedMass, Interaction.totalMass, Interaction.weight,terms]
      rw [mass0,z]
      simp
  obtain ⟨pass,wide,_,inhabited⟩ := selected_nonzero idx x.sourceHerm z
  have nearInhabited : B.Nonempty := by
    obtain ⟨i,hi⟩ := inhabited
    exact ⟨i,Finset.mem_biUnion.mpr ⟨i,hi,by simp [ball]⟩⟩
  have tail := farBank_ratio x.D radius W wide.le vle hg bd b0 small
  have real : far.RealDiagonal := farBank_real x.D x.diag radius F
  have gp : 0 < g/2 := by positivity
  have sep := near_sep_of_full ω o x.D x.diagIntervals x.diag hr v0 hg tail pass.2
  have two : 2/(g/2) = 4/g := by ring
  have qBound : 2*(2/(g/2))*weightedMass far v ≤ 1/2 := by rwa [two]
  have qSmall : 2*(2/(g/2))*weightedMass far v < 1 := by linarith only [qBound]
  obtain ⟨eq,mass⟩ := bank_exact far real nearInhabited near e sup flips v0 gp sep qSmall
    (fun s u same => near_far_gap ω o x.D x.diagIntervals hr s u same)
  refine ⟨eq,mass.trans ?_⟩
  have den : (1/2:ℝ) ≤ 1-2*(2/(g/2))*weightedMass far v := by linarith only [qBound]
  have numerator : 0 ≤ Real.exp (v*B.card)*(2/(g/2))*‖V.term F‖ := by positivity
  exact (div_le_div_of_nonneg_left numerator (by norm_num) den).trans_eq (by rw [two]; ring)

/-- The localized inverse occupies the same interval geometry as the old
diagonal and its near collar. Every live term retains its flip support. -/
theorem core_live (x : LogPower.State γ t o ω L A μ d r marks loss)
    (idx : x.X.region = id) (F S : Region L)
    (live : (coreBank x.energy (nearEnergy ω o x.D radius) g d radius W old x.D x.X idx F).term S ≠ 0) :
    (accepted x.energy g d old (x.X.short W).offPart).term F ≠ 0 ∧
      pad radius F ⊆ S ∧ S ⊆ pad (max radius d) F := by
  let V := accepted x.energy g d old (x.X.short W).offPart
  let B := pad radius F
  let near := nearEnergy ω o x.D radius
  let far := farBank x.D radius F
  have hreg : V.region F = F := congrFun idx F
  have suppF : MFI.SupportedOn F (V.term F) := by simpa only [hreg] using V.supported F
  have sup : MFI.SupportedOn B (V.term F) := suppF.mono
    (fun i hi => Finset.mem_biUnion.mpr ⟨i,hi,by simp [ball]⟩)
  change (bank far B near (V.term F) sup).term S ≠ 0 at live
  have source : V.term F ≠ 0 := fun z => live (bank_term_eq_zero_of_source far B near sup z S)
  refine ⟨source,bank_support_geometry far (pad_inc (le_max_left ..)) ?_ near _ sup live⟩
  intro j nz
  exact (farBank_fit x.D x.diagIntervals x.diagWidth radius F j nz).trans (pad_inc (le_max_right ..))

theorem core_intervals (x : LogPower.State γ t o ω L A μ d r marks loss)
    (idx : x.X.region = id) (F : Region L) :
    (coreBank x.energy (nearEnergy ω o x.D radius) g d radius W old x.D x.X idx F).Intervals := by
  intro S live
  have nz := (core_live x idx F S live).1
  obtain ⟨_,_,source,_⟩ := selected_nonzero idx x.sourceHerm nz
  have base : ∀ i ∈ pad radius F, ∀ j ∈ pad radius F, Finset.Icc i j ⊆ pad radius F := by
    exact pad_interval (by simpa only [idx,id_eq] using x.sourceIntervals F source) radius
  have far : (farBank x.D radius F).Intervals := intervals_select (intervals_select x.diagIntervals _) _
  exact bank_intervals _ far base _ _ _ S live

/-- Sum the exact inverses over all short passing sources. The estimate
charges their near collar once, with a count for the full support reach. -/
theorem inverseBank_controlled (x : LogPower.State γ t o ω L A μ d r marks loss)
    (idx : x.X.region = id) (hr : 2 ≤ radius)
    (v0 : 0 ≤ v) (vle : v ≤ μ) (hg : 0 < g) (bd : x.D.Bounded μ b) (b0 : 0 ≤ b)
    (small : 2*(4/g)*(W:ℝ)*Real.exp (-(μ-v)*radius)*b ≤ 1/2) :
    let G := inverseBank x.energy (nearEnergy ω o x.D radius) g d radius W old x.D x.X idx
    G.total = (generator x.energy g d old (x.X.short W).offPart x.local_gaps).total ∧
      G.Intervals ∧
      G.Bounded v ((2*(max radius d:ℕ)+1)*Real.exp (2*v*radius)*(8/g)*(2*Real.exp (-A))) := by
  intro G
  let V := accepted x.energy g d old (x.X.short W).offPart
  let B := fun F => coreBank x.energy (nearEnergy ω o x.D radius) g d radius W old x.D x.X idx F
  let R := max radius d
  let C := Real.exp (2*v*radius)*(8/g)
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have point (F : Region L) := core_pointwise (old:=old) x idx F hr v0 vle hg bd b0 small
  refine ⟨?_,fun j nz => core_intervals x idx j.1 j.2 nz,?_⟩
  · change (inverseBank ..).total = _
    rw [inverseBank_total]
    apply Finset.sum_congr rfl
    intro F _
    exact (point F).1
  have vIndex : V.region = id := idx
  have Vbd : V.Bounded v (2*Real.exp (-A)) := bounded_select _
    ((x.X.short W).offPart_bound (bounded_select _ (x.sourceMass.weaken vle)))
  intro i
  have count : ((ball i R).card:ℝ) ≤ 2*(R:ℝ)+1 := by exact_mod_cast MFI.card_ball_le i R
  have overall := (mul_le_mul_of_nonneg_left (touch_sum Vbd (ball i R)) C0).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right count (by positivity)) C0)
  refine le_trans ?_ (overall.trans_eq (by dsimp [C,R]; ring))
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro F _
  by_cases hit : Disjoint (ball i R) (V.region F)
  · simp only [hit,ite_true,mul_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro S _
    by_cases active : i ∈ S
    · have zero : (B F).term S = 0 := by
        by_contra nz
        have incl := (core_live x idx F S nz).2.2
        obtain ⟨j,hj,dist⟩ := Finset.mem_biUnion.mp (incl active)
        have close : j ∈ ball i R := by simpa [ball,and_comm] using dist
        exact Finset.disjoint_left.mp hit close (by simpa only [vIndex,id_eq] using hj)
      change (if i ∈ S then (B F).weight v S else 0) = 0
      simp [Interaction.weight,zero,active]
    · change (if i ∈ S then (B F).weight v S else 0) = 0
      exact ite_eq_right active
  · simp only [hit,ite_false]
    have first : (∑ S : Region L, if i ∈ S then (B F).weight v S else 0) ≤ weightedMass (B F) v := by
      unfold weightedMass Interaction.totalMass
      apply Finset.sum_le_sum
      intro S _
      split_ifs <;> first | exact le_rfl | exact (B F).weight_nonneg v S
    have core := (point F).2
    refine first.trans (core.trans ?_)
    change Real.exp (v*(pad radius F).card)*(8/g)*‖V.term F‖ ≤ C*V.weight v F
    by_cases z : V.term F = 0
    · simp [Interaction.weight,z]
    have source := (selected_nonzero idx x.sourceHerm z).2.2.1
    have wint : ∀ j ∈ F, ∀ k ∈ F, Finset.Icc j k ⊆ F := by
      simpa only [idx,id_eq] using x.sourceIntervals F source
    have bound : ((pad radius F).card:ℝ) ≤ F.card+2*(radius:ℝ) := by
      exact_mod_cast pad_card wint radius
    have expbd : Real.exp (v*(pad radius F).card) ≤ Real.exp (v*F.card)*Real.exp (2*v*radius) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left bound v0])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right expbd (by positivity)) (norm_nonneg _)).trans_eq
      (by unfold Interaction.weight; simp only [vIndex,id_eq,C]; ring)

end State
end ImbrieModel.Multiscale.FullVolume
