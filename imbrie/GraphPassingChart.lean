import imbrie.GraphPhysicalRectangle
import imbrie.UniformLaw
import Mathlib.Combinatorics.Colex

/-! # Positive probability of a nonzero-row passing run at every finite depth -/

noncomputable section
open MBL Finset MeasureTheory Filter
open scoped ENNReal Topology
namespace ImbrieModel.GraphRotation
variable {L N : ℕ}

theorem stream_neighborhood_pos (b : Fin 3) (h : Stream)
    (inside : ∀ i, h i ∈ Set.Ioo (-1) 1) (U : Set Stream) (nb : U ∈ 𝓝 h) :
    0 < streamLaw uniformLaw b U := by
  rw [nhds_pi] at nb
  obtain ⟨I,t,ht,sub⟩ := Filter.mem_pi'.mp nb
  let V := fun i => interior (t i) ∩ Set.Ioo (-1) 1
  have pos (i : ℤ) : 0 < uniformLaw.marginal (i,b) (V i) := by
    have op : IsOpen (V i) := isOpen_interior.inter isOpen_Ioo
    have inc : V i ⊆ Set.Icc (-1) 1 := fun x hx => Set.Ioo_subset_Icc_self hx.2
    change 0 < ((1/2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Set.Icc (-1) 1)) (V i)
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply op.measurableSet,Set.inter_eq_left.mpr inc]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num)
      (op.measure_pos _ ⟨h i,mem_interior_iff_mem_nhds.mpr (ht i),inside i⟩).ne')
  apply lt_of_lt_of_le (b := streamLaw uniformLaw b ((I : Set ℤ).pi V))
  · rw [streamLaw,Measure.infinitePi_pi _ (fun i _ => (isOpen_interior.inter isOpen_Ioo).measurableSet)]
    exact pos_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => (pos i).ne')
  · exact measure_mono fun f hf => sub (fun i hi => interior_subset (hf i hi).1)

theorem neighborhood_pos (ω : Disorder)
    (h : ∀ j, ω.1 j ∈ Set.Ioo (-1) 1) (a : ∀ j, ω.2.1 j ∈ Set.Ioo (-1) 1)
    (b : ∀ j, ω.2.2 j ∈ Set.Ioo (-1) 1) (U : Set Disorder) (nb : U ∈ 𝓝 ω) :
    0 < law uniformLaw U := by
  obtain ⟨H,hH,A,hA,sub⟩ := mem_nhds_prod_iff.mp nb
  obtain ⟨T,hT,J,hJ,subA⟩ := mem_nhds_prod_iff.mp hA
  apply lt_of_lt_of_le _ (measure_mono sub)
  rw [law,Measure.prod_prod]
  apply pos_iff_ne_zero.mpr
  apply mul_ne_zero (stream_neighborhood_pos 0 _ h H hH).ne'
  apply ne_of_gt
  apply lt_of_lt_of_le _ (measure_mono subA)
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (stream_neighborhood_pos 1 _ a T hT).ne'
    (stream_neighborhood_pos 2 _ b J hJ).ne')

private theorem snapshot_at_zero_transverse (γ ε : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ)
    (zero : ∀ j, transverse ω j = 0) :
    let X := snapshot γ ω o L N (extended ε) k
    X.energy = bareEnergy ω o ∧ ∀ i s, X.rows i s = 0 := by
  classical
  induction k with
  | zero => exact ⟨rfl,fun i _ => mul_eq_zero_of_right _ (zero (o+i.val))⟩
  | succ k ih =>
    let F := families L N k
    let X := snapshot γ ω o L N (extended ε) k
    have zr (i : F.Label) (s : Config L) : X.rows i s = 0 := ih.2 i s
    constructor
    · funext s
      change X.energy s + ∑ i, (if installed F (cut (k+1)) i then X.rows i s else 0) = _
      simp [zr,show X.energy = _ from ih.1]
    · rintro (i | ⟨j,c⟩) s
      · exact ih.2 i.val s
      · let G := generators F (cut (k+1))
        let g := genRows F (cut (k+1)) (extended ε) X.energy X.rows
        change layerRows G F g (fun i t => weight (accepted F (cut (k+1)) i) (j.val+1) * X.rows i t)
          (j.val+1) c s = 0
        rw [layerRows_eq_ordered]
        apply sum_eq_zero
        intro w _
        have rz (a : Config L) (l : List (Config L × (Config L → ℝ))) (t : Config L) :
            GraphRecursion.row a (fun _ => 0) l t = 0 := by
          induction l generalizing t with
          | nil => rfl
          | cons i l ih => simp [GraphRecursion.row,ih]
        rw [show X.rows c.val.1 = fun _ => 0 from funext (zr c.val.1),rz,mul_zero]

private theorem passing_neighborhood (γ ε : ℝ) (he : 0 < ε) (ω : Disorder) (o : ℤ) (L N K : ℕ)
    (zero : ∀ j, transverse ω j = 0)
    (floors : ∀ k < K, ∀ i : (generators (families L N k) (cut (k+1))).Label,
      ((regions L N k).row i.val).Nonempty → ∀ s,
      ε^((families L N k).degree i.val) < |gap (bareEnergy ω o) ((families L N k).flip i.val) s|) :
    ∀ᶠ x in 𝓝 ω, passingNonzero γ x o L N ε K := by
  induction K with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ K ih =>
    let F := families L N K
    let X := fun x => snapshot γ x o L N (extended ε) K
    have prev := ih (fun k hk => floors k (by omega))
    have each (i : (generators F (cut (K+1))).Label) (s : Config L) :
        ∀ᶠ x in 𝓝 ω, (X x).rows i.val s ≠ 0 →
          ε^(F.degree i.val) ≤ |gap (X x).energy (F.flip i.val) s| ∧
          |(X x).rows i.val s / gap (X x).energy (F.flip i.val) s| ≤ ε^(19*F.degree i.val) := by
      by_cases live : ((regions L N K).row i.val).Nonempty
      · let G := fun x => gap (X x).energy (F.flip i.val) s
        have g : Continuous G := ((snapshot_continuous γ ε o L N K).1 s).sub
          ((snapshot_continuous γ ε o L N K).1 _)
        have center := snapshot_at_zero_transverse γ ε ω o L N K zero
        have floor : ε^(F.degree i.val) < |G ω| := by
          change _ < |gap (X ω).energy _ _|
          rw [show (X ω).energy = _ from center.1]
          exact floors K (by omega) i live s
        have nz : G ω ≠ 0 := abs_pos.mp ((pow_pos he _).trans floor)
        have ratio := ((snapshot_continuous γ ε o L N K).2 i.val s).continuousAt.div g.continuousAt nz
        have amp : |(X ω).rows i.val s / G ω| < ε^(19*F.degree i.val) := by
          rw [show (X ω).rows i.val s = _ from center.2 ..,zero_div,abs_zero]
          positivity
        filter_upwards [g.abs.continuousAt.tendsto.eventually (eventually_gt_nhds floor),
          ratio.abs.tendsto.eventually (eventually_lt_nhds amp)] with x h₁ h₂
        exact fun _ => ⟨h₁.le,h₂.le⟩
      · apply Eventually.of_forall
        intro x nz
        rcases (regions_valid γ ε x o L N K).1 i.val with h|h
        · exact (live h.1).elim
        · exact (nz (h x.1 s)).elim
    filter_upwards [prev,Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (each i))]
      with x hp hx
    refine ⟨hp,?_⟩
    exact snapshot_agrees_nonzero γ x o L N he K hp ▸
      (show PassNonzero ε F (cut (K+1)) (X x).energy (X x).rows from hx)

theorem binary_gap (Q : ℕ) (q : ℝ) (hq : 0 < q) (ω : Disorder)
    (fields : ∀ i : Fin L, field ω (i.val : ℤ) = q*((2:ℕ)^(i.val%Q) : ℕ))
    (bonds : ∀ z, bond ω z = 0) (a s : Config L) (ne : a ≠ 0)
    (short : ∀ i ∈ maskSites a, ∀ j ∈ maskSites a, i.val < j.val+Q) :
    q ≤ |gap (bareEnergy ω 0) a s| := by
  classical
  let W := maskSites a
  let color := fun i : Fin L => i.val%Q
  let up := fun t : Config L => W.filter fun i => t i = 0
  let weight := fun i : Fin L => (2:ℕ)^(color i)
  let num := fun t : Config L => ∑ i ∈ up t, weight i
  have inj : Set.InjOn color W := by
    intro i hi j hj eq
    apply Fin.ext
    apply Nat.ModEq.eq_of_abs_lt (show i.val ≡ j.val [MOD Q] from eq)
    have l := short i hi j hj
    have r := short j hj i hi
    rw [abs_lt]; omega
  have sumColor (t : Config L) : (∑ c ∈ (up t).image color, (2:ℕ)^c) = num t :=
    sum_image (fun i hi j hj eq => inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 eq)
  have distinct : num s ≠ num (s+a) := by
    intro eq
    have codes := Finset.geomSum_injective (by decide : 2 ≤ 2)
      ((sumColor s).trans (eq.trans (sumColor (s+a)).symm))
    apply ne
    funext i
    by_contra ni
    have hi : i ∈ W := mem_filter.mpr ⟨mem_univ _,ni⟩
    have decode (t : Config L) : color i ∈ (up t).image color ↔ t i = 0 := by
      constructor
      · intro h
        obtain ⟨j,hj,hc⟩ := mem_image.mp h
        exact inj (mem_filter.mp hj).1 hi hc ▸ (mem_filter.mp hj).2
      · exact fun h => mem_image_of_mem _ (mem_filter.mpr ⟨hi,h⟩)
    have same := (decode s).symm.trans (codes ▸ decode (s+a))
    change a i ≠ 0 at ni
    simp only [Pi.add_apply] at same
    generalize ea : a i = b at ni same
    generalize es : s i = c at same
    fin_cases b <;> fin_cases c <;> revert ni same <;> decide
  have gap_eq : gap (bareEnergy ω 0) a s = 2*q*((num s : ℝ) - num (s+a)) := by
    simp only [gap,bareEnergy,bonds,zero_mul,sum_const_zero,add_zero,zero_add,fields,← sum_sub_distrib]
    rw [← sum_subset (s₁ := W) (subset_univ _) (fun i _ hi => by
      have zero : a i = 0 := by_contra fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [zero])]
    dsimp only [num,up]
    push_cast
    rw [sum_filter,sum_filter,← sum_sub_distrib,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [weight,color]
    unfold spinSign
    split_ifs <;> push_cast <;> ring
  rw [gap_eq,abs_mul,abs_of_pos (by positivity : 0 < 2*q)]
  have sep : (1:ℝ) ≤ |(num s : ℝ)-num (s+a)| := by
    rcases lt_or_gt_of_ne distinct with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h.le))]
      have : (num s : ℝ)+1 ≤ num (s+a) := by exact_mod_cast h
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le))]
      have : (num (s+a) : ℝ)+1 ≤ num s := by exact_mod_cast h
      linarith
  nlinarith [mul_le_mul_of_nonneg_left sep hq.le]

/-- For every prescribed finite number of rotations there is one
positive ε threshold for all volumes and all working arities. Under
uniform disorder the passing event has positive probability in each
finite box, at any fixed coupling (in particular at nonzero coupling). -/
theorem uniformLaw_passingNonzero_pos (K : ℕ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (γ : ℝ) (L N : ℕ),
      0 < law uniformLaw {ω | passingNonzero γ ω 0 L N ε K} := by
  let Q := 8^K * cut K + 1
  let q : ℝ := 1/(2:ℝ)^Q
  have qpos : 0 < q := by dsimp [q]; positivity
  have qle : q ≤ 1 := by
    dsimp [q]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  refine ⟨q,qpos,?_⟩
  intro ε he small γ L N
  let ω : Disorder := (fun z => q*((2:ℕ)^(z.toNat%Q) : ℕ),0,0)
  have inside (j : ℤ) : ω.1 j ∈ Set.Ioo (-1) 1 := by
    change _ < q*((2:ℕ)^(j.toNat%Q) : ℕ) ∧ q*((2:ℕ)^(j.toNat%Q) : ℕ) < _
    push_cast
    constructor
    · have : 0 < q * (2:ℝ)^(j.toNat%Q) := by positivity
      linarith
    · dsimp [q]
      rw [one_div,mul_comm,← div_eq_mul_inv,div_lt_one (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) (Nat.mod_lt _ (by dsimp [Q]; omega))
  apply neighborhood_pos ω inside (fun _ => by change (0:ℝ) ∈ _; constructor <;> norm_num)
    (fun _ => by change (0:ℝ) ∈ _; constructor <;> norm_num)
  apply passing_neighborhood γ ε he ω 0 L N K (fun _ => rfl)
  intro k hk i live s
  let F := families L N k
  have low := (cut_pos k).trans (families_lower L N k i.val)
  have band := i.property.1
  have upper : F.degree i.val ≤ cut K := (Nat.le_of_lt band).trans
    (monotone_nat_of_le_succ cut_mono hk)
  have span := (anchored_span i.val live).2
  have fits : 8^k*F.degree i.val < Q := Nat.lt_succ_of_le
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk.le) upper)
  have gap_bound := binary_gap Q q qpos ω
    (fun i : Fin L => by simp [ω,field]) (fun _ => rfl) (F.flip i.val) s i.property.2 (by
      intro u hu v hv
      have h := span u (live_mask_subset i.val live hu) v (live_mask_subset i.val live hv)
      change u.val ≤ v.val + 8^k*F.degree i.val at h
      omega)
  apply lt_of_lt_of_le _ gap_bound
  exact (show ε^((families L N k).degree i.val) ≤ ε by
    simpa only [pow_one] using pow_le_pow_of_le_one he.le (small.le.trans qle) low).trans_lt small

end ImbrieModel.GraphRotation
