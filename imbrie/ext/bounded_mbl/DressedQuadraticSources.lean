import imbrie.ext.bounded_mbl.RegularBareSweep
import imbrie.ext.bounded_mbl.CubicLieTail
import imbrie.ext.bounded_mbl.DressedIslandForm

/-! # Local quadratic terms of the physical bare sweep -/

open MBL Matrix MeasureTheory MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

def sweepCubic (J Δ g : ℝ) (ω : Disorder) :=
  let A := fieldGenerator (L := L) J Δ g ω
  (lieTail A (hopping J L) (fromTwo elimCoeff)).append
    (lieTail A (failedSource J (failedMask J Δ g L ω)) (fromTwo afterZero))

private def bracketRows (A V : Interaction L (Fin L)) (a : ∀ i, A.region i=ball i 5)
    (v : ∀ i, V.region i=ball i 1) (z : ℝ) : Interaction L (Fin L) where
  region i := ball i 7
  term i := ∑ j, (scaled z (A.bracket V)).term (i,j)
  supported i k hk P := by
    apply Commute.sum_right
    intro j _
    by_cases hd : Disjoint (A.region i) (V.region j)
    · have eq := (commute_supported_disjoint (A.supported i) (V.supported j) hd).eq
      simp [scaled,bracket,eq]
    · apply ((scaled z (A.bracket V)).supported (i,j)).mono _ k hk P
      obtain ⟨t,ht,hu⟩ := Finset.not_disjoint_iff.mp hd
      change A.region i ∪ V.region j ⊆ ball i 7
      rw [a,v]
      rw [a] at ht; rw [v] at hu
      intro s hs
      simp [ball] at ht hu hs ⊢
      omega

def sweepQuadratic (J Δ g : ℝ) (ω : Disorder) : Interaction L (Fin L) :=
  let A := fieldGenerator (L := L) J Δ g ω
  let V := hopping J L
  let K := failedSource J (failedMask J Δ g L ω)
  let Q := bracketRows A V (fun _ => rfl) (fun _ => rfl) (elimCoeff 1)
  let P := bracketRows A K (fun _ => rfl) (fun _ => rfl) (afterZero 1)
  { region := fun i => ball i 7, term := fun i => Q.term i+P.term i
    supported := fun i j hj X => (Q.supported i j hj X).add_right (P.supported i j hj X) }

private theorem bracketRows_total (A V : Interaction L (Fin L)) (a v z) :
    (bracketRows A V a v z).total=(scaled z (A.bracket V)).total := by
  simp [total,bracketRows,Fintype.sum_prod_type]

theorem sweepQuadratic_total (J Δ g : ℝ) (ω : Disorder) :
    let A := fieldGenerator (L := L) J Δ g ω
    (sweepQuadratic J Δ g ω).total =
      (scaled (elimCoeff 1) (A.bracket (hopping J L))).total+
      (scaled (afterZero 1) (A.bracket (failedSource J (failedMask J Δ g L ω)))).total := by
  intro A
  change (∑ i, ((bracketRows A _ _ _ _).term i+(bracketRows A _ _ _ _).term i))=_
  rw [Finset.sum_add_distrib]; exact congrArg₂ (·+·) (bracketRows_total ..) (bracketRows_total ..)

theorem sweepQuadratic_zero_of_generator (J Δ g : ℝ) (ω : Disorder) (i : Fin L)
    (h : (fieldGenerator J Δ g ω).term i=0) : (sweepQuadratic J Δ g ω).term i=0 := by
  simp [sweepQuadratic,bracketRows,scaled,bracket,h]

theorem sweep_split {J Δ g ν : ℝ} (hν : 0≤ν) (hlt : ν<4) (hg : 0<g) (sm : 1056*|J|≤g)
    (hc : 4*Real.exp 1*generatorCost J g/(4-ν)<1) (ω : Disorder) :
    let b := 6*Real.exp (4*3)*|J|
    let q := 4*Real.exp 1*generatorCost J g/(4-ν)
    let R := sweepCubic (L := L) J Δ g ω
    (sweepTail J Δ g ω).total=(sweepQuadratic (L := L) J Δ g ω).total+R.total ∧
    R.Intervals ∧ R.Bounded ν (2*(b*q^2/(1-q))) := by
  intro b q R
  let A := fieldGenerator (L := L) J Δ g ω
  let V := hopping J L
  let K := failedSource J (failedMask J Δ g L ω)
  have ha : 0≤generatorCost J g := by unfold generatorCost; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have ai : A.Intervals := intervals_of_balls id (fun _ => 5) (fun _ => rfl)
  have vi : V.Intervals := intervals_of_balls id (fun _ => 1) (fun _ => rfl)
  have vn (j : Fin L) : (V.region j).Nonempty := ⟨j,by simp [V,hopping,ball]⟩
  have hv : V.Bounded 4 b := hopping_bounded J L (by norm_num)
  have cert (W : Interaction L (Fin L)) (c : ℕ → ℝ) (c0 : c 0=0) (co : ∀ n, 0≤c n ∧ c n≤(n.factorial:ℝ)⁻¹)
      (wn : ∀ j, (W.region j).Nonempty) (wi : W.Intervals) (wb : W.Bounded 4 b) :
      (lieTail A W c).total=(scaled (c 1) (A.bracket W)).total+(lieTail A W (fromTwo c)).total ∧
      (lieTail A W (fromTwo c)).Intervals ∧ (lieTail A W (fromTwo c)).Bounded ν (b*q^2/(1-q)) := by
    have all := lieTail_cert A W c c0 co wn ai wi hν hlt
      ha hb (fieldGenerator_bound hg sm ω) wb hc
    have t := lieTail_cert_two A W (fromTwo c) (by simp [fromTwo]) (by simp [fromTwo]) (fromTwo_bounds co) wn ai wi
      hν hlt ha hb (fieldGenerator_bound hg sm ω) wb hc
    exact ⟨lieTail_total_split c0 all.2.2.1 t.2.2.1,t.1,t.2.1⟩
  have h := cert V elimCoeff (by norm_num [elimCoeff]) elimCoeff_bounds vn vi hv
  have k := cert K afterZero (by simp [afterZero]) afterZero_bounds vn (intervals_select vi _) (bounded_select _ hv)
  refine ⟨?_,intervals_append h.2.1 k.2.1,fun i => ((bounded_append h.2.2 k.2.2) i).trans_eq (by ring)⟩
  change ((lieTail A V elimCoeff).append (lieTail A K afterZero)).total=_+((lieTail A V _).append (lieTail A K _)).total
  rw [append_total,append_total,h.1,k.1]
  rw [sweepQuadratic_total]; abel

private theorem bracketRows_hermitian (A V : Interaction L (Fin L)) (a v z)
    (ha : ∀ i, star (A.term i) = -A.term i) (hv : ∀ i, (V.term i).IsHermitian) (i : Fin L) :
    ((bracketRows A V a v z).term i).IsHermitian := by
  change star (∑ j, (z:ℂ) • (A.term i * V.term j - V.term j * A.term i)) = _
  rw [star_sum]
  apply Finset.sum_congr rfl; intro j _
  have hj : star (V.term j)=V.term j := hv j
  simp [star_smul,star_sub,star_mul,ha,hj,scaled,bracket,smul_sub]; abel

theorem sweepQuadratic_hermitian (J Δ g : ℝ) (ω : Disorder) (i : Fin L) :
    ((sweepQuadratic J Δ g ω).term i).IsHermitian := by
  have ha (j : Fin L) : star ((fieldGenerator J Δ g ω).term j) = -(fieldGenerator J Δ g ω).term j := by
    by_cases fail : j∈failedMask J Δ g L ω
    · simp [fieldGenerator,fail]
    · simpa only [fieldGenerator,ite_eq_right fail] using swGenerator_skew (bareEnergy Δ ω 0 L) (cutBond_isHermitian J 0 j)
  apply Matrix.IsHermitian.add
  · exact bracketRows_hermitian _ _ _ _ _ ha (cutBond_isHermitian J 0) i
  · apply bracketRows_hermitian _ _ _ _ _ ha
    intro j; change (if j∈failedMask J Δ g L ω then cutBond J 0 j else 0).IsHermitian
    split_ifs
    · exact cutBond_isHermitian ..
    · exact Matrix.isHermitian_zero

theorem dressedQuadratic_supported (F : Region L) (J Δ g : ℝ) (ω : Disorder) (i : Fin L) :
    MFI.SupportedOn (ball i 11) ((dimerTransport F J Δ ω (sweepQuadratic J Δ g ω)).term i) := by
  apply ((dimerTransport F J Δ ω (sweepQuadratic J Δ g ω)).supported i).mono
  intro x hx
  obtain ⟨k,hk,near⟩ := Finset.mem_biUnion.mp hx
  change k∈ball i 7 at hk
  change x∈ball k 4 at near
  simp [ball] at hk near ⊢; omega

theorem dressedQuadratic_hermitian (F : Region L) (J Δ g : ℝ) (ω : Disorder) (i : Fin L) :
    ((dimerTransport F J Δ ω (sweepQuadratic J Δ g ω)).term i).IsHermitian :=
  isHermitian_inEigenbasis (sweepQuadratic_hermitian J Δ g ω i)

theorem dressed_sweep_split (F : Region L) (J Δ g : ℝ) (ω : Disorder)
    (h : (sweepTail J Δ g ω).total=(sweepQuadratic (L := L) J Δ g ω).total+(sweepCubic J Δ g ω).total) :
    (dimerTransport F J Δ ω (sweepTail J Δ g ω)).total=
      (dimerTransport F J Δ ω (sweepQuadratic J Δ g ω)).total+
      (dimerTransport F J Δ ω (sweepCubic J Δ g ω)).total := by
  simp only [dimerTransport,islandTransport_total,h,inEigenbasis,mul_add,add_mul]

private theorem bracketRows_bound {A V : Interaction L (Fin L)} (a v) {z d b : ℝ}
    (hz : 0≤z) (ha : A.Bounded 4 d) (hv : V.Bounded 4 b) (hd : 0≤d) (hb : 0≤b) (i : Fin L) :
    ‖(bracketRows A V a v z).term i‖≤z*(d*b) := by
  let P := scaled z (A.bracket V)
  let f (x : Fin L × Fin L) := if i∈P.region x then P.weight 0 x else 0
  have non (x) : 0≤f x := by dsimp [f]; split_ifs <;> first | exact weight_nonneg .. | rfl
  have sum : (∑ j, ‖P.term (i,j)‖) ≤ siteMass P 0 i := by
    change _≤∑ x, f x
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ j, f (k,j)) (fun k _ => Finset.sum_nonneg fun j _ => non _) (Finset.mem_univ i))
    apply Finset.sum_le_sum; intro j _
    have hi : i ∈ P.region (i,j) := Finset.mem_union_left _ (by rw [a]; simp [ball])
    simp [f,hi,weight]
  have bd := bounded_bracket (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)<4) ha hv hd hb i
  change siteMass (A.bracket V) 0 i ≤ _ at bd
  calc
    _ ≤ ∑ j, ‖P.term (i,j)‖ := norm_sum_le _ _
    _ ≤ siteMass P 0 i := sum
    _ = z*siteMass (A.bracket V) 0 i := scaled_mass hz _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (bd.trans_eq (by ring)) hz

theorem sweepQuadratic_norm {J Δ g : ℝ} (hg : 0<g) (sm : 1056*|J|≤g) (ω : Disorder) (i : Fin L) :
    ‖(sweepQuadratic J Δ g ω).term i‖≤(generatorCost 1 g*(6*Real.exp (4*3)))*|J|^2 := by
  have ga := fieldGenerator_bound (L := L) (Δ := Δ) hg sm ω
  have hv := hopping_bounded J L (by norm_num : (0:ℝ)≤4)
  have ha : 0≤generatorCost J g := by unfold generatorCost; positivity
  have hb : 0≤6*Real.exp (4*3)*|J| := by positivity
  apply (norm_add_le ..).trans
  apply (add_le_add (bracketRows_bound _ _ (elimCoeff_bounds 1).1 ga hv ha hb i)
    (bracketRows_bound _ _ (afterZero_bounds 1).1 ga (bounded_select _ hv) ha hb i)).trans_eq
  norm_num [elimCoeff,afterZero,generatorCost,Nat.factorial]
  rw [← sq_abs J]; ring

theorem sweepQuadratic_measurable (J Δ g : ℝ) (i : Fin L) (s t : Config L) :
    Measurable fun ω => (sweepQuadratic J Δ g ω).term i s t := by
  let A := fieldGenerator (L := L) J Δ g
  have row (V : Disorder → Interaction L (Fin L)) (v : ∀ ω j, (V ω).region j=ball j 1)
      (z : ℝ) (h : ∀ j u w, Measurable fun ω => (V ω).term j u w) :
      Measurable fun ω => (bracketRows (A ω) (V ω) (fun _ => rfl) (v ω) z).term i s t := by
    simp only [bracketRows,scaled,bracket,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.mul_apply]
    apply Finset.measurable_sum; intro j _
    apply measurable_const.mul
    exact (Finset.measurable_sum _ (fun k _ => (fieldGenerator_measurable J Δ g i s k).mul (h j k t))).sub
      (Finset.measurable_sum _ (fun k _ => (h j s k).mul (fieldGenerator_measurable J Δ g i k t)))
  apply Measurable.add
  · exact row (fun _ => hopping J L) (fun _ _ => rfl) _ (fun _ _ _ => measurable_const)
  · exact row (fun ω => failedSource J (failedMask J Δ g L ω)) (fun _ _ => rfl) _ (fun j u w T _ =>
      measurable_mask_property J Δ g (fun F => (failedSource J F).term j u w ∈ T))

/-- One length-independent hopping interval controls every cubic remainder at weight two. -/
theorem sweep_split_uniform {g : ℝ} (hg : 0<g) :
    ∃ j C : ℝ, 0<j ∧ 0<C ∧ ∀ J Δ : ℝ, |J|≤j → ∀ L (ω : Disorder),
      (sweepTail J Δ g ω).total=(sweepQuadratic (L := L) J Δ g ω).total+(sweepCubic J Δ g ω).total ∧
      (sweepCubic (L := L) J Δ g ω).Intervals ∧ (sweepCubic (L := L) J Δ g ω).Bounded 2 (C*|J|^3) ∧
      ∀ i, ‖(sweepQuadratic (L := L) J Δ g ω).term i‖≤C*|J|^2 := by
  let a := generatorCost 1 g
  let b := 6*Real.exp (4*3)
  let k := 4*Real.exp 1*a/(4-2)
  let C := max (4*b*k^2) (a*b)
  have ap : 0<a := by dsimp [a,generatorCost]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have kp : 0<k := by dsimp [k]; positivity
  refine ⟨min (g/1056) (1/(2*k)),C,lt_min (by positivity) (by positivity),
    (show 0<a*b by positivity).trans_le (le_max_right ..),?_⟩
  intro J Δ sm L ω
  have cut : 1056*|J|≤g := by linarith only [sm.trans (min_le_left ..)]
  have eq : 4*Real.exp 1*generatorCost J g/(4-2)=k*|J| := by dsimp [k,a,generatorCost]; rw [abs_one]; ring
  have qa : k*|J|≤1/2 := by linarith only [(le_div_iff₀ (show 0<2*k by positivity)).mp (sm.trans (min_le_right ..))]
  have gt : 0<1-k*|J| := by linarith
  have raw := sweep_split (L := L) (Δ := Δ) (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)<4) hg cut (by rw [eq]; linarith) ω
  refine ⟨raw.1,raw.2.1,fun i => (raw.2.2 i).trans ?_,fun i => (sweepQuadratic_norm hg cut ω i).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))⟩
  rw [eq]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity : 0≤|J|^3))
  change 2*(b*|J| *(k*|J|)^2/(1-k*|J|))≤4*b*k^2*|J|^3
  rw [← mul_div_assoc,div_le_iff₀ gt]
  have nn : 0≤4*b*k^2*|J|^3 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left qa nn]

end BoundedMBL
