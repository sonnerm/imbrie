import imbrie.ext.bounded_mbl.RankOneChannel

/-! # A physical box shift with a one-dimensional source charge sector -/

open MBL Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
variable {L : ℕ}

/-- All other configurations in the conserved total sector of the source. -/
def otherStates (s : Config L) := Finset.univ.filter (fun j => blockCharge Finset.univ j=blockCharge Finset.univ s ∧ j≠s)

/-- The normalized physical eigenstate is labeled by its source overlap
and the second moment of the shifted block charge. -/
def MatchedState (H : Op L) (S : Finset (Fin L)) (s : Config L) (overlap moment E : ℝ) (ψ : Config L → ℂ) :=
  H *ᵥ ψ=(E:ℂ) • ψ ∧
    (∀ j, blockCharge Finset.univ j≠blockCharge Finset.univ s → ψ j=0) ∧
    ∑ j,‖ψ j‖^2=1 ∧ overlap ≤ ‖ψ s‖^2 ∧
    ∑ j,‖ψ j‖^2*(blockCharge S j-blockCharge S s)^2 ≤ moment

def HasMatchedState (H : Op L) (S : Finset (Fin L)) (s : Config L) (overlap moment : ℝ) :=
  ∃ E ψ, MatchedState H S s overlap moment E ψ

theorem measurable_matchedState (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (s : Config L) (m n : ℝ) :
    MeasurableSet {ω | HasMatchedState (boxHam J Δ ω o L) S s m n} := by
  let : SigmaCompactSpace (Op L) := inferInstanceAs (SigmaCompactSpace (Config L → Config L → ℂ))
  let X := Op L × ℝ × (Config L → ℂ)
  let F : Set X := {z | z.1 *ᵥ z.2.2=(z.2.1:ℂ) • z.2.2 ∧
    (∀ j, blockCharge Finset.univ j≠blockCharge Finset.univ s → z.2.2 j=0) ∧
    ∑ j,‖z.2.2 j‖^2=1 ∧ m ≤ ‖z.2.2 s‖^2 ∧
    ∑ j,‖z.2.2 j‖^2*(blockCharge S j-blockCharge S s)^2 ≤ n}
  have coord j : Continuous (fun z : X => z.2.2 j) := (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have sec : IsClosed {z : X | ∀ j,blockCharge Finset.univ j≠blockCharge Finset.univ s → z.2.2 j=0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (coord j) continuous_const
  have left : Continuous (fun z : X => z.1 *ᵥ z.2.2) := by
    apply continuous_pi; intro j
    exact continuous_finsetSum _ fun k _ => ((continuous_fst.matrix_elem j k).mul (coord k))
  have right : Continuous (fun z : X => (z.2.1:ℂ) • z.2.2) := by fun_prop
  have cf : IsClosed F := (isClosed_eq left right).inter (sec.inter
    ((isClosed_eq (continuous_finsetSum _ fun j _ => (coord j).norm.pow 2) continuous_const).inter
    ((isClosed_le continuous_const ((coord s).norm.pow 2)).inter
    (isClosed_le (continuous_finsetSum _ fun j _ => ((coord j).norm.pow 2).mul continuous_const) continuous_const))))
  obtain ⟨K,comp,eq⟩ := IsSigmaCompact.image continuous_fst
    (isSigmaCompact_univ.of_isClosed_subset cf (Set.subset_univ _))
  have mproj : MeasurableSet (Prod.fst '' F) := eq ▸ MeasurableSet.iUnion fun j => (comp j).measurableSet
  have mh : Measurable (fun ω => boxHam J Δ ω o L) := by
    apply Measurable.of_eval_matrix; exact fun i j => measurable_sweep_entry (fun _ => id) (fun _ => 0) J Δ o 0 i j
  convert mh mproj using 1
  ext ω
  exact ⟨fun ⟨E,ψ,h⟩ => ⟨(_,E,ψ),h,rfl⟩,fun ⟨⟨_,E,ψ⟩,h,rfl⟩ => ⟨E,ψ,h⟩⟩

private theorem lift_channel (J Δ : ℝ) (ω : Disorder) (o : ℕ) (S : Finset (Fin L)) (s : Config L)
    (q : ℝ) (single : ∀ j ∈ otherStates s, blockCharge S s-blockCharge S j=q)
    (τ x E : ℝ) (z : otherStates s → ℂ) :
    let H := boxHam J Δ ω o L
    let D := H.submatrix (Subtype.val : otherStates s → Config L) Subtype.val
    let b (j : otherStates s) := H j.val s
    ((H s s).re+q*x:ℝ)+(star b ⬝ᵥ z)=(E:ℂ) →
    b+D *ᵥ z=(E:ℂ) • z → ∑ j,‖z j‖^2 ≤ τ^2 →
    ∃ energy ψ, MatchedState (boxHam J Δ (shiftFields (regionFields o S) x ω) o L)
      S s (1/(1+τ^2)) ((q*τ)^2) energy ψ ∧ ∀ k : otherStates s, ‖ψ k.val‖ ≤ ‖z k‖ := by
  classical
  intro H D b src tail leakage
  let T := otherStates s
  have ns : s∉T := by simp [T,otherStates]
  have splitSum (f : Config L → ℂ) (off : ∀ j, j≠s → j∉T → f j=0) :
      ∑ j,f j=f s+∑ j:T,f j.val := by
    rw [Finset.sum_coe_sort,← Finset.sum_insert ns]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => off j
      (fun eq => hj (eq ▸ Finset.mem_insert_self ..)) (fun h => hj (Finset.mem_insert_of_mem h)))).symm
  let y (j : Config L) : ℂ := if j=s then 1 else if hj : j∈T then z ⟨j,hj⟩ else 0
  have ys : y s=1 := by simp [y]
  have yt (j : T) : y j.val=z j := by
    have ne : j.val ≠ s := fun eq => ns (eq ▸ j.property)
    simp [y,ne,j.property]
  have yo (j) (ne : j≠s) (out : j∉T) : y j=0 := by simp [y,ne,out]
  have row (j) : (H *ᵥ y) j=H j s+∑ k:T,H j k.val*z k := by
    change ∑ k,H j k*y k=_
    rw [splitSum _ (fun k ne out => by simp [yo k ne out]),ys,mul_one]
    simp only [yt]
  let e := E+x*(blockCharge S s-q)
  let H' := boxHam J Δ (shiftFields (regionFields o S) x ω) o L
  have diag (j) : (H' *ᵥ y) j=(H *ᵥ y) j+((x*blockCharge S j:ℝ):ℂ)*y j := by
    dsimp only [H']; rw [boxHam_shiftFields,add_mulVec,Pi.add_apply]
    congr 1
    simp [mulVec,dotProduct,diagonal_apply]
  have eig : H' *ᵥ y=(e:ℂ) • y := by
    funext j; rw [diag,row,Pi.smul_apply,smul_eq_mul]
    by_cases eq : j=s
    · subst j
      have hsrc : ((H s s).re:ℂ)+(q:ℂ)*x+(∑ k:T,H s k.val*z k)=(E:ℂ) := by
        have adj (k : T) : star (H k.val s)=H s k.val := (boxHam_isHermitian J Δ ω o L).apply s k.val
        simpa only [Complex.ofReal_add,Complex.ofReal_mul,dotProduct,Pi.star_apply,b,adj] using src
      rw [ys,mul_one,mul_one]
      rw [show ((H s s).re:ℂ)=H s s from (boxHam_isHermitian J Δ ω o L).coe_re_apply_self s] at hsrc
      dsimp only [e]; push_cast; linear_combination hsrc
    · by_cases hj : j∈T
      · let k : T := ⟨j,hj⟩
        have hk := congrFun tail k
        change H j s+∑ l:T,H j l.val*z l=(E:ℂ)*z k at hk
        have sy : y j=z k := yt k
        rw [hk,sy]
        have qq : blockCharge S j=blockCharge S s-q := by linarith only [single j hj]
        dsimp only [e]; rw [qq]; push_cast; ring
      · have out : blockCharge Finset.univ j≠blockCharge Finset.univ s := by
          intro same; exact hj (by simp [T,otherStates,eq,same])
        have zero (k : Config L) (same : blockCharge Finset.univ k=blockCharge Finset.univ s) : H j k=0 := by
          have hz := congrFun (congrFun (chargePinch_univ J Δ ω o L) j) k
          have ne : blockCharge Finset.univ j≠blockCharge Finset.univ k := by rwa [same]
          simpa [chargePinch,ne] using hz.symm
        rw [yo j eq hj,zero s rfl]
        have allZero (k : T) : H j k.val=0 := zero k.val (Finset.mem_filter.mp k.property).2.1
        simp [allZero]
  let m := ∑ j,‖z j‖^2
  have mn : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have splitReal (f : Config L → ℝ) (off : ∀ j, j≠s → j∉T → f j=0) :
      ∑ j,f j=f s+∑ j:T,f j.val := by
    exact_mod_cast splitSum (fun j => (f j:ℂ)) (fun j ne out => by simp [off j ne out])
  have mass : ∑ j,‖y j‖^2=1+m := by
    rw [splitReal _ (fun j ne out => by simp [yo j ne out])]
    simp only [ys,yt,norm_one,one_pow]; rfl
  have mom : ∑ j,‖y j‖^2*(blockCharge S j-blockCharge S s)^2=m*q^2 := by
    rw [splitReal _ (fun j ne out => by simp [yo j ne out])]
    simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add,yt]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _; rw [show blockCharge S k.val-blockCharge S s= -q by linarith only [single k.val k.property],neg_sq]
  let c := (Real.sqrt (1+m))⁻¹
  have cp : 0<c := by dsimp [c]; positivity
  have cs : c^2=(1+m)⁻¹ := by rw [show c=(Real.sqrt (1+m))⁻¹ from rfl,inv_pow,Real.sq_sqrt (by linarith)]
  let ψ := (c:ℂ) • y
  have nψ (j) : ‖ψ j‖^2=c^2*‖y j‖^2 := by simp [ψ,mul_pow]
  have cn : c ≤ 1 := by
    change (Real.sqrt (1+m))⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ ((Real.one_le_sqrt).mpr (by linarith))
  refine ⟨e,ψ,⟨?_,?_,?_,?_,?_⟩,fun k => ?_⟩
  · change H' *ᵥ ((c:ℂ) • y)=(e:ℂ) • (c:ℂ) • y
    rw [mulVec_smul,eig,smul_comm]
  · intro j diff
    have ne : j≠s := fun eq => diff (eq ▸ rfl)
    have nj : j∉T := by simp [T,otherStates,diff]
    simp [ψ,yo j ne nj]
  · simp_rw [nψ]; rw [← Finset.mul_sum,mass,cs,inv_mul_cancel₀ (by positivity)]
  · rw [nψ,ys,norm_one,one_pow,mul_one,cs,one_div]
    exact inv_anti₀ (by positivity) (by dsimp only [m]; linarith only [leakage])
  · simp_rw [nψ,mul_assoc]; rw [← Finset.mul_sum,mom,cs,mul_pow]
    calc (1+m)⁻¹*(m*q^2) ≤ 1*(m*q^2) := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith)) (by positivity)
         _ ≤ _ := by rw [one_mul,mul_comm m]; exact mul_le_mul_of_nonneg_left leakage (sq_nonneg _)

  · change ‖(c:ℂ)*y k.val‖ ≤ _
    rw [yt k,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp]
    exact mul_le_of_le_one_left (norm_nonneg _) cn

/-- The channel term in the cost is measured in the exact complementary
eigenbasis. The complementary Hamiltonian may have arbitrary internal resonances. -/
theorem unif_box_rank_one (J Δ : ℝ) (ω : Disorder) (o : ℕ) (S : Finset (Fin L)) (s : Config L)
    {q τ : ℝ} (hq : q≠0) (single : ∀ j ∈ otherStates s,blockCharge S s-blockCharge S j=q)
    (pos : 0<τ) (small : τ^2<1) :
    let H := boxHam J Δ ω o L
    let T := otherStates s
    let hd := (boxHam_isHermitian J Δ ω o L).submatrix (Subtype.val : T → Config L)
    WeakLink.unif {x | ¬HasMatchedState (boxHam J Δ (shiftFields (regionFields o S) x ω) o L)
      S s (1/(1+τ^2)) ((q*τ)^2)} ≤
      ENNReal.ofReal ((Real.pi/τ+τ)*(∑ j,RankOne.amplitudes hd (fun j => H j.val s) j)/|q|) := by
  intro H T hd
  apply (measure_mono _).trans (RankOne.unif_channel_match hd (fun j => H j.val s) pos small (H s s).re q hq)
  rintro x fail ⟨E,z,src,tail,leak⟩
  obtain ⟨energy,ψ,matched,_⟩ := lift_channel J Δ ω o S s q single τ x E z src tail leak
  exact fail ⟨energy,ψ,matched⟩

/-- The same physical eigenstate satisfies the row tests and every distant
coordinate bound. Near-source failure is charged once. -/
theorem unif_box_rank_one_tails (J Δ : ℝ) (ω : Disorder) (o : ℕ) (S : Finset (Fin L)) (s : Config L)
    {q τ : ℝ} (hq : q≠0) (single : ∀ j ∈ otherStates s,blockCharge S s-blockCharge S j=q)
    (pos : 0<τ) (small : τ^2<1) (K : Finset (otherStates s)) (t : otherStates s → ℝ) (ht : ∀ k ∈ K,0<t k) :
    let H := boxHam J Δ ω o L
    let T := otherStates s
    let hd := (boxHam_isHermitian J Δ ω o L).submatrix (Subtype.val : T → Config L)
    let b (j : T) := H j.val s
    WeakLink.unif {x | ¬∃ E ψ, MatchedState (boxHam J Δ (shiftFields (regionFields o S) x ω) o L)
      S s (1/(1+τ^2)) ((q*τ)^2) E ψ ∧ ∀ k ∈ K, ‖ψ k.val‖ < t k} ≤
      ENNReal.ofReal ((Real.pi/τ+τ)*(∑ j,RankOne.amplitudes hd b j)/|q|) +
      ∑ k ∈ K, ENNReal.ofReal ((1+τ^2)*8*RankOne.targetWeight hd b k/(t k*|q|)) := by
  intro H T hd b
  apply (measure_mono _).trans (RankOne.unif_channel_match_with_tails hd b pos small (H s s).re q hq K t ht)
  rintro x fail ⟨E,z,src,tail,leak,bounds⟩
  obtain ⟨energy,ψ,matched,coords⟩ := lift_channel J Δ ω o S s q single τ x E z src tail leak
  exact fail ⟨energy,ψ,matched,fun k hk => (coords k).trans_lt (bounds k hk)⟩

end BoundedMBL
