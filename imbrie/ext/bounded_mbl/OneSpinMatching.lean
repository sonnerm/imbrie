import imbrie.ext.bounded_mbl.RankOneBox

/-! # Source matching in the one-down-spin sector of the interacting chain -/

open MBL Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
variable {L : ℕ}

def oneDown (i : Fin L) : Config L := fun j => if j=i then 1 else 0

theorem oneDown_down_sites (i : Fin L) :
    Finset.univ.filter (fun j => oneDown i j=1)={i} := by
  ext j; by_cases eq : j=i <;> simp [oneDown,eq]

theorem eq_oneDown_of_mem_otherStates (i : Fin L) (s : Config L) (hs : s∈otherStates (oneDown i)) :
    ∃ j : Fin L, j≠i ∧ s=oneDown j := by
  obtain ⟨eq,ne⟩ := (Finset.mem_filter.mp hs).2
  rw [blockCharge_eq_count,blockCharge_eq_count,oneDown_down_sites,Finset.card_singleton,Nat.cast_one] at eq
  have card : (Finset.univ.filter (fun j => s j=1)).card=1 := by exact_mod_cast
    (by linarith only [eq] : ((Finset.univ.filter (fun j => s j=1)).card:ℝ)=1)
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp card
  have same : s=oneDown j := by
    funext k
    have iff : s k=1 ↔ k=j := by
      simpa using (Finset.ext_iff.mp hj k)
    by_cases e : k=j
    · rw [show s k=1 from iff.mpr e]; simp [oneDown,e]
    · have no := mt iff.mp e
      have z : s k=0 := by have := (s k).isLt; apply Fin.ext; omega
      simp [oneDown,e,z]
  exact ⟨j,fun ji => ne (ji ▸ same),same⟩

private theorem charge_one_down (i : Fin L) (j) (hj : j∈otherStates (oneDown i)) :
    blockCharge {i} (oneDown i)-blockCharge {i} j= -2 := by
  obtain ⟨k,ne,rfl⟩ := eq_oneDown_of_mem_otherStates i j hj
  norm_num [blockCharge,Anderson.zsign,oneDown,ne.symm]

private theorem singleton_cut_norm (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L) :
    let H := boxHam J Δ ω o L
    ‖H-chargePinch {i} H‖ ≤ 4*|J| := by
  intro H
  have bond (k : Fin L) : ‖cutBond J 0 k‖ ≤ 2*|J| := by simpa using norm_cutBond_le J 0 k
  rw [singleton_cut_difference,pinHopping]
  split_ifs
  · rw [zero_add]; linarith only [bond i,abs_nonneg J]
  · exact (norm_add_le ..).trans (by linarith only [bond ⟨i.val-1,by have := i.isLt; omega⟩,bond i])

private theorem amplitude_one_down (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L) :
    let s := oneDown i
    let T := otherStates s
    let H := boxHam J Δ ω o L
    let hd := (boxHam_isHermitian J Δ ω o L).submatrix (Subtype.val : T → Config L)
    ∑ j,RankOne.amplitudes hd (fun j => H j.val s) j ≤ Real.sqrt L*(4*|J|) := by
  intro s T H hd
  have sub : T ⊆ Finset.univ.image (oneDown (L := L)) := by
    intro j hj; obtain ⟨k,_,eq⟩ := eq_oneDown_of_mem_otherStates i j hj
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,eq.symm⟩
  have card : T.card ≤ L := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
  let V := H-chargePinch {i} H
  have ent (j : T) : V j.val s=H j.val s := by
    have diff : blockCharge {i} j.val ≠ blockCharge {i} s := by
      intro eq; have := charge_one_down i j.val j.property
      change blockCharge {i} s-_=_ at this; rw [eq,sub_self] at this; norm_num at this
    simp [V,chargePinch,diff]
  have mass : ∑ j : T,‖H j.val s‖^2 ≤ (4*|J|)^2 := by
    simp_rw [← ent]; rw [Finset.sum_coe_sort T (fun j => ‖V j s‖^2)]
    exact (Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg _)).trans
      ((column_sq_le V s).trans (pow_le_pow_left₀ (norm_nonneg _) (singleton_cut_norm J Δ ω o i) 2))
  apply (RankOne.amplitudes_sum_le hd (fun j => H j.val s) (by positivity) mass).trans
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast (show Fintype.card T ≤ L from (Fintype.card_coe T) ▸ card))) (by positivity)

/-- At every length and every interaction strength, a prescribed bare
one-down-spin source has a normalized strongly matched exact eigenstate,
apart from an explicit probability. The coarse bound grows as √L. -/
theorem law_one_down_match (J Δ : ℝ) (o : ℕ) (i : Fin L) :
    law {ω | ¬HasMatchedState (boxHam J Δ ω o L) {i} (oneDown i) (64/65) (1/16)} ≤
      ENNReal.ofReal ((16*Real.pi+1/4)*|J| * Real.sqrt L) := by
  let W := {ω | ¬HasMatchedState (boxHam J Δ ω o L) {i} (oneDown i) (64/65) (1/16)}
  let c := (16*Real.pi+1/4)*|J| * Real.sqrt L
  let S := regionFields o {i}
  have slice : ShiftSlice S W (ENNReal.ofReal c) := by
    intro ω
    let ν := shiftFields S 1 ω
    have shift (x : ℝ) : shiftFields S x ν=shiftFields S (x+1) ω := by
      funext k; by_cases hk : k∈S <;> simp [ν,shiftFields,hk]; ring
    have law' := unif_box_rank_one J Δ ν o {i} (oneDown i) (q := -2) (τ := 1/8)
      (by norm_num) (charge_one_down i) (by norm_num) (by norm_num)
    dsimp only at law'
    norm_num only [show 1/(1+(1/8:ℝ)^2)=64/65 by norm_num,
      show ((-2:ℝ)*(1/8))^2=1/16 by norm_num] at law'
    change WeakLink.unif {x | ¬ HasMatchedState (boxHam J Δ (shiftFields S (x+1) ω) o L) {i} (oneDown i) _ _} ≤ _
    simp_rw [← shift]
    apply law'.trans (ENNReal.ofReal_le_ofReal ?_)
    have h := amplitude_one_down J Δ ν o i
    have k : 0 ≤ Real.pi/(1/8)+1/8 := by positivity
    have m := mul_le_mul_of_nonneg_left h k
    dsimp only [c]
    linarith only [m]
  have bound := law_slice_on_faces S ⟨_,(mem_regionFields o {i} i).mpr (Finset.mem_singleton_self i)⟩
    Set.univ MeasurableSet.univ (by simp) W (measurable_matchedState J Δ o {i} (oneDown i) (64/65) (1/16)).compl _ slice
  simpa [S,regionFields,W,c] using bound

end BoundedMBL
