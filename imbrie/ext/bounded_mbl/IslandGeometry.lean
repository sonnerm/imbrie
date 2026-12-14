import imbrie.ext.bounded_mbl.SweepHistory

/-! # Exponential radius of an island from joint defect probabilities -/

open MBL MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

/-- Each uncut midpoint witnesses at least one defect in its window. Disjoint
windows give distinct witnesses. A block reaching distance `width*m` supplies
`m` such windows on one side of the site. -/
theorem law_block_radius_of_defects {L width mid : ℕ} (hm : mid < width)
    (c : Disorder → Composition L) (bad : ℕ → Set Disorder) (q : ℝ≥0∞)
    (joint : ∀ S : Finset ℕ, law {ω | ∀ a ∈ S, ω ∈ bad a} ≤ q^S.card)
    (witness : ∀ ω p (h : p+mid+1 < L), (c ω).index ⟨p+mid,by omega⟩ = (c ω).index ⟨p+mid+1,h⟩ →
      ∃ d : Fin width, ω ∈ bad (p+d.val)) (i : Fin L) (m : ℕ) :
    law {ω | ¬ HeavyTail.blockSites (c ω) ((c ω).index i) ⊆ ball i (width*m)} ≤
      2*((width : ℝ≥0∞)*q)^m := by
  classical
  let marked (p : ℕ) := {ω | ∀ t : Fin m, ∃ d : Fin width, ω ∈ bad (p+width*t.val+d.val)}
  have cost (p : ℕ) : law (marked p) ≤ ((width : ℝ≥0∞)*q)^m := by
    let bond (f : Fin m → Fin width) (t : Fin m) := p+width*t.val+(f t).val
    let sites (f) := Finset.univ.image (bond f)
    have size (f) : (sites f).card = m := by
      have hin : Function.Injective (bond f) := by
        intro s t he
        change p+width*s.val+(f s).val = p+width*t.val+(f t).val at he
        rw [Nat.add_assoc,Nat.add_assoc,Nat.add_left_cancel_iff] at he
        have h := congrArg (· / width) he
        simp only [Nat.mul_add_div (by omega : 0 < width),Nat.div_eq_of_lt (f s).isLt,
          Nat.div_eq_of_lt (f t).isLt,Nat.add_zero] at h
        exact Fin.ext h
      simpa [sites] using Finset.card_image_of_injective Finset.univ hin
    let event (f) := {ω | ∀ a ∈ sites f, ω ∈ bad a}
    have sub : marked p ⊆ ⋃ f, event f := by
      intro ω hw
      choose f hf using hw
      refine Set.mem_iUnion.mpr ⟨f,?_⟩
      intro a ha
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
      exact hf t
    calc
      _ ≤ _ := (measure_mono sub).trans (measure_iUnion_le _)
      _ ≤ ∑' _f : Fin m → Fin width, q^m := ENNReal.tsum_le_tsum fun f => size f ▸ joint (sites f)
      _ = _ := by simp [nsmul_eq_mul,mul_pow]
  let p := i.val-width*m
  refine (measure_mono (t := marked i.val ∪ marked p) ?_).trans ((measure_union_le ..).trans
    ((add_le_add (cost i.val) (cost p)).trans_eq (two_mul _).symm))
  intro ω hw
  let b := (c ω).index i
  obtain ⟨x,hx,hfar⟩ := Finset.not_subset.mp hw
  have hx' := (HeavyTail.index_eq_iff (c ω) b x).mp (Finset.mem_filter.mp hx).2
  have hi' := (HeavyTail.index_eq_iff (c ω) b i).mp rfl
  have inside (a : ℕ) (hl : (c ω).sizeUpTo b ≤ a+mid) (hr : a+mid+1 < (c ω).sizeUpTo b+(c ω).blocksFun b)
      (hL : a+mid+1 < L) : ∃ d : Fin width, ω ∈ bad (a+d.val) := by
    apply witness ω a hL
    exact ((HeavyTail.index_eq_iff (c ω) b _).mpr ⟨hl,by dsimp; omega⟩).trans
      ((HeavyTail.index_eq_iff (c ω) b _).mpr ⟨by dsimp; omega,hr⟩).symm
  have bound (t : Fin m) : width*t.val+mid < width*m := by
    have h := Nat.mul_le_mul_left width (show t.val+1 ≤ m from t.isLt)
    rw [Nat.mul_succ] at h
    omega
  simp [ball] at hfar
  have hxi := x.isLt
  have hii := i.isLt
  by_cases h : i.val ≤ x.val
  · left
    intro t
    have ht := bound t
    exact inside (i.val+width*t.val) (by omega) (by omega) (by omega)
  · right
    intro t
    have ht := bound t
    dsimp [p]
    exact inside (i.val-width*m+width*t.val) (by omega) (by omega) (by omega)

end BoundedMBL
