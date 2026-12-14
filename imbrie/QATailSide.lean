import imbrie.QATailBarrier
import imbrie.QATailPair

/-! # Choose a boundary on the side away from the active part of the row -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QATail
variable {O R : Finset ℕ} {a : ℕ} {S : Finset ℕ}

theorem following (hi : QUPortLen.IvN R) (ha : a ∈ R) (hu : a ∉ O)
    {x : ℕ} (hx : x ∈ R) (hl : QRM7.projC O (a+1) < QRM7.projC O x) :
    ∃ b ∈ R, Next O a b := by
  have hxa : a+1 < x := lt_of_not_ge fun h => (not_le_of_gt hl) (QRM7.projC_mono O h)
  let B := (Finset.Ico (a+1) x).filter fun c => c ∉ O
  have hne : B.Nonempty := by
    by_contra hn
    apply ne_of_lt hl
    exact QRM7.QCurrentTail.projC_eq_of_between_repeated hxa.le fun c h1 h2 =>
      Classical.byContradiction fun hc => hn ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1,h2⟩,hc⟩⟩
  obtain ⟨hba,hb⟩ := Finset.mem_filter.mp (Finset.min'_mem B hne)
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hba
  refine ⟨_,hi a ha x hx _ (Nat.le_of_succ_le h1) h2.le,h1,hu,hb,?_⟩
  intro c hac hcb
  by_contra h
  exact (not_le_of_gt hcb) (Finset.min'_le B c (Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hac,hcb.trans h2⟩,h⟩))

theorem choose_side {x z : ℕ} (hi : QUPortLen.IvN R) (hs : S ⊆ R)
    (left : ∀ c ∈ S, ∃ u ∈ R, QRM7.projC O u < QRM7.projC O c)
    (right : ∀ c ∈ S, ∃ v ∈ R, QRM7.projC O c < QRM7.projC O v)
    (far : (∃ c ∈ S, c ∉ O ∧ QRM7.projC O c < x) ∨ (∃ c ∈ S, c ∉ O ∧ z < QRM7.projC O c)) :
    ∃ a ∈ S, ∃ b ∈ R, b ∉ S ∧ Barrier O a b ∧
      ∀ v ∈ middle a b, ∃ u ∈ S, QRM7.projC O v = QRM7.projC O u ∧
        (QRM7.projC O v < x ∨ z < QRM7.projC O v) := by
  rcases far with ⟨c,hc,hn,hx⟩|⟨c,hc,hn,hz⟩
  · have hc' : c ∈ S \ O := Finset.mem_sdiff.mpr ⟨hc,hn⟩
    let a := (S \ O).min' ⟨c,hc'⟩
    obtain ⟨ha,hu⟩ := Finset.mem_sdiff.mp (show a ∈ S \ O from Finset.min'_mem _ _)
    have hax := (QRM7.projC_mono O (Finset.min'_le _ c hc')).trans_lt hx
    obtain ⟨u,hm,hl⟩ := left a ha
    obtain ⟨b,hb,d⟩ := previous hi (hs ha) hu hm hl
    have hv : ∀ v ∈ middle a b, b < v ∧ v < a := by
      intro v hv
      have := d.lt
      rw [middle_iff] at hv
      omega
    refine ⟨a,ha,b,hb,?_,⟨hu,fun _ => d.left,fun v h => d.gap v (hv v h).1 (hv v h).2⟩,?_⟩
    · exact fun h => (not_le_of_gt d.lt) (Finset.min'_le (S \ O) b (Finset.mem_sdiff.mpr ⟨h,d.left⟩))
    · intro v h
      have eq := d.constant (hv v h).1 (hv v h).2.le
      exact ⟨a,ha,eq,Or.inl (eq.trans_lt hax)⟩
  · have hc' : c ∈ S \ O := Finset.mem_sdiff.mpr ⟨hc,hn⟩
    let a := (S \ O).max' ⟨c,hc'⟩
    obtain ⟨ha,hu⟩ := Finset.mem_sdiff.mp (show a ∈ S \ O from Finset.max'_mem _ _)
    have hza := hz.trans_le (QRM7.projC_mono O (Finset.le_max' _ c hc'))
    by_cases h1 : a+1 ∈ S
    · obtain ⟨u,hm,hl⟩ := right _ h1
      obtain ⟨b,hb,d⟩ := following hi (hs ha) hu hm hl
      have hv : ∀ v ∈ middle a b, a < v ∧ v < b := by
        intro v hv
        have := d.lt
        rw [middle_iff] at hv
        omega
      refine ⟨a,ha,b,hb,?_,⟨hu,fun _ => d.right,fun v h => d.gap v (hv v h).1 (hv v h).2⟩,?_⟩
      · exact fun h => (not_le_of_gt d.lt) (Finset.le_max' (S \ O) b (Finset.mem_sdiff.mpr ⟨h,d.right⟩))
      · intro v h
        have eq := d.constant (hv v h).1 (hv v h).2.le
        exact ⟨_,h1,eq.trans (d.constant (Nat.lt_succ_self a) d.lt).symm,
          Or.inr (hza.trans_le (QRM7.projC_mono O (hv v h).1.le))⟩
    · obtain ⟨u,hm,hl⟩ := right a ha
      have hlt : a < u := lt_of_not_ge fun h => (not_le_of_gt hl) (QRM7.projC_mono O h)
      have empty : ∀ v, v ∉ middle a (a+1) := by
        intro v hv
        rw [middle_iff] at hv
        omega
      exact ⟨a,ha,a+1,hi a (hs ha) u hm _ (Nat.le_succ _) hlt,h1,
        ⟨hu,fun ⟨v,h⟩ => False.elim (empty v h),fun v h => False.elim (empty v h)⟩,
        fun v h => False.elim (empty v h)⟩

end QATail
