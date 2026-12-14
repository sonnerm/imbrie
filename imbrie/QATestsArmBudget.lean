import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Lattice.Basic

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

variable {L : ℕ}


/-- Prices are recorded in thirds of a grade. Until the arm exits
the guard it reserves exactly the number of marked collar cells
it has traversed. After exiting it carries a reconstructible interval
anchored in the guard and covering its exterior. -/
def SideBudget (R : Finset (Fin L) → ℕ → Prop) (E G : Finset (Fin L))
    (f : Finset (Fin L) → ℕ) (b : ℕ) (A : Finset (Fin L)) (p : ℕ) : Prop :=
  (A ∩ E = ∅ ∧ f A ≤ p) ∨
  ∃ K ⊆ A, (K ∩ G).Nonempty ∧ A ∩ E ⊆ K ∧
    ∃ q, b ≤ q ∧ 3*q ≤ p ∧ R K q

variable {R R' : Finset (Fin L) → ℕ → Prop} {E G A U : Finset (Fin L)}
    {f : Finset (Fin L) → ℕ} {b p q : ℕ}

theorem side_map (h : SideBudget R E G f b A p)
    (hR : ∀ K ⊆ A, ∀ q ≥ b, R K q → R' K q) : SideBudget R' E G f b A p := by
  rcases h with h | ⟨K,hk,hm,he,k,hb,hp,hr⟩
  · exact Or.inl h
  exact Or.inr ⟨K,hk,hm,he,k,hb,hp,hR K hk k hb hr⟩

theorem side_keep (h : SideBudget R E G f b A p)
    (hu : U ∩ E ⊆ A)
    (hf : f (U ∪ A) ≤ f U + f A) :
    SideBudget R E G f b (U ∪ A) (p + f U) := by
  have hs : (U ∪ A) ∩ E ⊆ A ∩ E := by
    intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hx).elim
      (fun h => hu (Finset.mem_inter.mpr ⟨h,he⟩)) id,he⟩
  rcases h with ⟨he,hf'⟩ | ⟨K,hk,hm,he,k,hb,hc,hr⟩
  · rw [he] at hs
    exact Or.inl ⟨Finset.subset_empty.mp hs,by omega⟩
  exact Or.inr ⟨K,hk.trans Finset.subset_union_right,hm,hs.trans he,k,hb,by omega,hr⟩

theorem side_extend (h : SideBudget R E G f b A p)
    (hu : U ⊆ E) (hm : (U ∩ A).Nonempty)
    (hR : ∀ K ⊆ A, ∀ k, R K k → (U ∩ K).Nonempty → R (U ∪ K) (q+k)) :
    SideBudget R E G f b (U ∪ A) (p + 3*q) := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨hxu,hxa⟩ := Finset.mem_inter.mp hx
  have hxe := Finset.mem_inter.mpr ⟨hxa,hu hxu⟩
  rcases h with ⟨he,-⟩ | ⟨K,hk,hg,he,k,hb,hc,hr⟩
  · rw [he] at hxe
    exact False.elim (Finset.notMem_empty _ hxe)
  refine Or.inr ⟨U ∪ K,Finset.union_subset_union (Finset.Subset.refl _) hk,?_,?_,q+k,
    by omega,by omega,hR K hk k hr ⟨x,Finset.mem_inter.mpr ⟨hxu,he hxe⟩⟩⟩
  · obtain ⟨z,hz⟩ := hg
    obtain ⟨hz,hg⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hz,hg⟩⟩
  intro y hy
  obtain ⟨hy,he'⟩ := Finset.mem_inter.mp hy
  exact Finset.mem_union.mpr ((Finset.mem_union.mp hy).imp_right
    fun ha => he (Finset.mem_inter.mpr ⟨ha,he'⟩))

/-- A fresh exit may replace the old branch when it projects farther.
The new interval need only agree outside the guard. -/
theorem side_restart (h : SideBudget R E G f b A p)
    {K : Finset (Fin L)} (hk : K ⊆ U) (hm : (K ∩ G).Nonempty)
    (he : (U ∪ A) ∩ E ⊆ K) (hr : R K q) (hb : b ≤ q)
    {cost : ℕ}
    (hraw : 3*q ≤ f A + cost) (hpaid : 3*q ≤ 3*b + cost) :
    SideBudget R E G f b (U ∪ A) (p + cost) := by
  refine Or.inr ⟨K,hk.trans Finset.subset_union_left,hm,he,q,hb,?_,hr⟩
  rcases h with ⟨-,hf⟩ | ⟨_,_,_,_,k,hb,hc,_⟩ <;> omega

end QATests
