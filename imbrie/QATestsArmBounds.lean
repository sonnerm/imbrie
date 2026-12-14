import imbrie.PVTelescope
import imbrie.QATestsArmBudget

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

variable {L : ℕ}


/-- The exterior is entirely on one side of the guard. -/
def BeyondGuard (E G : Finset (Fin L)) : Prop :=
  (∀ x ∈ E, ∀ z ∈ G, x < z) ∨ (∀ x ∈ E, ∀ z ∈ G, z < x)

variable {R : Finset (Fin L) → ℕ → Prop}
    {E G A U K : Finset (Fin L)} {f : Finset (Fin L) → ℕ} {a b p c q : ℕ}

theorem tip_cover (he : BeyondGuard E G) (ha : PV.IsIval A)
    (hga : (A ∩ G).Nonempty) (hk : PV.IsIval K) (hgk : (K ∩ G).Nonempty)
    (hu : U ∩ E ⊆ K) (hx : ¬ U ∩ E ⊆ A) :
    (U ∪ A) ∩ E ⊆ K := by
  obtain ⟨x,hx,hxa⟩ := Finset.not_subset.mp hx
  have hxk := hu hx
  have hxe := (Finset.mem_inter.mp hx).2
  obtain ⟨z,hz⟩ := hga
  obtain ⟨z',hz'⟩ := hgk
  obtain ⟨hza,hzg⟩ := Finset.mem_inter.mp hz
  obtain ⟨hzk,hzg'⟩ := Finset.mem_inter.mp hz'
  intro y hy
  obtain ⟨hy,hye⟩ := Finset.mem_inter.mp hy
  rcases Finset.mem_union.mp hy with hy | hy
  · exact hu (Finset.mem_inter.mpr ⟨hy,hye⟩)
  rcases he with h | h
  · have hxy : x ≤ y := le_of_not_gt (fun hh =>
      hxa (ha _ _ x hy hza hh.le (h x hxe z hzg).le))
    exact hk _ _ y hxk hzk hxy (h y hye z' hzg').le
  have hyx : y ≤ x := le_of_not_gt (fun hh =>
    hxa (ha _ _ x hza hy (h x hxe z hzg).le hh.le))
  exact hk _ _ y hzk hxk (h y hye z' hzg').le hyx

/-- If the selected principal meets the inner collar it is absorbed.
Only one exterior connector is needed, at cost at most the next floor. -/
theorem side_absorbed (h : SideBudget R E G f b A p)
    (he : BeyondGuard E G) (ha : PV.IsIval A) (hga : (A ∩ G).Nonempty)
    (hx : ¬ U ∩ E ⊆ A) (hk : K ⊆ U) (hiv : PV.IsIval K)
    (hm : (K ∩ G).Nonempty) (hu : U ∩ E ⊆ K) (hr : R K b)
    (hf : f (U ∪ A) ≤ f U + f A) (hspan : 8*a-2 ≤ f (U ∪ A))
    (hb : 5*b ≤ 9*a) (hpos : 1 ≤ a) :
    SideBudget R E G f b (U ∪ A) (p + f U) :=
  side_restart h hk hm (tip_cover he ha hga hiv hm hu hx) hr le_rfl
    (by omega) (by omega)

/-- Otherwise the shell reaches at most three times the floor into the
inner collar. The remaining five times the floor pays for a new seed. -/
theorem side_detached (h : SideBudget R E G f b A p)
    (he : BeyondGuard E G) (ha : PV.IsIval A) (hga : (A ∩ G).Nonempty)
    (hx : ¬ U ∩ E ⊆ A) (hiv : PV.IsIval U) (hm : (U ∩ G).Nonempty)
    (hr : R U (max b (c+a))) (hf : f (U ∪ A) ≤ f U + f A)
    (hsmall : f U ≤ 3*a) (hspan : 8*a-2 ≤ f (U ∪ A))
    (hb : 5*b ≤ 9*a) (hba : a ≤ b) (hc : f U ≤ 3*c) (hpos : 1 ≤ a) :
    SideBudget R E G f b (U ∪ A) (p + 3*c) :=
  side_restart h (Finset.Subset.refl _) hm
    (tip_cover he ha hga hiv hm Finset.inter_subset_left hx) hr (le_max_left _ _)
    (by omega) (by omega)

end QATests
