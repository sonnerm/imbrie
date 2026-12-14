import imbrie.ext.anderson.Slater
import imbrie.ext.anderson.SpinAction

/-! Relating antisymmetric particle coordinates to the hard-core spin configurations. -/

noncomputable section
open MBL Matrix Finset
open Set.powersetCard
namespace Anderson

/-- The computational spin configuration of an increasing tuple of particle positions. -/
def configOf {L : ℕ} {n : Fin (L+1)} (s : Fin n.val ↪o Fin L) : Config L :=
  (sectorIndex L).symm ⟨n, ofFinEmbEquiv s⟩

@[simp] theorem sectorIndex_configOf {L : ℕ} {n : Fin (L+1)} (s : Fin n.val ↪o Fin L) :
    sectorIndex L (configOf s) = ⟨n, ofFinEmbEquiv s⟩ :=
  (sectorIndex L).apply_symm_apply _

theorem configOf_apply {L : ℕ} {n : Fin (L+1)} (s : Fin n.val ↪o Fin L) (x : Fin L) :
    configOf s x = 1 ↔ x ∈ Set.range s := by
  rw [← mem_ofFinEmbEquiv_iff_mem_range]
  change (if x ∈ (ofFinEmbEquiv s).val then (1 : Fin 2) else 0) = 1 ↔ x ∈ (ofFinEmbEquiv s).val
  split_ifs <;> simp_all

/-- A hop into an occupied site gives a determinant with two equal columns. -/
theorem slater_update_collision {L n : ℕ} (w : Matrix (Fin L) (Fin L) ℝ)
    (m s : Fin n → Fin L) {a b : Fin n} (hab : a ≠ b) :
    slater w m (Function.update s a (s b)) = 0 := by
  apply Matrix.det_zero_of_column_eq hab
  intro k
  simp [Matrix.of_apply, Function.update_of_ne hab.symm]

/-- Swapping a particle with a vacant nearest neighbor preserves spatial order. -/
def moveToNeighbor {L n : ℕ} (s : Fin n ↪o Fin L) (a : Fin n) (y : Fin L)
    (hadj : Nat.dist (s a).val y.val = 1) (vacant : y ∉ Set.range s) :
    Fin n ↪o Fin L := by
  apply OrderEmbedding.ofStrictMono (Function.update (s : Fin n → Fin L) a y)
  intro b c hbc
  have hsc := s.strictMono hbc
  have hne (j : Fin n) : (s j).val ≠ y.val := fun he => vacant ⟨j, Fin.ext he⟩
  by_cases hb : b = a
  · subst b
    rw [Function.update_self, Function.update_of_ne (ne_of_gt hbc)]
    change y.val < (s c).val
    have hsc' : (s a).val < (s c).val := hsc
    have := hne c
    unfold Nat.dist at hadj
    omega
  by_cases hc : c = a
  · subst c
    rw [Function.update_self, Function.update_of_ne hb]
    change (s b).val < y.val
    have hsc' : (s b).val < (s a).val := hsc
    have := hne b
    unfold Nat.dist at hadj
    omega
  simpa [Function.update_of_ne hb, Function.update_of_ne hc] using hsc

theorem moveToNeighbor_apply {L n : ℕ} (s : Fin n ↪o Fin L) (a : Fin n) (y : Fin L)
    (ha : Nat.dist (s a).val y.val = 1) (hv : y ∉ Set.range s) (j : Fin n) :
    moveToNeighbor s a y ha hv j = Equiv.swap (s a) y (s j) := by
  change Function.update (s : Fin n → Fin L) a y j = _
  by_cases hj : j = a
  · simp [hj]
  have hsa : s j ≠ s a := fun h => hj (s.injective h)
  have hsy : s j ≠ y := fun h => hv ⟨j,h⟩
  simp [hj, Equiv.swap_apply_of_ne_of_ne hsa hsy]

theorem configOf_neighbor {L : ℕ} {n : Fin (L+1)} (s : Fin n.val ↪o Fin L) (a : Fin n.val)
    (y : Fin L) (ha : Nat.dist (s a).val y.val = 1) (hv : y ∉ Set.range s) :
    configOf (moveToNeighbor s a y ha hv) = configOf s ∘ Equiv.swap (s a) y := by
  funext x
  have hr : x ∈ Set.range (moveToNeighbor s a y ha hv) ↔
      Equiv.swap (s a) y x ∈ Set.range s := by
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j, by simp [moveToNeighbor_apply]⟩
    · rintro ⟨j,hj⟩
      exact ⟨j, by simp [moveToNeighbor_apply, hj]⟩
  have heq := (configOf_apply (moveToNeighbor s a y ha hv) x).trans
    (hr.trans (configOf_apply s (Equiv.swap (s a) y x)).symm)
  generalize configOf (moveToNeighbor s a y ha hv) x = b at *
  change b = configOf s (Equiv.swap (s a) y x)
  generalize configOf s (Equiv.swap (s a) y x) = c at *
  fin_cases b <;> fin_cases c <;> simp_all

end Anderson
