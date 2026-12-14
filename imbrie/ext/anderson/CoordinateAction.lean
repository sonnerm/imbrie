import imbrie.ext.anderson.HardCore

/-! Restriction of the spin Hamiltonian to a fixed particle number. -/

noncomputable section
open Finset MBL Matrix
namespace Anderson

/-- Sum a function at the unique particle on a specified occupied site. -/
private theorem sum_at_site {L n : ℕ} (s : Fin n ↪o Fin L) (x : Fin L)
    (f : Fin n → ℂ) (a : Fin n) (ha : s a = x) :
    (∑ b, if s b = x then f b else 0) = f a := by
  subst x
  simp

private def orientedHop {L n : ℕ} (s : Fin n ↪o Fin L)
    (F : (Fin n → Fin L) → ℂ) (x y : Fin L) : ℂ :=
  ∑ a, if s a = x then F (Function.update (s : Fin n → Fin L) a y) else 0

private theorem bond_action {L : ℕ} {n : Fin (L+1)} (s : Fin n.val ↪o Fin L)
    (ψ : Config L → ℂ) (F : (Fin n.val → Fin L) → ℂ)
    (hψ : ∀ t : Fin n.val ↪o Fin L, ψ (configOf t) = F t)
    (hcoll : ∀ a b : Fin n.val, a ≠ b → F (Function.update (s : Fin n.val → Fin L) a (s b)) = 0)
    (x y : Fin L) (ha : Nat.dist x.val y.val = 1) :
    orientedHop s F x y + orientedHop s F y x =
      if configOf s x = configOf s y then 0 else ψ (configOf s ∘ Equiv.swap x y) := by
  classical
  have hxy : x ≠ y := by rintro rfl; simp at ha
  have empty (u v : Fin L) (hu : u ∉ Set.range s) : orientedHop s F u v = 0 := by
    have hh (a : Fin n.val) : s a ≠ u := fun h => hu ⟨a,h⟩
    simp [orientedHop, hh]
  have filled (a : Fin n.val) (z : Fin L) :
      orientedHop s F (s a) z = F (Function.update (s : Fin n.val → Fin L) a z) :=
    sum_at_site s (s a) _ a rfl
  have one (a : Fin n.val) (z : Fin L) (ha' : Nat.dist (s a).val z.val = 1)
      (hz : z ∉ Set.range s) :
      orientedHop s F (s a) z = ψ (configOf s ∘ Equiv.swap (s a) z) := by
    rw [filled, ← configOf_neighbor s a z ha' hz, hψ]
    rfl
  have bit0 (z : Fin L) (hz : z ∉ Set.range s) : configOf s z = 0 := by
    have hh : configOf s z ≠ 1 := mt (configOf_apply s z).mp hz
    generalize configOf s z = b at *
    fin_cases b <;> simp_all
  have bit1 (a : Fin n.val) : configOf s (s a) = 1 := (configOf_apply s _).mpr ⟨a,rfl⟩
  by_cases hx : x ∈ Set.range s <;> by_cases hy : y ∈ Set.range s
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    have hab : a ≠ b := fun h => hxy (congrArg s h)
    simp [filled, hcoll a b hab, hcoll b a hab.symm, bit1]
  · obtain ⟨a,rfl⟩ := hx
    simp [one a y ha hy, empty _ _ hy, bit0 y hy, bit1]
  · obtain ⟨b,rfl⟩ := hy
    rw [Nat.dist_comm] at ha
    simp [one b x ha hx, empty _ _ hx, bit0 x hx, bit1, Equiv.swap_comm x (s b)]
  · simp [empty _ _ hx, empty _ _ hy, bit0 x hx, bit0 y hy]

private def bondEntry {L : ℕ} (i x y : Fin L) : ℝ :=
  (if i = x then if y.val = i.val+1 then 1 else 0 else 0) +
  (if i = y then if x.val = i.val+1 then 1 else 0 else 0)

private theorem split_oneParticle {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) :
    oneParticle v x y = (if x = y then v x else 0) + ∑ i, bondEntry i x y := by
  simp only [bondEntry, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  by_cases h : x = y
  · subst y
    simp [oneParticle]
  · have hn : x.val ≠ y.val := fun he => h (Fin.ext he)
    simp only [oneParticle, Matrix.of_apply, h, ite_false, zero_add]
    unfold Nat.dist
    split_ifs <;> norm_num <;> omega

private theorem bond_sum {L n : ℕ} (s : Fin n ↪o Fin L)
    (F : (Fin n → Fin L) → ℂ) (i : Fin L) :
    (∑ a, ∑ y, (bondEntry i (s a) y : ℂ) * F (Function.update (s : Fin n → Fin L) a y)) =
    if h : i.val + 1 < L then
      orientedHop s F i ⟨i.val+1,h⟩ + orientedHop s F ⟨i.val+1,h⟩ i
    else 0 := by
  classical
  by_cases hi : i.val+1 < L
  · let j : Fin L := ⟨i.val+1, hi⟩
    have hj (x : Fin L) : x.val = i.val+1 ↔ x = j := by
      change x.val = j.val ↔ x = j
      exact Fin.ext_iff.symm
    simp only [hi, dite_true, bondEntry, hj, Complex.ofReal_add,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, add_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univ, ite_true]
    simp [orientedHop, j, eq_comm]
  · have hj (x : Fin L) : x.val ≠ i.val+1 := by have := x.isLt; omega
    simp [bondEntry, hi, hj]

/-- The coordinate action applies the one-particle Hamiltonian at each occupied position.
Antisymmetry is used only when a move would create a double occupation. -/
theorem spin_action_on_sector {L : ℕ} {n : Fin (L+1)} (v : ℕ → ℝ)
    (s : Fin n.val ↪o Fin L) (ψ : Config L → ℂ) (F : (Fin n.val → Fin L) → ℂ)
    (hψ : ∀ t : Fin n.val ↪o Fin L, ψ (configOf t) = F t)
    (hcoll : ∀ a b : Fin n.val, a ≠ b → F (Function.update (s : Fin n.val → Fin L) a (s b)) = 0) :
    (hamiltonian (fun i (_ : Unit) => v i) L () *ᵥ ψ) (configOf s) =
      ∑ a, ∑ y, (oneParticle (fun i : Fin L => v i.val) (s a) y : ℂ) *
        F (Function.update (s : Fin n.val → Fin L) a y) := by
  classical
  rw [hamiltonian_mulVec]
  simp only [split_oneParticle, Complex.ofReal_add, Complex.ofReal_sum, add_mul,
    Finset.sum_mul, Finset.sum_add_distrib, apply_ite Complex.ofReal, Complex.ofReal_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true, Function.update_eq_self]
  congr 1
  · calc
      _ = ∑ i : Fin L, ∑ a, if i = s a then (v i.val : ℂ) * F s else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ Set.range s
        · obtain ⟨a,rfl⟩ := hi
          simp [hψ, (configOf_apply s _).mpr ⟨a,rfl⟩]
        · have hne (a : Fin n.val) : i ≠ s a := fun h => hi ⟨a,h.symm⟩
          simp [hne, mt (configOf_apply s i).mp hi]
      _ = _ := by rw [Finset.sum_comm]; simp
  · conv_rhs =>
      enter [2, a]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := (univ : Finset (Fin n.val))) (t := (univ : Finset (Fin L)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [bond_sum]
    by_cases h : i.val+1 < L
    · simp only [h, dite_true]
      exact (bond_action s ψ F hψ hcoll i ⟨i.val+1,h⟩ (by simp [Nat.dist])).symm
    · simp [h]

end Anderson
