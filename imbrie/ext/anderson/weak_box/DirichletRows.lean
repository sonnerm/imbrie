import imbrie.ext.anderson.OneParticle

open Matrix Finset
noncomputable section
namespace AndersonTransfer
open Anderson

/-- Extend a site vector by zero. Site one is its first physical site. -/
def fromEnd {L : ℕ} (u : Fin L → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => if h : n < L then u ⟨n,h⟩ else 0

@[simp] theorem fromEnd_at_site {L : ℕ} (u : Fin L → ℝ) (j : Fin L) :
    fromEnd u (j.val+1) = u j := by simp [fromEnd,j.isLt]

/-- The three terms in a row of the repository's open-chain matrix. -/
theorem open_row {L : ℕ} (v u : Fin L → ℝ) (j : Fin L) :
    (oneParticle v *ᵥ u) j = fromEnd u j.val + v j * u j + fromEnd u (j.val+2) := by
  have hterm (i : Fin L) : oneParticle v j i * u i =
      (if i.val+1 = j.val then u i else 0) + (if i=j then v j * u j else 0) +
      (if j.val+1 = i.val then u i else 0) := by
    by_cases h : i = j
    · subst i
      simp [oneParticle]
    · have hne := Ne.symm h
      have hd : Nat.dist j.val i.val = 1 ↔ i.val+1 = j.val ∨ j.val+1 = i.val := by
        unfold Nat.dist
        omega
      by_cases h₁ : i.val+1 = j.val <;> by_cases h₂ : j.val+1 = i.val
      · omega
      all_goals simp [oneParticle,h,hne,hd,h₁,h₂]
  have prev : (∑ i : Fin L, if i.val+1 = j.val then u i else 0) = fromEnd u j.val := by
    cases hj : j.val with
    | zero => simp [fromEnd]
    | succ n =>
      let a : Fin L := ⟨n,by have := j.isLt; omega⟩
      have eq (i : Fin L) : i.val+1 = j.val ↔ i=a := by
        rw [hj,Nat.succ.injEq]
        exact (Fin.ext_iff (a := i) (b := a)).symm
      have eq' (i : Fin L) : i.val = n ↔ i = a := (Fin.ext_iff (a := i) (b := a)).symm
      simp [eq',fromEnd,a.isLt,a]
  have next : (∑ i : Fin L, if j.val+1 = i.val then u i else 0) = fromEnd u (j.val+2) := by
    by_cases h : j.val+1 < L
    · let a : Fin L := ⟨j.val+1,h⟩
      have eq (i : Fin L) : j.val+1 = i.val ↔ i=a := by
        rw [eq_comm]
        exact (Fin.ext_iff (a := i) (b := a)).symm
      simp [eq,fromEnd,h,a]
    · have hn (i : Fin L) : j.val+1 ≠ i.val := by have := i.isLt; omega
      simp [hn,fromEnd,h]
  change ∑ i, oneParticle v j i * u i = _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,prev,next]
  simp

/-- Reversing both site indices preserves the hopping term. -/
theorem oneParticle_rev {L : ℕ} (v : Fin L → ℝ) (i j : Fin L) :
    oneParticle (v ∘ Fin.rev) i j = oneParticle v i.rev j.rev := by
  have hdist : Nat.dist i.rev.val j.rev.val = Nat.dist i.val j.val := by
    simp only [Fin.val_rev,Nat.dist]
    have := i.isLt
    have := j.isLt
    omega
  simp only [oneParticle, Matrix.of_apply, Fin.rev_inj, Function.comp_apply, hdist]

theorem rev_eigenvector {L : ℕ} (v u : Fin L → ℝ) (E : ℝ)
    (he : oneParticle v *ᵥ u = E • u) :
    oneParticle (v ∘ Fin.rev) *ᵥ (u ∘ Fin.rev) = E • (u ∘ Fin.rev) := by
  funext j
  change (∑ i, oneParticle (v ∘ Fin.rev) j i * u i.rev) = E * u j.rev
  simp_rw [oneParticle_rev]
  exact (Equiv.sum_comp Fin.revPerm (fun i => oneParticle v j.rev i * u i)).trans (congrFun he j.rev)

/-- The restrictions of an eigenvector satisfy the Dirichlet recurrence in natural indices. -/
theorem fromEnd_recurrence {L : ℕ} (v u : Fin L → ℝ) (E : ℝ)
    (he : oneParticle v *ᵥ u = E • u) (i : ℕ) (hi : i < L) :
    fromEnd u (i+2) = (E-fromEnd v (i+1))*fromEnd u (i+1) - fromEnd u i := by
  let j : Fin L := ⟨i,hi⟩
  have row := congrFun he j
  rw [open_row] at row
  change fromEnd u i + v j * u j + fromEnd u (i+2) = E * u j at row
  have hu : fromEnd u (i+1) = u j := fromEnd_at_site u j
  have hv : fromEnd v (i+1) = v j := fromEnd_at_site v j
  rw [hu,hv]
  linarith

private theorem initial_mass {L : ℕ} (u : Fin L → ℝ) (n : ℕ) (hn : n ≤ L) :
    (∑ i ∈ range (n+1), (fromEnd u i)^2) =
      ∑ i : Fin L, if i.val < n then (u i)^2 else 0 := by
  let G := fun i => (fromEnd u (i+1))^2
  rw [sum_range_succ']
  simp only [fromEnd, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  change (∑ i ∈ range n, G i) = _
  have sets : (range L).filter (fun i => i<n) = range n := by
    ext i
    simp
    omega
  calc
    _ = ∑ i ∈ (range L).filter (fun i => i<n), G i := by rw [sets]
    _ = ∑ i ∈ range L, if i<n then G i else 0 := sum_filter _ _
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [G]

/-- The squared norms of both exterior segments plus the anchor are the full squared norm. -/
theorem mass_split {L : ℕ} (u : Fin L → ℝ) (x : Fin L) :
    (∑ i ∈ range (x.val+1), (fromEnd u i)^2) + (u x)^2 +
      (∑ i ∈ range (x.rev.val+1), (fromEnd (u ∘ Fin.rev) i)^2) = ∑ j, (u j)^2 := by
  rw [initial_mass _ _ x.isLt.le,initial_mass _ _ x.rev.isLt.le]
  have flip : (∑ i : Fin L, if i.val < x.rev.val then ((u ∘ Fin.rev) i)^2 else 0) =
      ∑ i : Fin L, if x.val < i.val then (u i)^2 else 0 := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin L => if x.val < i.val then (u i)^2 else 0)]
    refine sum_congr rfl fun i _ => ?_
    have h : i.val < x.rev.val ↔ x.val < i.rev.val := by
      simp only [Fin.val_rev]
      omega
    simp only [h, Function.comp_apply, Fin.revPerm_apply]
  rw [flip, show (u x)^2 = ∑ i : Fin L, if i=x then (u i)^2 else 0 by simp,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases eq : i=x
  · simp [eq]
  · have hv : i.val ≠ x.val := fun hv => eq (Fin.ext hv)
    rcases lt_or_gt_of_ne hv with lt|gt
    · simp [lt,not_lt.mpr lt.le,eq]
    · simp [gt,not_lt.mpr gt.le,eq]

/-- The neighbor towards the right end can be read in either site convention. -/
theorem neighbor_from_right {L : ℕ} (u : Fin L → ℝ) (x : Fin L) :
    fromEnd (u ∘ Fin.rev) x.rev.val = fromEnd u (x.val+2) := by
  have htot : x.val + x.rev.val + 1 = L := by simp only [Fin.val_rev]; omega
  cases hr : x.rev.val with
  | zero =>
    have h : ¬ x.val+1 < L := by omega
    simp [fromEnd,h]
  | succ i =>
    have hi : i < L := by omega
    have hx : x.val+1 < L := by omega
    simp [fromEnd,hi,hx]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
    omega

end AndersonTransfer
