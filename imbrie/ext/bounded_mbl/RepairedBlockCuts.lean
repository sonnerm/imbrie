import imbrie.ext.bounded_mbl.RepairedBlockSpectrum

/-! # Joint magnetization sectors implement the physical inter-block cuts -/

open MBL Matrix
open scoped Classical
noncomputable section
namespace BoundedMBL.RepairedBlockSpectrum

variable {L : ℕ} {τ : Type*} [DecidableEq τ]

/-- All sector labels agree on a nonzero internal exchange. A crossing
exchange changes the charge of the block on its left endpoint. -/
theorem pinch_hop (P : Fin L → τ) (a b : Fin L) (ne : a≠b) :
    sectorPinch (charge P) (hop a b) = if P a=P b then hop a b else 0 := by
  ext s t
  by_cases z : hop a b s t=0
  · simp [sectorPinch,z]; split_ifs <;> simp [z]
  obtain ⟨_,rfl⟩ := hop_labels a b ne s t z
  by_cases same : P a=P b
  · have eq : charge P s=charge P (s ∘ Equiv.swap a b) := funext fun k =>
      (blockCharge_swap_preserved (block P k) a b (by simp [block,same]) s).symm
    simp [sectorPinch,same,eq]
  · have out : b∉block P (P a) := by simp [block,Ne.symm same]
    have nx : ¬(a∈block P (P a) ↔ b∈block P (P a)) :=
      fun h => out (h.mp (by simp [block]))
    have hz : chargePinch (block P (P a)) (hop a b)=0 := (chargePinch_hop _ _ _ ne).trans (ite_eq_right nx)
    have neq : charge P s≠charge P (s ∘ Equiv.swap a b) := by
      intro eq
      have e := congrFun eq (P a)
      change blockCharge _ s=blockCharge _ _ at e
      have val := congrFun (congrFun hz s) (s ∘ Equiv.swap a b)
      exact z (by simpa only [chargePinch,of_apply,e,ite_true,Matrix.zero_apply] using val)
    simp [sectorPinch,neq,same]

/-- Exact Hamiltonian diagonalized by the repaired-block frame, with all
internal hoppings and all inter-block ZZ couplings at their original values. -/
theorem pinch_box (P : Fin L → τ) (J Δ : ℝ) (ω : Disorder) (o : ℕ) :
    sectorPinch (charge P) (boxHam J Δ ω o L) = boxHam 0 Δ ω o L +
      ∑ a : Fin L, if h : a.val+1<L then
        if P a=P ⟨a.val+1,h⟩ then cutBond J 0 a else 0 else 0 := by
  let pinch := sectorPinch (charge P)
  have lin (A B : Op L) : pinch (A+B)=pinch A+pinch B := by
    ext s t; by_cases eq : charge P s=charge P t <;> simp [pinch,sectorPinch,eq]
  have sum (V : Fin L → Op L) : pinch (∑ k,V k)=∑ k,pinch (V k) := by
    ext s t; by_cases eq : charge P s=charge P t <;> simp [pinch,sectorPinch,Matrix.sum_apply,eq]
  have diag : pinch (boxHam 0 Δ ω o L)=boxHam 0 Δ ω o L := by
    rw [boxHam_zero_diagonal]
    ext s t; by_cases eq : s=t
    · subst t; simp [pinch,sectorPinch]
    · simp [pinch,sectorPinch,diagonal_apply_ne _ eq]
  change pinch _=_
  rw [boxHam_eq_zero_add_hopping J Δ,lin,sum,diag]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a.val+1<L
  · let b : Fin L := ⟨a.val+1,h⟩
    have ne : a ≠ b := by intro eq; have := congrArg Fin.val eq; dsimp [b] at this; omega
    have scale (r : ℂ) (X : Op L) : pinch (r • X)=r • pinch X := by
      ext s t; by_cases eq : charge P s=charge P t <;> simp [pinch,sectorPinch,eq]
    simp only [cutBond,h,↓reduceDIte,Complex.ofReal_zero,zero_smul,add_zero,scale]
    change (J:ℂ) • sectorPinch (charge P) (hop a b) = if P a=P b then (J:ℂ) • hop a b else 0
    rw [pinch_hop P a b ne]
    split_ifs <;> simp
  · ext s t; simp [pinch,sectorPinch,cutBond,h]

end BoundedMBL.RepairedBlockSpectrum
