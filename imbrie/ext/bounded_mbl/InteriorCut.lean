import imbrie.ext.bounded_mbl.CutChargeRepair
import imbrie.ext.bounded_mbl.JointCutSpectrum

/-! # An interior block with both physical boundary hoppings removed -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
variable {L : ℕ}

/-- For the sites strictly after a through c, the two restored terms are
precisely the hopping bonds at a and c. A bond at the outer edge is zero. -/
theorem interior_cut_difference (J Δ : ℝ) (o : ℕ) (ω : Disorder) (a c : Fin L) (ac : a<c) :
    let H := boxHam J Δ ω o L
    H-chargePinch (Finset.Ioc a c) H=cutBond J 0 a+cutBond J 0 c := by
  intro H
  dsimp only [H]
  rw [chargePinch_boxHam,boxHam_eq_zero_add_hopping J Δ ω o,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin L, ((if j=a then cutBond J 0 a else 0)+(if j=c then cutBond J 0 c else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val+1<L
      · let k : Fin L := ⟨j.val+1,hj⟩
        have step : k.val=j.val+1 := rfl
        simp only [hj,↓reduceDIte]
        change cutBond J 0 j-(if j∈Finset.Ioc a c ↔ k∈Finset.Ioc a c then _ else _) = _
        by_cases ja : j=a
        · subst j
          have inside : k ∈ Finset.Ioc a c := Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
          simp [inside,ac.ne]
        by_cases jc : j=c
        · subst j
          have outside : k ∉ Finset.Ioc a c := fun h => by have := (Finset.mem_Ioc.mp h).2; omega
          simp [outside,ac,ja]
        have same : j∈Finset.Ioc a c ↔ k∈Finset.Ioc a c := by
          simp only [Finset.mem_Ioc]
          have na : j.val≠a.val := fun e => ja (Fin.ext e)
          have nc : j.val≠c.val := fun e => jc (Fin.ext e)
          omega
        simp [same,ja,jc]
      · have z : cutBond J 0 j=0 := by simp [cutBond,hj]
        rw [dite_eq_right hj,z,sub_zero]
        by_cases ja : j=a <;> by_cases jc : j=c <;> simp_all
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Physical hopping through a single site, including the end-site cases. -/
def pinHopping (J : ℝ) (i : Fin L) : Op L :=
  (if i.val=0 then 0 else cutBond J 0 ⟨i.val-1,by have := i.isLt; omega⟩)+cutBond J 0 i

theorem singleton_cut_difference (J Δ : ℝ) (ω : Disorder) (o : ℕ) (i : Fin L) :
    boxHam J Δ ω o L-chargePinch {i} (boxHam J Δ ω o L)=pinHopping J i := by
  by_cases first : i.val=0
  · have eq : Finset.Iic i={i} := by
      ext j; simp only [Finset.mem_Iic,Finset.mem_singleton]
      exact ⟨fun h => Fin.ext (Nat.le_antisymm h (by omega)),fun e => e ▸ le_rfl⟩
    rw [← eq,boxHam_sub_chargePinch_prefix J Δ ω o i]; simp [pinHopping,first]
  · let a : Fin L := ⟨i.val-1,by have := i.isLt; omega⟩
    have ac : a < i := by change i.val-1 < i.val; omega
    have eq : Finset.Ioc a i={i} := by
      ext j; simp only [Finset.mem_Ioc,Finset.mem_singleton]
      constructor
      · rintro ⟨lo,hi⟩; apply Fin.ext
        change i.val-1 < j.val at lo; change j.val ≤ i.val at hi; omega
      · rintro rfl; exact ⟨ac,le_rfl⟩
    rw [← eq,interior_cut_difference J Δ o ω a i ac]; simp [pinHopping,first,a]

theorem interior_ham_charge (J Δ : ℝ) (o : ℕ) (ω : Disorder) (a c : Fin L) (ac : a<c) :
    let H := boxHam J Δ ω o L
    let Q := regionZ (Finset.Ioc a c)
    ‖H*Q-Q*H‖ ≤ 8*|J| := by
  intro H Q
  have eq : Q=regionZ (Finset.Iic c)-regionZ (Finset.Iic a) := by
    apply eq_sub_iff_add_eq.mpr
    unfold Q regionZ
    rw [add_comm,← Finset.sum_union (Finset.Iic_disjoint_Ioc le_rfl),Finset.Iic_union_Ioc_eq_Iic ac.le]
  rw [eq,mul_sub,sub_mul]
  have comb (A B C D : Op L) : (A-B)-(C-D)=(A-C)-(B-D) := by abel
  rw [comb]
  apply (norm_sub_le ..).trans
  linarith only [prefix_ham_charge J Δ o ω c,prefix_ham_charge J Δ o ω a]

namespace SplitBox
variable (b : SplitBox L)

/-- The same exact cut eigenvectors label every shift even when both boundary
bonds are removed and the cut Hamiltonian has degenerate joint sectors. -/
theorem interior_trial_line (J Δ : ℝ) (a c : Fin L) (ac : a<c) (cut : b.left=Finset.Ioc a c)
    (ω : Disorder) :
    ∃ P : unitaryGroup (Config L) ℂ,
      (∀ i j,b.charges i≠b.charges j → (P:Op L) i j=0) ∧
      ∀ h, let ν := shiftFields (regionFields b.offset b.left) h ω
        inEigenbasis P (chargePinch b.left (boxHam J Δ ν b.offset L)) =
          diagonal (fun j => (b.energy J Δ ν j:ℂ)) ∧
        ‖boxHam J Δ ν b.offset L-chargePinch b.left (boxHam J Δ ν b.offset L)‖ ≤ 4*|J| := by
  obtain ⟨P,sector,diag⟩ := b.energy_exact J Δ ω
  refine ⟨P,sector,?_⟩
  intro h ν
  let D := diagonal (fun j => ((h*blockCharge b.left j:ℝ):ℂ))
  have comm : (P:Op L)*D=D*(P:Op L) := by
    ext i j
    simp only [D,diagonal_mul,mul_diagonal]
    by_cases eq : blockCharge b.left i=blockCharge b.left j
    · simp [eq,mul_comm]
    · simp [sector i j (fun he => eq (congrArg Prod.fst he))]
  have pin : chargePinch b.left (boxHam J Δ ν b.offset L)=
      chargePinch b.left (boxHam J Δ ω b.offset L)+D := by
    dsimp only [ν]; rw [boxHam_shiftFields]
    ext i j
    by_cases eq : blockCharge b.left i=blockCharge b.left j
    · simp [chargePinch,eq,D]
    · have ne : i≠j := fun he => eq (he ▸ rfl)
      simp [chargePinch,eq,D,diagonal_apply_ne _ ne]
  constructor
  · rw [pin]
    have lin : inEigenbasis P (chargePinch b.left (boxHam J Δ ω b.offset L)+D)=
        inEigenbasis P (chargePinch b.left (boxHam J Δ ω b.offset L))+D := by
      simp only [inEigenbasis,mul_add,add_mul,comm,Matrix.mul_assoc D,
        show (P:Op L)*star (P:Op L)=1 from Unitary.coe_mul_star_self P,mul_one]
    rw [lin,diag,show D=diagonal _ from rfl,diagonal_add]
    simp only [ν,b.energy_left,charges,Complex.ofReal_add]
  · rw [cut,interior_cut_difference J Δ b.offset ν a c ac]
    have each (j : Fin L) : ‖cutBond J 0 j‖ ≤ 2*|J| := by simpa using norm_cutBond_le J 0 j
    exact (norm_add_le ..).trans (by linarith only [each a,each c])

end SplitBox
end BoundedMBL
