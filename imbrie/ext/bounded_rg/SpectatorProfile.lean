import imbrie.ext.bounded_rg.WindowGate
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Restrict a paired gate to one exterior spin sector, then repeat that
unitary on every exterior sector. This retains the physical flip mask. -/

open MBL MBL.Imbrie Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedRG.Jacobi
open BoundedMBL
variable {L : ℕ}

private abbrev Outer (W : Finset (Fin L)) := {j // j ∉ W} → Fin 2

private def sector (W : Finset (Fin L)) (U : Op L) (z : Outer W) : Matrix (Inner W) (Inner W) ℂ :=
  U.submatrix (fun x => (split W).symm (x,z)) (fun x => (split W).symm (x,z))

private theorem split_sector {W : Finset (Fin L)} {d : Config L} (within : insideMask d W)
    {U : Op L} (paired : Paired d U) :
    U.submatrix (split W).symm (split W).symm = blockDiagonal (sector W U) := by
  ext ⟨i,z⟩ ⟨j,w⟩
  by_cases eq : z=w
  · subst w
    simp [sector]
  · rw [blockDiagonal_apply_ne _ _ _ eq, submatrix_apply]
    apply paired
    intro h
    apply eq
    rcases (pairLabel_eq ..).mp h with h | h
    · simpa using (congrArg (fun x => (split W x).2) h).symm
    · have e (s : Config L) : (split W (s+d)).2=(split W s).2 := by
        funext k
        change s k+d k=s k
        rw [within k k.2,add_zero]
      simpa only [e,Equiv.apply_symm_apply] using (congrArg (fun x => (split W x).2) h).symm

private theorem sector_unitary {W : Finset (Fin L)} {d : Config L} (within : insideMask d W)
    (U : unitaryGroup (Config L) ℂ) (paired : Paired d U) (z : Outer W) :
    sector W U z * star (sector W U z) = 1 := by
  let e := (split W).symm
  have hu := congrArg (fun A : Op L => A.submatrix e e) (Unitary.coe_mul_star_self U)
  have h := split_sector within paired
  change ((U : Op L) * star (U : Op L)).submatrix e e = (1 : Op L).submatrix e e at hu
  rw [← submatrix_mul_equiv (e₂ := e),submatrix_one_equiv,Matrix.star_eq_conjTranspose,
    ← conjTranspose_submatrix] at hu
  change (U : Op L).submatrix e e = _ at h
  rw [h,blockDiagonal_conjTranspose,← blockDiagonal_mul] at hu
  ext i j
  simpa [Matrix.star_eq_conjTranspose,Matrix.one_apply] using congrFun (congrFun hu (i,z)) (j,z)

private theorem sector_embed (W : Finset (Fin L)) (s b : Config L) :
    (split W).symm ((split W s).1,(split W b).2) = splice W s b := by
  apply (split W).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext <;> funext i
  · change s i=splice W s b i
    simp [splice,i.2]
  · change b i=splice W s b i
    simp [splice,i.2]

/-- Fix all spectators outside W to one common reference configuration. -/
def freeze (W : Finset (Fin L)) (b : Config L) (U : Op L) : Op L :=
  lift W (sector W U (split W b).2)

theorem freeze_apply (W : Finset (Fin L)) (b : Config L) (U : Op L) (s t : Config L) :
    freeze W b U s t = if ∀ i ∉ W,s i=t i then U (splice W s b) (splice W t b) else 0 := by
  rw [freeze,lift_apply]
  split_ifs
  · change U ((split W).symm ((split W s).1,(split W b).2))
        ((split W).symm ((split W t).1,(split W b).2)) = _
    rw [sector_embed,sector_embed]
  · rfl

theorem splice_add_mask {d : Config L} {W : Finset (Fin L)} (within : insideMask d W)
    (s b : Config L) : splice W (s+d) b=splice W s b+d := by
  funext i
  by_cases hi : i ∈ W
  · simp [splice,hi]
  · simp [splice,hi,within i hi]

theorem freeze_paired {W : Finset (Fin L)} {d : Config L} (within : insideMask d W)
    {U : Op L} (paired : Paired d U) (b : Config L) : Paired d (freeze W b U) := by
  intro s t ne
  rw [freeze_apply]
  split_ifs with st
  · apply paired
    intro h
    apply ne
    rw [pairLabel_eq] at h ⊢
    rcases h with h | h
    · left
      funext i
      by_cases hi : i ∈ W
      · simpa [splice,hi] using congrFun h i
      · exact (st i hi).symm
    · right
      rw [← splice_add_mask within] at h
      funext i
      by_cases hi : i ∈ W
      · simpa [splice,hi] using congrFun h i
      · simpa [within i hi] using (st i hi).symm
  · rfl

def freezeGate (G : Gate L) (W : Finset (Fin L)) (interval : Interval W)
    (within : insideMask G.mask W) (b : Config L) : Gate L where
  mask := G.mask
  window := W
  rotation := ⟨freeze W b G.rotation,by
    rw [mem_unitaryGroup_iff,freeze,← lift_star,← lift_mul,sector_unitary within G.rotation G.paired,lift_one]⟩
  interval := interval
  paired := freeze_paired within G.paired b
  localized := by
    change MFI.SupportedOn W (lift W _)
    rw [← lift_fixed]
    exact MFI.supportedOn_localize _ _ 

/-- A paired operator has one diagonal and at most one exchange entry per
row. Their uniform bounds give an operator norm estimate at every volume. -/
theorem norm_paired_le {d : Config L} {A : Op L} (paired : Paired d A) {a b : ℝ}
    (hb : 0 ≤ b) (diag : ∀ s, ‖A s s‖ ≤ a) (flip : ∀ s, s+d ≠ s → ‖A s (s+d)‖ ≤ b) :
    ‖A‖ ≤ a+b := by
  let p := Equiv.addRight d
  let c (s : Config L) := if s+d=s then 0 else A s (s+d)
  have rep : A = diagonal (fun s => A s s) + diagonal c * p.permMatrix ℂ := by
    ext s t
    rw [Matrix.add_apply,diagonal_mul]
    change A s t = (diagonal _ s t) + c s * (if t ∈ (p.toPEquiv s) then 1 else 0)
    have iff : t ∈ p.toPEquiv s ↔ t=s+d := by simp [p,eq_comm]
    rw [if_congr iff rfl rfl]
    by_cases same : s=t
    · subst t
      rw [diagonal_apply_eq]
      by_cases fixed : s+d=s
      · rw [show c s=0 from ite_eq_left fixed,zero_mul,add_zero]
      · rw [ite_eq_right (Ne.symm fixed),mul_zero,add_zero]
    · by_cases ht : t=s+d
      · subst t
        rw [diagonal_apply_ne _ same,ite_eq_left rfl,mul_one,zero_add]
        exact (ite_eq_right (Ne.symm same)).symm
      · have z := paired s t (fun h => ((pairLabel_eq ..).mp h).elim (Ne.symm same) ht)
        rw [diagonal_apply_ne _ same,ite_eq_right ht,mul_zero,add_zero,z]
  have na : ‖diagonal (fun s => A s s)‖ ≤ a := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (diag 0))).mpr diag
  have nb : ‖diagonal c‖ ≤ b := by
    rw [l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hb).mpr
    intro s
    by_cases eq : s+d=s
    · simpa only [c,ite_eq_left eq,norm_zero] using hb
    · simpa only [c,ite_eq_right eq] using flip s eq
  calc
    ‖A‖ = _ := congrArg norm rep
    _ ≤ _ := norm_add_le .. 
    _ ≤ a+b := add_le_add na ((norm_mul_le ..).trans (by rwa [permMatrix_l2_opNorm_eq,mul_one]))

/-- For nested windows the two coefficient tests compare configurations
differing only on the added sites. They do not count spectator patterns. -/
theorem freeze_shell_norm {d : Config L} {U : Op L} (paired : Paired d U)
    {W V : Finset (Fin L)} (sub : W ⊆ V) (within : insideMask d W) (ref : Config L)
    {a b : ℝ} (hb : 0 ≤ b)
    (diag : ∀ s t : Config L, (∀ i ∉ V \ W,s i=t i) → ‖U s s-U t t‖ ≤ a)
    (flip : ∀ s t : Config L, (∀ i ∉ V \ W,s i=t i) → s+d ≠ s →
      ‖U s (s+d)-U t (t+d)‖ ≤ b) :
    ‖freeze V ref U-freeze W ref U‖ ≤ a+b := by
  have hv : insideMask d V := fun i hi => within i (fun h => hi (sub h))
  apply norm_paired_le (d := d) (b := b) (fun s t h => by
    simp [Matrix.sub_apply,freeze_paired hv paired ref s t h,freeze_paired within paired ref s t h]) hb
  · intro s
    simp only [Matrix.sub_apply,freeze_apply,implies_true,ite_true]
    apply diag
    intro i hi
    by_cases h : i ∈ W
    · simp [splice,h,sub h]
    · have off : i ∉ V := fun hh => hi (Finset.mem_sdiff.mpr ⟨hh,h⟩)
      simp [splice,h,off]
  · intro s ne
    have out {T : Finset (Fin L)} (hT : insideMask d T) : ∀ i ∉ T,s i=(s+d) i := by
      intro i hi
      simp [hT i hi]
    simp only [Matrix.sub_apply,freeze_apply,ite_eq_left (out hv),ite_eq_left (out within),
      splice_add_mask hv,splice_add_mask within]
    apply flip
    · intro i hi
      by_cases h : i ∈ W
      · simp [splice,h,sub h]
      · have off : i ∉ V := fun hh => hi (Finset.mem_sdiff.mpr ⟨hh,h⟩)
        simp [splice,h,off]
    · intro eq
      exact ne (by simpa only [add_left_cancel_iff,add_eq_left] using eq)

/-- Freezing outside the known support reproduces the original gate. -/
theorem freeze_eq_of_supported {U : Op L} {W : Finset (Fin L)} (supp : MFI.SupportedOn W U)
    (ref : Config L) : freeze W ref U = U := by
  have fix := WeakLink.localize_eq_of_commute U W fun i hi P => (supp i hi P).symm
  ext s t
  rw [freeze_apply]
  split_ifs with st
  · apply fixed_apply_congr fix
    · intro i hi; simp [splice,hi]
    · intro i hi; simp [splice,hi]
    · intro i hi; simp [splice,hi]
    · exact st
  · push Not at st
    obtain ⟨i,hi,ne⟩ := st
    exact (fixed_apply_eq_zero fix hi ne).symm

theorem oscillation_sum (f : Config L → ℂ) (c : Fin L → ℝ) (R : Finset (Fin L))
    (oneSite : ∀ i ∈ R, ∀ s t : Config L, (∀ j, j ≠ i → s j=t j) → ‖f s-f t‖ ≤ c i)
    (s t : Config L) (agree : ∀ i ∉ R,s i=t i) : ‖f s-f t‖ ≤ ∑ i ∈ R,c i := by
  induction R using Finset.induction_on generalizing s t with
  | empty =>
    have eq : s=t := funext fun i => agree i (Finset.notMem_empty i)
    simp [eq]
  | @insert i R hi ih =>
    let u := Function.update s i (t i)
    have first := oneSite i (Finset.mem_insert_self ..) s u (fun j hj => by simp [u,hj])
    have rest := ih (fun j hj => oneSite j (Finset.mem_insert_of_mem hj)) u t (by
      intro j hj
      by_cases e : j=i
      · subst j; simp [u]
      · simpa [u,e] using agree j (by simp [e,hj]))
    rw [Finset.sum_insert hi,show f s-f t=(f s-f u)+(f u-f t) by abel]
    exact (norm_add_le ..).trans (add_le_add first rest)

/-- The cost of a whole annulus is at most the sum of its individual
spectator oscillations, without any factor for the number of spin patterns. -/
theorem freeze_shell_sites {d : Config L} {U : Op L} (paired : Paired d U)
    {W V : Finset (Fin L)} (sub : W ⊆ V) (within : insideMask d W) (ref : Config L)
    (a b : Fin L → ℝ) (hb : ∀ i ∈ V \ W,0 ≤ b i)
    (diag : ∀ i ∈ V \ W, ∀ s t : Config L, (∀ j, j ≠ i → s j=t j) → ‖U s s-U t t‖ ≤ a i)
    (flip : ∀ i ∈ V \ W, ∀ s t : Config L, (∀ j, j ≠ i → s j=t j) →
      ‖U s (s+d)-U t (t+d)‖ ≤ b i) :
    ‖freeze V ref U-freeze W ref U‖ ≤ ∑ i ∈ V \ W,(a i+b i) := by
  rw [Finset.sum_add_distrib]
  exact freeze_shell_norm paired sub within ref (Finset.sum_nonneg hb)
    (oscillation_sum (fun s => U s s) a _ diag)
    (fun s t h _ => oscillation_sum (fun u => U u (u+d)) b _ flip s t h)

end BoundedRG.Jacobi
