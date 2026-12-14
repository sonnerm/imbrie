import imbrie.QRCLEdge
import imbrie.I1OpStep

/-! # QRCLStep · item 6 of `QRCL_workorder.md`: `StepFlip`

The births keep flip invariance at `z` when no birth's `B` contains `z`: the cell rotations are
controlled unitaries on `clip L B ∌ z` whose block depends on the slice of the birth matrix, a sum of
flip-invariant items (hence flip-invariant slices); all carried items are `T · T*`; new tables are
`Tall · A_τ · Tall*`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCL

open MBL ImbrieModel PX PX.PW PX.RS I1OpStep

variable {L : ℕ}

/-- A controlled unitary on `Q ∌ z` whose block is flip-symmetric is flip-invariant. -/
theorem flipInv_join {z : Fin L} {Q : Finset (Fin L)} (hz : z ∉ Q)
    (A : BHFibers.Outside Q → BHFibers.Block Q)
    (hA : ∀ s : Config L, A (BHFibers.labels Q (QRCS.fz z s)).2 = A (BHFibers.labels Q s).2) :
    QRCS.FlipInv z (BHFibers.join Q A) := by
  intro x y
  rw [BHFibers.entry, BHFibers.entry]
  have h1 : ∀ s : Config L, (BHFibers.labels Q (QRCS.fz z s)).1 = (BHFibers.labels Q s).1 := by
    intro s
    funext i
    have : (i : Fin L) ≠ z := fun h => hz (h ▸ i.2)
    simp [BHFibers.labels, Equiv.piEquivPiSubtypeProd, QRCS.fz, Pi.single_eq_of_ne this]
  have h2 : (BHFibers.labels Q (QRCS.fz z x)).2 = (BHFibers.labels Q (QRCS.fz z y)).2 ↔
      (BHFibers.labels Q x).2 = (BHFibers.labels Q y).2 := by
    constructor
    · intro h
      funext i
      have := congrFun h i
      simpa [BHFibers.labels, Equiv.piEquivPiSubtypeProd, QRCS.fz] using this
    · intro h
      funext i
      have := congrFun h i
      have h' : x i = y i := this
      simp [QRCS.fz, BHFibers.labels, Equiv.piEquivPiSubtypeProd, h']
  rw [h1, h1, hA]
  simp only [h2]

theorem symm_fz {z : Fin L} {Q : Finset (Fin L)} (hz : z ∉ Q) (a : BHFibers.Inside Q) (s : Config L) :
    (BHFibers.labels Q).symm (a, (BHFibers.labels Q (QRCS.fz z s)).2) =
      QRCS.fz z ((BHFibers.labels Q).symm (a, (BHFibers.labels Q s).2)) := by
  funext i
  by_cases hi : i ∈ Q
  · have : i ≠ z := fun h => hz (h ▸ hi)
    simp [BHFibers.labels, Equiv.piEquivPiSubtypeProd, QRCS.fz, hi, Pi.single_eq_of_ne this]
  · simp [BHFibers.labels, Equiv.piEquivPiSubtypeProd, QRCS.fz, hi]

theorem slice_fz {z : Fin L} {Q : Finset (Fin L)} (hz : z ∉ Q) {H : Op L} (hH : QRCS.FlipInv z H)
    (s : Config L) :
    BHFibers.slice Q H (BHFibers.labels Q (QRCS.fz z s)).2 = BHFibers.slice Q H (BHFibers.labels Q s).2 := by
  ext a b
  simp only [BHFibers.slice, Matrix.submatrix_apply]
  rw [symm_fz hz, symm_fz hz]
  exact hH _ _

/-- The rotation `T_B` of a birth is flip-invariant at `z ∉ clip B` when the state is. -/
theorem flipInv_sRot {z : Fin L} (P : PX.Params) (D : Diag L) (Z : GState L) (C B : PP.Iv)
    (hZ : QRCS.FlipInv z (birthOp P Z C B)) (hB : z ∉ clip L B) :
    QRCS.FlipInv z ((sRot P D Z C B : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  unfold sRot BHFibers.controlled
  apply flipInv_join hB
  intro s
  simp only [slice_fz hB hZ s]

theorem flipInv_tsum {z : Fin L} {ι : Type*} (F : ι → Op L) (h : ∀ i, QRCS.FlipInv z (F i)) :
    QRCS.FlipInv z (∑' i, F i) := by
  by_cases hs : Summable F
  · have h' := fun i => (QRCS.flipInv_iff_commute z _).1 (h i)
    rw [QRCS.flipInv_iff_commute]
    show _ * _ = _ * _
    rw [← hs.tsum_mul_left, ← hs.tsum_mul_right]
    exact tsum_congr fun i => (h' i).eq
  · rw [tsum_eq_zero_of_not_summable hs]
    exact QRCS.flipInv_zero z

theorem flipInv_ite {z : Fin L} (p : Prop) [Decidable p] (A : Op L) (h : QRCS.FlipInv z A) :
    QRCS.FlipInv z (if p then A else 0) := by
  split_ifs
  · exact h
  · exact QRCS.flipInv_zero z

theorem flipInv_listProd {z : Fin L} (l : List (Matrix.unitaryGroup (Config L) ℂ))
    (h : ∀ g ∈ l, QRCS.FlipInv z (g : Op L)) :
    QRCS.FlipInv z ((l.prod : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  induction l with
  | nil => exact QRCS.flipInv_one z
  | cons g l ih =>
    rw [List.prod_cons, Submonoid.coe_mul]
    exact QRCS.flipInv_mul (h g (by simp)) (ih fun g' hg => h g' (by simp [hg]))

theorem flipInv_gates {z : Fin L} (Pt : Partition L) (T : Fin Pt.n → Matrix.unitaryGroup (Config L) ℂ)
    (h : ∀ c, QRCS.FlipInv z (T c : Op L)) :
    QRCS.FlipInv z ((BHComponents.gates (Pt.parts T) : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
  apply flipInv_listProd
  intro g hg
  simp only [PX.Partition.parts, List.map_ofFn, List.mem_ofFn] at hg
  obtain ⟨c, rfl⟩ := hg
  exact h c

theorem flipInv_birthOp {z : Fin L} (P : PX.Params) (Z : GState L) (C B : PP.Iv)
    (hZ : FlipSt z Z.st) : QRCS.FlipInv z (birthOp P Z C B) := by
  unfold birthOp
  exact QRCS.flipInv_add (QRCS.flipInv_sum _ _ fun j _ => hZ.atom j)
    (flipInv_tsum _ fun q => flipInv_ite _ _ (hZ.pend q))

theorem stepFlip : StepFlip := by
  intro P L D Z R' bs z hZ hbs _
  have hT : ∀ c, QRCS.FlipInv z (((stepData P D Z R' bs).toStrongData.T c : Matrix.unitaryGroup (Config L) ℂ) : Op L) := by
    intro c
    simp only [stepData, stepStrong]
    split_ifs with h
    · refine flipInv_sRot P D Z _ _ (flipInv_birthOp P Z _ _ hZ) ?_
      exact (hbs _ (List.get_mem _ _)).1
    · exact QRCS.flipInv_one z
  have hTall : QRCS.FlipInv z (((stepData P D Z R' bs).toStrongData.Tall : Matrix.unitaryGroup (Config L) ℂ) : Op L) :=
    flipInv_gates _ _ hT
  have hS : QRCS.FlipInv z (star ((stepData P D Z R' bs).toStrongData.Tall : Matrix.unitaryGroup (Config L) ℂ) : Op L) :=
    QRCS.flipInv_conjTranspose hTall
  have hconj : ∀ A : Op L, QRCS.FlipInv z A →
      QRCS.FlipInv z (((stepData P D Z R' bs).toStrongData.Tall : Op L) * A *
        star ((stepData P D Z R' bs).toStrongData.Tall : Op L)) :=
    fun A hA => QRCS.flipInv_mul (QRCS.flipInv_mul hTall hA) hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases j with j | τ
    · exact hZ.atom j.1
    · show QRCS.FlipInv z (((stepData P D Z R' bs).toStrongData.Ftab τ))
      refine hconj _ ?_
      exact QRCS.flipInv_add (QRCS.flipInv_sum _ _ fun j _ => hZ.atom j)
        (flipInv_tsum _ fun q => flipInv_ite _ _ (hZ.pend q))
  · intro i
    rcases i with i | q
    · exact hconj _ (hZ.ord i)
    · exact hconj _ (hZ.pend q.1)
  · intro q
    exact hconj _ (hZ.pend q.1)
  · intro c
    exact QRCS.flipInv_mul (hT c) (flipInv_listProd _ fun g hg => by
      obtain ⟨c0, _, rfl⟩ := List.mem_map.1 hg
      exact hZ.gate c0)
  · exact hZ.U

end QRCL
