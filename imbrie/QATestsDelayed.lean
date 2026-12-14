import imbrie.QRCol0Roster

/-! # Hard records at exact grade and partition refinement

Constructs an initial ordinary roster record of prescribed grade for a hard
visit, and records cell-equality preservation under partition refinement.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open MBL ImbrieModel PX PX.SB PX.FC
open Birth.Geometry (Ival)
open QRCol0 (Live inOrd_yRun)

variable {L : ℕ}

/-- Roster word of exact grade, with no upper bound on its length.
This uses the prefix construction of `QRCol0.sel_record_of_hard`. -/
theorem record_at_grade (P : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder)
    (plus : Config L) (h1 : 2 ≤ P.a 1) {a : ℤ} {T d : ℕ}
    (hd : P.a 1 ≤ d) (hl : T + 1 ≤ d) (ha : 0 ≤ a)
    (hb : a + T < (L : ℤ)) (hh : ∀ y : ℤ, a ≤ y → y ≤ a + T → μ (0 + y) = true) :
    ∃ i : (startStYm P n μ ω 0 L plus).ord.idx,
      ((startStYm P n μ ω 0 L plus).ord.entry i).grade = d ∧
      (startStYm P n μ ω 0 L plus).part.phys ((startStYm P n μ ω 0 L plus).ord.entry i).book =
        buf (⟨a, T⟩ : Ival) := by
  have hK : 1 ≤ K P := by unfold K; omega
  have hKa : K P + 1 = P.a 1 := by unfold K; omega
  have hd1 : K P + 1 ≤ d := by omega
  have hd2 : T + 1 ≤ d := hl
  obtain ⟨j, hj⟩ : ∃ j : (I1ZDefs.ordFamR (I1YDefs.yOut P μ 0 L)).idx,
      Live (⟨a, T⟩ : Ival) d ((I1ZDefs.ordFamR (I1YDefs.yOut P μ 0 L)).term j) :=
    inOrd_yRun (N := K P) (mask := μ) (o := 0) (L := L) hK hd1 hd2 ha hb hh (K P) hK le_rfl
  have hkeep : I1ZDefs.KeepZ ((I1ZDefs.ordFamR (I1YDefs.yOut P μ 0 L)).term j) := by
    show ∃ y : Fin L, (y.val : ℤ) = ((I1ZDefs.ordFamR (I1YDefs.yOut P μ 0 L)).term j).visit.lo
    rw [hj.1]
    exact ⟨⟨a.toNat, by omega⟩, by show ((a.toNat : ℕ) : ℤ) = a; omega⟩
  have hwt : ((I1ZDefs.ordFamR (I1YDefs.yOut P μ 0 L)).term j).wt ≠ 0 := ne_of_gt hj.2.2
  let i : (startStYm P n μ ω 0 L plus).ord.idx := ⟨⟨j, hkeep⟩, hwt⟩
  have hgrade : ((startStYm P n μ ω 0 L plus).ord.entry i).grade = d := by
    show ((I1ZDefs.ordFamR (I1YDefs.yOut P μ 0 L)).term j).deg = d
    exact hj.2.1

  refine ⟨i, hgrade, ?_⟩
  show (Partition.single L).phys (buf ((I1ZDefs.ordFamR (I1YDefs.yOut P μ 0 L)).term j).visit) = _
  rw [PX.phys_single, hj.1]
  rfl

theorem refines_cell_eq {Y Y' : Partition L} (hr : Y.Refines Y') {u v : Fin L}
    (he : Y.cellOf u = Y.cellOf v) : Y'.cellOf u = Y'.cellOf v := by
  obtain ⟨d, hd⟩ := hr (Y.cellOf v)
  have hu : u ∈ Y.cell (Y.cellOf v) := by rw [← he]; exact Y.mem_cellOf u
  exact (Y'.cellOf_eq (hd hu)).trans (Y'.cellOf_eq (hd (Y.mem_cellOf v))).symm

end QATests
