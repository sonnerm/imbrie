import imbrie.QRM7W9R

/-! # The key box contains every physical site of every root cell -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)

theorem booked (y : Fin L)
    (h : y ∈ (QPT2Cover.St F γ ω L j).part.phys ((QPT2Cover.St F γ ω L j).ord.entry i).book) :
    QPBXTCCls.InIv (QPT2Code.QIv (QPT2Cover.key F γ ω L j i)) y.val := by
  have h1 := QUGCbBase.phys_sub_ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 i h
  have hy : (y.val : ℤ) ∈ QPT2Cat.Qu (QPT2Cover.key F γ ω L j i) := by
    apply QULd.icc_boxG_sub_Qu L ω j i
    apply Finset.mem_Icc.mpr
    unfold boxG
    constructor
    · rw [QUGCbStmt.boxOf_lo]
      omega
    · refine le_trans ?_ (QUGCbStmt.le_boxOf_hi _ _ _)
      omega
  have hv := Finset.mem_Icc.mp hy
  exact ⟨hv.1, hv.2.trans (le_max_right _ _)⟩

theorem in_key (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) (y : Fin L) (hy : ρ₀ y.val ∈ QUY1Tree.rootCells T₀ ρ₀) :
    QPBXTCCls.InIv (QPT2Code.QIv (QPT2Cover.key F γ ω L j i)) y.val := by
  rw [QRM7.rootCells_eq_book h hω] at hy
  obtain ⟨z,hz,hzy⟩ := Finset.mem_image.mp hy
  rw [QUY1Tree.rootCell, dite_eq_left y.isLt] at hzy
  apply booked
  rw [Partition.mem_phys]
  exact (Fin.ext hzy : z = (QPT2Cover.St F γ ω L j).part.cellOf y) ▸ hz

end QATail
