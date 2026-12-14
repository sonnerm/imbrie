import imbrie.QFEtM4
import imbrie.QFEtTst

/-!
# The left collar for the radius coordinates

The guard of a birth containing a changed spin lies in the principal
booking after clipping. The extra unit of padding on the principal box
therefore separates the birth radius from the left collar whenever the
collar is a physical site.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RS PX.RP QFEtM4

namespace QACollar

variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}
  {n : ℕ} {r : QPRLK.RowKey''} {x : QPT1Price.coords e → ℝ} {k : ℕ}

/-- The entire clipped guard shares the final cell of any changed site it contains. -/
theorem guard_in_book (hr : (QPD4.rowBaseC'' F par' γ L e n r).Nonempty)
    (hloc : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x)
    (hk : k < QPT1Price.jOf F.par e) (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k))
    {y : Fin L} (hy : (QPRLT1.labL r.1.2.2.1 : Config L) y ≠ QPRLT1.labL r.1.2.2.2 y)
    (hyS : y ∈ clip L (qOf r τ).2.2)
    {i : (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st.ord.idx}
    (hi : QPRLK.IsPrin'' F γ (QPRLT1.ofBox e x) e n
      (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st
      (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).F r.2 i) :
    clip L (qOf r τ).2.2 ⊆ (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st.part.phys
      ((QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st.ord.entry i).book := by
  have hyB := QUT1Ref.labDiff_sub_book (hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)) y hy
  rw [← hi.2] at hyB
  obtain ⟨y', hy', heq⟩ := Finset.mem_image.mp hyB
  rw [QPRLK.cast_inj L heq] at hy'
  have co := QFEtTst.part_refines_to r.1 hloc (k := k+1) (m := QPT1Price.jOf F.par e) hk le_rfl
  obtain ⟨c, hc⟩ := co (I1OpStep.sCell (QUGCbBase.regL F par' γ L e r.1 x k) (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k) τ)
  have hclk := hloc.clock k hk
  have hcS : (I1OpStep.sPart L (QUGCbBase.regL F par' γ L e r.1 x k)).cell
      (I1OpStep.sCell (QUGCbBase.regL F par' γ L e r.1 x k) (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k) τ) =
      clip L (qOf r τ).2.2 := I1TAdm.cellS_of hclk.reg hclk.cells τ
  intro z hz
  rw [← hcS] at hyS hz
  rw [Partition.mem_phys] at hy' ⊢
  have e1 : (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st.part.cellOf y = c :=
    Partition.cellOf_eq _ (hc hyS)
  have e2 : (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st.part.cellOf z = c :=
    Partition.cellOf_eq _ (hc hz)
  rwa [e2, ← e1]

/-- Strict margin at every physical left collar. -/
theorem margin (hc : QPDRO1.ClockStmt F γ)
    (hr : (QPD4.rowBaseC'' F par' γ L e n r).Nonempty)
    (hx : x ∈ QPRLK.Dr'' F par' γ L e n r)
    (hloc : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x)
    (hk : k < QPT1Price.jOf F.par e) (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k))
    {y : Fin L} (hy : (QPRLT1.labL r.1.2.2.1 : Config L) y ≠ QPRLT1.labL r.1.2.2.2 y)
    (hyS : y ∈ clip L (qOf r τ).2.2) (he : 0 ≤ CD.lo e) :
    CD.lo e + 1 < (I1WRun.boxS F.bp (F.P γ) 0 L (k+1) (qOf r τ).2.2).lo := by
  obtain ⟨_, i, hi⟩ := hx
  have hbook := guard_in_book hr hloc hk τ hy hyS hi
  let S := (qOf r τ).2.2
  let J := ctxG (F.Pr γ (QPRLT1.ofBox e x)) (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).F
    (QPRLT1.runL F par' γ L e r.1 x (QPT1Price.jOf F.par e)).Y.st i
  have hyJ := mem_clip.mp hyS
  have hy1 : S.lo ≤ (y.val : ℤ) := hyJ.1
  have hy2 : (y.val : ℤ) ≤ S.hi := hyJ.2
  have hz : (max S.lo 0).toNat < L := by have := y.isLt; omega
  let z : Fin L := ⟨(max S.lo 0).toNat, hz⟩
  have hzv : (z.val : ℤ) = max S.lo 0 := by simp only [z]; omega
  have hzS : z ∈ clip L S := mem_clip.mpr ⟨by omega, by omega⟩
  have hJ : J.lo ≤ (z.val : ℤ) := (QUGCbBase.phys_sub_ctxG (F.Pr γ (QPRLT1.ofBox e x)) _ i (hbook hzS)).1
  have hlo : (boxOf 0 L J (reach F.bp (F.P γ) (QPT1Price.jOf F.par e + 1) + 1)).lo = CD.lo e + 1 := by
    have h := hi.1.2.2.1
    unfold boxG at h
    change (boxOf 0 L J (reach F.bp (F.P γ)
      (QPT1Def.runT F par' γ L (QPRLT1.ofBox e x) (QPRLT1.maskL e r.1) (QPRLT1.decH r.1.1) (QPT1Price.jOf F.par e)).Y.st.k + 1)).lo = _ at h
    rw [QPRLBox.clock_runT] at h
    exact h
  have hp := QPDRO1.pad_le_reach F.bp (F.P γ) (k := k+1) (k' := QPT1Price.jOf F.par e + 1)
    (by omega) (by have := hc.1; omega) (hc.2 (QPRLT1.ofBox e x) (k+1))
  rw [QUGCbStmt.boxOf_lo] at hlo
  unfold I1WRun.boxS
  rw [QUGCbStmt.boxOf_lo]
  dsimp only [S] at *
  omega

end QACollar
