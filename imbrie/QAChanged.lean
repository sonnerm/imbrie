import imbrie.QAReadCompare

/-!
# A separate matrix for each changed block

The scalar for a birth compares the two interior labels in the exterior
context of the first label. The labels may have other differences elsewhere.
This proves the matrix input for each such block. It leaves the variation of
the remaining terms, including contributions of other blocks, to be bounded.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX.RS

namespace QAChanged

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

theorem tested (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hk : k < QPT1Price.jOf (F₀).par e) (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k))
    {y : Fin L} (hy : (QPRLT1.labL r.1.2.2.1 : Config L) y ≠ QPRLT1.labL r.1.2.2.2 y)
    (hyB : y ∈ clip L (I1OpStep.tB τ)) :
    ∀ x ∈ QCDom.DStar F₀ p₀ γ L e n r, QUGCbStmt.Tested F₀ γ L e r.1 x k (QFEtM4.qOf r τ) := by
  intro x hx
  have hloc := QFEtAuditR6.locRun_dStar hs hγ hr x hx
  have hq : QFEtM4.qOf r τ ∈ I1OpRun.birthsAt (QPRLT1.decH r.1.1) k := List.get_mem _ _
  rcases QUGCbStmt.tested_or_ring F₀ γ L e r.1 x hq hk with ht | hR
  · exact ht
  have hc := hloc.clock k hk
  have hyS : y ∈ clip L (QFEtM4.qOf r τ).2.2 := clip_mono (hc.reg.BS _ hq) hyB
  have hcell : (I1OpStep.sPart L (QUGCbBase.regL F₀ p₀ γ L e r.1 x k)).cell
      (I1OpStep.sCell (QUGCbBase.regL F₀ p₀ γ L e r.1 x k) (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k) τ) =
      clip L (QFEtM4.qOf r τ).2.2 := I1TAdm.cellS_of hc.reg hc.cells τ
  obtain ⟨hlo, hhi⟩ := mem_clip.mp hyS
  have hyL : (y.val : ℤ) ≤ (L : ℤ) - 1 := by have := y.isLt; omega
  have hychg : y ∈ QUGCbStmt.chg r.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  exact (QFEtTst.not_ring_of_chg_any (QFTyIRootInert.clockStmt_F3g P QUConst.qStar γ)
    (hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)) hx.1 hloc k hk τ (by have := y.isLt; omega)
    (hlo.trans hyL) ((Int.natCast_nonneg _).trans hhi) hcell hychg (by rw [hcell]; exact hyS) hR).elim

/-- Neither agreement outside the block nor survival to the final clock is
required to construct the homogeneous matrix. -/
theorem coreM4_changed (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hd : (QCDom.DStar F₀ p₀ γ L e n r).Nonempty)
    (hk : k < QPT1Price.jOf (F₀).par e) (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k))
    {y : Fin L} (hy : (QPRLT1.labL r.1.2.2.1 : Config L) y ≠ QPRLT1.labL r.1.2.2.2 y)
    (hyB : y ∈ clip L (I1OpStep.tB τ)) :
    QFEtR6Frz.CoreM4Out F₀ p₀ γ L e n r τ (QCDom.DStar F₀ p₀ γ L e n r)
      (QARadial.columns e (I1WRun.boxS (F₀).bp ((F₀).P γ) 0 L (k+1) (QFEtM4.qOf r τ).2.2)) := by
  have htest := tested hs hγ hr hk τ hy hyB
  have hz : QFEtM4.zaOf r τ ≠ QFEtM4.zbOf r τ := fun he => hy (congrFun he ⟨y, hyB⟩)
  exact QACoreM4.of_inside τ hz hd htest rfl (QARadial.tag_le hr hk)
    (QAReadCompare.onRays hs hγ hr hk τ htest)

end QAChanged
