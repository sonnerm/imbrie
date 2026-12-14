import imbrie.QFEtR6Frz

/-! # QFEtTst · truth check of `QFEtR6Frz.CoreTestedStmt` (worker et6-tst, engtyi, round six)

Question: is the core of a core row a TESTED birth at every clock `k < jOf`, not only at the last clock?

Answer [Lean]: yes, given the run-level hypotheses `QUGCdRun.LocRunHyp` of the local run at the point `x`.
The proof of `QUGCbBase.ringCell_disjoint_chg` uses `hM : jOf = M + 1` only to say that the partition of the
row's state (the one that holds the principal's booking) is the partition `sPart L (regL M)` that holds the
new cell of the birth. At an earlier clock `M + 1 < jOf` the partition of the row's state is a COARSENING of
`sPart L (regL M)` (`I1VCompose.Coarsen` at every clock, from `LocRunHyp`), so a cell of the earlier
partition lies in one cell of the row's partition, and the booking (a union of cells of the row's partition)
that holds one site of the cell holds all of it.

Headlines:
* `part_refines_to`: the partitions of the local run grow coarser along the clocks (`LocRunHyp`).
* `ringCell_disjoint_chg_any`: `QUGCbBase.ringCell_disjoint_chg` at any clock `M < jOf` (extra hypothesis
  `hloc : LocRunHyp`).
* `not_ring_of_chg_any`: `QUCore.core_not_ring_last` at any clock.
* `coreTested_of`: `QFEtR6Frz.CoreTestedStmt Crec P` from the strip `QFTyIR3.StripNeedC Crec P`.
  The frozen name `coreTested` is NOT proved: its statement carries no strip hypothesis, and `LocRunHyp`
  (clauses `reg`, `cells` for `cellS_of`, and the coarsening) is not available at `F3g` without it.
  `hlast` is not used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPEvents QPObs QPT1Def

namespace QFEtTst
open QPT1Price QPRLT1 QPDR QPDRA QPDRAe QPRLK QPDRA2 ImbrieModel.SLPolar QUO2aRun QUO2a I1OpStep
  I1OpRun I1WRun QUCore QPD8b I1RLDefs QUNear QUNv QRD8 I1ZDefs I1QRel QRS4C I1YDefs
  QUGCbStmt QUGCbBase

section Part
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **One clock coarsens the partition** [Lean]: the partition of the local run at clock `j` is refined by
the partition at `j + 1` (`I1VCompose.Coarsen` of the pass state and the register of the step, from
`LocRunHyp`). -/
theorem part_succ_refines (r : RowKey) {x : coords e → ℝ}
    (h : QUGCdRun.LocRunHyp F par' γ L e r (F.D L) x) {j : ℕ} (hj : j < jOf F.par e) :
    (runL F par' γ L e r x j).Y.st.part.Refines (runL F par' γ L e r x (j + 1)).Y.st.part := by
  have hrun := QUGCdRun.h1_wRunC (par := par') (W := WT F par' γ (ofBox e x)) (D := F.D L)
    (ω := ofBox e x) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1) h.start rfl (jOf F.par e) h.clock
  have hR := (hrun j hj.le).1.1
  obtain ⟨-, hco, -⟩ := QPD7.pass_loc hR (h.clock j hj)
  exact hco

/-- **The partitions of the local run grow coarser along the clocks** [Lean]. -/
theorem part_refines_to (r : RowKey) {x : coords e → ℝ}
    (h : QUGCdRun.LocRunHyp F par' γ L e r (F.D L) x) {k m : ℕ} (hk : k ≤ m) (hm : m ≤ jOf F.par e) :
    (runL F par' γ L e r x k).Y.st.part.Refines (runL F par' γ L e r x m).Y.st.part := by
  induction m, hk using Nat.le_induction with
  | base => exact PX.Partition.Refines.refl _
  | succ m hkm ih =>
    exact (ih (by omega)).trans (part_succ_refines r h (by omega))

end Part

section Geom
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}

/-- **`QUGCbBase.ringCell_disjoint_chg` at any clock `M < jOf`** [Lean]. Differences from the original:
`hM : jOf = M + 1` is replaced by `hM : M < jOf`, and the hypothesis `hloc : LocRunHyp` of the local run at
`x` is added (it gives the coarsening of the partitions from clock `M + 1` to the row's clock). -/
theorem ringCell_disjoint_chg_any (hc : QPDRO1.ClockStmt F γ) {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {x : coords e → ℝ}
    (hx : x ∈ Dr'' F par' γ L e n r)
    (hloc : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x) (M : ℕ) (hM : M < jOf F.par e)
    (τ : TIx L (I1OpRun.birthsAt (decH r.1.1) M))
    (hR : Ring F γ L e r.1 x M ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1))
    (hL : 0 < L) (hS1 : ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2.lo ≤ (L : ℤ) - 1)
    (hS2 : 0 ≤ ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2.hi)
    (hcS : (sPart L (regL F par' γ L e r.1 x M)).cell
        (sCell (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M) τ) =
      clip L ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2) :
    Disjoint ((sPart L (regL F par' γ L e r.1 x M)).cell
        (sCell (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M) τ)) (chg r.1) := by
  obtain ⟨-, i, hi⟩ := hx
  obtain ⟨y₀, h01, h02, hout⟩ := chainSite_of_ring hc hR hi.1 hL hS1 hS2
  have h01a : ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2.lo ≤ y₀ := le_of_max_le_left h01
  have h01b : (0 : ℤ) ≤ y₀ := le_of_max_le_right h01
  have h02a : y₀ ≤ ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2.hi := (le_min_iff.1 h02).1
  have h02b : y₀ ≤ (L : ℤ) - 1 := (le_min_iff.1 h02).2
  -- every changed site lies in the principal's booking
  have hchg : ∀ y ∈ chg (L := L) r.1, y ∈ (runL F par' γ L e r.1 x (jOf F.par e)).Y.st.part.phys
      ((runL F par' γ L e r.1 x (jOf F.par e)).Y.st.ord.entry i).book := by
    intro y hych
    have hyB : ((y : ℕ) : ℤ) ∈ r.2 := QUT1Ref.labDiff_sub_book hne y (Finset.mem_filter.1 hych).2
    rw [← hi.2] at hyB
    obtain ⟨y', hy', heq⟩ := Finset.mem_image.1 hyB
    rwa [QPRLK.cast_inj L heq] at hy'
  -- that booking lies in `ctxG`
  have hctx : ∀ w : Fin L, w ∈ (runL F par' γ L e r.1 x (jOf F.par e)).Y.st.part.phys
      ((runL F par' γ L e r.1 x (jOf F.par e)).Y.st.ord.entry i).book →
      (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r.1 x (jOf F.par e)).F
          (runL F par' γ L e r.1 x (jOf F.par e)).Y.st i).lo ≤ ((w : ℕ) : ℤ) ∧
        ((w : ℕ) : ℤ) ≤ (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r.1 x (jOf F.par e)).F
          (runL F par' γ L e r.1 x (jOf F.par e)).Y.st i).hi :=
    fun w hw => phys_sub_ctxG (F.Pr γ (ofBox e x)) _ i hw
  -- the chain site of the guard, as a site of `Fin L`, lies in the ring cell
  have hy0L : y₀.toNat < L := by omega
  set z₀ : Fin L := ⟨y₀.toNat, hy0L⟩ with hz₀
  have hz₀v : ((z₀ : ℕ) : ℤ) = y₀ := by simp only [hz₀]; omega
  have hz₀c : z₀ ∈ (sPart L (regL F par' γ L e r.1 x M)).cell
      (sCell (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M) τ) := by
    rw [hcS, mem_clip]
    constructor <;> omega
  rw [Finset.disjoint_left]
  intro y hyc hych
  have hyB := hchg y hych
  -- the partition at the row's clock is coarser than the partition of the step of clock `M`
  have hco := part_refines_to r.1 hloc (k := M + 1) (m := jOf F.par e) (by omega) le_rfl
  obtain ⟨c', hc'⟩ := hco (sCell (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M) τ)
  have hz0B : z₀ ∈ (runL F par' γ L e r.1 x (jOf F.par e)).Y.st.part.phys
      ((runL F par' γ L e r.1 x (jOf F.par e)).Y.st.ord.entry i).book := by
    rw [Partition.mem_phys] at hyB ⊢
    have e1 : (runL F par' γ L e r.1 x (jOf F.par e)).Y.st.part.cellOf y = c' :=
      Partition.cellOf_eq _ (hc' hyc)
    have e2 : (runL F par' γ L e r.1 x (jOf F.par e)).Y.st.part.cellOf z₀ = c' :=
      Partition.cellOf_eq _ (hc' hz₀c)
    rw [e2, ← e1]
    exact hyB
  have hin := hctx z₀ hz0B
  rw [hz₀v] at hin
  omega

/-- **`QUCore.core_not_ring_last` at any clock `M < jOf`** [Lean]: a birth whose new cell holds a changed
site is not a ring birth. -/
theorem not_ring_of_chg_any (hc : QPDRO1.ClockStmt F γ) {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {x : coords e → ℝ}
    (hx : x ∈ Dr'' F par' γ L e n r)
    (hloc : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x) (M : ℕ) (hM : M < jOf F.par e)
    (τ : TIx L (I1OpRun.birthsAt (decH r.1.1) M)) (hL : 0 < L)
    (hS1 : ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2.lo ≤ (L : ℤ) - 1)
    (hS2 : 0 ≤ ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2.hi)
    (hcS : (sPart L (regL F par' γ L e r.1 x M)).cell
        (sCell (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M) τ) =
      clip L ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2)
    {y : Fin L} (hy : y ∈ chg r.1)
    (hyc : y ∈ (sPart L (regL F par' γ L e r.1 x M)).cell
      (sCell (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M) τ)) :
    ¬ Ring F γ L e r.1 x M ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1) := fun hR =>
  Finset.disjoint_left.1
    (ringCell_disjoint_chg_any hc hne hx hloc M hM τ hR hL hS1 hS2 hcS) hyc hy

end Geom

section Core
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **`CoreTestedStmt` from `LocRunHyp` on `Dr''`** [Lean, modulo `hl`]. The residual is the run-level
hypothesis of the local run at every point of `Dr''` of a canonical row (`QFTyIR3b.LocRunOnDrC`). `hlast` is
not used. -/
theorem coreTested_of_loc (P : DisorderLaw) (hl : QFTyIR3b.LocRunOnDrC Crec P) :
    QFEtR6Frz.CoreTestedStmt Crec P := by
  intro γ hγ L e n r hne k hk τ₀ huv huv' hlast x hx
  have hxD : x ∈ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r := hx.1
  have hne'' := hne.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)
  have hloc : QUGCdRun.LocRunHyp (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
      ((QXFinal3.F3g Crec P QUConst.qStar).D L) x :=
    hl γ hγ L e n r hne x hxD
  have hq : ((birthsAt (decH r.1.1) k).get τ₀.1) ∈ birthsAt (decH r.1.1) k := List.get_mem _ _
  rcases QUGCbStmt.tested_or_ring (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 x hq hk with ht | hR
  · exact ht
  · exfalso
    -- a changed site lies in `clip L B₀`
    obtain ⟨y, hy⟩ : ∃ y : Fin L, (labL r.1.2.2.1 : Config L) y ≠ labL r.1.2.2.2 y :=
      Function.ne_iff.1 huv'
    have hyB : y ∈ clip L (tB τ₀) := by
      by_contra hyn
      exact hy (huv y hyn)
    have hclk := hloc.clock k hk
    have hSB : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2 :=
      clip_mono (hclk.reg.BS _ hq)
    have hyS : y ∈ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2 := hSB hyB
    have hyS' := mem_clip.1 hyS
    have hycell := hyS
    have hcS : (sPart L (regL (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x k)).cell
        (sCell (regL (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x k)
          (birthsAt (decH r.1.1) k) τ₀) =
        clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2 :=
      I1TAdm.cellS_of hclk.reg hclk.cells τ₀
    have hyc : y ∈ (sPart L (regL (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x k)).cell
        (sCell (regL (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x k)
          (birthsAt (decH r.1.1) k) τ₀) := by
      rw [hcS]; exact hycell
    have hychg : y ∈ chg r.1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
    have hyL : (y.val : ℤ) ≤ (L : ℤ) - 1 := by have := y.isLt; omega
    exact not_ring_of_chg_any (QFTyIRootInert.clockStmt_F3g P QUConst.qStar γ) hne'' hxD hloc k hk τ₀
      (by have := y.isLt; omega) (by omega) (by omega) hcS hychg hyc hR

/-- **`CoreTestedStmt` from the strip** [Lean, modulo the hypothesis `hs`]: `coreTested_of_loc` with
`LocRunOnDrC` from the strip (`QFTyIDr.locRunOfOp`, `QFTyIDr.opOnDr`). -/
theorem coreTested_of (P : DisorderLaw) (hs : QFTyIR3.StripNeedC Crec P) :
    QFEtR6Frz.CoreTestedStmt Crec P :=
  coreTested_of_loc Crec P (QFTyIDr.locRunOfOp (Crec := Crec) P (QFTyIDr.opOnDr (Crec := Crec) P hs))

end Core

end QFEtTst

#print axioms QFEtTst.part_refines_to
#print axioms QFEtTst.ringCell_disjoint_chg_any
#print axioms QFEtTst.not_ring_of_chg_any
#print axioms QFEtTst.coreTested_of_loc
#print axioms QFEtTst.coreTested_of
