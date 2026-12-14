import imbrie.QRS4CInv
import imbrie.QRS4FOK
import imbrie.QRRAS2
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.QPRLKey
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QUNvRun
import imbrie.QUO2aRun

/-! # QFTyIFacts · W5-facts: `OK` of the all-frozen two-run and `SStepFacts` from its `asg` field

Log `imbrie/QF_TYI_Facts_log.md`. New file.

* `frzTwo_ok_of_reg`, `frzTwo_ok_F3g`, `frzTwo_ok_F3`: `QRS4C.frzTwo F par' γ L e r cn p x y` satisfies
  `TwoRun.OK (jOf F.par e)` from the register data `RowReg` at `x` and at `y` (any frames `p`, any modes `cn`).
* `sStepFacts_of_asg`: `SStepFacts` of the pair at every clock `j` from the field `asg` alone (`rot` is
  `frzTwo_rot`; `herm`, `herm'` are the Hermitian slices of the canonical tables, from the Hermitian start).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel QPRun

namespace QFTyIFacts
open QPT1Price QUO2aRun I1OpStep
open QUNv QRS4C QPRLK I1RLDefs

section Ok
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
  {x y : coords e → ℝ}

/-- **`OK` of the all-frozen two-run from the register data at both samples** (any frames `p`, any modes). -/
theorem frzTwo_ok_of_reg (RX : QRS5P.RowReg F par' γ L e r x) (RY : QRS5P.RowReg F par' γ L e r y)
    (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) :
    (QRS4C.frzTwo F par' γ L e r cn p x y).OK (jOf F.par e) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · exact (QRS4F.okRun_of_reg RX (frzProv p) cn hj.le).1
  · exact (QRS4F.okRun_of_reg RY (frzProv p) cn hj.le).1
  · exact (QRS4F.okRun_of_reg RX (frzProv p) cn hj.le).2.1
  · exact (QRS4F.okRun_of_reg RY (frzProv p) cn hj.le).2.1
  · exact (QRS4F.okRun_of_reg RX (frzProv p) cn hj.le).2.2
  · exact (QRS4F.okRun_of_reg RY (frzProv p) cn hj.le).2.2

end Ok

/-- **`OK` at `F3g`** for `x, y ∈ Dr''` of a row with nonempty `rowBase''`. -/
theorem frzTwo_ok_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {x y : coords e → ℝ}
    (hx : x ∈ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hy : y ∈ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) :
    (QRS4C.frzTwo (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 cn p x y).OK
      (jOf (QXFinal3.F3g Crec P QUConst.qStar).par e) :=
  frzTwo_ok_of_reg (QRS5P.rowReg (QUDRFin.legal_F3g P QUConst.qStar hγ) hne hx)
    (QRS5P.rowReg (QUDRFin.legal_F3g P QUConst.qStar hγ) hne hy) cn p

/-- **`OK` at `F3`** (twin). -/
theorem frzTwo_ok_F3 {P : DisorderLaw} {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    {x y : coords e → ℝ}
    (hx : x ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hy : y ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) :
    (QRS4C.frzTwo (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 cn p x y).OK
      (jOf (QXFinal3.F3 P QUConst.qStar).par e) :=
  frzTwo_ok_of_reg (QRS5P.rowReg (QUDRFin.legal_F3 P QUConst.qStar hγ) hne hx)
    (QRS5P.rowReg (QUDRFin.legal_F3 P QUConst.qStar hγ) hne hy) cn p

/-! ## `SStepFacts` from the field `asg` -/

section Facts

/-- **The field `asg` of `SStepFacts T …`, verbatim** (a definition, so that it can be stated for the
all-frozen two-run without repeating the type; `AsgStmt T … j` is definitionally the field). -/
def AsgStmt {L : ℕ} {κ : Type} (T : TwoRun L) (W ε us Ct : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (j : ℕ) :
    Prop :=
  ∃ Sq : TIx L (T.bs j) → Finset (T.zA j).st.pend.idx,
    (∀ τ q, (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).asgQ q = some τ → q ∈ Sq τ) ∧
    ∀ τ, ∀ c ∈ S,
      ∑ i ∈ Finset.univ.filter
          (fun i => (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).asgA i = some τ),
          QPS2.env W ε us (tW Ct ((T.zA j).st.atom i)) ((T.zA j).st.atom i).grade 0
            (sFloor (φ c) (aSupp (T.zA j) i)) +
        ∑ q ∈ Sq τ, QPS2.env W ε us ((T.zA j).st.pend.entry q).weight ((T.zA j).st.pend.entry q).grade 0
          (φ c ((T.zA j).st.pend.entry q).anchor) ≤
      QPS2.env W ε us (Ct * ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCore τ).card) 0 0
        (sFloor (φ c) ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).part.phys
          {(QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCell τ} ∪
          (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCore τ))

/-- **`SStepFacts` of the all-frozen pair from `asg`.** For ANY frames `p` and ANY table modes `cn`, at EVERY
clock `j` (not only `j < jOf`): `rot` holds because the frozen frames do not read the state, and `herm`,
`herm'` because both runs are provider runs from a Hermitian start (`x`, `y ∈ Dr''`, `QPS3.hstart_typeI`;
`QRRA.hermSt_wRunR_any` holds for every provider and every mode). -/
theorem sStepFacts_of_asg (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} {x y : coords e → ℝ} (hx : x ∈ Dr'' F par' γ L e n r) (hy : y ∈ Dr'' F par' γ L e n r)
    (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) {κ : Type} (W ε us Ct : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (j : ℕ)
    (hasg : AsgStmt (QRS4C.frzTwo F par' γ L e r.1 cn p x y) W ε us Ct S φ j) :
    SStepFacts (QRS4C.frzTwo F par' γ L e r.1 cn p x y) W ε us Ct S φ j := by
  refine ⟨frzTwo_rot F par' γ L e r.1 cn p x y j, ?_, ?_, hasg⟩
  · intro τ _ c
    exact QRRA.atab_slice_herm _ _ _ _ _
      (QRRA.hermSt_wRunR_any (QPS3.hstart_typeI F par' γ L e n r x hx) j).2 τ c
  · intro τ _ c
    exact QRRA.atab_slice_herm _ _ _ _ _
      (QRRA.hermSt_wRunR_any (QPS3.hstart_typeI F par' γ L e n r y hy) j).2 τ c

end Facts

end QFTyIFacts
