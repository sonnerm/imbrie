import imbrie.QULjCtx
import imbrie.QULjGate
import imbrie.QULjDiam
import imbrie.QULjSel
import imbrie.QULdR
import imbrie.QULcL0
import imbrie.QUDRFin
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3
import imbrie.QPConstExGeom
import imbrie.QPConstExFam
import imbrie.QPConstExRule

/-! # QULjF3 · the fields of `PrinRestD`, `GateRestD` at `F3` (worker QULj)

Round of 2026-12-07 20:00, Item 3, row `QULj`. Log: `QU_LJ_log.md`.

**Refutations (finding G1).** At `F3` (`τ_0 ≤ 1/4`, `ε > 0` in the range, collar `c = 320`, span
`1080`, guard bound `8640`): `not_bvol_pos_F3` (the clause `GateRestD.bvol`, even at `0 < L`),
`not_gateRestD_F3`, `not_gateRest_F3` (for every box family), hence `not_t1LocWR_F3` (QULb's repaired
`T1LocWR`, independently of QULc's `L = 0` finding), `not_remaining3LDR`, `not_remaining3LSR`.

**`PrinRestD` at `F3`.** `diam0_F3` (every `D0 ≥ 40`), `selFin_F3` (in the range), `ctx_F3` (from
`CtxCellsEdge`: the locality of the collar cells at keys touching an end of `Λ` and steps `≥ 1`, the
only place where `ctx` can fail), and **`prinRestD_F3`**.

**`GateRestD` at `F3`.** `gateRestD_of_out`: `GateRestD` from its clause at keys NOT inside `Λ` (the
clause at keys inside `Λ` is proved, `bvol_in`); that remaining clause is false (`not_bvol_pos_F3`).
The true replacement is `bvol_prin` (witnesses with a principal, `0 < L`): `bvolPrin_F3`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULj

open ImbrieModel PX PX.RS QPRun QPT1Def QPT1Price QPRLT1 QXFinal3 QPConstEx

variable (P : DisorderLaw) (q : QXFinal3.Par)

/-! ## 1. Constants of `F3` -/

theorem K_F3 (γ : ℝ) : SB.K ((F3 P q).P γ) + 1 = 40 := rfl

theorem cJ_F3 : cJ (F3 P q) = 320 := by
  show ⌈(8 : ℝ) * ((aT 1 : ℕ) : ℝ)⌉₊ = 320
  rw [aT_one]
  norm_num

theorem span_F3 : (PX.FH.FPar.ofReg (F3 P q).par).span 0 = 1080 := by
  show ⌊(27 : ℝ) * ((aT 1 : ℕ) : ℝ)⌋₊ = 1080
  rw [aT_one]
  norm_num

theorem gl_F3 : (PX.FH.FPar.ofReg (F3 P q).par).gl ((PX.FH.FPar.ofReg (F3 P q).par).a 0) = 8640 := by
  show ⌊(216 : ℝ) * ((aT 1 : ℕ) : ℝ)⌋₊ = 8640
  rw [aT_one]
  norm_num

theorem tau_F3 : (F3 P q).bp.τ0 ≤ 1 := (τT_le _).trans (by norm_num)

theorem eps_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) : 0 < ((F3 P q).P γ).ε := epsOf_pos hγ.1

theorem valid_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) : ((F3 P q).P γ).Valid :=
  (QUDRFin.legal_F3 P q hγ).valid

theorem span_ok_F3 : 2 * cJ (F3 P q) + 1 ≤ (PX.FH.FPar.ofReg (F3 P q).par).span 0 := by
  rw [cJ_F3, span_F3]
  norm_num

theorem gl_ok_F3 :
    2 * cJ (F3 P q) + 1 ≤ (PX.FH.FPar.ofReg (F3 P q).par).gl ((PX.FH.FPar.ofReg (F3 P q).par).a 0) := by
  rw [cJ_F3, gl_F3]
  norm_num

/-! ## 2. Refutations at `F3` -/

/-- **The clause `GateRestD.bvol` is false at `F3`, even at positive volume** (witness `rowWit_J`). -/
theorem not_bvol_pos_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) :
    ¬ (∀ L e r ω H μ j, 0 < L → RowWit (F3 P q) q.par1 γ L e r ω H μ j →
      ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
        (I1WRun.boxS (F3 P q).bp ((F3 P q).Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
          (clip L β.B).Nonempty) :=
  not_bvol_pos (tau_F3 P q) (eps_F3 P q hγ) (span_ok_F3 P q) (gl_ok_F3 P q)

/-- **`QULd.GateRestD` is false at `F3`** (every `γ` in the range). -/
theorem not_gateRestD_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) : ¬ QULd.GateRestD (F3 P q) q.par1 γ :=
  not_gateRestD_of (tau_F3 P q) (eps_F3 P q hγ) (span_ok_F3 P q) (gl_ok_F3 P q)

/-- **`QPLR.GateRest` is false at `F3` for every box family.** -/
theorem not_gateRest_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ)
    (Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : ¬ QPLR.GateRest (F3 P q) q.par1 γ Km :=
  not_gateRest_of (tau_F3 P q) (eps_F3 P q hγ) (span_ok_F3 P q) (gl_ok_F3 P q) Km

/-- **QULb's repaired `T1LocWR` is false at `F3`** (through its `GateRest`, at `L = 1`). -/
theorem not_t1LocWR_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) : ¬ QULb.T1LocWR (F3 P q) q.par1 γ := by
  rintro ⟨K, Km, -, -, hG⟩
  exact not_gateRest_F3 P q hγ Km hG

/-- **Upstream's `QPLR.T1Loc` is false at `F3`** (through its `GateRest`, at `L = 1`; independent of
QULa's and QULc's mechanisms). -/
theorem not_t1Loc_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) : ¬ QPLR.T1Loc (F3 P q) q.par1 γ := by
  rintro ⟨K, Km, -, -, hG⟩
  exact not_gateRest_F3 P q hγ Km hG

/-- **`QUGSep.T1LocW` is false at `F3`** (through its `GateRest`). -/
theorem not_t1LocW_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) : ¬ QUGSep.T1LocW (F3 P q) q.par1 γ := by
  rintro ⟨K, Km, -, -, hG⟩
  exact not_gateRest_F3 P q hγ Km hG

/-- **`QULd.Remaining3LDR` is unsatisfiable** (through `gate`, at `γ = γ_b / 2`). -/
theorem not_remaining3LDR (cp r0 D0 : ℕ) : ¬ QULd.Remaining3LDR P q cp r0 D0 := fun h =>
  not_gateRestD_F3 P q (QULcL0.inRange_half P q h.S_pos) (h.gate _ (QULcL0.inRange_half P q h.S_pos))

/-- **`QULb.Remaining3LSR` is unsatisfiable** (through `t1locW`, at `γ = γ_b / 2`). -/
theorem not_remaining3LSR : ¬ QULb.Remaining3LSR P q := fun h =>
  not_t1LocWR_F3 P q (QULcL0.inRange_half P q h.S_pos) (h.t1locW _ (QULcL0.inRange_half P q h.S_pos))

/-! ## 3. `PrinRestD` at `F3` -/

/-- **`PrinRestD.diam0` at `F3`** for every `D0 ≥ 40`. -/
theorem diam0_F3 (γ : ℝ) {D0 : ℕ} (hD : 40 ≤ D0) :
    ∀ L e r ω H μ, RowWit (F3 P q) q.par1 γ L e r ω H μ 0 →
      QLPass.AllDiam D0 (runT (F3 P q) q.par1 γ L ω μ H 0).Y ∧
        QLPass.AllDiam D0 (runL (F3 P q) q.par1 γ L e r (QPT2Moment.sample (coords e) ω) 0).Y :=
  diam0_of (F3 P q) q.par1 γ (by rw [K_F3]; exact hD)

/-- **`PrinRestD.selFin` at `F3`**, every `γ` in the range. -/
theorem selFin_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) :
    ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j →
      (Weak.selSet ((F3 P q).Pr γ (QPLR.wL e ω))
        (runL (F3 P q) q.par1 γ L e r (QPT2Moment.sample (coords e) ω) (jOf (F3 P q).par e)).Y.st).Finite :=
  selFin_of (F3 P q) q.par1 γ (valid_F3 P q hγ)

/-- **The residual of `ctx`**: the locality of the collar cells at keys touching an end of `Λ`, at
steps `≥ 1` (at interior keys and at step `0` it is proved: `ctxCells_interior`, `ctxCells_zero`). -/
def CtxCellsEdge (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j → 1 ≤ j → ¬ (0 ≤ CD.lo e ∧ CD.hi e + 1 < L) →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      ∀ c ∈ (runT F par' γ L ω μ H j).F.cells,
        c.Meets (PP.preimage (runT F par' γ L ω μ H j).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k)) → c.Meets (Qiv e)

theorem ctxCells_of_edge {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} (h : CtxCellsEdge F par' γ) :
    CtxCells F par' γ := by
  intro L e n r ω H μ j hW i hi
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact fun c hc _ => ctxCells_zero L e n r ω H μ hW i hi c hc
  · by_cases hint : 0 ≤ CD.lo e ∧ CD.hi e + 1 < L
    · exact ctxCells_interior L e n r ω H μ j hW hint.1 hint.2 i hi
    · exact h L e n r ω H μ j hW hj hint i hi

/-- **`PrinRestD.ctx` at `F3`** from the edge residual. -/
theorem ctx_F3 (γ : ℝ) (hC : CtxCellsEdge (F3 P q) q.par1 γ) :
    ∀ L e n r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j →
    ∀ i, IsPrin (F3 P q) γ ω e n (runT (F3 P q) q.par1 γ L ω μ H j).Y.st
        (runT (F3 P q) q.par1 γ L ω μ H j).F i →
      PP.preimage (runL (F3 P q) q.par1 γ L e r (QPT2Moment.sample (coords e) ω)
          (jOf (F3 P q).par e)).F.cells
          (ivOf ((runT (F3 P q) q.par1 γ L ω μ H j).Y.st.part.phys
            ((runT (F3 P q) q.par1 γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * ((F3 P q).Pr γ ω).a (runT (F3 P q) q.par1 γ L ω μ H j).Y.st.k) =
        PP.preimage (runT (F3 P q) q.par1 γ L ω μ H j).F.cells
          (ivOf ((runT (F3 P q) q.par1 γ L ω μ H j).Y.st.part.phys
            ((runT (F3 P q) q.par1 γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * ((F3 P q).Pr γ ω).a (runT (F3 P q) q.par1 γ L ω μ H j).Y.st.k) :=
  ctx_of_cells (fun _ => rfl) (ctxCells_of_edge hC)

/-- **`QULd.PrinRestD` at `F3`**: `diam0` and `selFin` proved, `ctx` from the edge residual
`CtxCellsEdge` (keys touching an end of `Λ`, steps `≥ 1`). -/
theorem prinRestD_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) {D0 : ℕ} (hD : 40 ≤ D0)
    (hC : CtxCellsEdge (F3 P q) q.par1 γ) : QULd.PrinRestD (F3 P q) q.par1 γ D0 :=
  ⟨diam0_F3 P q γ hD, selFin_F3 P q hγ, ctx_F3 P q γ hC⟩

/-! ## 4. `GateRestD` at `F3`: what remains, and the true replacement -/

/-- **`GateRestD` from its clause at keys not inside `Λ`** (the clause at keys inside `Λ` is
`bvol_in`). The remaining clause is false: `not_bvol_pos_F3`. -/
theorem gateRestD_of_out {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (hout : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ¬ (0 ≤ (Qiv e).lo ∧ (Qiv e).hi < L) →
      ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
        (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e → (clip L β.B).Nonempty) :
    QULd.GateRestD F par' γ := by
  refine ⟨fun L e r ω H μ j hW => ?_⟩
  by_cases hin : 0 ≤ (Qiv e).lo ∧ (Qiv e).hi < L
  · exact bvol_in L e r ω H μ j hW hin.1 hin.2
  · exact hout L e r ω H μ j hW hin

/-- `gateRestD_F3`: the statement asked for, from the remaining (false) clause. -/
theorem gateRestD_F3 (γ : ℝ)
    (hout : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j →
      ¬ (0 ≤ (Qiv e).lo ∧ (Qiv e).hi < L) →
      ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
        (I1WRun.boxS (F3 P q).bp ((F3 P q).Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
          (clip L β.B).Nonempty) :
    QULd.GateRestD (F3 P q) q.par1 γ :=
  gateRestD_of_out hout

/-- **The true replacement of `bvol` at `F3`**: at every row witness with a principal (positive
volume), every recorded birth of the restricted history has `B` meeting `Λ`. -/
theorem bvolPrin_F3 (γ : ℝ) :
    ∀ L e n r ω H μ j, 0 < L → RowWit (F3 P q) q.par1 γ L e r ω H μ j →
    ∀ i, IsPrin (F3 P q) γ ω e n (runT (F3 P q) q.par1 γ L ω μ H j).Y.st
        (runT (F3 P q) q.par1 γ L ω μ H j).F i →
    ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
      (I1WRun.boxS (F3 P q).bp ((F3 P q).Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
        (clip L β.B).Nonempty :=
  bvol_prin

end QULj

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QULj
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX QPT1Def QPT1Price QPRLT1 QXFinal3
variable (P : DisorderLaw) (q : QXFinal3.Par)

theorem K_F3g (γ : ℝ) : SB.K ((F3g Crec P q).P γ) + 1 = 40 := rfl

theorem valid_F3g {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) : ((F3g Crec P q).P γ).Valid :=
  (QUDRFin.legal_F3g P q hγ).valid

theorem diam0_F3g (γ : ℝ) {D0 : ℕ} (hD : 40 ≤ D0) :
    ∀ L e r ω H μ, RowWit (F3g Crec P q) q.par1 γ L e r ω H μ 0 →
      QLPass.AllDiam D0 (runT (F3g Crec P q) q.par1 γ L ω μ H 0).Y ∧
        QLPass.AllDiam D0 (runL (F3g Crec P q) q.par1 γ L e r (QPT2Moment.sample (coords e) ω) 0).Y :=
  diam0_of (F3g Crec P q) q.par1 γ (by rw [(K_F3g (Crec := Crec))]; exact hD)

theorem selFin_F3g {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) :
    ∀ L e r ω H μ j, RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j →
      (Weak.selSet ((F3g Crec P q).Pr γ (QPLR.wL e ω))
        (runL (F3g Crec P q) q.par1 γ L e r (QPT2Moment.sample (coords e) ω) (jOf (F3g Crec P q).par e)).Y.st).Finite :=
  selFin_of (F3g Crec P q) q.par1 γ (valid_F3g P q hγ)

end QULj
