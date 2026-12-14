import imbrie.QULmJ
import imbrie.QULjBox
import imbrie.QPRun
import imbrie.QXFinal3

/-! # QULmJB · the principal's fields at QULd's families are proved: Type I reduces to `T1RunsDRp`
(worker QULm)

Round of 2026-12-07 20:00 (extra worker), item 3. Log: `QU_LM_log.md`. Imports QULj's `QULjBox` (built in
the library at 20:48; QULj's files may still change).

* `ctxC_F3`: the clipped-box context `QULm.CtxC` at `F3` IS QULj's `QULjBox.ctxBox` (unfold `boxG`, `ctxG`);
* `prinRestDpC_F3'`: `PrinRestDpC (F3 P q) q.par1 γ D0` for `40 ≤ D0`, every `γ` in the range, PROVED;
* **`t1_of_T1RunsDRp`**: QUFinR's Type I field `∀ γ ∈ range, PrinLocT1'' ∧ GateLocT1` from `T1RunsDRp` alone
  (QULd's families, `r0 ≤ 441`, `c_p ≤ 4000`);
* **`Remaining3LDRt`** (= `Remaining3LDRc` at `D0 = 40` without `prin`: the only Type I field is
  `t1runs : T1RunsDRp`), `Remaining3LDRt.toRemaining3LDRc`, **`qaStatement_of_remaining3LDRt`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QXFinal3

namespace QULm

variable (P : DisorderLaw) (q : Par)

/-- **`CtxC` at `F3` is PROVED**: QULj's `ctxBox` (the box `boxG` read with the local register at the
witness's booking is the witness's `boxG`), which is `CtxC` after unfolding `boxG`, `ctxG`. -/
theorem ctxC_F3 (γ : ℝ) : CtxC P q γ :=
  fun L e n r ω H μ j hW hL i hi =>
    QULj.ctxBox (F := F3 P q) (par' := q.par1) (γ := γ) (fun _ => rfl) L e n r ω H μ j hL hW i hi

/-- **`PrinRestDpC` at `F3` is PROVED** for every `D0 ≥ 40` (QULj's `diam0_F3`, `selFin_F3`,
`ctxBox`). -/
theorem prinRestDpC_F3' {γ : ℝ} (hγ : (F3 P q).InRange γ) {D0 : ℕ} (hD : 40 ≤ D0) :
    PrinRestDpC (F3 P q) q.par1 γ D0 :=
  prinRestDpC_F3 P q hγ hD (ctxC_F3 P q γ)

/-- **QUFinR's Type I field from `T1RunsDRp` alone** (QULd's families). -/
theorem t1_of_T1RunsDRp {cp r0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 ≤ 441)
    (hT : ∀ γ, (F3 P q).InRange γ → T1RunsDRp (F3 P q) q.par1 γ r0 (QULd.pF cp)) :
    ∀ γ, (F3 P q).InRange γ →
      QPRLK.PrinLocT1'' (F3 P q) q.par1 γ ∧ QPRLVGate.GateLocT1 (F3 P q) q.par1 γ :=
  t1_of_DRj P q hcp hr0 hT (fun γ _ => ctxC_F3 P q γ)

/-- **`Remaining3LDRc` at `D0 = 40` without `prin`**: the only Type I field is `t1runs : T1RunsDRp`. -/
structure Remaining3LDRt (P : DisorderLaw) (q : Par) (cp r0 : ℕ) : Prop where
  hcp : cp ≤ 4000
  hr0 : r0 ≤ 441
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1
  t1runs : ∀ γ, (F3 P q).InRange γ → T1RunsDRp (F3 P q) q.par1 γ r0 (QULd.pF cp)
  t2runs : ∀ γ, (F3 P q).InRange γ → QULd.T2RunsDR (T3 P q) (F3 P q) γ r0 (QULd.pF cp)
  row : ∀ γ, (F3 P q).InRange γ →
    QULd.RowRestD (T3 P q) (F3 P q) γ (QULd.pF cp) (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
  test : ∀ γ, (F3 P q).InRange γ → QULd.TestRestD (T3 P q) (F3 P q) γ

theorem Remaining3LDRt.toRemaining3LDRc {cp r0 : ℕ} (h : Remaining3LDRt P q cp r0) :
    Remaining3LDRc P q cp r0 40 :=
  ⟨h.hcp, by have := h.hr0; omega, h.S_pos, h.bx, h.iso, h.meas, h.dr, h.t1runs,
    fun _ hγ => prinRestDpC_F3' P q hγ le_rfl, h.t2runs, h.row, h.test⟩

/-- **`QAStatement P` from `Remaining3LDRt`** (QULd's families; Type I = `T1RunsDRp` only). -/
theorem qaStatement_of_remaining3LDRt {cp r0 : ℕ} (h : Remaining3LDRt P q cp r0) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3LDRc P (Remaining3LDRt.toRemaining3LDRc P q h)

end QULm

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QULm
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : Par)

theorem ctxC_F3g (γ : ℝ) : (CtxCg Crec) P q γ :=
  fun L e n r ω H μ j hW hL i hi =>
    QULj.ctxBox (F := (F3g Crec) P q) (par' := q.par1) (γ := γ) (fun _ => rfl) L e n r ω H μ j hL hW i hi

end QULm
