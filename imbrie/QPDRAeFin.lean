import imbrie.QXFinal3
import imbrie.QPDRAe

/-! # QPDRAeFin · the swap of the field `dr` of `Remaining3` (package DRAE)

Log: `QP_DRAE_log.md` §4. At FIN3's family `F3 P q`, `K1`:

* `drT1Hyp''_F3_ofAe`: `DRT1HypAe (F3 P q) q.par1 γ → DRT1Hyp'' (F3 P q) q.par1 γ K1` (no run
  constants, no use of the cut `eDR`);
* `Remaining3Ae`: `Remaining3` with `dr` replaced by `dra : DRT1HypAe`, all other fields verbatim;
  `Remaining3Ae.toRemaining3`, `qaStatement_of_remaining3Ae`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QXFinal3

namespace QPDRAe

theorem κB_F3_nonneg (P : DisorderLaw) (q : QXFinal3.Par) : 0 ≤ (F3 P q).bp.κB := by
  show (0 : ℝ) ≤ QPConstEx.κBT
  unfold QPConstEx.κBT QPConstEx.κT
  norm_num

theorem qm_F3_pos (P : DisorderLaw) (q : QXFinal3.Par) : 0 < (F3 P q).par.qm := by
  show (0 : ℝ) < QPConstEx.parT.qm
  rw [QPConstEx.parT_qm]
  norm_num

/-- **The field `Remaining3.dr` from its a.e. form.** -/
theorem drT1Hyp''_F3_ofAe {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} (hγ : (F3 P q).InRange γ)
    (h : DRT1HypAe (F3 P q) q.par1 γ) : QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1 :=
  h.toDR QXFinal2.K1 rfl (QXFinal.eps_X hγ).1 (QXFinal.eps_X hγ).2 (κB_F3_nonneg P q) (qm_F3_pos P q)

/-- **`Remaining3` with the field `dr` in a.e. form** (`dra`); every other field verbatim. -/
structure Remaining3Ae (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  t2_rl : ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  prin : ∀ γ, (F3 P q).InRange γ → QPRLK.PrinLocT1'' (F3 P q) q.par1 γ
  gate : ∀ γ, (F3 P q).InRange γ → QPRLVGate.GateLocT1 (F3 P q) q.par1 γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  /-- **DRAE `DRT1HypAe`**: a.e. free-label or pure-core row data on `Dr''` for `Fr''`. -/
  dra : ∀ γ, (F3 P q).InRange γ → DRT1HypAe (F3 P q) q.par1 γ

theorem Remaining3Ae.toRemaining3 {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3Ae P q) :
    Remaining3 P q :=
  ⟨h.S_pos, h.bx, h.t2_rl, h.iso, h.prin, h.gate, h.meas,
    fun γ hγ => drT1Hyp''_F3_ofAe hγ (h.dra γ hγ)⟩

/-- **`QAStatement P` from `Remaining3Ae P q`.** -/
theorem qaStatement_of_remaining3Ae (P : DisorderLaw) {q : QXFinal3.Par} (h : Remaining3Ae P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3 P h.toRemaining3

end QPDRAe

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPDRAe
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem κB_F3_nonnegg (P : DisorderLaw) (q : QXFinal3.Par) : 0 ≤ (F3g Crec P q).bp.κB := by
  show (0 : ℝ) ≤ QPConstEx.κBT
  unfold QPConstEx.κBT QPConstEx.κT
  norm_num

theorem qm_F3_posg (P : DisorderLaw) (q : QXFinal3.Par) : 0 < (F3g Crec P q).par.qm := by
  show (0 : ℝ) < QPConstEx.parT.qm
  rw [QPConstEx.parT_qm]
  norm_num

theorem drT1Hyp''_F3_ofAeg {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (h : DRT1HypAe (F3g Crec P q) q.par1 γ) : QPRLK.DRT1Hyp'' (F3g Crec P q) q.par1 γ QXFinal2.K1 :=
  h.toDR QXFinal2.K1 rfl (QXFinal.eps_X hγ).1 (QXFinal.eps_X hγ).2 (κB_F3_nonnegg (Crec := Crec) P q) (qm_F3_posg (Crec := Crec) P q)

end QPDRAe
