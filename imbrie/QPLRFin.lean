import imbrie.QPLRPrin
import imbrie.QPLRT2
import imbrie.QXFinal3

/-! # QPLRFin · `Remaining3.prin`, `.gate`, `.t2_rl` at F3 from the run locality (package LOCRUN)

Log: `QP_LOCRUN_log.md` §4.

* `T1Loc F par' γ`: box families `K`, `Km` with `T1Runs` (clock hypotheses of both completed runs
  and RLV's comparison of the formal runs), `PrinRest` (margins/collar of the principal), `GateRest`
  (margins of the births).
* `T2Loc T F γ`: box families with `T2Runs`, `RowRest`, `TestRest`.
* `prin_F3`, `gate_F3`, `t2_rl_F3`: exactly the types of the three fields of `QXFinal3.Remaining3`.
* `Remaining3L`: `Remaining3` with `prin`, `gate`, `t2_rl` replaced by `t1loc`, `t2loc`;
  `toRemaining3`, `qaStatement_of_remaining3L`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QXFinal3

namespace QPLR

/-- **The Type I residual of LOCRUN.** Non-vacuity: see `T1Runs`, `PrinRest`, `GateRest` (each a
statement per row witness, each field can fail). -/
def T1Loc (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1Runs F par' γ K Km ∧ PrinRest F par' γ (fun L e j => K L e j j) ∧ GateRest F par' γ Km

/-- **The Type II residual of LOCRUN.** Non-vacuity: see `T2Runs`, `RowRest`, `TestRest`. -/
def T2Loc (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → Disorder → ℕ → CD.Key → QPT2Cat.T2Class → ℕ → Finset (Fin L),
    T2Runs T F γ K Km ∧ RowRest T F γ K ∧ TestRest T F γ Km

/-- **The field `Remaining3.prin`.** -/
theorem prin_F3 (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T1Loc (F3 P q) q.par1 γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLK.PrinLocT1'' (F3 P q) q.par1 γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, hp, -⟩ := h γ hγ
  exact prin_of_runs hr hp (fun _ => rfl)

/-- **The field `Remaining3.gate`.** -/
theorem gate_F3 (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T1Loc (F3 P q) q.par1 γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLVGate.GateLocT1 (F3 P q) q.par1 γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, -, hg⟩ := h γ hγ
  exact QPGLoc.gateLocT1_of (birthLocT1_of hr hg)

/-- **The field `Remaining3.t2_rl`.** -/
theorem t2_rl_F3 (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T2Loc (T3 P q) (F3 P q) γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, hw, ht⟩ := h γ hγ
  exact ⟨QPRLV2Row.row_loc_of (rowLocIn_of hr hw),
    QPGLoc.tests_loc_F3 P q hγ (birthLocT2_of hr ht)⟩

/-- **`Remaining3` with the three RL fields replaced by LOCRUN's residuals.** -/
structure Remaining3L (P : DisorderLaw) (q : Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  t2loc : ∀ γ, (F3 P q).InRange γ → T2Loc (T3 P q) (F3 P q) γ
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  t1loc : ∀ γ, (F3 P q).InRange γ → T1Loc (F3 P q) q.par1 γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1

theorem toRemaining3 {P : DisorderLaw} {q : Par} (h : Remaining3L P q) : Remaining3 P q :=
  ⟨h.S_pos, h.bx, t2_rl_F3 P q h.t2loc, h.iso, prin_F3 P q h.t1loc, gate_F3 P q h.t1loc, h.meas,
    h.dr⟩

/-- **`QAStatement P` from `Remaining3L`.** -/
theorem qaStatement_of_remaining3L (P : DisorderLaw) {q : Par} (h : Remaining3L P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3 P (toRemaining3 h)

end QPLR
