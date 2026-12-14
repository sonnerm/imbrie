import imbrie.FCGenHyp
import imbrie.FCRule
import imbrie.I1JAgree
import imbrie.RURun

/-!
# FCGenRun · N1 and T1 for general parameters (FC round, item R1)

No-refusal (N1) and legal-run assembly (T1) for general parameters `P`, `par`, `n`, `K`, under
`LegalRunHyp P par n C θ0 β' K` and the unit box. Each numerical fact about `PSJ` is replaced by
the field of the bundle it instantiates:

| at `PSJ` | here |
|---|---|
| `hypY_PSJ hω` | `h.hypY hω` |
| `SL.legal_params` (`Small θS`, `Compat KS`, `Valid`) | `h.small_θ`, `h.compat`, `h.valid` |
| `SL.legal_params` (`C_ph`, `β′` at `7/8`), `by norm_num` for `0 < 7/8 ≤ 1` | `h.cph`, `h.beta`, `h.β'_pos`; `h.β'_le` is a theorem (from `beta`, `Valid`, `Sched`) |
| `SL.adm_hyps` | `h.tau_pos`, `h.tau_le`, `h.ksh`, `h.margin`, `h.eps_aux`, `h.crowd_small` |
| `ST.frameExp_startS` (`K PSJ = 15`, `C = 1`) | `frameExp_start_of` (cost `ℓpre P n C`) |
| `ST.hs_PSJ`, `ST.ℓSJ_le` | `h.series`, `h.series_sum`, `h.budget` |
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace PX.FC

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.SB PX.RT
open Birth.Stage (Numerics)

section Gen
variable {P : Params} {par : PP.RegParams} {n : Numerics} {C θ0 β' : ℝ} {K : Count.Consts}

/-- The start invariant of `startY` at the rule's window. -/
theorem startY_inv_withRq_of (h : LegalRunHyp P par n C θ0 β' K) (bp : BoxPar) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (o : ℤ) (L : ℕ) (plus : Config L) :
    RP.StartInv (RT.withRq bp P ω o) ω o par (I1YDefs.startY (RT.withRq bp P ω o) n ω o L par plus)
      (startReg (RT.withRq bp P ω o) n ω o L par) :=
  startY_inv_of (hypY_withRq bp o (h.hypY hω)) o L plus

/-- **The admission test is its norm half** along the rule's run from `startY` (general
parameters; as `legal_isLong_iffY`). -/
theorem legal_isLong_iffY_of (h : LegalRunHyp P par n C θ0 β' K) (bp : BoxPar) (ω : Disorder)
    (hω : AJGood.UnitBox ω) {o : ℤ} {L : ℕ} (plus : Config L) (D : Diag L) (j : ℕ)
    (i : (rXY bp P par n ω o plus D j).1.st.ord.idx) :
    Weak.IsLong (RT.withRq bp P ω o) (rXY bp P par n ω o plus D j).1.st i ↔
      Weak.Crowded (RT.withRq bp P ω o) (rXY bp P par n ω o plus D j).1.st i ∧
      ∃ t ∈ Weak.shells (rXY bp P par n ω o plus D j).1.st i,
        ¬ ‖Weak.A (RT.withRq bp P ω o) (rXY bp P par n ω o plus D j).1.st i t‖ ≤
          Weak.tS (RT.withRq bp P ω o) (rXY bp P par n ω o plus D j).1.st i t := by
  have hH := SJ.withRq_hyp bp P ω o (h.hypY hω).hyp
  exact RP.ruleRunS_isLong_iff D _ θ0 K hH.valid (SJ.withRq_small bp P ω o h.small_θ)
    (SJ.withRq_compat bp P ω o h.compat) hω hH.sched (startY_inv_withRq_of h bp hω o L plus) β'
    h.β'_pos h.β'_le h.cph h.beta j i

/-- **`τ_0 ≤ rq`** along the rule's run from `startY` (general parameters; as `rq_ge_runY`). -/
theorem rq_ge_runY_of (h : LegalRunHyp P par n C θ0 β' K) (bp : BoxPar) (ω : Disorder) {o : ℤ}
    {L : ℕ} (plus : Config L) (D : Diag L) (j : ℕ)
    (i : (rXY bp P par n ω o plus D j).1.st.ord.idx) :
    n.τ0 ≤ (RT.withRq bp P ω o).rq L (rXY bp P par n ω o plus D j).1.st.part
      ((rXY bp P par n ω o plus D j).1.st.ord.entry i).book (rXY bp P par n ω o plus D j).1.st.k :=
  (RT.window_pos_of_hard (bp := bp) (P := P) h.tau_pos h.valid.ε_pos
    (hardInv_runY plus D _ (PX.SH.withRq_valid bp h.valid) j).ord i).1

/-- **`‖A_t‖ ≤ S_t` for every shell of every crowded record** along the rule's run from `startY`
(general parameters; as `legal_norm_A_le_tSY`). -/
theorem legal_norm_A_le_tSY_of (h : LegalRunHyp P par n C θ0 β' K) (bp : BoxPar) (ω : Disorder)
    (hω : AJGood.UnitBox ω) {o : ℤ} {L : ℕ} (plus : Config L) (D : Diag L) (j : ℕ)
    (i : (rXY bp P par n ω o plus D j).1.st.ord.idx)
    (hc : Weak.Crowded (RT.withRq bp P ω o) (rXY bp P par n ω o plus D j).1.st i)
    (t : ShellIx (rXY bp P par n ω o plus D j).1.st.aIdx)
    (ht : t ∈ Weak.shells (rXY bp P par n ω o plus D j).1.st i) :
    ‖Weak.A (RT.withRq bp P ω o) (rXY bp P par n ω o plus D j).1.st i t‖ ≤
      Weak.tS (RT.withRq bp P ω o) (rXY bp P par n ω o plus D j).1.st i t := by
  have hH := SJ.withRq_hyp bp P ω o (h.hypY hω).hyp
  have hG := (ruleRunS_inv D (ruleGate bp (RT.withRq bp P ω o) ω o) θ0 K hH.valid
    (SJ.withRq_small bp P ω o h.small_θ) (SJ.withRq_compat bp P ω o h.compat) hω hH.sched
    (startY_inv_withRq_of h bp hω o L plus) j).2.1
  exact SK.norm_A_le_tS_tau (P := RT.withRq bp P ω o) hH.valid h.ksh h.margin h.eps_aux
    h.tau_pos h.tau_le h.crowd_small hG.wf.j4 hG.wf.j6 hc (rq_ge_runY_of h bp ω plus D j i) ht

/-- **(N1) for general parameters**: no record is refused along the rule's run from the canonical
start. -/
theorem legal_not_isLongY_of (h : LegalRunHyp P par n C θ0 β' K) (bp : BoxPar) (ω : Disorder)
    (hω : AJGood.UnitBox ω) {o : ℤ} {L : ℕ} (plus : Config L) (D : Diag L) (j : ℕ)
    (i : (rXY bp P par n ω o plus D j).1.st.ord.idx) :
    ¬ Weak.IsLong (RT.withRq bp P ω o) (rXY bp P par n ω o plus D j).1.st i := by
  rw [legal_isLong_iffY_of h bp ω hω plus D j i]
  rintro ⟨hc, t, ht, hn⟩
  exact hn (legal_norm_A_le_tSY_of h bp ω hω plus D j i hc t ht)

/-- **`NoRefRun` for general parameters**. -/
theorem noRefRun_of (h : LegalRunHyp P par n C θ0 β' K) (bp : BoxPar) (ω : Disorder)
    (hω : AJGood.UnitBox ω) {o : ℤ} {L : ℕ} (plus : Config L) (D : Diag L) (j : ℕ) :
    I1JAgree.NoRefRun (RT.withRq bp P ω o) par D
      (ruleGate bp (RT.withRq bp P ω o) ω o)
      (I1YDefs.startY (RT.withRq bp P ω o) n ω o L par plus)
      (startReg (RT.withRq bp P ω o) n ω o L par) j :=
  fun i _ k => legal_not_isLongY_of h bp ω hω plus D i k

/-- **(T1) for general parameters**. -/
theorem rule_run_legalY_of (h : LegalRunHyp P par n C θ0 β' K) (bp : BoxPar) (ω : Disorder)
    (hω : AJGood.UnitBox ω) (o : ℤ) {L : ℕ} (plus : Config L) (D : Diag L) :
    let Pr := withRq bp P ω o
    let gate : GateRule L := ruleGate bp Pr ω o
    let Y0 := I1YDefs.startY Pr n ω o L par plus
    let R0 := startReg Pr n ω o L par
    let S := fun j => runStW Pr par D gate Y0 R0 j
    (∀ j,
      (((S j).1.st.k = j + 1 ∧ GInv Pr ω o (S j).1 ∧ RInv par (S j).1 (S j).2 ∧
        PP.WFReg par j (S j).2 ∧
        IsGated Pr (ruleDataG Pr par D gate (gpassZ Pr) (S j).1 (S j).2) ∧
        safeDataZ Pr par D gate (S j).1 (S j).2 =
          ruleDataG Pr par D gate (gpassZ Pr) (S j).1 (S j).2 ∧
        ∀ i, Weak.win Pr (S j).1.st i = thrG bp P ω o (S j).2 (S j).1.st i) ∧
      (∀ i : (S j).1.st.ord.idx,
        Weak.IsLong Pr (S j).1.st i ↔
          Weak.Crowded Pr (S j).1.st i ∧
          ∃ t ∈ Weak.shells (S j).1.st i,
            ¬ ‖Weak.A Pr (S j).1.st i t‖ ≤ Weak.tS Pr (S j).1.st i t) ∧
      RT.HardBooked n.τ0 ω o (S j).1.st) ∧
      (∀ i : (S j).1.st.ord.idx, Weak.Crowded Pr (S j).1.st i →
        ∀ t ∈ Weak.shells (S j).1.st i, ‖Weak.A Pr (S j).1.st i t‖ ≤ Weak.tS Pr (S j).1.st i t) ∧
      (∀ i : (S j).1.st.ord.idx, ¬ Weak.IsLong Pr (S j).1.st i) ∧
      (∀ (y : Fin L) (p : ℕ),
        ∑ x ∈ (Weak.accSet Pr (S j).1.st).filter (fun x => ((S j).1.st.ord.entry x.1).anchor = y ∧
            Weak.tGrade Pr (S j).1.st x.1 x.2 = p), Weak.tWeight Pr (S j).1.st x.1 x.2 ≤
          Count.Psh (K.crowd Pr.cfac) p * Pr.Dprev (1 + j) ^ p) ∧
      opNorm (PMLimit.offDiag ((S j).1.st.work (boxHam Pr.γ ω o L))) ≤
        Pr.δk L (1 + j) + pendLoad Pr L 0 ∧
      (Local.WeakFwd (S j).1.st.U (32 * Real.exp 1 / (1 - Real.exp (-(1 - 2 * (1 / 4 : ℝ)))) ^ 2)
          (1 - 2 * (1 / 4 : ℝ)) ∧
        Local.WeakInv (S j).1.st.U (32 * Real.exp 1 / (1 - Real.exp (-(1 - 2 * (1 / 4 : ℝ)))) ^ 2)
          (1 - 2 * (1 / 4 : ℝ)))) ∧
    (∃ st : ∀ j, PMLimit.StageOutputs
        (32 * Real.exp 1 / (1 - Real.exp (-(1 - 2 * (1 / 4 : ℝ)))) ^ 2)
        (1 - 2 * (1 / 4 : ℝ)) (boxHam Pr.γ ω o L) (Pr.δk L (1 + j) + pendLoad Pr L 0),
      (∀ j, (st j).U = (S j).1.st.U ∧ (st j).parts = (S j).1.st.part.parts (S j).1.st.gate) ∧
      PMLimit.Coarsening st) := by
  intro Pr gate Y0 R0 S
  have hH := hypY_withRq bp o (h.hypY hω)
  have hSI : RP.StartInv Pr ω o par Y0 R0 := startY_inv_withRq_of h bp hω o L plus
  have hS' := SJ.withRq_small bp P ω o h.small_θ
  have hK' := SJ.withRq_compat bp P ω o h.compat
  have hV := hH.hyp.valid
  have hU := hH.hyp.unit
  have hlaws := gpassZ_laws (L := L) Pr ω o θ0 K hV hS' hK' hU
  have hF : RU.FrameExp Y0.st.U 1 (ℓpre P n C) := frameExp_start_of (h.hypY hω).hyp o L plus
  have hs1 : ∀ j, Summable fun p => weakTerm Pr K 1 (1 + j) p := h.series
  have hs2 : Summable fun j => ∑' p, weakTerm Pr K 1 (1 + j) p := h.series_sum
  have hβ4 : ℓpre P n C + ∑' j, ∑' p, weakTerm Pr K 1 (1 + j) p ≤ 1 / 4 := h.budget
  have h24 : 2 * (1 / 4 : ℝ) < 1 := by norm_num
  let R := ruleRunW Pr par D gate Y0 R0 hV.a_mono
  refine ⟨fun j => ⟨⟨?_, legal_isLong_iffY_of h bp ω hω plus D j,
      (hardInv_runY plus D gate (SH.withRq_valid bp h.valid) j).ord⟩,
    fun i hc t ht => legal_norm_A_le_tSY_of h bp ω hω plus D j i hc t ht,
    fun i => legal_not_isLongY_of h bp ω hω plus D j i,
    fun y p => RU.GRunW.shellInv' R θ0 K hV hS' hK' hU hlaws hSI.inv j y p,
    RU.GRunW.error' R θ0 K hV hS' hK' hU hlaws hSI.inv (fun _ => 0)
      (fun _ _ _ => Nat.zero_le _) j,
    RU.GRunW.weak' R θ0 K hV hS' hK' hU hlaws hSI.inv hF hs1 hs2 hβ4 h24 j⟩,
    RU.GRunW.stages' R θ0 K hV hS' hK' hU hlaws hSI.inv (RU.gpassZ_cell Pr) (fun _ => 0)
      (fun _ _ _ => Nat.zero_le _) hF hs1 hs2 hβ4 h24⟩
  have H := run_from_startY (o := o) plus D gate θ0 K hH hS' hK' j
  exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2,
    fun i => win_withRq_eq_thrG H.2.2.1 i⟩

end Gen

end PX.FC
