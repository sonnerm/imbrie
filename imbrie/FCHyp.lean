import imbrie.I1YDefs
import imbrie.I1YInvPJ
import imbrie.I1YP2
import imbrie.SHPass
import imbrie.SHPrefix
import imbrie.SJRule

/-!
# FCHyp · the hypotheses of the run from the canonical start (FC round, decision 1)

Design: `FC_design.md` §1.3. The start invariant of `I1YDefs.startY` (`I1YInvB.startY_inv`) needs
`SB.Hyp`, `P2MY` (a theorem under `SB.Hyp`, `I1YP2.p2mY_of_hyp`) and `InvRY` (from (C-pre) and
`C_res ≥ 1`, `I1YInvR.invRY_sample`). So the hypothesis of every statement about the run from the
canonical start is `HypY := SB.Hyp ∧ (C-pre) ∧ C_res ≥ 1`. It holds at `SJ.PJ` at every unit-box
sample (`hypY_PJ`).

The along-the-run theorems of `RP`, `RURun` (`GRunW.*`), `SH.hardInv_runStW`, `RF.frameExp_run` are
generic in the start; everything in `SH*Run`, `SK*`, `SL*`, `RURule`, `RUInst`, `ST*`, `SJ*`, `I1Act*`,
`I1NRAct` is stated at `SB.start` and is a corollary of a generic theorem plus the start facts:
the start invariant (here `startY_inv_of`) and `HardInv` of the start (`hardInv_startY`);
`FrameExp` of the start frame carries over (`startStY.U` is `startSt.U`) (`FC_design.md` §1.4, table).
-/

set_option autoImplicit false

noncomputable section

namespace PX.FC

open MBL ImbrieModel PX.PW PX.RS PX.RP PX.SB I1YDefs
open Birth.Stage (Numerics)

variable {L : ℕ}

/-- **The hypotheses of the run from the canonical start**: `SB.Hyp`, (C-pre), `C_res ≥ 1`. -/
structure HypY (P : Params) (par : PP.RegParams) (n : Numerics) (C : ℝ) (ω : Disorder) : Prop where
  hyp : Hyp P par n C ω
  cpre : I1YInvR.Dpre P ≤ P.Dprev 1
  cres : 1 ≤ P.Cres

/-- **The start invariant of the canonical start.** -/
theorem startY_inv_of {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
    (h : HypY P par n C ω) (o : ℤ) (L : ℕ) (plus : Config L) :
    RP.StartInv P ω o par (startY P n ω o L par plus) (startReg P n ω o L par) :=
  I1YInvB.startY_inv h.hyp (I1YP2.p2mY_of_hyp h.hyp) (I1YInvR.invRY_sample n ω o L h.cpre h.cres)

/-- `HypY` at `SJ.PJ`, every unit-box sample. -/
theorem hypY_PJ {ω : Disorder} (hω : AJGood.UnitBox ω) :
    HypY SJ.PJ PX.RP.NVP.parP1 SJ.nJ 1 ω :=
  ⟨(SJ.legal_params ω hω).1, I1YInvPJ.Dpre_PJ, I1YInvPJ.PJ_Cres⟩

/-- `HypY` does not read the window `rq`. -/
theorem hypY_withRq (bp : BoxPar) {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ}
    {ω : Disorder} (o : ℤ) (h : HypY P par n C ω) : HypY (RT.withRq bp P ω o) par n C ω :=
  ⟨SJ.withRq_hyp bp P ω o h.hyp, h.cpre, h.cres⟩

/-- **(S3) A hard site in every record of the canonical start** (as `SH.hardInv_start`). -/
theorem hardInv_startY (P : Params) (n : Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
    (par : PP.RegParams) (plus : Config L) :
    SH.HardInv n.τ0 ω o (startY P n ω o L par plus) := by
  refine ⟨?_, ?_⟩
  · intro i
    let i' : OrdIdxY (sOutY P n ω o L) := i
    have hT := SH.ordFam_hard P n ω o L ((ordIsoY P n ω o L).e.symm i'.1.1)
    have hv : (ordTermY P n ω o L i'.1).visit = (I1ZDefs.ordRT _ i'.1).visit :=
      (I1ZSkel.sk_eq_iff.1 (ordTermY_sk P n ω o L i'.1)).2.1
    have h := SH.hardIn_buf (τ0 := n.τ0) hT
    change SH.HardIn n.τ0 ω o ((Partition.single L).phys (buf (ordTermY P n ω o L i'.1).visit)) at h
    rw [hv] at h
    exact h
  · intro q hq
    let q' : PendIdxY (sOrigsY P n ω o L) := q
    have hf := SH.prun_famHard (mask := SB.mask n ω) (o := o) (L := L) (N := SB.K P) P.χ n ω P.γ
      (SB.K P) _ (List.get_mem _ (origIdxY P n ω o L q'.1.1))
    have hsk := I1ZSkel.sk_eq_iff.1 (pendTermY_sk P n ω o L q'.1)
    have hq' : 2 ≤ (pendTermY P n ω o L q'.1).degree := by
      have : (I1ZDefs.pendRT _ q'.1).deg = (pendEntryY P n ω o L q').grade := rfl
      rw [hsk.1, this]; exact hq
    have h := SH.hardIn_buf (τ0 := n.τ0) (hf (((origOLY P n ω o L).get (origIdxY P n ω o L q'.1.1)).e.symm q'.1.2.1) hq')
    change SH.HardIn n.τ0 ω o ((Partition.single L).phys (buf (pendTermY P n ω o L q'.1).visit)) at h
    rw [hsk.2.1] at h
    exact h

/-- **The rule's run from the canonical start** (`RP.ruleRunS_inv` at `startY`). -/
theorem run_from_startY {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ}
    {ω : Disorder} {o : ℤ} (plus : Config L) (D : Diag L) (gate : GateRule L)
    (θ0 : ℝ) (K : Count.Consts) (h : HypY P par n C ω) (hSm : P.Small θ0) (hK : P.Compat K)
    (j : ℕ) :
    let Y0 := startY P n ω o L par plus
    let R0 := startReg P n ω o L par
    (runStW P par D gate Y0 R0 j).1.st.k = j + 1 ∧
    GInv P ω o (runStW P par D gate Y0 R0 j).1 ∧
    RInv par (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2 ∧
    PP.WFReg par j (runStW P par D gate Y0 R0 j).2 ∧
    IsGated P (ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
      (runStW P par D gate Y0 R0 j).2) ∧
    safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2 =
      ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
        (runStW P par D gate Y0 R0 j).2 :=
  ruleRunS_inv D gate θ0 K h.hyp.valid hSm hK h.hyp.unit h.hyp.sched (startY_inv_of h o L plus) j

/-- **`HardInv` along the rule's run from the canonical start** (from (S3)). -/
theorem hardInv_runY {P : Params} {par : PP.RegParams} {n : Numerics} {ω : Disorder} {o : ℤ}
    (plus : Config L) (D : Diag L) (gate : GateRule L) (hP : P.Valid) (j : ℕ) :
    SH.HardInv n.τ0 ω o
      (runStW P par D gate (startY P n ω o L par plus) (startReg P n ω o L par) j).1 :=
  SH.hardInv_runStW D gate hP (hardInv_startY P n ω o L par plus) j

end PX.FC
