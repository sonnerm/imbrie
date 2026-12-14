import imbrie.FCHyp
import imbrie.I1NVGate
import imbrie.I1NVZero
import imbrie.I1NVReg
import imbrie.I1JPass
import imbrie.I1OpRun
import imbrie.PWRetire

/-!
# FCV1Birth · (V1) the birth `(I00, B28, B28)` from the canonical start (FC round, item V1)

`I1NV.nv_birth` for the start `startY` (the paper's roster: live names by weight) in place of `SB.start`.
At the hard flat sample `ωh` every live ordinary name and positive atom of `startY` has operator
`0` (`I1YPhys.ordY_zero_or_inj`, `posY_zero_or_inj`: a live name is zero or an image of `SB.start`'s
names, which are none), the only pending record with a nonzero operator is the image of the one of
`SB.start`, `γ X_0`. So the pass `gpassZ` has the same nonzero data as at `SB.start` and the birth matrix
is `γ X_0`; the only difference is that the pass now selects a zero record of grade `4` (a seed with
`nz = false`), which G1 adds to the origins and nothing else.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.FC.V1

open ImbrieModel PX PX.PW PX.RP PX.RP.NVP I1NVZero I1NVReg I1NVGate

section Facts
variable (bp : BoxPar) (plus : MBL.Config 1)

/-- The canonical start at the rule's window on the hard one-site sample. -/
abbrev Ys : GState 1 := I1YDefs.startY (Pw bp) SJ.nJ ωh 0 1 parP1 plus

theorem atom_zero (j : (Ys bp plus).st.aIdx) : ((Ys bp plus).st.atom j).op = 0 := by
  rcases j with (i | k) | p
  · show bareTerm ωh 0 (Sum.inl i) = 0
    ext s t; simp [bareTerm, field, I1ZInvInst.ωhard]
  · show bareTerm ωh 0 (Sum.inr k) = 0
    ext s t; simp [bareTerm, bond, I1ZInvInst.ωhard]
  · rcases I1YPhys.posY_zero_or_inj (Pw bp) SJ.nJ ωh 0 1 plus p with h | ⟨i, _⟩
    · exact h
    · exact isEmptyElim (posIdx_empty (Pw bp) SJ.nJ (one_le_K bp) flat_h |>.false i)

theorem ord_zero (i : (Ys bp plus).st.ord.idx) : ((Ys bp plus).st.ord.entry i).op = 0 := by
  rcases I1YPhys.ordY_zero_or_inj (Pw bp) SJ.nJ ωh 0 1 plus i with h | ⟨i', _⟩
  · exact h
  · exact isEmptyElim (ordIdx_empty (Pw bp) SJ.nJ (one_le_K bp) flat_h |>.false i')


/-- **The pending ledger of the canonical start**: one record with a nonzero operator, `γ X_0` of
grade `1`; all others have operator `0`. -/
theorem pend_data : ∃ q1 : I1YDefs.PendIdxY (I1YDefs.sOrigsY (Pw bp) SJ.nJ ωh 0 1),
    ((I1YDefs.startStY (Pw bp) SJ.nJ ωh 0 1 plus).pend.entry q1).op = Xc (Pw bp).γ ∧
      ((I1YDefs.startStY (Pw bp) SJ.nJ ωh 0 1 plus).pend.entry q1).grade = 1 ∧
      ∀ q, q ≠ q1 → ((I1YDefs.startStY (Pw bp) SJ.nJ ωh 0 1 plus).pend.entry q).op = 0 := by
  obtain ⟨q0⟩ := pend_nonempty (Pw bp) SJ.nJ (one_le_K bp) flat_h I1YNV.mask_hardJ (pend_ne bp)
  have h1 := I1YPhys.injPendY_entry (Pw bp) SJ.nJ ωh 0 1 plus q0
  have hT := pendTerm_eq (Pw bp) SJ.nJ (one_le_K bp) flat_h I1YNV.mask_hardJ q0
  have hop : ∀ (P : Params) (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
      (plus : MBL.Config L) (q : SB.PendIdx P n ω o L),
      ((SB.startSt P n ω o L plus).pend.entry q).op = (SB.pendTerm P n ω o L q).value :=
    fun _ _ _ _ _ _ _ => rfl
  have hdg : ∀ (P : Params) (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ) (L : ℕ)
      (plus : MBL.Config L) (q : SB.PendIdx P n ω o L),
      ((SB.startSt P n ω o L plus).pend.entry q).grade = (SB.pendTerm P n ω o L q).degree :=
    fun _ _ _ _ _ _ _ => rfl
  refine ⟨I1YPhys.injPendY (Pw bp) SJ.nJ ωh 0 1 q0, ?_, ?_, ?_⟩
  · rw [h1.1, hop, hT, Rres_value]
  · rw [h1.2.1, hdg, hT]; rfl
  · intro q hq
    rcases I1YPhys.pendY_zero_or_inj (Pw bp) SJ.nJ ωh 0 1 plus q with h | ⟨q', hq'⟩
    · exact h
    · exact absurd (by rw [← hq', pend_sub (Pw bp) SJ.nJ (one_le_K bp) flat_h I1YNV.mask_hardJ q' q0]) hq

end Facts

section Pass
variable (bp : BoxPar) (plus : MBL.Config 1)

/-- **The birth matrix of `([0,0], [-28,28])` after the pass of PX clock 1 from the canonical start**
is `γ X_0`: every other atom and pending record of the pass has operator `0`. -/
theorem birthOp_Y : RS.birthOp (Pw bp) (gpassZ (Pw bp) (Ys bp plus)) I00 B28 = Xc (Pw bp).γ := by
  obtain ⟨q1, hop, hgr, hz⟩ := pend_data bp plus
  have hat := atom_zero bp plus
  have hpi : ∀ i, pinch ((Ys bp plus).st.ord.entry i).op = 0 := fun i => by
    rw [ord_zero bp plus i]; exact PX.PW.NVRetire.pinch_zero
  unfold RS.birthOp
  rw [Finset.sum_eq_zero, zero_add]
  · let q1' : (gpassZ (Pw bp) (Ys bp plus)).st.pend.idx := Sum.inl (Sum.inl q1)
    have hasg : RS.AsgPend (Pw bp) (gpassZ (Pw bp) (Ys bp plus)) I00 q1' := by
      refine ⟨?_, rfl, ?_⟩
      · show ((I1YDefs.startStY (Pw bp) SJ.nJ ωh 0 1 plus).pend.entry q1).grade < (Pw bp).a (1 + 1)
        rw [hgr]
        show 1 < aP 2
        rw [SJ.aP_two]; norm_num
      · intro i _
        rw [RS.mem_clip]
        have := i.2
        simp only [I00]
        omega
    have hop' : ((gpassZ (Pw bp) (Ys bp plus)).st.pend.entry q1').op = Xc (Pw bp).γ := hop
    rw [tsum_eq_sum (s := {q1'}), Finset.sum_singleton, ite_eq_left_of_eq_true _ _ (eq_true hasg), hop']
    rintro ((q | nw) | z) hne
    · have hq : q ≠ q1 := fun h => hne (by rw [h]; exact Finset.mem_singleton_self _)
      have : ((I1YDefs.startStY (Pw bp) SJ.nJ ωh 0 1 plus).pend.entry q).op = 0 := hz q hq
      show (if _ then ((I1YDefs.startStY (Pw bp) SJ.nJ ωh 0 1 plus).pend.entry q).op else 0) = 0
      rw [this]; exact ite_self _
    · rcases nw with i | w | w
      · have : Weak.R (Pw bp) (Ys bp plus).st i.1 = 0 := by
          rw [PX.PW.NVRetire.R_eq (Pw bp) (Ys bp plus).st hat i.1 (hpi i.1)]
          exact ord_zero bp plus i.1
        show (if _ then Weak.R (Pw bp) (Ys bp plus).st i.1 else 0) = 0
        rw [this]; exact ite_self _
      · have : Weak.wOp (Pw bp) (Ys bp plus).st w.1 = 0 :=
          PX.PW.NVRetire.wOp_zero (Pw bp) (Ys bp plus).st hat w.1
        show (if _ then Weak.wOp (Pw bp) (Ys bp plus).st w.1 else 0) = 0
        rw [this]; exact ite_self _
      · have : QWord.op w = 0 := PX.PW.NVRetire.QWord_op_zero (Pw bp) (Ys bp plus).st hat w
        show (if _ then QWord.op w else 0) = 0
        rw [this]; exact ite_self _
    · have : ZWord.op z = 0 := ZWord.op_eq_zero z
      show (if _ then ZWord.op z else 0) = 0
      rw [this]; exact ite_self _
  · intro j _
    rcases j with j | i
    · exact hat j
    · show (Weak.promote (Ys bp plus).st i.1).op = 0
      simp only [Weak.promote, Weak.gd]
      exact hpi i.1

end Pass

section Gate
variable (bp : BoxPar) (plus : MBL.Config 1) {R : PP.Reg} (hR : R.cells = [])
include hR

theorem boxB_Y : RP.boxB bp (Pw bp) 0 (gpassZ (Pw bp) (Ys bp plus)) R B28 = ⟨0, 0⟩ := by
  unfold RP.boxB
  rw [guard_h _ hR]
  exact boxOf_h B28 _ (by decide)

theorem thrB_Y : RP.thrB bp (Pw bp) ωh 0 (gpassZ (Pw bp) (Ys bp plus)) R B28 =
    SJ.εJ ^ (bp.κB * 4) := by
  unfold RP.thrB
  rw [boxB_Y bp plus hR, rad_h, one_mul, ε_Pw]
  congr 2
  show (((aP 1 : ℕ) : ℝ)) = 4
  rw [SB.aP_one]; norm_num

theorem hardB_Y (hτ : bp.τ0 ≤ 1) : RP.hardB bp (Pw bp) ωh 0 (gpassZ (Pw bp) (Ys bp plus)) R B28 = true := by
  unfold RP.hardB
  rw [boxB_Y bp plus hR]
  refine decide_eq_true ⟨0, ?_, ?_⟩
  · simp [Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi]
  · show bp.τ0 ≤ |transverse ωh 0|
    rw [trans_h, abs_one]; exact hτ

/-- **The rule's gate at `([0,0], [-28,28])` on the state after the pass of PX clock 1 passes** when
`τ_0 ≤ 1` and `κ_B ≥ 1/2`: a hard site in `Q_B = {0}`, and the two eigenvalues `±γ` of the slice of
`K_B = γX_0` are `2γ = 2ε²` apart, above the threshold `r_{Q_B} ε^{κ_B a_1} = ε^{4κ_B} ≤ ε²`. -/
theorem gate_passY (hτ : bp.τ0 ≤ 1) (hκ : 1 / 2 ≤ bp.κB) :
    RP.ruleGate bp (Pw bp) ωh 0 (gpassZ (Pw bp) (Ys bp plus)) R I00 B28 = true := by
  show RS.gapGate (Pw bp) _ _ _ R I00 B28 = true
  unfold RS.gapGate
  rw [hardB_Y bp plus hR hτ, Bool.true_and, birthOp_Y]
  refine decide_eq_true fun e => ⟨slice_herm _ e, fun x y hxy => ?_⟩
  rw [slice_gap clip_B28 _ e _ hxy, thrB_Y bp plus hR, abs_of_pos (γ_pos bp), γ_eq]
  have hε := SJ.εJ_pos
  have hε1 : SJ.εJ ≤ 1 := by linarith [εJ_le]
  have h1 : SJ.εJ ^ (bp.κB * 4) ≤ SJ.εJ ^ ((2 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by push_cast; linarith)
  rw [Real.rpow_natCast] at h1
  linarith [pow_pos hε 2]


end Gate

/-! ## The register step of PX clock 1 -/

section Reg

/-- The oracle's seeds do not matter beyond G1 (the rest of the step reads `guard`, `gate`). -/
theorem runFuel_seeds (c : PP.StepCfg) (s1 s2 : List PP.Seed) (g : PP.Iv → PP.Iv)
    (gt : PP.Iv → PP.Iv → Bool) :
    ∀ f R log, PP.runFuel c ⟨s1, g, gt⟩ f R log = PP.runFuel c ⟨s2, g, gt⟩ f R log := by
  intro f
  induction f with
  | zero => intro R log; rfl
  | succ f ih =>
    intro R log
    have hr : ∀ R1 : PP.Reg, R1.round c ⟨s1, g, gt⟩ = R1.round c ⟨s2, g, gt⟩ := fun _ => rfl
    simp only [PP.runFuel, hr, ih]

theorem g1_nil (c : PP.StepCfg) (R : PP.Reg) : R.g1 c [] = R := by
  unfold PP.Reg.g1; simp

theorem strongRegLog_seeds (c : PP.StepCfg) (seeds : List PP.Seed) (g : PP.Iv → PP.Iv)
    (gt : PP.Iv → PP.Iv → Bool) (R : PP.Reg) :
    PP.strongRegLog c ⟨seeds, g, gt⟩ R = PP.strongRegLog c ⟨[], g, gt⟩ (R.g1 c seeds) := by
  unfold PP.strongRegLog PP.strongRegResult
  simp only [g1_nil]
  rw [runFuel_seeds c seeds [] g gt]

theorem g1_nz (c : PP.StepCfg) (seeds : List PP.Seed) (h : ∀ s ∈ seeds, s.nz = false) (R : PP.Reg) :
    R.g1 c seeds = ⟨R.waiting, R.cores, R.cells,
      R.origins ++ seeds.map (fun s => (⟨s.iv, s.n, true, s.nz⟩ : PP.Origin))⟩ := by
  have hf : seeds.filter (fun s => s.nz) = [] := by
    rw [List.filter_eq_nil_iff]
    intro s hs; simp [h s hs]
  unfold PP.Reg.g1
  simp [hf]

variable (bp : BoxPar) (plus : MBL.Config 1)

theorem seeds_nz (R : PP.Reg) : ∀ s ∈ RS.seedList (Pw bp) (Ys bp plus) R, s.nz = false := by
  intro s hs
  unfold RS.seedList at hs
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
  have hat := atom_zero bp plus
  have hpi : pinch ((Ys bp plus).st.ord.entry i).op = 0 := by
    rw [ord_zero bp plus i]; exact PX.PW.NVRetire.pinch_zero
  have : Weak.R (Pw bp) (Ys bp plus).st i = 0 := by
    rw [PX.PW.NVRetire.R_eq (Pw bp) (Ys bp plus).st hat i hpi]
    exact ord_zero bp plus i
  show decide (Weak.R (Pw bp) (Ys bp plus).st i ≠ 0) = false
  simp [this]

/-- The register step of PX clock 1 from the canonical start: as `I1NVGate.regLog_h`, with the
seeds of the pass (zero records, `nz = false`) only adding origins. -/
theorem regLog_Y : ∃ os, SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1 = ⟨[⟨I00, 4⟩], [], [], os⟩ ∧
    ∃ os', RP.regLogG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Ys bp plus)
        (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) =
      PP.strongRegLog cfgJ1 ⟨[], fun B => RS.guardIv (gpassZ (Pw bp) (Ys bp plus))
          (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) B,
        RP.ruleGate bp (Pw bp) ωh 0 (gpassZ (Pw bp) (Ys bp plus)) (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1)⟩
        ⟨[⟨I00, 4⟩], [], [], os'⟩ := by
  obtain ⟨os, hos⟩ := startReg_h bp
  refine ⟨os, hos, ?_⟩
  unfold RP.regLogG RP.oracleG
  rw [show (Ys bp plus).st.k = 1 from rfl, cfg_one, strongRegLog_seeds,
    g1_nz _ _ (seeds_nz bp plus _)]
  rw [hos]
  exact ⟨_, rfl⟩

end Reg

/-! ## The step 0 and the assembly -/

section Step
variable (bp : BoxPar) (plus : MBL.Config 1)

theorem step_birthY (hτ : bp.τ0 ≤ 1) (hκ : 1 / 2 ≤ bp.κB) :
    RP.bsG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp)) (Ys bp plus)
        (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) = [(I00, B28, B28)] := by
  obtain ⟨os, hos, os', hlog⟩ := regLog_Y bp plus
  have hcells : (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1).cells = [] := by rw [hos]
  have hg := guard_h (gpassZ (Pw bp) (Ys bp plus)) hcells
  have hgate := gate_passY bp plus hcells hτ hκ
  obtain ⟨h1, -, -, -⟩ := step1_birth (fun B => RS.guardIv (gpassZ (Pw bp) (Ys bp plus))
    (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) B)
    (RP.ruleGate bp (Pw bp) ωh 0 (gpassZ (Pw bp) (Ys bp plus)) (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1))
    os' hgate
  unfold RP.bsG
  rw [hlog, h1]
  simp only [hg]
  rfl

end Step


section Final
variable (bp : BoxPar) (plus : MBL.Config 1)

/-- **No record of the canonical start is refused at `Pw bp`**: not crowded (`k_c = ⊤`), not
physically long (`C_ph · p ≥ 3 ≥ 1 ≥ |I(Σ_g)|` on one site, `p ≥ 1` by `J0`). -/
theorem noRef_Y : I1JPass.NoRef (Pw bp) (Ys bp plus).st := by
  have hinv := (startY_inv_of (hypY_withRq bp 0 (hypY_PJ I1ZInvInst.ωhard_unit)) 0 1 plus).inv
  intro i hl
  have hkc : (Pw bp).kc = ⊤ := rfl
  have hC : (Pw bp).Cph = 3 := rfl
  rcases hl with h | ⟨hc, -⟩
  · have hg := (hinv.wf.j0.ord i).2.1
    have hcard : (((Ys bp plus).st.part.phys ((Ys bp plus).st.ord.entry i).book).card : ℝ) ≤ 1 := by
      have := Finset.card_le_univ ((Ys bp plus).st.part.phys ((Ys bp plus).st.ord.entry i).book)
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    unfold Weak.IsLongPhys at h
    rw [hC] at h
    have hg' : (1 : ℝ) ≤ (((Ys bp plus).st.ord.entry i).grade : ℝ) := by exact_mod_cast hg
    linarith
  · exact Weak.not_crowded_of_top (Pw bp) (Ys bp plus).st hkc i hc

/-- **(V1)** the rule's run from the canonical start, at the explicit constants of `I1NV.nv_birth`. -/
theorem nv_birthY_gen (hτ : bp.τ0 ≤ 1) (hκ : 1 / 2 ≤ bp.κB) (D : RS.Diag 1) :
    I1OpRun.birthsAt (I1OpRun.runHist (Pw bp) parP1 (gpassZ (Pw bp)) (RP.ruleGate bp (Pw bp) ωh 0)
        (RP.runStW (Pw bp) parP1 D (RP.ruleGate bp (Pw bp) ωh 0) (Ys bp plus)
          (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1)) 1) 0 = [(I00, B28, B28)] ∧
      I1JPass.NoRef (Pw bp)
        (RP.runStW (Pw bp) parP1 D (RP.ruleGate bp (Pw bp) ωh 0) (Ys bp plus)
          (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) 0).1.st := by
  have hX : RP.runStW (Pw bp) parP1 D (RP.ruleGate bp (Pw bp) ωh 0) (Ys bp plus)
      (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) 0 = (Ys bp plus, SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) := by
    unfold RP.runStW; rfl
  rw [hX]
  refine ⟨?_, noRef_Y bp plus⟩
  rw [I1OpRun.birthsAt_runHist _ _ _ _ _ 1 0 one_pos]
  show RP.bsG (Pw bp) parP1 (RP.ruleGate bp (Pw bp) ωh 0) (gpassZ (Pw bp))
    (RP.runStW (Pw bp) parP1 D (RP.ruleGate bp (Pw bp) ωh 0) (Ys bp plus)
      (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) 0).1 (RP.runStW (Pw bp) parP1 D (RP.ruleGate bp (Pw bp) ωh 0) (Ys bp plus)
      (SB.startReg (Pw bp) SJ.nJ ωh 0 1 parP1) 0).2 = _
  rw [hX]
  have hb := step_birthY bp plus hτ hκ
  dsimp only
  exact hb

end Final

end PX.FC.V1
