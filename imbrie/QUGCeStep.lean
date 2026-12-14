import imbrie.QPLRRun
import imbrie.QULbSep
import imbrie.I1RLStep
import imbrie.I1RLStepAux
import imbrie.QLRun
import imbrie.QPRLV2

/-! # QUGCeStep · one clock of two completed runs with two diagonalisation rules

Round of 2026-12-07 20:00, row `QUGCe` (ring births: the induction over passes). Log:
`imbrie/QU_GCE_log.md`.

The inertness of ring births (`QUGCbStmt.RingInertStmt`) compares two completed runs that differ ONLY in
the diagonalisation rule: `F.D L` and a rule `D'` that agrees with it on the blocks of the tested births.
Upstream's clock induction (`QPLR.locC`, QULb's `locCR`) compares runs with ONE rule. The rule enters a
clock only through the rotations of its births (`QUGCbStmt.wRunC_congr`), and in the strong step only
through the NEAR factors (the far factors cancel in the split `T = N · M`, `QPRLCov.NearSplit`). So the
one-rule step lemma holds verbatim for two rules that agree on the blocks of the births whose guard meets
the value box:

* `oRot_oracle`: a rotation reads the rule only on its block;
* **`nearStep_ofR2`**: QULb's `nearStep_ofR` with two rules agreeing on the near births (`horc`);
* `stepConj_ofR2`, **`stepLocR2`**: QULb's `stepLocR` with two rules: `LocEq Kv` before the step gives
  `LocEq K` after it, from `StepSt2R` (`GuardSepR` at the value box on both sides) and `horc`;
* **`passLoc2`**: the pass of two completed states, through the formal pass of each (`QPLR.PassC` with the
  second completed state in the place of the formal state, and the local Lemma G of the second state). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open PX PX.PW PX.RS

namespace QUGCeStep

open QLRun
open PX.FC

variable {L : ℕ}

section Two
open PX.FH I1RLStepAux I1RLStep QPRLV2 QULb

/-- **A rotation reads the rule only on its block.** -/
theorem oRot_oracle {P : Params} {D D' : RS.Diag L} {Z : GState L} {C B : PP.Iv}
    (h : D'.U (clip L B) = D.U (clip L B)) : oRot P D' Z C B = oRot P D Z C B := by
  unfold oRot
  rw [h]

variable {P P' : Params} {D D' : RS.Diag L} {Z Z' : GState L}
  {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} {x x' : CC} {K W Kv : Finset (Fin L)}

/-- **`NearStepR` with two rules** (QULb's `nearStep_ofR`, whose proof is reused): the rules `D`, `D'`
agree on the block of every birth (meeting `Λ`) whose guard meets the value box `Kv`. -/
theorem nearStep_ofR2 (R R' : PP.Reg) (hy : Hyp P P' Z Z' bs bs' x x' K)
    (hnv : bs.filter (fun c => decide (NearK Kv c)) = bs'.filter (fun c => decide (NearK Kv c)))
    (ev : I1RLDefs.LocIso Kv Z Z') (hv : I1RPVal.ValAgree ev) (gs : GuardSepR P Z bs x Kv)
    (gs' : GuardSepR P' Z' bs' x' Kv) (hb : BoxOK bs K W Kv)
    (horc : ∀ c ∈ bs, (clip L c.2.1).Nonempty → NearK Kv c →
      D'.U (clip L c.2.1) = D.U (clip L c.2.1)) :
    NearStepR (D := D) (D' := D') hy R R' W := by
  have hbq : P'.b Z'.st.k = P.b Z.st.k := QPGLoc.b_eq_of hy.ha ev.k_eq
  have hin' : ∀ c ∈ bs', NearK W c → clip L c.2.2 ⊆ Kv := inV_of_near hnv hb
  have hq : (bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)) =
      bs'.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c) :=
    by
      convert (filter_of_near hnv (fun c => (clip L c.2.1).Nonempty ∧ NearK W c)
        (fun c _ h => nearK_mono hb.wv h.2) (fun c _ h => nearK_mono hb.wv h.2))
  have hrot : (bs.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map (rotZ P D Z) =
      (bs'.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c)).map (rotZ P' D' Z') := by
    rw [← hq]
    refine List.map_congr_left fun c hc => ?_
    have hc' : c ∈ bs'.filter fun c => decide ((clip L c.2.1).Nonempty ∧ NearK W c) := hq ▸ hc
    obtain ⟨hcm, hcq⟩ := List.mem_filter.1 hc
    have hcq' : (clip L c.2.1).Nonempty ∧ NearK W c := by simpa using hcq
    have hcm' := (List.mem_filter.1 hc').1
    have hG := hb.inV c hcm hcq'.2
    have e1 : oRot P D Z c.1 c.2.1 = oRot P' D Z' c.1 c.2.1 :=
      (QPRLCov.oRot_congr D (QPGLoc.birthOp_eq ev hv hbq (AsgIn.mono (gs.asg c hcm hcq'.1 hG) hG)
        (AsgIn.mono (gs'.asg c hcm' hcq'.1 hG) hG))).symm
    have e2 : oRot P' D' Z' c.1 c.2.1 = oRot P' D Z' c.1 c.2.1 :=
      oRot_oracle (horc c hcm hcq'.1 (nearK_mono hb.wv hcq'.2))
    show oRot P D Z c.1 c.2.1 = oRot P' D' Z' c.1 c.2.1
    rw [e2]
    exact e1
  have hnearτ : ∀ τ : OTIdx (L := L) bs, (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K →
      clip L (oS τ) ⊆ W := by
    intro τ hj
    have hm := List.get_mem bs τ.1
    obtain ⟨s, hs⟩ := τ.2
    exact hb.inW _ hm ⟨s, Finset.mem_inter.2 ⟨clip_mono (hy.a0 _ hm).2 hs,
      hj (Finset.mem_union_right _ hs)⟩⟩
  refine ⟨hb.kw, ⟨facs_commR gs hy.a0 hb.wv hb.inV R, facs_commR gs' hy.a0' hb.wv hin' R', ?_⟩, ?_, ?_⟩
  · refine (perm_facsR gs hy.a0 R hb.wv).trans ?_
    rw [hrot]
    exact (perm_facsR gs' hy.a0' R' hb.wv).symm
  · intro τ hj
    have hm := List.get_mem bs τ.1
    have hG : clip L (oS τ) ⊆ Kv := (hnearτ τ hj).trans hb.wv
    have hg := tabE_get hy ⟨τ, hj⟩
    have hG' : clip L (bs'.get (tabE hy ⟨τ, hj⟩).1.1).2.2 ⊆ Kv := by rw [hg]; exact hG
    have hm' : bs.get τ.1 ∈ bs' := hg ▸ List.get_mem bs' (tabE hy ⟨τ, hj⟩).1.1
    have a1 : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ) := gs.asg _ hm τ.2 hG
    have a2 := gs'.asg _ (List.get_mem bs' (tabE hy ⟨τ, hj⟩).1.1) (tabE hy ⟨τ, hj⟩).1.2 hG'
    rw [atab_eqR gs' hy.a0' R' (tabE hy ⟨τ, hj⟩).1 a2, atab_eqR gs hy.a0 R τ a1]
    show birthOp P' Z' (bs'.get (tabE hy ⟨τ, hj⟩).1.1).1 (bs'.get (tabE hy ⟨τ, hj⟩).1.1).2.1 =
      birthOp P Z (bs.get τ.1).1 (bs.get τ.1).2.1
    rw [hg]
    exact QPGLoc.birthOp_eq ev hv hbq (AsgIn.mono a1 hG) (AsgIn.mono (gs'.asg _ hm' τ.2 hG) hG)
  · intro τ hj
    have hm := List.get_mem bs τ.1
    have hSW := hnearτ τ hj
    have a1 : QPGLoc.AsgIn P (clip L (oS τ)) Z (oC τ) (oB τ) := gs.asg _ hm τ.2 (hSW.trans hb.wv)
    rw [atab_eqR gs hy.a0 R τ a1]
    exact birthOp_supp_of gs.aop gs.pop (AsgIn.mono a1 hSW)

/-- **`StepConj` with two rules** agreeing on the near births. -/
theorem stepConj_ofR2 (R R' : PP.Reg) (hy : Hyp P P' Z Z' bs bs' x x' K)
    (hnv : bs.filter (fun c => decide (NearK Kv c)) = bs'.filter (fun c => decide (NearK Kv c)))
    (ev : I1RLDefs.LocIso Kv Z Z') (hv : I1RPVal.ValAgree ev) (gs : GuardSepR P Z bs x Kv)
    (gs' : GuardSepR P' Z' bs' x' Kv) (hb : BoxOK bs K W Kv)
    (horc : ∀ c ∈ bs, (clip L c.2.1).Nonempty → NearK Kv c →
      D'.U (clip L c.2.1) = D.U (clip L c.2.1)) :
    QLStep.StepConj (D := D) (D' := D') hy R R' :=
  stepConj_of_nearStepR (nearStep_ofR2 R R' hy hnv ev hv gs gs' hb horc)

end Two

open I1RLStep I1RLStepAux QULb in
/-- **One strong step of two runs with two rules, same births, same cells** (QULb's `stepLocR` with
`D' ≠ D`): `LocEq Kv` before the step gives `LocEq K` after it, from `StepSt2R` and the agreement of the
rules on the blocks of the births whose guard meets `Kv`. -/
theorem stepLocR2 {P : Params} {D D' : RS.Diag L} {Z Z' : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {x : FH.CC} (R R' : PP.Reg) {K Kv : Finset (Fin L)} (hK : K ⊆ Kv) (h : LocEq Kv Z Z')
    (i1 : I1RLRun.InterOK Z) (i2 : I1RLRun.InterOK Z') (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (hst : StepSt2R P P Z Z' bs bs x x K Kv)
    (horc : ∀ c ∈ bs, (clip L c.2.1).Nonempty → NearK Kv c →
      D'.U (clip L c.2.1) = D.U (clip L c.2.1)) :
    LocEq K (I1RLStepIso.Out P D Z bs x R) (I1RLStepIso.Out P D' Z' bs x R') := by
  obtain ⟨e, hv⟩ := h
  have hy : Hyp P P Z Z' bs bs x x K :=
    { ha := rfl, p2 := i1.1, p2' := i2.1, bb := i1.2, bb' := i2.2, near := rfl, a0 := ha0,
      a0' := ha0, cells := fun _ _ _ => Iff.rfl }
  obtain ⟨W, hW⟩ := hst.box
  have hc := stepConj_ofR2 (D := D) (D' := D') R R' hy rfl e hv hst.gs hst.gs' hW horc
  exact ⟨I1RLStepIso.stepIso (D := D) (D' := D') R R' hy (e.mono hK),
    QLStep.stepVal_of _ _ hy _ (QPRLV2.valAgree_mono hv hK) hst.osup hst.psup hc⟩

/-- **The pass of two completed states** `x`, `x'` (any primitives, any gates): from `LocEq K` before
the passes, `LocEq Km` after them. The first state's half is upstream's `QPLR.PassC` with the second
completed state in the place of the formal state (QL's `passVal_near` between the two formal passes); the
second state's half is its local Lemma G (`lg'`). -/
theorem passLoc2 {par : I1FRun.Params} {W : I1WRun.WPar} {K Km : Finset (Fin L)} {x x' : I1WRun.WSt L}
    (hKm : Km ⊆ K) (hp : QPLR.PassC par W K Km x x'.Y)
    (hlg' : LocEq Km (wPassC par W x') (I1JPass.gpassF W.P x'.Y)) (h : LocEq K x.Y x'.Y) :
    LocEq Km (wPassC par W x) (wPassC par W x') :=
  QPLR.locEq_trans (QPLR.passLoc hKm hp h) hlg'.symm

end QUGCeStep
