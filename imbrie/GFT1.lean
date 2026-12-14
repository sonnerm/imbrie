import imbrie.GFDefs
import imbrie.FCHyp

/-!
# GFT1 · item T1 of the GF round: the canonical start is a metadata start
(statement copy of `GFStart.startM_fstartY`; imports the root's prerequisites only)
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open MBL ImbrieModel PX.PW PX.RP PX.FC
open Birth.Stage (Numerics)

private theorem startM_of_startInv {P : Params} {ω : Disorder} {o : ℤ} {par : PP.RegParams}
    {L : ℕ} {X : GState L} {R : PP.Reg}
    (hs : StartInv P ω o par X R) (hcc : I1OpStep.cc R = I1Geom.reg0) :
    StartM P (I1OpStep.strip X) I1Geom.reg0 := by
  have hG := hs.inv
  have hW := hG.wf
  have hP := hG.pend
  have hcells : R.cells = [] := congrArg PP.Reg.cells hcc
  refine ⟨hs.clock, rfl, ⟨fun c hc' => ?_, fun c hc' => ?_⟩,
    { st :=
      { ordAnc := fun i => (hW.j2.ord i).2.1
        ordBk := fun i => (hW.j2.ord i).2.2
        ordJ3 := hW.j3.ord
        ordPos := fun i => (hW.j0.ord i).2.1
        posBk := fun j p x α I0 hk => (hW.j2.pos j p x α I0 hk).2.2.1
        posJ3 := hW.j3.pos
        pendBk := fun q => (hW.j2.pend q).2.2.2
        pendGF := hG.hist.pendGF }
      p2 := ⟨hP.p2.ival, hP.p2.sub, hP.p2.anchor⟩
      p3 := ⟨hP.p3.npos, hP.p3.grade, hP.p3.reach⟩ }⟩
  · obtain ⟨d, hd, -⟩ := hs.rinv.part.stored c hc'
    rw [hcells] at hd
    exact absurd hd List.not_mem_nil
  · obtain ⟨i, e, -⟩ := hs.rinv.part.free c hc'
    exact ⟨i, e, fun _ hd => absurd hd List.not_mem_nil⟩

theorem gfT1_start {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
    (h : HypY P par n C ω) (o : ℤ) (L : ℕ) (plus : Config L) :
    StartM P (fstartY P n (SB.mask n ω) ω o L plus) I1Geom.reg0 := by
  rw [← strip_startY P n ω o L par plus]
  exact startM_of_startInv (startY_inv_of h o L plus) (I1OpStart.cc_startReg P n ω o L par)

end PX.GF
