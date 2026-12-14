import imbrie.QAShellPaid
import imbrie.QAGaugeWindowReady
import imbrie.QAGaugeGateShell

/-! # Both pass estimates on the primitives of the two actual runs -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open PX PX.PW

namespace QAShell
variable {L j N : ℕ} {κ : Type} {W : ℝ} {S : Finset κ}
  {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {V K : Finset (Fin L)} {T : QUNv.TwoRun L}
  {P P' : Params} {Y Z : GState L}

theorem disjoint {F : PP.Reg} (h : I1TCover.RegDisj F) (gt : PP.Iv → ℝ × ℝ) :
    (I1WPrim.coreUnits (L := L) F gt).Pairwise (fun c c' => Disjoint c.1 c'.1) := by
  rw [I1WPrim.coreUnits,List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} ha => I1UBirth.disjoint_clip (L := L) ha) h

theorem in_range {gt : PP.Iv → ℝ × ℝ} (h : QFEcSplit.GateAll gt) (F : PP.Reg) :
    ∀ c ∈ I1WPrim.coreUnits (L := L) F gt, 0 ≤ c.2 ∧ c.2 ≤ 1 := by
  intro c hc
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hc
  exact h p.iv

variable {e : I1RLDefs.LocIso (QUNear.UL L) (T.rA j).Y (T.rB j).Y}

theorem pass (h : Tiny T.W.P.ε) (hP : T.W.P.Valid) (h4 : J4 T.W.P (T.rA j).Y.st)
    (hmeta : T.W.P = {QPConstEx.PT T.W.P.ε with rq := T.W.P.rq})
    (ok : T.OK N) (hj : j < N) (hrd : QAGauge.PairReady T j K V) (hb : I1RPShell.Book (T.rA j).Y)
    (hp : (T.rB j).Y.st.part = (T.rA j).Y.st.part)
    (hga : QFEcSplit.GateAll (T.rA j).gt) (hgb : QFEcSplit.GateAll (T.rB j).gt)
    (hw : 0 ≤ W) (hd : ∀ c, 0 ≤ dv c)
    (hr : ∀ a : QULocNF.AccN T.W.P (T.rA j).Y.st (QUNv.lF T.W.P (T.rA j).Y), QPConstEx.aT (j+1) ≤ ((T.rA j).Y.st.ord.entry a.1.1).grade ∧
        ((T.rA j).Y.st.ord.entry a.1.1).grade ≤ 2*QPConstEx.aT (j+1))
    (hs : Distances T.W.P (T.rA j).Y j S φ V)
    (hi : ∀ a, InPass T.W.P (T.rA j).Y V a → Input T.W.P T.W'.P (T.rA j).Y (T.rB j).Y e (QADual.reserve W T.W.P.ε j) S φ dv a)
    (hg : QAGauge.Triangle.GateShift T j V (QAGauge.Triangle.toll j * (QADual.reserve W T.W.P.ε (j+1)/4))
      (fun n => QADual.reserve W T.W.P.ε j * T.W.P.ε ^ (-(n:ℝ)/5)) S φ dv) :
    QAGauge.AbsMotion (QUNv.TwoRun.ctx ok j hj e) (T.πA j) (T.πB j) V
        (QADual.reserve W T.W.P.ε (j+1)/4) 157 (QAGauge.Triangle.toll j) S φ dv ∧
      Anchors (QUNv.TwoRun.ctx ok j hj e) (T.πA j) (T.πB j) V (QADual.reserve W T.W.P.ε j) S φ dv := by
  let C := QUNv.TwoRun.ctx ok j hj e
  refine paid C (T.πA j) (T.πB j) h hb hw hd hr hs (QAGauge.Triangle.gateShift T j)
    (fun _ => norm_nonneg _) ?_ hg.profile hg.anchored
  intro a hv
  exact observed C h hP h4 hmeta hrd.same hp _ (disjoint hrd.left.disj _) (in_range hga _)
    _ (disjoint hrd.right.disj _) (in_range hgb _) a ((QPConstEx.aT_pos _).trans_le (hr a).1) (hi a hv)

end QAShell
