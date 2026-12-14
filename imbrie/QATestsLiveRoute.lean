import imbrie.QATestsLivePrim
import imbrie.QPRLT1

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.PW PX.RS QPRLT1

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j s t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {C θ0 β' : ℝ} {Kc : Count.Consts}


/-- A local trajectory. The two pass conventions differ on coefficients and
register bookkeeping, but satisfy this common contract. -/
structure LocalRoute (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : QPT1Price.RowKey) (D : Diag L) (u : QPT1Price.coords e → ℝ) where
  pre : ℕ → GState L
  prim : ∀ s, I1WPass.Prim (pre s).st
  reg : ℕ → PP.Reg
  start : pre 0 = FC.fstartY (F.Pr γ (ofBox e u)) (F.n γ) (maskL e r) (ofBox e u) 0 L (F.plus L)
  succ : ∀ s,
    let P := F.Pr γ (ofBox e u)
    let W := FC.cpassC P (pre s) (prim s) (I1JPass.IsLongF P (pre s).st)
    FH.stripW (pre (s+1)) = FH.stripW (I1OpStep.stepData P D W (reg s) (I1OpRun.birthsAt (decH r.1) s)).out
  live : ∀ s, LivePrim (F.Pr γ (ofBox e u)) (pre s).st (prim s)
  same : ∀ s, Nonempty (I1QRel.RIso (QUGCbStmt.runLD F par' γ L e r D u s).Y (pre s))


variable {D : Diag L} {u : QPT1Price.coords e → ℝ}

abbrev LocalRoute.post (R : LocalRoute F par' γ L e r D u) (s : ℕ) : GState L :=
  let P := F.Pr γ (ofBox e u)
  FC.cpassC P (R.pre s) (R.prim s) (I1JPass.IsLongF P (R.pre s).st)

abbrev LocalRoute.step (R : LocalRoute F par' γ L e r D u) (s : ℕ) : GData (R.post s) :=
  I1OpStep.stepData (F.Pr γ (ofBox e u)) D (R.post s) (R.reg s) (I1OpRun.birthsAt (decH r.1) s)

theorem route_next (R : LocalRoute F par' γ L e r D u) (s : ℕ) :
    (R.pre (s+1)).st = (R.step s).out.st :=
  by have h := congrArg GState.st (R.succ s); exact h

theorem route_part (R : LocalRoute F par' γ L e r D u) (s : ℕ) :
    (R.pre s).st.part = (QUGCbStmt.runLD F par' γ L e r D u s).Y.st.part := by
  obtain ⟨i⟩ := R.same s
  exact i.part_eq

theorem route_step_part (R : LocalRoute F par' γ L e r D u) (s : ℕ) :
    (R.step s).part = (QUGCbStmt.runLD F par' γ L e r D u (s+1)).Y.st.part :=
  (congrArg PX.State.part (route_next R s)).symm.trans (route_part R (s+1))

theorem route_clock (R : LocalRoute F par' γ L e r D u) (s : ℕ) :
    (R.pre s).st.k = s+1 := by
  obtain ⟨i⟩ := R.same s
  exact i.k_eq.trans (QUGCdPair.runLD_k D u s)

def completed_route (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : QPT1Price.RowKey) (D : Diag L) (u : QPT1Price.coords e → ℝ) : LocalRoute F par' γ L e r D u where
  pre s := (QUGCbStmt.runLD F par' γ L e r D u s).Y
  prim s := let X := QUGCbStmt.runLD F par' γ L e r D u s
            I1WTRun.compPrimT par' (F.Pr γ (ofBox e u)) X.F X.gt X.Y.st
  reg s := (QUGCbStmt.runLD F par' γ L e r D u (s+1)).F
  start := rfl
  succ _ := rfl
  live _ := live_prim _ _ _ _ _
  same _ := I1QRel.sameRoster_of_eq rfl

abbrev formalState (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : QPT1Price.RowKey) (D : Diag L) (u : QPT1Price.coords e → ℝ) (s : ℕ) : GState L :=
  QPLR.fZ (QPT1Def.WT F par' γ (ofBox e u)) D
    (FC.fstartY (F.Pr γ (ofBox e u)) (F.n γ) (maskL e r) (ofBox e u) 0 L (F.plus L)) I1Geom.reg0
    (decH r.1) s

def formal_route (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (par' : I1FRun.Params) (L : ℕ) (e : CD.Key)
    (r : QPT1Price.RowKey) (D : Diag L) (u : QPT1Price.coords e → ℝ) : LocalRoute F par' γ L e r D u where
  pre := formalState F par' γ L e r D u
  prim s := I1WPass.rulePrim (F.Pr γ (ofBox e u)) (formalState F par' γ L e r D u s).st
  reg s := (FH.fRegFrom (FH.FPar.ofReg (QPT1Def.WT F par' γ (ofBox e u)).par).a
    (FH.Reg.cc I1Geom.reg0) (decH r.1) (s+1)).toReg
  start := rfl
  succ := by
    intro s
    dsimp only
    rw [FC.cpassC_rulePrim]
    rfl
  live _ := live_rule _ _
  same s := (QULe.sameRoster_run (par := par') (W := QPT1Def.WT F par' γ (ofBox e u))
    (D := D) (ω := ofBox e u) (o := 0)
    (Y0 := FC.fstartY (F.Pr γ (ofBox e u)) (F.n γ) (maskL e r) (ofBox e u) 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := decH r.1) rfl (decH_sorted r.1)
    (PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e u) 0 hL.valid)
    (QULh.minv_start hL (ofBox e u) (maskL e r) (ofBox e u) 0 (F.plus L)).pendGF s).1

theorem formal_route_eq (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) (s : ℕ) :
    (formal_route hL par' L e r D u).post s = QUSur.formD F par' γ L e r D u s :=
  FC.cpassC_rulePrim _ _ _



end QATests
