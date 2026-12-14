import imbrie.QFEtR6Frz

/-! # QFEtFrmR · `RingLoc` from `RingAt` and `LocRunHyp` at the base points (worker et6-frmr, round six)

New file. Proves `QFEtR6Frz.RingLocOfAtStmt`: clauses (i) and (iii) of `RingLoc` are `RingAt`; the frame clause
(ii) at a birth of `T` is `I1VFrame.sRot_supp` at the ring copy's post-pass state, with `hK` from `RingAt`'s
clause (iii) and `hB` from (BL) of the own run at `x` transported by `QFEtOff.regC_point`; at a birth not in `T`
the rotation is the own rotation of `x`'s run and the same `sRot_supp` applies with both clauses of (BL) at `x`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPEvents QPObs QPT1Def

namespace QFEtFrmR
open QPT1Price QPRLT1 QPDR QPDRA QPDRAe QPRLK QPDRA2 ImbrieModel.SLPolar QUO2aRun QUO2a I1OpStep
  I1OpRun I1WRun QUCore QPD8b I1RLDefs QUNear QUNv QRD8 I1ZDefs I1QRel QRS4C I1YDefs

theorem ringLocOfAt : QFEtR6Frz.RingLocOfAtStmt := by
  intro F par' γ L e r T D S hloc hat x hx u hu hux j hj
  obtain ⟨hs, hX⟩ := hat x hx u hu hux j hj
  refine ⟨hs, ?_, hX⟩
  intro τ
  have hl := (QPD7.own_supp_loc F par' γ L e (r, ∅) x (hloc x hx) hj).2.2.1 τ
  have hreg := QFEtOff.regC_point F par' γ L e r (ownAt F γ L e x) 
    (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
    (fun _ _ => false) (fun _ _ => false) x (dil S u x) j
  rw [show QUP3.regAt (WT F par' γ (ofBox e (dil S u x))) (birthsAt (decH r.1) j)
      (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
        (fun _ _ => false) (dil S u x) j) =
      QPD7.Rj F par' γ L e (r, ∅) x j from hreg.symm]
  by_cases hT : T (j, (birthsAt (decH r.1) j).get τ.1)
  · have hK := hX τ hT
    rw [show QUP3.regAt (WT F par' γ (ofBox e (dil S u x))) (birthsAt (decH r.1) j)
      (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
        (fun _ _ => false) (dil S u x) j) =
      QPD7.Rj F par' γ L e (r, ∅) x j from hreg.symm] at hK
    unfold ringFrz mixProv
    simp only [hT, ↓reduceIte]
    unfold ownAt ownProv
    exact I1VFrame.sRot_supp (F.Pr γ (ofBox e (dil S u x))) (F.D L) _ hl.1 hK
  · unfold ringFrz mixProv
    simp only [hT, ↓reduceIte]
    unfold frzProv framesR framesW ownAt ownProv
    exact I1VFrame.sRot_supp (F.Pr γ (ofBox e x)) (F.D L) _ hl.1 hl.2

end QFEtFrmR
