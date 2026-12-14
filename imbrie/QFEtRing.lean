import imbrie.QFEtR5Frz
import imbrie.I1OpRun
import imbrie.QPT1Price
import imbrie.QUO2aRun
import imbrie.QPD8bRad
import imbrie.QPRLT1
import imbrie.QPT1Def
import imbrie.I1OpStep
import imbrie.SLPolar
import imbrie.QPRun

/-! # QFEtRing · `RingTC` from three local facts (worker et5-ring, round five)

New file. `RingLoc` states, at every birth of `T` of the ring-frozen copy at `y`, the three local facts
(BS), frame locality of the clock, support of the birth matrix; `ringTC_of_loc` derives
`QFEtR5Frz.RingTC` from them with `QFEtOff.tabIsCanon_Dfull`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS QPRun QPT1Def

namespace QFEtRing
open QPT1Price QPRLT1 ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QPD8b

/-- **The three local facts at the births of `T` of the ring-frozen copy at `y`** (clock `j`): (i) (BS),
(ii) frame locality of the clock, (iii) support of the birth matrix on the new cell, for every birth of `T`. -/
def RingLoc (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e)) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ j, j < jOf F.par e →
    I1VFrame.BirthSep (WT F par' γ (ofBox e (dil S u x))).P
        (FC.wPassC par' (WT F par' γ (ofBox e (dil S u x)))
          (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
            (fun _ _ => false) (dil S u x) j))
        (QUP3.regAt (WT F par' γ (ofBox e (dil S u x))) (birthsAt (decH r.1) j)
          (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
            (fun _ _ => false) (dil S u x) j))
        (birthsAt (decH r.1) j) ∧
    QFEtOff.FrmLoc
        (QUP3.regAt (WT F par' γ (ofBox e (dil S u x))) (birthsAt (decH r.1) j)
          (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
            (fun _ _ => false) (dil S u x) j))
        (birthsAt (decH r.1) j)
        (fun i => ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x) j
          ((birthsAt (decH r.1) j).get i)
          (FC.wPassC par' (WT F par' γ (ofBox e (dil S u x)))
            (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
              (fun _ _ => false) (dil S u x) j))) ∧
    ∀ τ : TIx L (birthsAt (decH r.1) j), T (j, (birthsAt (decH r.1) j).get τ.1) →
      MFI.SupportedOn
        ((sPart L (QUP3.regAt (WT F par' γ (ofBox e (dil S u x))) (birthsAt (decH r.1) j)
          (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
            (fun _ _ => false) (dil S u x) j))).cell
          (sCell (QUP3.regAt (WT F par' γ (ofBox e (dil S u x))) (birthsAt (decH r.1) j)
            (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
              (fun _ _ => false) (dil S u x) j)) (birthsAt (decH r.1) j) τ))
        (birthOp (WT F par' γ (ofBox e (dil S u x))).P
          (FC.wPassC par' (WT F par' γ (ofBox e (dil S u x)))
            (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
              (fun _ _ => false) (dil S u x) j)) (tC τ) (tB τ))

/-- **`RingTC` from the three local facts** [Lean, if built]: (TC) at the births of `T` of the ring-frozen copy,
at the table mode `modeOf T`. -/
theorem ringTC_of_loc {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    {T : Bix → Prop} {D : Set (coords e → ℝ)} {S : Finset (coords e)}
    (hD : F.D L = QPDFull.Dfull L) (h : RingLoc F par' γ L e r T D S) :
    QFEtR5Frz.RingTC F par' γ L e r T D S (QUO2aRun.modeOf T) := by
  intro x hx u hu hy j hj τ hτ
  obtain ⟨hs, hf, hX⟩ := h x hx u hu hy j hj
  have hT : T (j, (birthsAt (decH r.1) j).get τ.1) := by
    unfold QUO2aRun.modeOf at hτ
    exact of_decide_eq_true hτ
  have hH : I1WHerm.HermSt (FC.wPassC par' (WT F par' γ (ofBox e (dil S u x)))
      (runR F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
        (fun _ _ => false) (dil S u x) j)).st :=
    (QRRA.hermSt_wRunR_any
      (QUSup.herm_startStYm (WT F par' γ (ofBox e (dil S u x))).P (F.n γ) (maskL e r) (ofBox e (dil S u x)) 0 L
        (F.plus L)) j).2
  refine QFEtOff.tabIsCanon_Dfull _ _ _ _ _ hs hf τ (hX τ hT) hH ?_
  show ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x) j _ _ = _
  unfold ringFrz mixProv
  simp only [hT, ↓reduceIte]
  unfold ownAt ownProv
  rw [hD]
  rfl

end QFEtRing
