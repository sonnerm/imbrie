import imbrie.GFRun

/-! # GFO1Aux · helpers for O1 (GF round) -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open ImbrieModel PX.PW PX.RS PX.FC

variable {L : ℕ}

theorem o1a_cpassC (P : Params) (hP : P.Valid) (Y : GState L) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) (hG : Y.st.GradedFinite) :
    (cpassC P Y π lng).st.GradedFinite := by
  intro p
  have hseed : ∀ q, Set.Finite {s : Seed P Y.st π lng | (Y.st.ord.entry s.1.1).grade ≤ q} := by
    intro q
    have hf : Set.Finite ({i | (Y.st.ord.entry i).grade ≤ q} ×ˢ (Set.univ : Set Weak.SeedKind)) :=
      (State.finite_grade_le Y.st hG q).prod (Set.toFinite _)
    refine (hf.preimage (f := fun s : Seed P Y.st π lng => s.1) Subtype.val_injective.injOn).subset ?_
    intro s hs
    exact ⟨hs, Set.mem_univ _⟩
  have hword : Set.Finite {w : Word P Y.st π lng | wGrade P Y.st π lng w = p} :=
    I1QWord.WordT.finite_grade (S := Seed P Y.st π lng) (A := AccIx P Y.st π lng)
      (K := fun s => sBook P Y.st π lng s) (tb := fun x => Weak.tBook Y.st x.1.1 x.1.2)
      (fun s => (Y.st.ord.entry s.1.1).grade) (fun x => Weak.tGrade P Y.st x.1.1 x.1.2)
      (fun x => PassAux.one_le_tGrade P π lng hP x) hseed p
  have hO : Set.Finite {w : OWord P Y.st π lng | wGrade P Y.st π lng w.1 = p} :=
    hword.preimage (f := fun w : OWord P Y.st π lng => w.1) Subtype.val_injective.injOn
  have hleft : Set.Finite {i : {i // i ∉ Weak.sel P Y.st} | (Y.st.ord.entry i.1).grade = p} :=
    (hG p).preimage (f := fun i : {i // i ∉ Weak.sel P Y.st} => i.1) Subtype.val_injective.injOn
  refine ((hleft.image Sum.inl).union (hO.image Sum.inr)).subset ?_
  rintro (i | w) hi
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨w, hi, rfl⟩


theorem o1_stepData (P : Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (h : Roster P Z) (hG : Z.st.GradedFinite) :
    (I1OpStep.stepData P D Z R' bs).out.st.GradedFinite := by
  intro p
  have h1 : Set.Finite (Sum.inl '' {i | (Z.st.ord.entry i).grade = p} :
      Set (I1OpStep.stepData P D Z R' bs).outSt.ord.idx) := (hG p).image _
  have h2 : Set.Finite {q : (I1OpStep.stepData P D Z R' bs).Rel | (Z.st.pend.entry q.1).grade = p} :=
    ((h.st.pendGF p).preimage Subtype.val_injective.injOn)
  refine (h1.union (h2.image Sum.inr)).subset ?_
  intro i hi
  rcases i with i | q
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨q, hi, rfl⟩

theorem o1b (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (hP : W.P.Valid) (hH : I1Geom.Adm W.par H)
    (hs : StartM W.P Y0 F0) (h0 : Y0.st.GradedFinite) (j : ℕ) :
    (wRunC par W D ω o Y0 F0 H j).Y.st.GradedFinite ∧
      (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.GradedFinite := by
  have hR := runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs
  have key : ∀ j, (wRunC par W D ω o Y0 F0 H j).Y.st.GradedFinite := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih =>
      exact o1_stepData W.P D _ _ _ (hR j).rosterZ (o1a_cpassC W.P hP _ _ _ ih)
  exact ⟨key j, o1a_cpassC W.P hP _ _ _ (key j)⟩

end PX.GF
