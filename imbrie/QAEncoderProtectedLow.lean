import imbrie.QUNvNF

/-! # Low pending records assigned after a selected core

Every pending arrival of lower grade than the selected scale is the
carry of a record present just after the selection. Its base only grows,
so its original base already missed the protected sites.
-/

set_option autoImplicit false
noncomputable section
open PX PX.PW

namespace QAProtected

section Local
variable {L : ℕ} {Y : GState L} {P : Params} {m : ℕ}

theorem first_letter {n : ℕ} {S A : Type} {K : S → Finset (Fin n)}
    {tb : A → Finset (Fin n)} (sg : S → ℕ) (tg : A → ℕ) (h : ∀ a, m ≤ tg a)
    (w : I1QWord.WordT S A K tb) : m ≤ I1QWord.WordT.grade sg tg w := by
  let i : Fin w.1 := ⟨0,w.2.2.1⟩
  unfold I1QWord.WordT.grade
  refine (h (w.2.1.2 i)).trans (le_add_left ?_)
  exact Finset.single_le_sum (f := fun j => tg (w.2.1.2 j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem letters_min (hP : P.Valid) (hm : m ≤ P.ashell Y.st.k)
    (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) : m ≤ QULocNF.tgN P Y.st (QUNv.lF P Y) a := by
  have hs := WeakA.mem_selSet_of_mem_sel P
    (I1JNat.mem_short_sel P Y.st (QUNv.lF P Y) (I1JNat.acc_short P Y.st (QUNv.lF P Y) a))
  exact hm.trans ((Weak.ashell_le_reset' P Y.st hP hs.1).trans (Weak.reset_le_tGrade P Y.st _ _))

def Earlier (Y : GState L) (p : ℕ) (U : Finset (Fin L)) :=
  ∃ q : Y.st.pend.idx, (Y.st.pend.entry q).grade = p ∧
    Y.st.part.phys (Y.st.pend.entry q).base ⊆ U

theorem Earlier.widen {p : ℕ} {U V : Finset (Fin L)} (h : Earlier Y p U) (hu : U ⊆ V) :
    Earlier Y p V := by
  obtain ⟨q,hq,hb⟩ := h
  exact ⟨q,hq,hb.trans hu⟩

theorem low_pass (hP : P.Valid) (hm : m ≤ P.ashell Y.st.k)
    (ho : ∀ i, m ≤ (Y.st.ord.entry i).grade) (π : I1WPass.Prim Y.st) :
    let Z := FC.cpassC P Y π (QUNv.lF P Y)
    ∀ q : Z.st.pend.idx, (Z.st.pend.entry q).grade < m →
      Earlier Y (Z.st.pend.entry q).grade (Z.st.part.phys (Z.st.pend.entry q).base) := by
  dsimp only
  intro q hq
  rw [QULocNF.grade_pendE] at hq
  rw [QULocNF.grade_pendE,QULocNF.base_pendE]
  generalize QULocNF.pendE P Y (QUNv.lF P Y) π q = v at hq ⊢
  rcases v with ((q|i|w)|w)
  · exact ⟨q,rfl,Finset.Subset.refl _⟩
  · exact False.elim ((Nat.not_lt_of_ge (ho i.1)) hq)
  · exact False.elim ((Nat.not_lt_of_ge
      (first_letter (fun q : Y.st.pend.idx => (Y.st.pend.entry q).grade) _
        (letters_min hP hm) w)) hq)
  · exact False.elim ((Nat.not_lt_of_ge
      (first_letter (fun i : QULocNF.SelN P Y.st => (Y.st.ord.entry i.1).grade) _
        (letters_min hP hm) w)) hq)

theorem low_step (g : GData Y) (cn : g.tIdx → Bool) (q : (QUO2aRun.outR g cn).st.pend.idx) :
    Earlier Y ((QUO2aRun.outR g cn).st.pend.entry q).grade
      ((QUO2aRun.outR g cn).st.part.phys ((QUO2aRun.outR g cn).st.pend.entry q).base) :=
  ⟨q.1,rfl,Y.st.part.phys_subset_rebook g.part (Y.st.pend.entry q.1).base⟩

end Local

theorem floor_shell (j : ℕ) : QPConstEx.aT j ≤ QPConstEx.ashT (j+1) := by
  have h : (QPConstEx.aT j : ℝ) ≤ QPConstEx.ashT (j+1) := by
    linarith [(QPConstEx.aT_ratio j).1,QPConstEx.ashT_ge (j+1),
      Nat.cast_nonneg (α := ℝ) (QPConstEx.aT j)]
  exact_mod_cast h

end QAProtected
