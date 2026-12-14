import imbrie.QATestsPending

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}

/-- A single witness word can use either an ordinary or a pending
seed. No coefficient test is needed for either family. -/
theorem available_word {m : ℕ} {Q : PX.Params} (Y : GState L) (π : I1WPass.Prim Y.st)
    (hshort : ∀ {i}, i ∈ Weak.sel Q Y.st → i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    {I : Finset (Fin L)} {p : ℕ} {B : Finset (Fin Y.st.part.n)} (h : Available Y I p B)
    (i : Fin m → Y.st.ord.idx) (hi : ∀ j, i j ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    (hm : 1 ≤ m)
    (b : Fin m → ShellIx Y.st.aIdx) (hb : ∀ j, b j ∈ Weak.acc Q Y.st (i j))
    (hover : ∀ j, (Weak.tBook Y.st (i j) (b j) ∩ (B ∪
      (Finset.univ.filter fun d => d < j).biUnion fun d => Weak.tBook Y.st (i d) (b d))).Nonempty) :
    Available (FC.cpassC Q Y π (I1JPass.IsLongF Q Y.st)) I
      (p + ∑ j, Weak.tGrade Q Y.st (i j) (b j))
      (B ∪ Finset.univ.biUnion fun j => Weak.tBook Y.st (i j) (b j)) := by
  let lng := I1JPass.IsLongF Q Y.st
  rcases h with ⟨q,hg,hB,hl,hI⟩ | ⟨k,hg,hB⟩
  · let a : Fin m → FC.AccIx Q Y.st π lng := fun j => ⟨(i j,b j),Finset.mem_biUnion.mpr
      ⟨i j,hi j,Finset.mem_image.mpr ⟨b j,hb j,rfl⟩⟩⟩
    have hr : FC.RetK Q Y.st π lng (Y.st.pend.entry q).base a := by
      rw [hB]
      exact hover
    let w : FC.QWord Q Y.st π lng := ⟨m,⟨(q,a),hm,hr⟩⟩
    refine Or.inl ⟨Sum.inl (Sum.inr (Sum.inr (Sum.inr w))),?_,?_,hl,hI⟩
    · change FC.qGrade Q Y.st π lng w = _
      rw [← hg]
      rfl
    · change FC.qExt Q Y.st π lng w = _
      rw [← hB]
      rfl
  · rw [← hg,← hB]
    rw [← hB] at hover
    obtain ⟨w,hw,he⟩ := ord_exact_shells Y.st π k (fun h => hshort h) i hi hm b hb hover
    exact Or.inr ⟨w,hw,he⟩

/-- The ordinary and pending passes share a single word-extension
argument when the seed can be freely padded and all attached shells
have copies at no higher cost. -/
theorem extend_word {m : ℕ} {Q : PX.Params} (Y : GState L) (π : I1WPass.Prim Y.st)
    (hshort : ∀ {i}, i ∈ Weak.sel Q Y.st → i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st))
    {X : Partition L} {I : Finset (Fin L)} {p : ℕ} {B : Finset (Fin X.n)}
    {U : Fin m → Finset (Fin X.n)} {c : Fin m → ℕ}
    (h : ∀ d, p ≤ d → Available Y I d (X.rebook Y.st.part B)) (hm : 1 ≤ m)
    (hr : ∀ j, (U j ∩ (B ∪ (Finset.univ.filter fun l => l < j).biUnion U)).Nonempty)
    (hgen : ∀ j, ∃ i ∈ FC.short Q Y.st π (I1JPass.IsLongF Q Y.st),
      ∃ b ∈ Weak.acc Q Y.st i, Weak.tBook Y.st i b = X.rebook Y.st.part (U j) ∧
        Weak.tGrade Q Y.st i b ≤ c j)
    {d : ℕ} (hd : p + ∑ j, c j ≤ d) :
    Available (FC.cpassC Q Y π (I1JPass.IsLongF Q Y.st)) I d
      (X.rebook Y.st.part (B ∪ Finset.univ.biUnion U)) := by
  choose i hi b hb he hg using hgen
  let cost := ∑ j, Weak.tGrade Q Y.st (i j) (b j)
  have hcost : cost ≤ ∑ j, c j := Finset.sum_le_sum (fun j _ => hg j)
  have hret : ∀ j, (Weak.tBook Y.st (i j) (b j) ∩ (X.rebook Y.st.part B ∪
      (Finset.univ.filter fun l => l < j).biUnion fun l => Weak.tBook Y.st (i l) (b l))).Nonempty := by
    intro j
    simp only [he,← rebook_word]
    exact rebook_meet X Y.st.part (hr j)
  have ha := available_word Y π hshort (h (d-cost) (by omega)) i hi hm b hb hret
  have hc : d-cost + (∑ j, Weak.tGrade Q Y.st (i j) (b j)) = d := Nat.sub_add_cancel (by omega)
  simp only [hc,he] at ha
  rw [rebook_word]
  exact ha

end QATests
