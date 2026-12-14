import imbrie.QAEncoderIntervals
import imbrie.QAEncoderFixed
import imbrie.QPBXTermsC
import imbrie.QPBXEncG

/-! The set of connector addresses, indexed by their actual roots in
the rotation encoder. No multiplicity is lost when the same atom is
reused in more than one shell. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset QPBXTC QPBXEncG

namespace QAEncoder.Launch
variable {L m : ℕ}

def addresses : CLEx L → Path → Finset Path
  | .opq _, _ => ∅
  | .un _ _ _ _ a, p => addresses a (p ++ [0])
  | .word _ _ _ _ a _ _ _ _ as, p =>
    addresses a (p ++ [0]) ∪ univ.biUnion fun i => addresses (as i) (p ++ [i.val+1])
  | .shell _ _ _ _ _ _ a _ _ _ _ _ as, p =>
    addresses a (p ++ [0,0]) ∪ univ.biUnion fun i =>
      insert (p ++ [i.val+1]) (addresses (as i) (p ++ [i.val+1]))

theorem descends : ∀ (a : CLEx L) (p q : Path), q ∈ addresses a p → ∃ i, p ++ [i] <+: q
  | .opq _, _, _, h => by cases h
  | .un _ _ _ _ a, p, q, h => by
    obtain ⟨_,hk⟩ := descends a (p ++ [0]) q h
    exact ⟨0,(List.prefix_append _ _).trans hk⟩
  | .word _ _ _ _ a _ _ _ _ as, p, q, h => by
    rw [addresses] at h
    rcases mem_union.mp h with h | h
    · obtain ⟨_,hk⟩ := descends a (p ++ [0]) q h
      exact ⟨0,(List.prefix_append _ _).trans hk⟩
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      obtain ⟨_,hk⟩ := descends (as i) _ q hi
      exact ⟨i.val+1,(List.prefix_append _ _).trans hk⟩
  | .shell _ _ _ _ _ _ a _ _ _ _ _ as, p, q, h => by
    rw [addresses] at h
    rcases mem_union.mp h with h | h
    · obtain ⟨_,hk⟩ := descends a (p ++ [0,0]) q h
      have he : p ++ [0] <+: p ++ [0,0] := ⟨[0],by simp [List.append_assoc]⟩
      exact ⟨0,he.trans ((List.prefix_append _ _).trans hk)⟩
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨_, List.prefix_refl _⟩
      · obtain ⟨_,hk⟩ := descends (as i) _ q hi
        exact ⟨i.val+1,(List.prefix_append _ _).trans hk⟩

private theorem precursor {q p : Path} {a : CLEx L} (h : q ∈ addresses a p) : p <+: q := by
  obtain ⟨_,hk⟩ := descends a p q h
  exact (List.prefix_append _ _).trans hk

private theorem precursor' {q p : Path} {a : CLEx L} (h : q ∈ insert p (addresses a p)) : p <+: q := by
  rcases mem_insert.mp h with rfl | h
  · exact List.prefix_refl _
  · exact precursor h

private theorem disj {p q : Path} {k l : ℕ} (h : k ≠ l)
    (hk : p ++ [k] <+: q) (hl : p ++ [l] <+: q) : False := by
  have he := (List.prefix_of_prefix_length_le hk hl (by simp)).eq_of_length (by simp)
  exact h (by simpa using he)

private theorem branch (pay : Path → ℕ) (p : Path) (A : Finset Path) (B : Fin m → Finset Path)
    (ha : ∀ q ∈ A, p ++ [0] <+: q) (hb : ∀ i q, q ∈ B i → p ++ [i.val+1] <+: q) :
    ∑ q ∈ A ∪ univ.biUnion B, pay q = (∑ q ∈ A, pay q) + ∑ i, ∑ q ∈ B i, pay q := by
  rw [sum_union,sum_biUnion]
  · intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro q hq hr
    exact disj (show i.val+1 ≠ j.val+1 from fun e => hij (Fin.ext (by omega)))
      (hb i q hq) (hb j q hr)
  · rw [disjoint_left]
    intro q hq hr
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    exact disj (show 0 ≠ i.val+1 from by omega) (ha q hq) (hb i q hi)

theorem word_sum (pay : Path → ℕ) (p : Path) (a : CLEx L) (as : Fin m → CLEx L)
    (cc S₀ z₀ z₀' S z z') :
    ∑ q ∈ addresses (.word cc S₀ z₀ z₀' a m S z z' as) p, pay q =
      (∑ q ∈ addresses a (p ++ [0]), pay q) +
      ∑ i, ∑ q ∈ addresses (as i) (p ++ [i.val+1]), pay q := by
  rw [addresses]
  exact branch pay p _ _ (fun _ h => precursor h) (fun _ _ h => precursor h)

theorem shell_sum (pay : Path → ℕ) (p : Path) (a : CLEx L) (as : Fin m → CLEx L)
    (σ cc κ S₀ z₀ z₀' nums S z z') :
    ∑ q ∈ addresses (.shell σ cc κ S₀ z₀ z₀' a m nums S z z' as) p, pay q =
      (∑ q ∈ addresses a (p ++ [0,0]), pay q) +
      ∑ i, (pay (p ++ [i.val+1]) + ∑ q ∈ addresses (as i) (p ++ [i.val+1]), pay q) := by
  rw [addresses]
  have he : p ++ [0] <+: p ++ [0,0] := ⟨[0],by simp [List.append_assoc]⟩
  rw [branch pay p _ _ (fun _ h => he.trans (precursor h)) (fun _ _ h => precursor' h)]
  congr 1
  refine sum_congr rfl fun i _ => sum_insert ?_
  intro h
  obtain ⟨k,hk⟩ := descends _ _ _ h
  have := hk.length_le
  simp at this

variable (root : QPBXT.LEx L) (cells : QPCodex.CellRule.Cells L) (g : QPBXEncF.Gd)

def jumpHull (p : Path) : Finset ℤ :=
  match atP root p with
  | some a => QREBGuide.hullI ((g.chI p \ QPCodex.CellRule.dropped (cells p) (QPBXEncF.usubF root) a) ∩ QPBXEncF.usubF a)
  | none => ∅

theorem jump_eq {p : Path} {a : QPBXT.LEx L} (h : atP root p = some a) :
    (jumpHull root cells g p).card = Trace.paidJump cells (QPBXEncF.usubF root) g p ∅ a := by
  simp only [jumpHull,h,Trace.paidJump,QPBXBitsGeo.img_empty,empty_union,QREBGuide.hullLen_eq_card]

theorem envelop : ∀ (a : CLEx L) (p : Path), atP root p = some a.toL → Ready a →
    ∀ q ∈ addresses a p, Inside root q (jumpHull root cells g q)
  | .opq _, _, _, _, _, h => by cases h
  | .un _ _ _ _ a, p, hp, h, q, hq => by
    apply envelop a (p ++ [0]) _ h q hq
    rw [atP_append _ _ _ _ hp, CLEx.toL,atP,atP_nil]
  | .word _ _ _ _ a _ _ _ _ as, p, hp, h, q, hq => by
    rw [addresses] at hq
    rcases mem_union.mp hq with he | he
    · apply envelop a _ _ h.1 q he
      rw [atP_append _ _ _ _ hp,CLEx.toL,atP,atP_nil]
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      apply envelop (as i) _ _ (h.2 i) q hi
      simp only [atP_append _ _ _ _ hp,CLEx.toL,atP,i.isLt,↓reduceDIte,atP_nil]
  | .shell _ _ _ _ _ _ a _ _ _ _ _ as, p, hp, h, q, hq => by
    rw [addresses] at hq
    rcases mem_union.mp hq with he | he
    · apply envelop a _ _ h.1 q he
      rw [atP_append _ _ _ _ hp,CLEx.toL,atP,atP,atP_nil]
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      have he' : atP root (p ++ [i.val+1]) = some (as i).toL := by
        simp only [atP_append _ _ _ _ hp,CLEx.toL,atP,i.isLt,↓reduceDIte,atP_nil]
      rcases mem_insert.mp hi with rfl | hi
      · refine ⟨_,he',(h.2 i).1,?_⟩
        simp only [jumpHull,he']
        exact hull_mono inter_subset_right
      · exact envelop (as i) _ he' (h.2 i).2 q hi

end QAEncoder.Launch
