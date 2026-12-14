import imbrie.QAEncoderGuide
import imbrie.QPBXEncF
import imbrie.QPBXTermsC

/-! # A guide following actual nonzero matrix entries at all depths

A nonvanishing product expansion can have cancellations at an internal
node. To retain support information there, first factor just one level,
keeping each child's evaluated operator as a single leaf. Then replace
each leaf by a guide for that particular nonzero entry. All choices of
sides and all diagonal reading points are preserved under replacement.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL QPBXTC QPBXEncF

namespace QAEncoder.Thread
variable {L : ℕ}

/-- The endpoints at each node are nonzero entries of the labelled node
itself. The configuration at an enclosing slot can be read in reverse. -/
def Witness : CLEx L → Bool → Finset ℤ → Gd → Config L → Config L → Prop
  | .opq e, o, _, g, u, v => oriented o (Entry (CEx.ceval e)) u v ∧ g.chI [] = changeSet u v
  | a'@(.un k S z z' a), o, J, g, u, v =>
    oriented o (Entry a'.lEvalC) u v ∧
    ∃ x y, Unary k J o u v x y (g.ori []) (g.chI []) (g.chO []) ∧
      oriented (g.ori []) (Slot S z z' (Path a)) x y ∧
      Witness a (g.ori []) ∅ (child g 0) x y
  | a'@(.word _ S₀ z₀ z₀' a m S z z' as), o, J, g, u, v =>
    let R : Fin (m+1) → Route L := Fin.cases (oriented o (Slot S₀ z₀ z₀' (Path a)))
      (fun i => oriented o (Slot (S i) (z i) (z' i) (Path (as i))))
    oriented o (Entry a'.lEvalC) u v ∧
    g.chI [] = J ∧ ∃ c d, History R univ u v (fun i => g.side [i]) c d ∧
      Witness a o ∅ (child g 0) (c 0) (d 0) ∧
      ∀ i, Witness (as i) o ∅ (child g (i.val+1)) (c i.succ) (d i.succ)
  | a'@(.shell _ _ _ S₀ z₀ z₀' a _ nums S z z' as), o, J, g, u, v =>
    let b := g.ori [0]
    oriented o (Entry a'.lEvalC) u v ∧
    g.chI [] = J ∧ oriented b (Slot S₀ z₀ z₀' (Path a)) u v ∧
      Witness a b ∅ (child (child g 0) 0) u v ∧
      ∀ i, ∃ q ∈ nums i,
        let x := if g.side [i.val+1] then u else v
        let y := q.2 x
        Slot (S i) (z i) (z' i) (Path (as i)) y y ∧
          Witness (as i) false (changeSet x y) (child g (i.val+1)) y y

theorem Witness.entry {a : CLEx L} {o : Bool} {J : Finset ℤ} {g : Gd} {u v : Config L}
    (h : Witness a o J g u v) : oriented o (Entry a.lEvalC) u v := by
  cases a <;> exact h.1

theorem Witness.program : ∀ {a : CLEx L} {o : Bool} {J : Finset ℤ} {g : Gd} {u v : Config L},
    Witness a o J g u v → Program a o J g u v
  | .opq _, _, _, _, _, _, h => h
  | .un .., _, _, _, _, _, h => by
    obtain ⟨_,x,y,hk,hs,h⟩ := h
    exact ⟨x,y,hk,hs,Witness.program h⟩
  | .word .., _, _, _, _, _, h => by
    obtain ⟨_,hi,c,d,hh,ha,hk⟩ := h
    exact ⟨hi,c,d,hh,Witness.program ha,fun i => Witness.program (hk i)⟩
  | .shell .., _, _, _, _, _, h => by
    obtain ⟨_,hi,hs,ha,hk⟩ := h
    refine ⟨hi,hs,Witness.program ha,fun i => ?_⟩
    obtain ⟨q,hq,hw,hh⟩ := hk i
    exact ⟨q,hq,hw,Witness.program hh⟩

private def packed (a : CLEx L) : CLEx L := .opq (.leaf .start a.lEvalC)

private def oneLevel : CLEx L → CLEx L
  | .opq e => .opq e
  | .un k S z z' a => .un k S z z' (packed a)
  | .word cc S₀ z₀ z₀' a m S z z' as =>
    .word cc S₀ z₀ z₀' (packed a) m S z z' (fun i => packed (as i))
  | .shell σ cc κ S₀ z₀ z₀' a m nums S z z' as =>
    .shell σ cc κ S₀ z₀ z₀' (packed a) m nums S z z' (fun i => packed (as i))

private theorem one_step (a : CLEx L) (o : Bool) (u v : Config L)
    (h : oriented o (Entry a.lEvalC) u v) (J : Finset ℤ) (s : Bool) :
    ∃ g, g.side [] = s ∧ Program (oneLevel a) o J g u v := by
  have he : (oneLevel a).lEvalC = a.lEvalC := by cases a <;> rfl
  rw [← he] at h
  apply compile_path
  cases o with
  | false => exact path _ u v h
  | true => exact path _ v u h

private theorem unpack {a : CLEx L} {S : Finset (Fin L)} {z z' u v : Config L} {o : Bool}
    (h : oriented o (Slot S z z' (Path (packed a))) u v) :
    oriented o (Entry a.lEvalC) u v ∧ oriented o (Slot S z z' (Path a)) u v := by
  cases o <;> exact ⟨h.2.2,h.1,h.2.1,path a _ _ h.2.2⟩

private def graft (g : Gd) (f : ℕ → Gd) : Gd where
  side := fun p => match p with | [] => g.side [] | i :: q => (f i).side q
  ori := fun p => match p with | [] => g.ori [] | i :: q => (f i).ori q
  chI := fun p => match p with | [] => g.chI [] | i :: q => (f i).chI q
  chO := fun p => match p with | [] => g.chO [] | i :: q => (f i).chO q

private def replace {m : ℕ} (g a : Gd) (f : Fin m → Gd) : ℕ → Gd
  | 0 => a
  | i+1 => if h : i < m then f ⟨i,h⟩ else child g (i+1)

private theorem replace_succ {m : ℕ} (g a : Gd) (f : Fin m → Gd) (i : Fin m) :
    replace g a f (i.val+1) = f i := by simp [replace]

private theorem replace_sides {m : ℕ} {g a : Gd} {f : Fin m → Gd}
    (h₀ : a.side [] = g.side [0]) (hf : ∀ i, (f i).side [] = g.side [i.val+1]) :
    (fun i => (replace g a f i).side []) = (fun i => g.side [i]) := by
  funext i
  cases i with
  | zero => exact h₀
  | succ i =>
    by_cases hi : i < m
    · simpa [replace,hi] using hf ⟨i,hi⟩
    · simp [replace,hi,child]

theorem witness_entry : ∀ (a : CLEx L) (o : Bool) (u v : Config L),
    oriented o (Entry a.lEvalC) u v → ∀ (J : Finset ℤ) (s : Bool),
      ∃ g : Gd, g.side [] = s ∧ Witness a o J g u v
  | .opq e, o, u, v, h, J, s => one_step (.opq e) o u v h J s
  | .un k S z z' a, o, u, v, h, J, s => by
    obtain ⟨g,hs,x,y,hk,ht,_⟩ := one_step (.un k S z z' a) o u v h J s
    obtain ⟨ha,hh⟩ := unpack ht
    obtain ⟨f,_,hf⟩ := witness_entry a _ _ _ ha ∅ false
    exact ⟨graft g (fun _ => f),hs,h,x,y,hk,hh,hf⟩
  | .word cc S₀ z₀ z₀' a m S z z' as, o, u, v, h, J, s => by
    obtain ⟨g,hs,hj,b,d,hh,_⟩ := one_step (.word cc S₀ z₀ z₀' a m S z z' as) o u v h J s
    have h₀ : oriented o (Slot S₀ z₀ z₀' (Path (packed a))) (b 0) (d 0) := hh.step 0 (mem_univ _)
    have hi (i : Fin m) :
        oriented o (Slot (S i) (z i) (z' i) (Path (packed (as i)))) (b i.succ) (d i.succ) :=
      hh.step i.succ (mem_univ _)
    obtain ⟨a',ha',hw⟩ := witness_entry a o _ _ (unpack h₀).1 ∅ (g.side [0])
    choose f hf ht using fun i : Fin m =>
      witness_entry (as i) o _ _ (unpack (hi i)).1 ∅ (g.side [i.val+1])
    refine ⟨graft g (replace g a' f),hs,h,hj,b,d,?_,hw,?_⟩
    · change History _ univ u v (fun i => (replace g a' f i).side []) b d
      rw [replace_sides ha' hf]
      refine ⟨?_,hh.before,hh.after⟩
      intro i _
      cases i using Fin.cases with
      | zero => exact (unpack h₀).2
      | succ i => exact (unpack (hi i)).2
    · intro i
      change Witness _ _ _ (replace g a' f (i.val+1)) _ _
      rw [replace_succ]
      exact ht i
  | .shell σ cc κ S₀ z₀ z₀' a m nums S z z' as, o, u, v, h, J, s => by
    obtain ⟨g,hs,hj,h₀,_,hi⟩ := one_step (.shell σ cc κ S₀ z₀ z₀' a m nums S z z' as) o u v h J s
    obtain ⟨a',_,ha'⟩ := witness_entry a _ _ _ (unpack h₀).1 ∅ false
    choose q hq ht using hi
    let x (i : Fin m) := if g.side [i.val+1] then u else v
    let y (i : Fin m) := (q i).2 (x i)
    have hy (i : Fin m) :
        oriented false (Slot (S i) (z i) (z' i) (Path (packed (as i)))) (y i) (y i) := (ht i).1
    choose f hf hw using fun i : Fin m =>
      witness_entry (as i) false _ _ (unpack (hy i)).1 (changeSet (x i) (y i)) (g.side [i.val+1])
    let base := graft (child g 0) (fun _ => a')
    let gs := replace g base f
    refine ⟨graft g gs,hs,h,hj,(unpack h₀).2,ha',fun i => ⟨q i,hq i,?_⟩⟩
    change (let t := if (gs (i.val+1)).side [] then u else v
            let z₁ := (q i).2 t
            Slot (S i) (z i) (z' i) (Path (as i)) z₁ z₁ ∧
            Witness (as i) false (changeSet t z₁) (gs (i.val+1)) z₁ z₁)
    unfold gs
    rw [replace_succ, hf]
    exact ⟨(unpack (hy i)).2, hw i⟩

theorem witness {a : CLEx L} (h : a.lEvalC ≠ 0) :
    ∃ u v g, Witness a false ∅ g u v := by
  obtain ⟨u,v,he⟩ : ∃ u v, a.lEvalC u v ≠ 0 := by
    by_contra! hn
    exact h (Matrix.ext hn)
  obtain ⟨g,_,hg⟩ := witness_entry a false u v he ∅ false
  exact ⟨u,v,g,hg⟩

end QAEncoder.Thread
