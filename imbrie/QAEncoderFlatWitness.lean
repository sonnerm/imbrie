import imbrie.QAEncoderFlat
import imbrie.QAEncoderWitness

/-! # Transferring a physical history to its packed description

Every retained node keeps its chosen order and side. Hidden rotations
have a single replacement header recording their net change. The
header of any child with a tracked slot is unchanged.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Flat
open Thread
variable {L : ℕ}

def Copies : QPBXTC.CLEx L → QPBXEncF.Gd → QPBXEncF.Gd → Prop
  | .opq _, _, _ => True
  | .un _ _ _ _ a, g, g' =>
    QPBXEncF.usubF a.toL ≠ ∅ → Copies a (child g 0) (child g' 0)
  | .word _ _ _ _ a _ _ _ _ as, g, g' =>
    Copies a (child g 0) (child g' 0) ∧ ∀ i,
      (QPBXEncF.usubF (as i).toL ≠ ∅ → g.chI [i.val+1] = g'.chI [i.val+1]) ∧
      Copies (as i) (child g (i.val+1)) (child g' (i.val+1))
  | .shell _ _ _ _ _ _ a _ _ _ _ _ as, g, g' =>
    Copies a (child (child g 0) 0) (child (child g' 0) 0) ∧ ∀ i,
      (QPBXEncF.usubF (as i).toL ≠ ∅ → g.chI [i.val+1] = g'.chI [i.val+1]) ∧
      Copies (as i) (child g (i.val+1)) (child g' (i.val+1))

private def graft (g : QPBXEncF.Gd) (f : ℕ → QPBXEncF.Gd) : QPBXEncF.Gd where
  side := fun p => match p with | [] => g.side [] | i :: q => (f i).side q
  ori := fun p => match p with | [] => g.ori [] | i :: q => (f i).ori q
  chI := fun p => match p with | [] => g.chI [] | i :: q => (f i).chI q
  chO := fun p => match p with | [] => g.chO [] | i :: q => (f i).chO q

private def replace {m : ℕ} (g a : QPBXEncF.Gd) (f : Fin m → QPBXEncF.Gd) : ℕ → QPBXEncF.Gd
  | 0 => a
  | i+1 => if h : i < m then f ⟨i,h⟩ else child g (i+1)

private theorem replace_succ {m : ℕ} (g a : QPBXEncF.Gd) (f : Fin m → QPBXEncF.Gd) (i : Fin m) :
    replace g a f (i.val+1) = f i := by simp only [replace, i.isLt, ↓reduceDIte, Fin.eta]

private theorem replace_sides {m : ℕ} {g a : QPBXEncF.Gd} {f : Fin m → QPBXEncF.Gd}
    (h₀ : a.side [] = g.side [0]) (hf : ∀ i, (f i).side [] = g.side [i.val+1]) :
    (fun i => (replace g a f i).side []) = (fun i => g.side [i]) := by
  funext i
  cases i with
  | zero => exact h₀
  | succ i =>
    by_cases hi : i < m
    · simpa only [replace, hi, ↓reduceDIte] using hf ⟨i,hi⟩
    · simp only [replace, hi, ↓reduceDIte, child]



private theorem original {a : QPBXTC.CLEx L} {o : Bool} {u v : Config L} {J : Finset ℤ} {g : QPBXEncF.Gd}
    (h : Witness a o J g u v) : oriented o (Entry (slim a).lEvalC) u v := by
  rw [value]; exact h.entry

private theorem relabel {a : QPBXTC.CLEx L} {o : Bool} {u v : Config L} {J : Finset ℤ} {g : QPBXEncF.Gd}
    {S z z'} (h : Witness a o J g u v) (hs : oriented o (Slot S z z' (Path a)) u v) :
    oriented o (Slot S z z' (Path (slim a))) u v := by
  cases o <;> exact ⟨hs.1,hs.2.1,path _ _ _ (original h)⟩

def Transfer (a : QPBXTC.CLEx L) (o : Bool) (J : Finset ℤ) (g : QPBXEncF.Gd) (u v : Config L) : Prop :=
  ∃ g' : QPBXEncF.Gd, g'.side [] = g.side [] ∧ (QPBXEncF.usubF a.toL ≠ ∅ → g.chI [] = g'.chI []) ∧
    Copies a g g' ∧ Witness (slim a) o J g' u v

private theorem unary {k : QPBXT.UKind L} {S z z'} {a : QPBXTC.CLEx L} {o : Bool} {u v : Config L}
    {J : Finset ℤ} {g : QPBXEncF.Gd} (h : Witness (.un k S z z' a) o J g u v)
    (ih : ∀ x y, Witness a (g.ori []) ∅ (child g 0) x y →
      Transfer a (g.ori []) ∅ (child g 0) x y) :
    Transfer (.un k S z z' a) o J g u v := by
  have he := original h
  rcases cases_node k S z z' a with hb | ⟨_,rfl,hq,hb⟩
  · obtain ⟨_,x,y,hk,hs,hw⟩ := h
    obtain ⟨f,_,_,hc,hh⟩ := ih x y hw
    refine ⟨graft g (fun _ => f),rfl,fun _ => rfl,fun _ => hc,?_⟩
    rw [hb] at he ⊢
    exact ⟨he,x,y,hk,relabel hw hs,hh⟩
  · let g' : QPBXEncF.Gd := { g with chI := fun _ => changeSet u v }
    refine ⟨g',rfl,?_,fun hn => (hn (quiet_empty hq)).elim,?_⟩
    · intro hn; exact (hn (by rw [QPBXTC.CLEx.toL,QPBXEncF.usubF,QPBXBitsGeo.img_empty,empty_union,quiet_empty hq])).elim
    · rw [hb] at he ⊢
      exact ⟨he,rfl⟩

private theorem transfer_word {c S₀ z₀ z₀' n S z z'} {a : QPBXTC.CLEx L} {as : Fin n → QPBXTC.CLEx L}
    {o : Bool} {u v : Config L} {J : Finset ℤ} {g : QPBXEncF.Gd}
    (h : Witness (.word c S₀ z₀ z₀' a n S z z' as) o J g u v)
    (ih : ∀ x y, Witness a o ∅ (child g 0) x y → Transfer a o ∅ (child g 0) x y)
    (ik : ∀ i x y, Witness (as i) o ∅ (child g (i.val+1)) x y →
      Transfer (as i) o ∅ (child g (i.val+1)) x y) :
    Transfer (.word c S₀ z₀ z₀' a n S z z' as) o J g u v := by
  have he := original h
  obtain ⟨_,hj,b,d,hh,ha,hk⟩ := h
  obtain ⟨r,hr,_,hc,hw⟩ := ih _ _ ha
  choose f hf ht hi hp using fun i => ik i _ _ (hk i)
  refine ⟨graft g (replace g r f),rfl,fun _ => rfl,⟨hc,?_⟩,?_⟩
  · intro i
    change (_ → _ = (replace g r f (i.val+1)).chI []) ∧ Copies _ _ (replace g r f (i.val+1))
    rw [replace_succ]; exact ⟨ht i,hi i⟩
  · refine ⟨he,hj,b,d,?_,hw,?_⟩
    · have hs : (fun i => (graft g (replace g r f)).side [i]) = (fun i => g.side [i]) :=
        replace_sides hr hf
      rw [hs]
      refine ⟨?_,hh.before,hh.after⟩
      intro i hmem
      have hu := hh.step i hmem
      cases i using Fin.cases with
      | zero => exact relabel ha hu
      | succ k => exact relabel (hk k) hu
    · intro i
      change Witness _ _ _ (replace g r f (i.val+1)) _ _
      rw [replace_succ]; exact hp i

private theorem transfer_shell {σ c κ S₀ z₀ z₀' n nums S z z'} {a : QPBXTC.CLEx L} {as : Fin n → QPBXTC.CLEx L}
    {o : Bool} {u v : Config L} {J : Finset ℤ} {g : QPBXEncF.Gd}
    (h : Witness (.shell σ c κ S₀ z₀ z₀' a n nums S z z' as) o J g u v)
    (ih : ∀ b, Witness a b ∅ (child (child g 0) 0) u v → Transfer a b ∅ (child (child g 0) 0) u v)
    (ik : ∀ i x K, Witness (as i) false K (child g (i.val+1)) x x →
      Transfer (as i) false K (child g (i.val+1)) x x) :
    Transfer (.shell σ c κ S₀ z₀ z₀' a n nums S z z' as) o J g u v := by
  have he := original h
  obtain ⟨_,hj,h₀,ha,hk⟩ := h
  obtain ⟨r,_,_,hc,hw⟩ := ih _ ha
  choose q hq ho hd using hk
  choose f hf ht hi hp using fun i => ik i _ _ (hd i)
  let base := graft (child g 0) (fun _ => r)
  let gs := replace g base f
  refine ⟨graft g gs,rfl,fun _ => rfl,⟨hc,?_⟩,he,hj,relabel ha h₀,hw,?_⟩
  · intro i
    change (_ → _ = (gs (i.val+1)).chI []) ∧ Copies _ _ (gs (i.val+1))
    unfold gs
    rw [replace_succ]; exact ⟨ht i,hi i⟩
  · intro i
    refine ⟨q i,hq i,?_⟩
    change (let x := if (gs (i.val+1)).side [] then u else v
            let y := (q i).2 x
            Slot (S i) (z i) (z' i) (Path (slim (as i))) y y ∧
            Witness (slim (as i)) false (changeSet x y) (gs (i.val+1)) y y)
    unfold gs
    rw [replace_succ,hf]
    exact ⟨relabel (hd i) (ho i),hp i⟩

theorem transfer : ∀ (a : QPBXTC.CLEx L) (o : Bool) (J : Finset ℤ) (g : QPBXEncF.Gd) (u v : Config L),
    Witness a o J g u v → Transfer a o J g u v
  | .opq _, _, _, g, _, _, h => ⟨g,rfl,fun _ => rfl,trivial,h⟩
  | .un _ _ _ _ a, _, _, _, _, _, h => unary h (transfer a _ _ _)
  | .word _ _ _ _ a _ _ _ _ as, _, _, _, _, _, h =>
    transfer_word h (transfer a _ _ _) (fun i => transfer (as i) _ _ _)
  | .shell _ _ _ _ _ _ a _ _ _ _ _ as, _, _, _, _, _, h =>
    transfer_shell h (fun b => transfer a b _ _ _ _) (fun i x K => transfer (as i) _ K _ x x)

end QAEncoder.Flat
