import imbrie.QAEncoderCarrier

/-! # A single ideal trace for an entire physical term

Every ideal read coincides with the actual labelled configuration. The
first-pass window therefore decomposes exactly as fixed charges plus
reads of the initial discrepancy and omitted rotation changes.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Trace
variable {L : ℕ}

private theorem plus_eq (p : Config L) (k : QPBXT.UKind L) : QPBXT.slotPlus (fun _ => p) k = p := by
  cases k <;> rfl

theorem program_local (cells : QPCodex.CellRule.Cells L) (p : Config L) (U : Finset ℤ)
    (g : QPBXEncF.Gd) :
    ∀ (a : QPBXTC.CLEx L) (pos : List ℕ) (o : Bool) (J : Finset ℤ) (u v : Config L),
      Thread.Slots a → Thread.Program a o J (focus g pos) u v → QPBXEncF.usubF a.toL ⊆ U →
      Local cells p U g a.toL pos u v
  | QPBXTC.CLEx.opq e, pos, o, J, u, v, _, h, _ => by
    intro c
    have hc : g.chI pos = Thread.changeSet u v := by
      simpa only [focus, List.append_nil] using h.2
    rw [QPBXTC.CLEx.toL, code, hc]
    exact realizes_leaf (T := QPBXTC.CEx.ceval e) (o := o) h.1
  | QPBXTC.CLEx.un k S z z' a, pos, o, J, u, v, hs, h, hu => by
    obtain ⟨x,y,hk,ht,hp⟩ := h
    rw [focus_child] at hp
    have hadd : QPBXT.img S ∪ QPBXEncF.usubF a.toL ⊆ U := hu
    have ih := program_local cells p U g a (pos ++ [0]) _ _ x y hs.2 hp
      (subset_union_right.trans hadd)
    simp only [focus, List.append_nil] at hk ht
    intro c
    rw [QPBXTC.CLEx.toL, code, plus_eq]
    exact realizes_unary hk _ _ (realizes_slot ht (ih _) (subset_union_left.trans hadd)) hu
  | QPBXTC.CLEx.word cc S₀ z₀ z₀' a m S z z' as, pos, o, J, u, v, hs, h, hu => by
    obtain ⟨rfl,hs₀,hss⟩ := hs
    obtain ⟨_,b,d,hh,hp,hk⟩ := h
    rw [focus_child] at hp
    have ih := program_local cells p U g a (pos ++ [0]) _ _ _ _ hs₀ hp
      (fun _ hx => hu (mem_union_left _ (mem_union_right _ hx)))
    refine word_local cc z₀ z₀' a.toL S z z' (fun i => (as i).toL) hh hu ih ?_ ?_ ?_
    · intro i c
      have hpi := hk i
      rw [focus_child] at hpi
      have hsub : QPBXEncF.usubF (as i).toL ⊆ U := fun _ hx =>
        hu (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ hx⟩))
      have hi := program_local cells p U g (as i) _ _ _ _ _ (hss i).2.2 hpi hsub
      rw [(hss i).1]
      exact empty_wordFactor _ _ c (hss i).2.1 hpi hi
    · intro x hx hn
      exact outside (a := a) (S := ∅) (z := z₀) (z' := z₀') (o := o) hx
        (hh.step 0 (mem_univ _)) hn
    · intro i x hx hn
      exact outside (a := as i) (S := S i) (z := z i) (z' := z' i) (o := o) hx
        (hh.step i.succ (mem_univ _)) hn
  | QPBXTC.CLEx.shell σ cc κ S₀ z₀ z₀' a m nums S z z' as, pos, o, J, u, v, hs, h, hu => by
    obtain ⟨_,ha,hp,hk⟩ := h
    rw [focus_child, focus_child] at hp
    let k : QPBXT.UKind L := QPBXT.UKind.shell σ cc κ 0 (fun i => i.elim0)
    let host := QPBXT.LEx.un k S₀ z₀ z₀' a.toL
    have hadd : QPBXT.img S₀ ∪ QPBXEncF.usubF a.toL ⊆ U := fun _ hx =>
      hu (mem_union_left _ (mem_union_right _ hx))
    have ih := program_local cells p U g a _ _ _ _ _ hs.2.1 hp (subset_union_right.trans hadd)
    have hseed : Local cells p U g host (pos ++ [0]) u v := by
      intro c
      unfold host
      rw [code, plus_eq]
      exact realizes_slot ha (ih _) (subset_union_left.trans hadd)
    let sd := fun i => g.side (pos ++ [i])
    refine word_local 1 0 0 host S z z' (fun i => (as i).toL)
      (carrier_history (m := m) sd u v) hu hseed ?_ ?_ ?_
    · intro i c
      obtain ⟨q,_,_,hpi⟩ := hk i
      rw [focus_child] at hpi
      have hsub : QPBXEncF.usubF (as i).toL ⊆ U := fun _ hx =>
        hu (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ hx⟩))
      have hi := program_local cells p U g (as i) _ _ _ _ _ (hs.2.2 i).2.2 hpi hsub
      rw [(hs.2.2 i).1]
      exact diagonal_wordFactor _ _ c (hs.2.2 i).2.1 hpi hi
    · intro x hx hn
      exact outside hx ha (fun hx' => hn (mem_union_left _ (mem_union_right _ hx')))
    · intro i x _ _; rfl

theorem guide_cost {a : QPBXTC.CLEx L} {u v : Config L} {g : QPBXEncF.Gd}
    (hs : Thread.Slots a) (hg : Thread.Program a false ∅ g u v)
    (cells : QPCodex.CellRule.Cells L) (p : Config L) (val : QPT2Cat.KRow → ℝ)
    (keep : QPBXT.SInfo L → QPT2Cat.KRow → Bool) (c : ℤ) :
    let U := QPBXEncF.usubF a.toL
    let t := code cells (fun _ => p) U g a.toL [] c
    QPCodex.CellRule.costF3 cells (fun _ => p) val keep c a.toL g =
      base t + (residual t (bits U (u-p))).1 := by
  intro U t
  let E := bits U (u-p)
  let r : Label := fun _ => false
  have hr : Fits U p u (QPBXT.flipSet r E) := by
    intro x hx
    simp [QPBXT.flipSet, r, E, mem_bits, hx, sub_ne_zero]
  have h := program_local cells p U g a [] false ∅ u v hs hg Subset.rfl c _ hr
  have he := account h E
  rw [QPBXLabRec.flipSet_flipSet] at he
  have hw := matches_code cells (fun _ => p) U g val keep a.toL [] c r
  exact congrArg Prod.fst (hw.symm.trans he)

end QAEncoder.Trace
