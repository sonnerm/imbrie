import imbrie.QAEncoderPassage

/-! # After a reset, a repeated jump needs a source of motion

Among sibling branches whose positions are seen by a common
width-two family, one branch is already occupied by the target.
The one remaining branch can supply a nonreference value on at
most one side. A connector reading needs two.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Sides
variable {L : ℕ}
variable {τ : QPBXTC.CLEx L} {pl : Config L} {x : Fin L} {g : QPBXEncF.Gd} {cells : QPCodex.CellRule.Cells L}
variable {p q : List ℕ} {A : Finset (List ℕ)}

theorem needed (hn : Forks.Narrow A) (ht : Visible A q)
    (hj : (x.val : ℤ) ∈ Launch.jumpSites τ.toL cells g q) :
    ∀ (a : QPBXTC.CLEx L) (pos : List ℕ) (o : Bool) (J : Finset ℤ) (u v : Config L),
    Thread.Slots a → Thread.Clipped pl a → Thread.Witness a o J (Trace.focus g pos) u v →
    Launch.atC τ pos = some a → q ∈ Launch.addresses a pos → Corridor τ x A q pos →
    2 ≤ load pl x A q pos u v
  | .opq _, _, _, _, _, _, _, _, _, _, h, _ => by cases h
  | .un k S z z' a, pos, _, _, _, _, hs, hc, h, hp, hq, he => by
    obtain ⟨_,u,v,hk,_,ha⟩ := h
    rw [Trace.focus_child] at ha
    have hh : Launch.atC τ (pos ++ [0]) = some a := by
      rw [Launch.atC_append _ _ _ hp,Launch.atC,Launch.atC_nil]
    exact (needed hn ht hj a _ _ _ u v hs.2 hc ha hh hq (he.descend _)).trans
      (unary_load pl A pos q hk (he.here hp hq))
  | .word cc S₀ z₀ z₀' a m S z z' as, pos, _, _, _, _, hs, hc, h, hp, hq, he => by
    obtain ⟨_,_,_,_,hh,ha,hk⟩ := h
    have hl := word_load pl hn ht hh ha hk (he.here hp hq)
    rw [Launch.addresses] at hq
    rcases mem_union.mp hq with hq | hq
    · rw [Trace.focus_child] at ha
      have hh : Launch.atC τ (pos ++ [0]) = some a := by
        rw [Launch.atC_append _ _ _ hp,Launch.atC,Launch.atC_nil]
      exact (needed hn ht hj a _ _ _ _ _ hs.2.1 hc.1 ha hh hq (he.descend _)).trans
        (hl 0 (parent hq))
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
      have h₁ := hk i
      rw [Trace.focus_child] at h₁
      have hh : Launch.atC τ (pos ++ [i.val+1]) = some (as i) := by
        simp only [Launch.atC_append _ _ _ hp,Launch.atC,i.isLt,↓reduceDIte,Launch.atC_nil]
      exact (needed hn ht hj (as i) _ _ _ _ _ (hs.2.2 i).2.2 (hc.2 i) h₁ hh hi
        (he.descend _)).trans (hl i.succ (parent hi))
  | .shell σ cc κ S₀ z₀ z₀' a m nums S z z' as, pos, _, _, u, v, hs, hc, h, hp, hq, he => by
    obtain ⟨_,_,_,ha,hk⟩ := h
    rw [Trace.focus_child,Trace.focus_child,List.append_assoc] at ha
    have hl := he.here hp hq
    rw [Launch.addresses] at hq
    rcases mem_union.mp hq with hq | hq
    · have hh : Launch.atC τ (pos ++ [0,0]) = some a := by
        rw [Launch.atC_append _ _ _ hp,Launch.atC,Launch.atC_nil]
      have h₀ := needed hn ht hj a _ _ _ _ _ hs.2.1 hc.1 ha hh hq (he.descend _)
      exact h₀.trans (Nat.add_le_add le_rfl (credit_mono (List.prefix_append _ _)))
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
      have hi' : pos ++ [i.val+1] <+: q := by
        rcases mem_insert.mp hi with rfl | hi
        · exact List.prefix_refl _
        · exact parent hi
      have hm : u x ≠ v x → Visible A (pos ++ [0,0]) :=
        fun hh => hl (fun hh' => not_other hi' (show 0 ≠ i.val+1 by omega)
          ((show pos ++ [0] <+: pos ++ [0,0] from ⟨[0],by simp [List.append_assoc]⟩).trans hh'))
          (moves ha hh)
      obtain ⟨d,hd,_,h₁⟩ := hk i
      rw [Trace.focus_child] at h₁
      obtain ⟨W,_,_,hz,hw⟩ := (hc.2 i).2 d hd
      have hh : Launch.atC τ (pos ++ [i.val+1]) = some (as i) := by
        simp only [Launch.atC_append _ _ _ hp,Launch.atC,i.isLt,↓reduceDIte,Launch.atC_nil]
      let s := (Trace.focus g pos).side [i.val+1]
      rcases mem_insert.mp hi with eq | hi
      · have hj' := hj
        rw [eq] at hj'
        exact target pl x i.val eq.symm hm s (jumping hh (hs.2.2 i).2.1 h₁ (hw _) hj')
      · have hy := reading (jump_at hi' hh hj) (hw (if s then u else v)) (hz _ x (jump_at hi' hh hj))
        exact (needed hn ht hj (as i) _ _ _ _ _ (hs.2.2 i).2.2 (hc.2 i).1 h₁ hh hi
          (he.descend _)).trans (carrier pl x hn ht i.val hi' hm s hy)

theorem changed (hn : Forks.Narrow A) (ht : Visible A q)
    (hr : Launch.ResetAt τ g pl p x) (hq : q ∈ Launch.addresses τ []) (hle : p <+: q) (hne : p ≠ q)
    (hj : (x.val : ℤ) ∈ Launch.jumpSites τ.toL cells g q) : ¬ Corridor τ x A q p := by
  intro h
  obtain ⟨a,u,J,ha,hs,hc,hu,hw⟩ := hr
  have hq' : q ∈ Launch.addresses a p := Launch.below_address τ [] p ha hq hle hne
  have hh := needed hn ht hj a p _ J u u hs hc hw ha hq' h
  simp only [load,weight,side,hu,↓reduceIte,zero_add] at hh
  have := credit_le A q p
  omega

end QAEncoder.Sides
