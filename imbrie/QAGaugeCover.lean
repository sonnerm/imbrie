import imbrie.QPGeoFzDef
import imbrie.QPT2CatCode

/-! # Saturation of the affected set

A strict increase after `n` rounds requires at least `n+1` distinct
births. Consequently every core whose guard meets the affected set is
already contained in that set, including after clipping to the chain.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.RS QPT2Cat QPGeoFz
namespace QAGauge

def hitBirths (c : T2Class) (t : ℕ) (W : Finset ℤ) :=
  c.hist.toFinset.filter fun b => b.k < t ∧ ¬ Disjoint (gS b) W

theorem hitBirths_mono (c : T2Class) (t : ℕ) {V W : Finset ℤ} (h : V ⊆ W) :
    hitBirths c t V ⊆ hitBirths c t W := by
  intro b hb
  obtain ⟨hb,hk,hd⟩ := Finset.mem_filter.1 hb
  exact Finset.mem_filter.2 ⟨hb,hk,fun hm => hd (hm.mono_right h)⟩

theorem hitBirths_witness (c : T2Class) (t : ℕ) {W : Finset ℤ} (h : ¬ affStep c t W ⊆ W) :
    ∃ b ∈ hitBirths c t W, ¬ qS b ⊆ W := by
  by_contra! hn
  apply h
  intro y hy
  rcases Finset.mem_union.1 hy with hw|hb
  · exact hw
  · obtain ⟨b,hb,he⟩ := Finset.mem_biUnion.1 hb
    exact hn b hb he

theorem hitBirths_count (c : T2Class) (t : ℕ) (W : Finset ℤ) (n : ℕ)
    (h : ¬ affStep c t ((affStep c t)^[n] W) ⊆ (affStep c t)^[n] W) :
    n < (hitBirths c t ((affStep c t)^[n] W)).card := by
  induction n with
  | zero =>
    obtain ⟨b,hb,-⟩ := hitBirths_witness c t h
    exact Finset.card_pos.2 ⟨b,hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    let V := (affStep c t)^[n] W
    have hV : ¬ affStep c t V ⊆ V := by
      intro hs
      have he : affStep c t V = V := Finset.Subset.antisymm hs (subset_affStep _ _ _)
      exact h (by change affStep c t (affStep c t V) ⊆ affStep c t V; rw [he,he])
    obtain ⟨b,hb,hn⟩ := hitBirths_witness c t h
    have hlt : hitBirths c t V ⊂ hitBirths c t (affStep c t V) := by
      refine ⟨hitBirths_mono c t (subset_affStep _ _ _),fun hh => hn ?_⟩
      exact fun y hy => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b,hh hb,hy⟩)
    exact Nat.lt_of_le_of_lt (ih hV) (Finset.card_lt_card hlt)

theorem S0_closed (c : T2Class) (h : KRow) : affStep c h.t (S0 c h) ⊆ S0 c h := by
  by_contra hn
  have hlt := hitBirths_count c h.t (QPBXTCCert.act h) c.hist.length hn
  exact hlt.not_ge ((Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _))

theorem core_in_S0 {c : T2Class} {h : KRow} {b : FH.BirthRec} (hb : b ∈ c.hist)
    (hk : b.k < h.t) (hd : ¬ Disjoint (gS b) (S0 c h)) : qS b ⊆ S0 c h := by
  intro y hy
  exact S0_closed c h (Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨b,Finset.mem_filter.2 ⟨List.mem_toFinset.2 hb,hk,hd⟩,hy⟩))

def insideS0 (L : ℕ) (c : T2Class) (h : KRow) : Finset (Fin L) :=
  Finset.univ.filter fun i => (i.val : ℤ) ∈ S0 c h

theorem core_insideS0 {L : ℕ} {c : T2Class} {h : KRow} {b : FH.BirthRec} (hb : b ∈ c.hist)
    (hk : b.k < h.t) (hd : ¬ Disjoint (clip L b.S) (insideS0 L c h)) :
    clip L b.B ⊆ insideS0 L c h := by
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.1 hd
  have hs := core_in_S0 hb hk (Finset.not_disjoint_iff.2
    ⟨x.val,Finset.mem_Icc.2 (mem_clip.1 hx),(Finset.mem_filter.1 hy).2⟩)
  exact fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _,hs (Finset.mem_Icc.2 (mem_clip.1 hi))⟩

end QAGauge
