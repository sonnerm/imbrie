import imbrie.QAEncoderLaunch
import imbrie.QAEncoderForks
import imbrie.QPBXTerms
import imbrie.QPBXEncF
import imbrie.QPBXEncG
import imbrie.QR3PPly
import imbrie.QUY1Tree
import imbrie.QREBGuide

/-! # Tracked hulls and visibility at connector positions

Helper lemmas for connector positions: tracked site containment along paths,
integer hull monotonicity, visibility of a point inside a connector hull from
a touching rotation position, and reducing an antichain of paths to one of
touching positions.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL PX QPBXT QPBXEncF QPBXEncG QR3P QUY1Tree QREBGuide

namespace QAEncoder.Launch
abbrev Path := List ℕ
variable {L : ℕ}

theorem rotation {T : Op L} {S z z' b} :
    ∀ (r : Path) (a : LEx L) (p : Path), atP a r = some (.un (.conj T) S z z' b) →
    p ++ r ∈ ply_conjPos a p
  | [], a, p, h => by
    rw [atP_nil] at h
    cases h
    simp [ply_conjPos]
  | _ :: _, .opq _, _, h | (_+1) :: _, .un .., _, h => by cases h
  | 0 :: r, .un _ _ _ _ a, p, h => by
    simp only [ply_conjPos]
    exact mem_union_right _ (by
      have ih := rotation r a (p ++ [0]) h
      rw [List.append_assoc] at ih
      exact ih)
  | 0 :: r, .word _ _ _ _ a _ _ _ _ _, p, h => by
    simp only [ply_conjPos]
    exact mem_union_left _ (by
      have ih := rotation r a (p ++ [0]) h
      rw [List.append_assoc] at ih
      exact ih)
  | (i+1) :: r, .word _ _ _ _ _ m _ _ _ as, p, h => by
    rw [atP] at h
    split at h
    · rename_i hi
      simp only [ply_conjPos]
      refine mem_union_right _ (mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,?_⟩)
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using rotation r (as ⟨i,hi⟩) (p ++ [i+1]) h
    · cases h

theorem tracked {a : LEx L} : ∀ (p : Path) (τ : LEx L),
    atP τ p = some a → usubF a ⊆ usubF τ
  | [], τ, hp => by rw [atP_nil] at hp; cases hp; exact Subset.rfl
  | _ :: _, .opq _, hp | (_ + 1) :: _, .un .., hp => by cases hp
  | 0 :: p, .un _ _ _ _ b, hp => (tracked p b hp).trans subset_union_right
  | 0 :: p, .word _ _ _ _ b _ _ _ _ _, hp =>
    (tracked p b hp).trans (subset_union_right.trans subset_union_left)
  | (i+1) :: p, .word _ _ _ _ _ m S _ _ as, hp => by
    rw [atP] at hp
    split at hp
    · rename_i hi
      rw [usubF]
      exact (tracked p (as ⟨i,hi⟩) hp).trans (subset_union_right.trans
        ((subset_biUnion_of_mem (fun k => img (S k) ∪ usubF (as k)) (mem_univ _)).trans
          subset_union_right))
    · cases hp

theorem bracket {D : Finset ℤ} {x : ℤ} (hx : x ∈ hullI D) :
    ∃ l ∈ D, ∃ r ∈ D, l ≤ x ∧ x ≤ r := by
  unfold hullI at hx
  split at hx
  · rename_i hn
    exact ⟨_, min'_mem D hn, _, max'_mem D hn, mem_Icc.mp hx⟩
  · cases notMem_empty x hx

theorem hull_of_between {D : Finset ℤ} {l r x : ℤ} (hl : l ∈ D) (hr : r ∈ D)
    (h₁ : l ≤ x) (h₂ : x ≤ r) : x ∈ hullI D := by
  unfold hullI
  rw [dite_eq_left (show D.Nonempty from ⟨l,hl⟩)]
  exact mem_Icc.mpr ⟨(min'_le _ _ hl).trans h₁,h₂.trans (le_max' _ _ hr)⟩

theorem hull_mono {D E : Finset ℤ} (h : D ⊆ E) : hullI D ⊆ hullI E := by
  intro z hz
  obtain ⟨_,hl,_,hr,h₁,h₂⟩ := bracket hz
  exact hull_of_between (h hl) (h hr) h₁ h₂

def Inside (a : LEx L) (p : Path) (D : Finset ℤ) : Prop :=
  ∃ b, atP a p = some b ∧ Begins b ∧ D ⊆ hullI (usubF b)

theorem Inside.sub {a : LEx L} {p : Path} {D : Finset ℤ} (h : Inside a p D) :
    D ⊆ hullI (usubF a) := by
  obtain ⟨b,hp,_,hd⟩ := h
  exact hd.trans (hull_mono (tracked _ _ hp))

theorem Inside.sees (X : State L) {a : LEx L} {p : Path} {D : Finset ℤ} (h : Inside a p D)
    {x : ℤ} (hx : x ∈ D) :
    ∃ r ∈ Forks.touching X a (rootCell X x.toNat), p <+: r := by
  obtain ⟨b,hp,hb,hd⟩ := h
  obtain ⟨l,hl,r,hr,h₁,h₂⟩ := bracket (hd hx)
  have hn : usubF b ≠ ∅ := ne_empty_of_mem hl
  obtain ⟨q,T,S,z,z',c,hq,hh⟩ := hb hn
  have he := (atP_append p a b q hp).trans hq
  have hrp : p ++ q ∈ ply_conjPos a [] := by simpa using rotation _ _ [] he
  refine ⟨p ++ q,mem_filter.mpr ⟨hrp,?_,?_⟩,List.prefix_append _ _⟩
  · rwa [locAt_of he,ply_loc_empty,hh]
  have hs : usubF b ⊆ locAt (usubF a) a (p ++ q) := by
    rw [locAt_of he,← hh]
    exact usubF_sub_loc _ _
  obtain ⟨u,_,rfl⟩ := QPBXBitsGeo.mem_img'.mp (QPBXEncFRec.usubF_sub b hl)
  obtain ⟨v,_,rfl⟩ := QPBXBitsGeo.mem_img'.mp (QPBXEncFRec.usubF_sub b hr)
  refine ⟨u,mem_filter.mpr ⟨mem_univ _,hs hl⟩,v,mem_filter.mpr ⟨mem_univ _,hs hr⟩,?_⟩
  let i : Fin L := ⟨x.toNat,by omega⟩
  change rootCell X u.val ≤ rootCell X i.val ∧ rootCell X i.val ≤ rootCell X v.val
  rw [QUTreeLeaf.rootCell_val,QUTreeLeaf.rootCell_val,QUTreeLeaf.rootCell_val]
  exact ⟨QPBXW3.cellOf_mono _ (show u ≤ i from Fin.le_def.mpr (by dsimp [i]; omega)),
    QPBXW3.cellOf_mono _ (show i ≤ v from Fin.le_def.mpr (by dsimp [i]; omega))⟩

theorem shrink {P Q : Finset Path} (h : Forks.Narrow Q)
    (ha : ∀ p ∈ P, ∀ q ∈ P, p <+: q → p = q) (he : ∀ p ∈ P, ∃ q ∈ Q, p <+: q) :
    P.card ≤ 2 := by
  choose! f hf hp using he
  have sub {p q} (h₁ : p ∈ P) (h₂ : q ∈ P) (e : f p <+: f q) : p = q := by
    rcases le_total p.length q.length with hh | hh
    · exact ha p h₁ q h₂ (List.prefix_of_prefix_length_le ((hp p h₁).trans e) (hp q h₂) hh)
    · exact (ha q h₂ p h₁ (List.prefix_of_prefix_length_le (hp q h₂) ((hp p h₁).trans e) hh)).symm
  rw [← card_image_of_injOn (f := f) (s := P) (by
    intro p h₁ q h₂ e
    exact sub h₁ h₂ (e ▸ List.prefix_refl _))]
  apply h _ (image_subset_iff.mpr hf)
  intro x hx y hy hxy
  obtain ⟨p,h₁,rfl⟩ := mem_image.mp hx
  obtain ⟨q,h₂,rfl⟩ := mem_image.mp hy
  rw [sub h₁ h₂ hxy]

end QAEncoder.Launch
