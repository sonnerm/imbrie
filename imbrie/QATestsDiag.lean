import imbrie.I1YDefs
import imbrie.I1YRoster
import imbrie.I1ZDefs
import imbrie.I1ZRoster
import imbrie.QULaRoster

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX
open I1ZRoster I1ZDefs I1YRoster I1YDefs

variable {L : ℕ}

/-- A term only needs witness hardness inside its own visit. -/
def HardOn (μ : ℤ → Bool) (x : RT L) : Prop :=
  ∀ i : Fin L, x.visit.lo ≤ i.val → (i.val : ℤ) ≤ x.visit.hi → μ i.val = true

/-- The witness list need not agree off the region where the terms are hard. -/
def IncludesHard (μ : ℤ → Bool) (xs ys : List (RT L)) : Prop :=
  ∀ x ∈ xs, HardOn μ x → x ∈ ys

variable {μ : ℤ → Bool} {gs gs' xs xs' ys ys' : List (RT L)}

theorem hard_append (hx : IncludesHard μ xs xs') (hy : IncludesHard μ ys ys') :
    IncludesHard μ (xs ++ ys) (xs' ++ ys') := by
  intro x h hx'
  exact List.mem_append.mpr ((List.mem_append.mp h).imp (fun h => hx _ h hx') (fun h => hy _ h hx'))

theorem hard_filter (hx : IncludesHard μ xs xs') (p : RT L → Bool) :
    IncludesHard μ (xs.filter p) (xs'.filter p) := by
  intro x h hx'
  obtain ⟨h,hp⟩ := List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨hx _ h hx',hp⟩

theorem hard_map (hx : IncludesHard μ xs xs') (f : RT L → RT L) (hf : ∀ x, (f x).visit = x.visit) :
    IncludesHard μ (xs.map f) (xs'.map f) := by
  intro y h hy
  obtain ⟨x,hx',rfl⟩ := List.mem_map.mp h
  unfold HardOn at hy
  rw [hf] at hy
  exact List.mem_map.mpr ⟨x,hx _ hx' hy,rfl⟩

theorem hard_layer (hg : IncludesHard μ gs gs') (hx : IncludesHard μ xs xs') (k : ℕ) :
    IncludesHard μ (rLayer gs xs k) (rLayer gs' xs' k) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    intro z h hz
    rw [rLayer] at h ⊢
    obtain ⟨g,hg',hz'⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx',hmem⟩ := List.mem_flatMap.mp hz'
    split_ifs at hmem with hj
    · obtain rfl := List.mem_singleton.mp hmem
      unfold HardOn at hz
      change ∀ i : Fin L, (g.visit.hull x.visit).lo ≤ i.val → (i.val : ℤ) ≤
        (g.visit.hull x.visit).hi → μ i.val = true at hz
      rw [QULa.hull_lo, QULa.hull_hi] at hz
      have hgm : HardOn μ g := fun i hl hu => hz i (by omega) (by omega)
      have hxm : HardOn μ x := fun i hl hu => hz i (by omega) (by omega)
      refine List.mem_flatMap.mpr ⟨g,hg _ hg' hgm,List.mem_flatMap.mpr ⟨x,ih _ hx' hxm,?_⟩⟩
      simp [hj]
    · cases hmem

theorem hard_words (hg : IncludesHard μ gs gs') (hx : IncludesHard μ xs xs')
    (hy : IncludesHard μ ys ys') (N : ℕ) :
    IncludesHard μ (rFiniteWords N (rCorrection gs xs ys)) (rFiniteWords N (rCorrection gs' xs' ys')) := by
  intro x h hm
  obtain ⟨k,hk,hx'⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨k,hk,?_⟩
  have hc : IncludesHard μ (rCorrection gs xs ys k) (rCorrection gs' xs' ys' k) :=
    hard_append (hard_map (hard_layer hg hx (k+1)) _ (fun _ => rfl))
      (hard_map (hard_layer hg hy (k+1)) _ (fun _ => rfl))
  exact hc _ hx' hm

/-- At every stage of the finite prefix, the entire diagonal and regular
lists transfer term by term, including the flip and the syntactic weight. -/
theorem hard_roster (L N : ℕ) (m μ : ℤ → Bool) (k : ℕ) :
    IncludesHard μ (yRun N m 0 L k).diagonal (yRun N μ 0 L k).diagonal ∧
    IncludesHard μ (yRun N m 0 L k).regular (yRun N μ 0 L k).regular := by
  induction k with
  | zero =>
    constructor
    · exact fun _ h _ => h
    · intro x h hm
      obtain ⟨hx,-⟩ := List.mem_filter.mp h
      refine List.mem_filter.mpr ⟨hx,?_⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      rw [zero_add]
      exact hm i le_rfl (by change (i.val : ℤ) ≤ (i.val : ℤ) + ((0 : ℕ) : ℤ); omega)
  | succ k ih =>
    let X := yRun N m 0 L k
    let Y := yRun N μ 0 L k
    have hs := hard_filter ih.2 (rSelect (k+1))
    have hg : IncludesHard μ (yGens (k+1) X) (yGens (k+1) Y) := hard_map hs yOff (fun _ => rfl)
    have hd := hard_append ih.1 (hard_map hs yDiag (fun _ => rfl))
    have hu := hard_filter ih.2 (fun x => !rSelect (k+1) x)
    exact ⟨hd,hard_append hu (hard_words hg hg (hard_append hd hu) N)⟩

/-- Each positive either maps to at most one cell, or a positive
exists on exactly the corresponding cells at no higher grade. -/
def PosCopy (X Y : State L) (a : X.aIdx) : Prop :=
  (X.part.rebook Y.part (X.atom a).book).card ≤ 1 ∨
    ∃ b : Y.aIdx, (Y.atom b).IsPos ∧ (Y.atom b).book = X.part.rebook Y.part (X.atom a).book ∧
      (Y.atom b).grade ≤ (X.atom a).grade

theorem diag_match (P Q : PX.Params) (m μ : ℤ → Bool) (he : P.a = Q.a)
    (a : PosIdxY (yOut P m 0 L)) (h : HardOn μ (posRT _ a.1)) :
    ∃ b : PosIdxY (yOut Q μ 0 L), posRT _ b.1 = posRT _ a.1 := by
  have hj : SB.K P = SB.K Q := by rw [SB.K, SB.K,he]
  have hmem : posRT _ a.1 ∈ (yOut Q μ 0 L).diagonal := by
    have hm := (hard_roster L (SB.K P) m μ (SB.K P)).1 _ (List.get_mem _ a.1.1) h
    unfold yOut
    rw [← hj]
    exact hm
  obtain ⟨j,hj⟩ := List.get_of_mem hmem
  have hk : KeepZ ((yOut Q μ 0 L).diagonal.get j) := by rw [hj]; exact a.1.2
  have hw : (posRT (yOut Q μ 0 L) ⟨j,hk⟩).wt ≠ 0 := by
    change ((yOut Q μ 0 L).diagonal.get j).wt ≠ 0
    rw [hj]
    exact a.2
  exact ⟨⟨⟨j,hk⟩,hw⟩,hj⟩

end QATests
