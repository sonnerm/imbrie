import imbrie.QPLiveMSum
import imbrie.QPEncL1Term

/-! # QPLiveMPly · LIVE-MASS-R: toward the ply bound `LivePlyR … 2` (unfinished)

Roadmap leaf M2, log `QP_LIVEM_log.md` (section PLY). No existing file is edited.
`LivePlyR` is NOT proved here; it is the only open piece of `QPLiveMTop.liveMassR_F3_of_ply`.

* `ply_le_two` (combinatorics, no run): interval windows, each covered by its own pairwise disjoint
  group of cells and each holding a site met by only one cell of `LP` (not in
  `QUY1Frontier.rep`), cover any point at most twice.
* `sibling_live_occurrences`: in the terminal-life family of `QPEncL1Term` with two colleagues,
  both colleague shells are live entries `(univ, 1, 2)` of `liveList`. With `k` colleagues the
  same computation should give `k` live windows on all sites at one clock (not in Lean; term
  side only, the family is not shown to be a run term).
* `sibling_tree_positions`: tree positions of the first two colleagues in `gChain`. -/

set_option autoImplicit false

noncomputable section
open Finset

namespace QPLiveM

theorem ply_le_two {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (LP : Finset ι) (cl : ι → Finset ℕ)
    (𝒜 : Finset κ) (G : κ → Finset ι) (W : κ → Finset ℕ)
    (hG : ∀ p ∈ 𝒜, G p ⊆ LP) (hdisj : (↑𝒜 : Set κ).PairwiseDisjoint G)
    (hW : ∀ p ∈ 𝒜, W p ⊆ (G p).biUnion cl)
    (hiv : ∀ p ∈ 𝒜, ∀ a ∈ W p, ∀ b ∈ W p, ∀ c, a ≤ c → c ≤ b → c ∈ W p)
    (hne : ∀ p ∈ 𝒜, ∃ u ∈ W p, u ∉ QUY1Frontier.rep LP cl) (y : ℕ) :
    (𝒜.filter fun p => y ∈ W p).card ≤ 2 := by
  classical
  have privateSite : ∀ p ∈ 𝒜, ∃ u ∈ W p, ∀ q ∈ 𝒜, q ≠ p → u ∉ W q := by
    intro p hp
    obtain ⟨u, hu, hn⟩ := hne p hp
    refine ⟨u, hu, ?_⟩
    intro q hq hqp huq
    obtain ⟨i, hi, hui⟩ := mem_biUnion.mp (hW p hp hu)
    obtain ⟨j, hj, huj⟩ := mem_biUnion.mp (hW q hq huq)
    have hij : i ≠ j := by
      intro e
      subst j
      exact (disjoint_left.mp (hdisj hp hq hqp.symm)) hi hj
    have hsub : ({i, j} : Finset ι) ⊆ LP.filter (fun l => u ∈ cl l) := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
      exact ⟨⟨hG p hp hi, hui⟩, ⟨hG q hq hj, huj⟩⟩
    have hcard := card_le_card hsub
    have : u ∈ QUY1Frontier.rep LP cl := by
      apply mem_filter.mpr
      constructor
      · exact mem_biUnion.mpr ⟨i, hG p hp hi, hui⟩
      · have hc : 2 ≤ (LP.filter fun l => u ∈ cl l).card := by simpa [hij] using hcard
        omega
    exact hn this
  let u : κ → ℕ := fun p => if hp : p ∈ 𝒜 then (privateSite p hp).choose else 0
  have hu (p : κ) (hp : p ∈ 𝒜) : u p ∈ W p ∧ ∀ q ∈ 𝒜, q ≠ p → u p ∉ W q := by
    simpa [u, hp] using (privateSite p hp).choose_spec
  let t := 𝒜.filter fun p => y ∈ W p
  let colour : κ → Bool := fun p => decide (u p < y)
  have inj : Set.InjOn colour (t : Set κ) := by
    intro p hp q hq heq
    obtain ⟨hp, hyp⟩ := mem_filter.mp hp
    obtain ⟨hq, hyq⟩ := mem_filter.mp hq
    by_contra hpq
    have hup := hu p hp
    have huq := hu q hq
    have hnq : u p ∉ W q := hup.2 q hq (Ne.symm hpq)
    have hnp : u q ∉ W p := huq.2 p hp hpq
    have hpY : u p ≠ y := by intro e; apply hnq; simpa [e] using hyq
    have hqY : u q ≠ y := by intro e; apply hnp; simpa [e] using hyp
    have hc : (u p < y) ↔ (u q < y) := by simpa [colour] using heq
    by_cases h : u p < y
    · have h' := hc.mp h
      by_cases hle : u p ≤ u q
      · exact hnp (hiv p hp (u p) hup.1 y hyp (u q) hle (by omega))
      · exact hnq (hiv q hq (u q) huq.1 y hyq (u p) (by omega) (by omega))
    · have h' : ¬ u q < y := fun hq' => h (hc.mpr hq')
      by_cases hle : u p ≤ u q
      · exact hnq (hiv q hq y hyq (u q) huq.1 (u p) (by omega) hle)
      · exact hnp (hiv p hp y hyp (u p) hup.1 (u q) (by omega) (by omega))
  calc
    t.card = (t.image colour).card := (card_image_of_injOn inj).symm
    _ ≤ Fintype.card Bool := card_le_univ _
    _ = 2 := rfl

/-- Two siblings at clock 1 both remain live at clock 1, when entered non-fresh at 2. -/
theorem sibling_live_occurrences (n : ℕ) (cut : QPBXM.Note (n + 3) → Bool)
    (cL : Fin (n + 3)) (X : ℕ → MBL.Op (n + 3)) :
    liveList cut false 2 (QPEncL1.eW n 2 cL X) =
      [(Finset.univ, 1, 2), (Finset.univ, 1, 2)] := by
  simp [QPEncL1.eW, QPEncL1.eP, QPEncL1.eT, QPEncL1.sI,
    liveList, QPBXTCSel.nSh, List.ofFn_succ]

/-- The first two colleagues occupy a chain node and its child 2. -/
theorem sibling_tree_positions (g h : QUBxTree.Gen) :
    QUY1Tree.sub (QUBxTree.gChain [g,h]) [] =
      some (.gcons g.d g.iv g.x g.pr g.cs (QUBxTree.gChain [h])) ∧
    QUY1Tree.sub (QUBxTree.gChain [g,h]) [2] =
      some (.gcons h.d h.iv h.x h.pr h.cs .gnil) := by
  exact ⟨rfl, rfl⟩

end QPLiveM
