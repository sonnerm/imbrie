import imbrie.CDMore
import imbrie.CDHeadline

/-! # Pruned witnesses as a property of trees (paper D, what is counted)

`Wit M w` lists the properties of a pruned witness that the count (paper D) and the price
(paper E) use. They are properties of the tree alone: no run, no sample. `witness_of_reachable`
shows that for every run, every operational root has a pruned witness with these properties,
whose owners occur. -/

noncomputable section
namespace ImbrieModel.CD
open Finset ReserveFunction

/-- Facts about one leaf of a witness. -/
structure WTip (M : Params) (tp : Tip ID) : Prop where
  key : ∃ j, KeyOK M j tp.id.1
  halo : InHalo tp.obj tp.id.1 (M.H * scale tp.id.1)
  fresh : tp.obj.wait = true → tp.id.2 = none ∧ tp.weight = scale tp.id.1 ∧
    lo tp.id.1 ≤ tp.obj.hi ∧ tp.obj.lo ≤ hi tp.id.1
  term : tp.obj.wait = false → tp.id.2 = some (tp.obj.lo, tp.obj.hi)

/-- A pruned witness: the properties of `Tree.prune (cert r)` used by the count and the price. -/
structure Wit (M : Params) (w : Tree ID) : Prop where
  valid : w.Valid M.toGeometry
  reduced : Tree.Reduced w
  tips : ∀ tp ∈ w.tips, WTip M tp
  births : Tree.BirthOK M w
  term_apart : ∀ tp ∈ w.tips, ∀ tp' ∈ w.tips, tp.obj.wait = false → tp'.obj.wait = false →
    tp ≠ tp' → Apart tp.obj tp'.obj
  colour : ∃ col : Key → Bool, ∀ e ∈ owners w.tips, ∀ e' ∈ owners w.tips, e ≠ e' →
    col e = col e' → Disjoint (box e) (box e')
  budget : (w.weight : ℝ) ≤ M.Bc * uweight w.tips

/-- For every run, every operational root has a pruned witness with the root's interval, mass
and type, whose owners occur. -/
theorem witness_of_reachable (M : Params) (occ : Key → Prop) {n : ℕ} {st : St}
    (h : Reachable M occ n st) :
    ∃ cert : Object → Tree ID, ∀ r ∈ st.roots,
      Wit M (Tree.prune (cert r)) ∧ Tree.Same (Tree.prune (cert r)).obj r ∧
      ∀ e ∈ owners (Tree.prune (cert r)).tips, occ e := by
  obtain ⟨cert, hist, I, X, Y⟩ := exists_forest_more h
  obtain ⟨col, hcol⟩ := colours I X
  refine ⟨cert, fun r hr => ?_⟩
  have v := I.valid r hr
  have sm := I.same r hr
  have vw := Tree.prune_valid v
  have sw := Tree.prune_same v
  have sub := Tree.prune_tips (cert r)
  have idmem : ∀ tp ∈ (cert r).tips, tp.id ∈ (cert r).ids := fun tp htp => by
    rw [Tree.ids_eq_tips]; exact mem_image_of_mem _ htp
  have ownid : ∀ e ∈ owners (Tree.prune (cert r)).tips, ∃ i ∈ (cert r).ids, i.1 = e := by
    intro e he
    obtain ⟨tp, htp, rfl⟩ := mem_image.mp he
    exact ⟨tp.id, idmem tp (sub htp), rfl⟩
  refine ⟨⟨vw, Tree.prune_reduced v, ?_, Tree.prune_birthOK (Y.births r hr).1, ?_, ?_, ?_⟩,
    ⟨sw.lo.trans sm.lo, sw.hi.trans sm.hi, sw.mass.trans sm.mass, sw.wait.trans sm.wait⟩, ?_⟩
  · intro tp htp
    have ht := sub htp
    have tok : TipOK M n tp := Tree.allTips_iff.mp (I.tips r hr) tp ht
    obtain ⟨j, _, kj, _⟩ := I.owners r hr tp.id (idmem tp ht)
    obtain ⟨hh, hw, _⟩ := X.halo r hr tp ht
    refine ⟨⟨j, kj⟩, hh, fun w => ⟨(tok.1 w).1, hw w, Y.fresh_box r hr tp ht w⟩, tok.2⟩
  · intro tp htp tp' htp' w w' hne
    exact Y.term_apart r hr r hr tp (sub htp) tp' (sub htp') w w' hne
  · refine ⟨col, fun e he e' he' hne hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := ownid e he
    obtain ⟨i', hi', rfl⟩ := ownid e' he'
    exact hcol r hr r hr i hi i' hi' hne hc
  · rw [vw.weight_eq]
    push_cast
    exact budget I X hr _ sub
  · intro e he
    obtain ⟨i, hi, rfl⟩ := ownid e he
    obtain ⟨_, _, _, ho⟩ := I.owners r hr i hi
    exact ho

namespace Wit
variable {M : Params} {w : Tree ID}

theorem tips_nonempty (t : Tree ID) : t.tips.Nonempty := by
  induction t with
  | tip tp => exact ⟨tp, by simp [Tree.tips]⟩
  | join a b ha _ => exact ha.mono (by simp [Tree.tips])
  | birth o u hu => simpa [Tree.tips] using hu

/-- The unique weight of a witness is at least one. -/
theorem one_le_N (h : Wit M w) : 1 ≤ uweight w.tips := by
  obtain ⟨tp, htp⟩ := tips_nonempty w
  obtain ⟨j, kj⟩ := (h.tips tp htp).key
  have hmem : tp.id.1 ∈ owners w.tips := mem_image_of_mem _ htp
  have h1 : 1 ≤ scale tp.id.1 := by
    rw [kj.scale]; exact M.a0.trans (M.mono.monotone (Nat.zero_le j))
  exact h1.trans (single_le_sum (f := scale) (fun _ _ => Nat.zero_le _) hmem)

/-- The root reserve of a witness: `mass ≤ F (B N)`. -/
theorem mass_le (h : Wit M w) :
    (w.obj.mass : ℝ) ≤ F M.p M.Arec M.Cs (M.Bc * uweight w.tips) := by
  have res := h.valid.reserve
  unfold Tree.Reserve at res
  have hm : (w.obj.mass : ℝ) ≤ F M.p M.Arec M.Cs (w.weight : ℝ) := by
    have h0 : (0 : ℝ) ≤ w.obj.mass := by positivity
    have hK := M.hK
    split_ifs at res
    · exact (le_mul_of_one_le_left h0 hK).trans res
    · linarith
  exact hm.trans (F_mono M.hp M.hp₂ M.hconv (Set.mem_Ici.mpr (by positivity))
    (Set.mem_Ici.mpr ((Nat.cast_nonneg _).trans h.budget)) h.budget)

end Wit

end ImbrieModel.CD
