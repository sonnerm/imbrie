import imbrie.CDBudget
import imbrie.CDPrice

/-! # Headline: certified witnesses for every run of the machine (paper C and E, first part)

For every finite run of the machine and every operational root `r` there is a pruned
witness tree with `r`'s interval, mass and type, whose leaf owners are occurring retained
keys, with `mass r ≤ F (B N)` (`N` the unique weight of the witness), and whose owner events
cost at most `e^{-λ N/2}` under any law with independence over disjoint boxes and
single-key prices `e^{-λ a}`. The law is quantified after the run's constants, and nothing
depends on the volume or on the number of stages. -/

noncomputable section
namespace ImbrieModel.CD
open Finset MeasureTheory Real ReserveFunction

theorem Tree.prune_tips {κ : Type*} [DecidableEq κ] (t : Tree κ) :
    (Tree.prune t).tips ⊆ t.tips := by
  induction t with
  | tip _ => exact subset_rfl
  | join a b ha hb =>
    simp only [Tree.prune]
    split
    · exact ha.trans (by simp [Tree.tips])
    · split
      · exact hb.trans (by simp [Tree.tips])
      · simpa [Tree.tips] using union_subset_union ha hb
  | birth o u hu => simpa [Tree.prune, Tree.tips] using hu

theorem machine_witness (M : Params) (occ : Key → Prop) {n : ℕ} {st : St}
    (h : Reachable M occ n st) :
    ∃ cert : Object → Tree ID, ∀ r ∈ st.roots,
      (Tree.prune (cert r)).Valid M.toGeometry ∧
      Tree.Same (Tree.prune (cert r)).obj r ∧
      Tree.Reduced (Tree.prune (cert r)) ∧
      (∀ e ∈ owners (Tree.prune (cert r)).tips, occ e) ∧
      (r.mass : ℝ) ≤ F M.p M.Arec M.Cs (M.Bc * uweight (Tree.prune (cert r)).tips) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Ev : Key → Set Ω) (lam : ℝ),
        0 ≤ lam →
        (∀ S : Finset Key, (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Disjoint (box e) (box e')) →
          μ (⋂ e ∈ S, Ev e) ≤ ∏ e ∈ S, μ (Ev e)) →
        (∀ e, μ (Ev e) ≤ ENNReal.ofReal (exp (-lam * scale e))) →
        μ (⋂ e ∈ owners (Tree.prune (cert r)).tips, Ev e) ≤
          ENNReal.ofReal (exp (-(lam / 2) * (uweight (Tree.prune (cert r)).tips : ℝ))) := by
  obtain ⟨cert, hist, I, X⟩ := exists_forest_extra h
  obtain ⟨col, hcol⟩ := colours I X
  refine ⟨cert, fun r hr => ?_⟩
  have v := I.valid r hr
  have sm := I.same r hr
  have vw := Tree.prune_valid v
  have sw := Tree.prune_same v
  have sub := Tree.prune_tips (cert r)
  have ownid : ∀ e ∈ owners (Tree.prune (cert r)).tips, ∃ i ∈ (cert r).ids, i.1 = e := by
    intro e he
    obtain ⟨tp, htp, rfl⟩ := mem_image.mp he
    exact ⟨tp.id, by rw [Tree.ids_eq_tips]; exact mem_image_of_mem _ (sub htp), rfl⟩
  refine ⟨vw, ⟨sw.lo.trans sm.lo, sw.hi.trans sm.hi, sw.mass.trans sm.mass, sw.wait.trans sm.wait⟩,
    Tree.prune_reduced v, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := ownid e he
    obtain ⟨_, _, _, ho⟩ := I.owners r hr i hi
    exact ho
  · have res := vw.reserve
    unfold Tree.Reserve at res
    have hm : ((Tree.prune (cert r)).obj.mass : ℝ) ≤
        F M.p M.Arec M.Cs ((Tree.prune (cert r)).weight : ℝ) := by
      have h0 : (0 : ℝ) ≤ (Tree.prune (cert r)).obj.mass := by positivity
      have hK := M.hK
      split_ifs at res
      · nlinarith
      · linarith
    have hw : ((Tree.prune (cert r)).weight : ℝ) ≤ M.Bc * uweight (Tree.prune (cert r)).tips := by
      rw [vw.weight_eq]
      push_cast
      exact budget I X hr _ sub
    have hmass : r.mass = (Tree.prune (cert r)).obj.mass := (sw.mass.trans sm.mass).symm
    rw [hmass]
    refine hm.trans (F_mono M.hp M.hp₂ M.hconv (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr ((Nat.cast_nonneg _).trans hw)) hw)
  · intro Ω _ μ Ev lam hlam indep price
    have hp := witness_price μ Ev lam hlam indep price (owners (Tree.prune (cert r)).tips) col
      (fun e he e' he' ne hc => by
        obtain ⟨i, hi, rfl⟩ := ownid e he
        obtain ⟨i', hi', rfl⟩ := ownid e' he'
        exact hcol r hr r hr i hi i' hi' ne hc)
    simpa [uweight] using hp

end ImbrieModel.CD
