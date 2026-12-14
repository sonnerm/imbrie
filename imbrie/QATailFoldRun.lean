import imbrie.QATailBoundary
import imbrie.QATailUnions
import imbrie.QATailOperators
import imbrie.QATailWord

/-! # Combining the labeled word signals on their actual tree cells -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)
local notation "O₀" => QRM7.repF F γ L ω j i
variable {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} {τ : QPBXTC.CLEx L} {K : Finset (Fin L)}
  {cut : QPBXM.Note L → Bool} {fs : List (QFClsTrS.Frame L)} {N : QPBXTC.CLEx L}
variable {a b : ℕ} {p : List ℕ}
local notation "Y₀" => QPT2Cover.St F γ ω L j
local notation "K₀" => strip (QPT2Cover.St F γ ω L j) a b
variable {c : ℝ} {n : ℕ} {s : QPBXTC.CLEx L} {S : Finset (Fin L)} {z w : Config L}
    {T : Fin n → Finset (Fin L)} {u v : Fin n → Config L} {as : Fin n → QPBXTC.CLEx L}
    {r : Fin n} {after : List (QFClsTrS.Frame L)}
local notation "Z₀" => QRM7.zcells F γ L ω j i
local notation "M₀" => QRL6V2C.nodeCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (QPT2Cover.St F γ ω L j))
local notation "E₀" => QPBXTCLink.rootE F γ L ω j i

theorem in_word_full {R : Seed.Rel L} {x : QUBxTree.AT} {A : QPBXTC.CEx L} {sh : Fin n → QPBXTC.CEx L}
    (h : Aligned R x (.word c A n sh)) (hl : Live x) :
    ∃ d sk iv r ys gs, x = .word d sk iv r ys gs ∧ Seed.TF R ys A ∧ Seed.TFG R gs (List.ofFn sh) ∧
      R (.word d sk iv r ys gs) (.word c A n sh) := by
  rcases h with h|⟨_,h⟩
  · cases h with
    | leaf => exact False.elim (leaf_dead hl)
    | word hs hg hw => exact ⟨_,_,_,_,_,_,rfl,hs,hg,hw⟩
  · cases h

theorem seed_meet {k : ℕ} {x : ℕ} (hs : x ∈ Z₀ (p ++ [0]))
    (hg : x ∈ M₀ (slot p k)) : x ∈ O₀ := by
  have h1 : ¬ (p ++ [0]) <+: slot p k := by
    simp only [slot, List.prefix_append_right_inj, List.cons_prefix_cons, reduceCtorEq, false_and, not_false_eq_true]
  have h2 : ¬ slot p k <+: (p ++ [0]) := by
    simp only [slot, List.prefix_append_right_inj, List.cons_prefix_cons, reduceCtorEq, false_and, not_false_eq_true]
  exact QRM7.QCurrentTail.incomparable_cells_repeated h1 h2 hs (subcells hg)

theorem gens_meet {k l : ℕ} (hne : k ≠ l) {x : ℕ}
    (h1 : x ∈ M₀ (slot p k)) (h2 : x ∈ M₀ (slot p l)) : x ∈ O₀ := by
  apply shared _ h1 h2
  simpa only [List.append_nil] using slots_disjoint (t := T₀) (p := p) hne
    (show Starts [] from Or.inl rfl)

local notation "W₀" => QPBXTC.CLEx.word c S z w s n T u v as

theorem Boundary.fold (d : Boundary F γ ω L j i t τ σ q a b)
    {clk idx : ℕ} {sk : QUBxTree.SK} {iv : Finset ℕ} {ys gs : QUBxTree.AT}
    (hy : QUY1Tree.sub T₀ p = some (.word clk sk iv idx ys gs))
    (hg : Seed.TFG (Seed.Born F γ ω L j σ.clock ((F.Pr γ ω).a (σ.clock+1)) ∅)
      gs (List.ofFn fun k => QPBXTC.CLEx.lforgetC (as k)))
    (plain : Plain (QPBXTC.CLEx.lforgetC W₀)) (hv : Valid (QPBXTC.stdPlanC cut) W₀) (hn : QPBXTC.CLEx.lEvalC W₀ ≠ 0)
    (seed : Signal Y₀ a b (Z₀ (p ++ [0])) (QPBXTC.CLEx.lEvalC s))
    (gens : ∀ k : Fin n, Signal Y₀ a b (M₀ (slot p k.val)) (QPBXTC.CLEx.lEvalC (as k))) :
    Pass Y₀ a b (Z₀ p) (QPBXTC.CLEx.lEvalC W₀) := by
  unfold QRM7.zcells
  rw [split_cells hy hg]
  exact word_signal d.wall seed gens (fun _ _ => seed_meet)
    (fun _ _ h _ => gens_meet (fun e => h (Fin.ext e))) (clean hv plain) hn

theorem Boundary.wseed (d : Boundary F γ ω L j i t τ σ q a b)
    (hq : q = steps fs ++ 0 :: steps after)
    (hv : QFClsTrS.plugAll fs (.word c S z w (QFClsTrS.plugAll after N) n T u v as) ∈
      QPBXTC.labelingsC (QPBXTC.stdPlanC cut) E₀)
    (hz : QPBXTC.CLEx.lEvalC (.word c S z w (QFClsTrS.plugAll after N) n T u v as) ≠ 0)
    (hc : clock (QPBXTC.CLEx.lforgetC N) = σ.clock)
    (ih : Pass Y₀ a b (Z₀ (steps fs ++ [0])) (QPBXTC.CLEx.lEvalC (QFClsTrS.plugAll after N))) :
    Pass Y₀ a b (Z₀ (steps fs)) (QPBXTC.CLEx.lEvalC (.word c S z w (QFClsTrS.plugAll after N) n T u v as)) := by
  obtain ⟨y,hy,he,hl⟩ := d.toTrail.aligned hq hv
  rw [QPBXTC.CLEx.lforgetC] at he
  obtain ⟨clk,sk,iv,x,ys,gs,rfl,hs,hg,hw⟩ := in_word_full he hl
  have hn := hw.in_seed (fs := after) (N := N) rfl
  rw [hc] at hn
  have hchild := Valid.path (valid hv)
  have hsubs := subs hchild
  refine d.fold hy hg (hw.plain d.legal d.fail.1) hchild hz ?_ ?_
  · have hp : QUY1Tree.sub T₀ (steps fs ++ [0]) = some ys := QRL6V2CLink.sub_snoc hy rfl
    have co : QRM7.QCurrentTail.CoefficientAt T₀ (steps fs ++ [0]) := ⟨ys,hp,hs.coef⟩
    exact ih.signal (QRM7.QCurrentTail.actual_coefficient_interval d.legal d.fail.1 co)
      (hw.sites (i := i) d.legal d.fail.1 _ hp cut _ hsubs.1)
  · intro k
    refine d.generator (hw.info d.legal d.fail.1 hy k) ?_ (d.gen clk hn) (hsubs.2 k)
    rw [hq]
    exact seed_disjoint

end QATail
