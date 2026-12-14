import imbrie.QAEncoderCredit

/-! # The full creation interval at every visible rotation

A motion may have propagated away from a slot before the record was
selected. Testing the whole creation interval in the root partition
still gives width two, simultaneously at every clock.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX

namespace QAEncoder.Vision
variable {L : ℕ}

def Full (X : State L) (a : QPBXT.LEx L) (d : ℕ) (p : Launch.Path) :=
  ∃ T S z z' b, QPBXEncG.atP a p = some (.un (.conj T) S z z' b) ∧
    QPBXEncF.usubF (.un (.conj T) S z z' b) ≠ ∅ ∧ ∀ m, Mark m b → d ∈ QPCodex.windowCells X m.ext

def sights (X : State L) (a : QPBXT.LEx L) (x : Fin L) :=
  (QR3P.ply_conjPos a []).filter (Full X a (QUY1Tree.rootCell X x.val))

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {j : ℕ}
local notation "F" => QXFinal3.F3g Crec P q

theorem narrow (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t))
      (QPBXTC.texShellAtC F γ ω L j i t))
    (x : Fin L) : Forks.Narrow (sights (QPT2Cover.St F γ ω L j) τ.toL x) := by
  intro B hb hanti
  have hr : ∀ p ∈ B, ∃ V S z z' b, QPBXEncG.atP τ.toL p = some (.un (.conj V) S z z' b) :=
    fun p hp => at_rotation τ.toL [] p (QPBXEncG.atP_nil _) (mem_filter.mp (hb hp)).1
  obtain ⟨tp,ha,hm⟩ := Coordinates.tree_map hγ hf hτ B hr hanti
  let root := QPBXY.rootT F γ L ω j i
  let X := QPT2Cover.St F γ ω L j
  let W (p : Launch.Path) := (QUY1Tree.below root (tp p)).biUnion (QUY1Tree.leafCells root (QUY1Tree.rootCell X))
  have geom (p) (hp : p ∈ B) :
      ∃ m y, QUY1Tree.sub root (tp p) = some y ∧ QPBXY.atKey y = some (QPBXY.noteKey m) ∧
      QPBXTCLink.cutYO F γ (2/3) L ω j i t m = false ∧ PKOutputs.IsInterval m.ext ∧
      W p = QPCodex.windowCells X m.ext ∧ QUY1Tree.rootCell X x.val ∈ W p := by
    obtain ⟨T,S,z,z',b,he,hn,hw⟩ := (mem_filter.mp (hb hp)).2
    obtain ⟨m,y,hmark,hy,hk,hc,hi,hp',_⟩ := Launch.stamp hγ hf hτ he hn (hm p hp)
    exact ⟨m,y,hy,hk,hc,hi,hp',by rw [show W p = _ from hp'];exact hw _ hmark⟩
  have hd p (hp : p ∈ B) : QUY1Tree.rootCell X x.val ∈ W p := by
    obtain ⟨_,_,_,_,_,_,_,hh⟩ := geom p hp
    exact hh
  have hdis : (↑B : Set Launch.Path).PairwiseDisjoint (fun p => QUY1Tree.below root (tp p)) :=
    fun p hp v hv hne => QUY1Tree.below_disjoint _ (ha p hp v hv hne) (ha v hv p hp hne.symm)
  by_cases h₁ : B.card ≤ 1
  · omega
  have hi (p) (hp : p ∈ B) :
      ∀ a ∈ W p, ∀ b ∈ W p, ∀ d, a ≤ d → d ≤ b → d ∈ W p := by
    obtain ⟨_,_,_,_,_,hi,he,_⟩ := geom p hp
    rw [he]
    exact QPCodex.windowCells_interval X hi
  have hpos := QUBxTreeRun.good_runTrees (QXFinal.legal_X P.densityBound hγ) hf.1 L j
  have hp (p) (h : p ∈ B) :
      ∃ u ∈ W p, u ∉ QUY1Frontier.rep (QUY1Tree.lpos root) (QUY1Tree.leafCells root (QUY1Tree.rootCell X)) := by
    have hother : ∃ v ∈ B, v ≠ p := by
      by_contra! he
      exact h₁ (card_le_one.mpr fun v hv w hw => (he v hv).trans (he w hw).symm)
    obtain ⟨v,hv,hne⟩ := hother
    obtain ⟨m,y,hy,hk,hcut,_⟩ := geom p h
    obtain ⟨l,hl,_⟩ := mem_biUnion.mp (hd v hv)
    have hlt := Launch.smaller (QPBXTCLink.pos_of_sh _ _ (hpos.sord i)) hy (hdis h hv hne.symm) ⟨l,hl⟩
    have hg : m.grade < QPT2Cover.grade F γ ω L j i :=
      (QPBXTCLink.atKey_mass hk).trans_lt (hlt.trans_eq (hpos.mord i))
    have hn : ¬QPBXY.StopAt F γ (2/3) L ω j i (tp p) := by
      intro hs
      have hc : QPBXTCLink.StopNoteO F γ (2/3) L ω j i m := Or.inl ⟨hg,tp p,y,hy,hk,hs⟩
      exact Bool.false_ne_true (hcut.symm.trans (decide_eq_true hc))
    exact QPCodex.privateCell_of_noStop hn
  have ht := QPLiveM.ply_le_two (QUY1Tree.lpos root) (QUY1Tree.leafCells root (QUY1Tree.rootCell X)) B
    (fun p => QUY1Tree.below root (tp p)) W (fun p _ => QUY1Tree.below_sub _ _) hdis
    (fun _ _ => Subset.rfl) hi hp (QUY1Tree.rootCell X x.val)
  rwa [filter_true_of_mem hd] at ht

omit [QRPC.Adm Crec] in
theorem visible (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t))
      (QPBXTC.texShellAtC F γ ω L j i t))
    {p : Launch.Path} {a : QPBXT.LEx L} (ht : QPBXEncG.atP τ.toL p = some a) (ha : Launch.Begins a)
    {x : Fin L} (hx : (x.val : ℤ) ∈ QPBXEncF.usubF a) : Sides.Visible (sights (QPT2Cover.St F γ ω L j) τ.toL x) p := by
  obtain ⟨q,T,S,z,z',b,hq,he⟩ := ha (ne_empty_of_mem hx)
  have hr := (QPBXEncG.atP_append p τ.toL a q ht).trans hq
  rw [← he] at hx
  refine ⟨p ++ q,mem_filter.mpr ⟨?_,_,_,_,_,_,hr,ne_empty_of_mem hx,?_⟩,List.prefix_append _ _⟩
  · simpa using Launch.rotation _ _ [] hr
  intro m hm
  have h := Reach.inside (QXFinal.legal_X P.densityBound hγ) hf.1 hτ _ _ _ _ _ _ hr m hm
  refine mem_image_of_mem _ (h (mem_filter.mpr ⟨mem_univ _,?_⟩))
  rw [QR3P.locAt_of hr]
  exact QR3P.usubF_sub_loc _ _ hx

end QAEncoder.Vision
