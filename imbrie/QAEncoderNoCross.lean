import imbrie.QAEncoderIntervals
import imbrie.QAEncoderExtent

/-! # A tracked connector cannot span an active principal

If the connector reaches through the whole reading window of a
principal, its creation note covers all projected cells of the
principal's creation note. The notes are on incomparable branches.
The occurrence cut would therefore have removed the principal.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX

namespace QAEncoder.Launch
variable {L : ℕ}

theorem hull_inside {D : Finset ℤ} {W : Finset (Fin L)} (hw : PKOutputs.IsInterval W)
    (hd : D ⊆ QPBXT.img W) : QREBGuide.hullI D ⊆ QPBXT.img W := by
  intro z hz
  obtain ⟨_,hl,_,hr,h₁,h₂⟩ := bracket hz
  obtain ⟨u,hu,rfl⟩ := QPBXBitsGeo.mem_img'.mp (hd hl)
  obtain ⟨v,hv,rfl⟩ := QPBXBitsGeo.mem_img'.mp (hd hr)
  let i : Fin L := ⟨z.toNat, by omega⟩
  exact QPBXBitsGeo.mem_img'.mpr ⟨i,hw _ _ _ hu hv
    (Fin.le_def.mpr (by dsimp [i]; omega)) (Fin.le_def.mpr (by dsimp [i]; omega)),
    by dsimp [i]; omega⟩

theorem smaller {root y : QUBxTree.AT} {v w : List ℕ}
    (hpos : ∀ l ∈ QUY1Tree.lpos root, 1 ≤ QUY1Tree.leafMass root l)
    (hv : QUY1Tree.sub root v = some y) (hd : Disjoint (QUY1Tree.below root v) (QUY1Tree.below root w))
    (hw : (QUY1Tree.below root w).Nonempty) : y.mass < root.mass := by
  obtain ⟨l, hl⟩ := hw
  have hlt : 1 ≤ ∑ r ∈ (QUY1Tree.lpos root) \ QUY1Tree.below root v, QUY1Tree.leafMass root r := by
    refine (hpos l (QUY1Tree.below_sub _ _ hl)).trans (single_le_sum
      (f := QUY1Tree.leafMass root) (fun _ _ => Nat.zero_le _) ?_)
    exact mem_sdiff.mpr ⟨QUY1Tree.below_sub _ _ hl, fun h => disjoint_left.mp hd h hl⟩
  have hv' := QUY1Tree.msub_eq_sum hv
  have he : QUY1Tree.msub root v = y.mass := by unfold QUY1Tree.msub; rw [hv]
  have hs := sum_sdiff (QUY1Tree.below_sub root v) (f := QUY1Tree.leafMass root)
  rw [QUY1Tree.mass_eq_sum root]
  omega

def Apart (p r : Path) : Prop := ¬ p <+: r ∧ ¬ r <+: p

theorem Apart.extend {p r u v : Path} (h : Apart p r) (hu : p <+: u) (hv : r <+: v) :
    Apart u v := by
  have hh {s : Path} (hp : p <+: s) (hr : r <+: s) : False := by
    rcases le_total p.length r.length with hle | hle
    · exact h.1 (List.prefix_of_prefix_length_le hp hr hle)
    · exact h.2 (List.prefix_of_prefix_length_le hr hp hle)
  exact ⟨fun he => hh (hu.trans he) hv,fun he => hh hu (hv.trans he)⟩

theorem apart (p : Path) (k : ℕ) : Apart (p ++ [0,0]) (p ++ [k+1]) := by
  have h₀ : Apart (p ++ [0]) (p ++ [k+1]) := by
    constructor <;> intro he <;> have := he.eq_of_length (by simp) <;> simp at this
  exact h₀.extend ⟨[0],by simp [List.append_assoc]⟩ (List.prefix_refl _)

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}
variable {γ : ℝ} {ω : Disorder} {j : ℕ}
local notation "F" => QXFinal3.F3g Crec P q

omit [QRPC.Adm Crec] in
theorem stamp (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t)
    {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t))
      (QPBXTC.texShellAtC F γ ω L j i t))
    {p v : Path} {T S z z' b}
    (hp : QPBXEncG.atP τ.toL p = some (.un (.conj T) S z z' b))
    (hn : QPBXEncF.usubF (.un (.conj T) S z z' b) ≠ ∅)
    (ha : Aligned (QPBXY.rootT F γ L ω j i) (QPBXTCLink.cutYO F γ (2/3) L ω j i t) τ.toL p v) :
    let root := QPBXY.rootT F γ L ω j i
    let X := QPT2Cover.St F γ ω L j
    ∃ m y, Mark m b ∧ QUY1Tree.sub root v = some y ∧ QPBXY.atKey y = some (QPBXY.noteKey m) ∧
      QPBXTCLink.cutYO F γ (2/3) L ω j i t m = false ∧ PKOutputs.IsInterval m.ext ∧
      (QUY1Tree.below root v).biUnion (QUY1Tree.leafCells root (QUY1Tree.rootCell X)) =
        QPCodex.windowCells X m.ext ∧
      QREBGuide.hullI (QPBXEncF.usubF (.un (.conj T) S z z' b)) ⊆ QPBXT.img m.ext := by
  intro root X
  obtain ⟨V,R,u,w,c,e,y,hq,hy,ht,hc⟩ := ha
  rw [hp] at hq
  cases hq
  have h := QXFinal.legal_X P.densityBound hγ
  obtain ⟨m,hm,hcut,hiv⟩ := creation_note h hf.1 hτ hp (by rwa [QR3P.locAt_of hp,QR3P.ply_loc_empty])
  have hk := mark_key ht hc hm
  refine ⟨m,y,hm,hy,hk,hcut,hiv,?_,hull_inside hiv ?_⟩
  · have he := QPBXTCCover.nodeCover_of_legal h L ω hf.1 j i v y m.k m.grade (QPBXY.natSites m.ext) hy hk
    have hsites : QPBXY.natSites m.ext = m.ext.image (fun x : Fin L => x.val) := by
      ext x
      simp [QPBXY.natSites]
    rw [hsites,Finset.image_image] at he
    exact he
  · have hr := Reach.inside h hf.1 hτ p _ _ _ _ _ hp m hm
    intro x hx
    obtain ⟨i,_,rfl⟩ := QPBXBitsGeo.mem_img'.mp (QPBXEncFRec.usubF_sub _ hx)
    refine QPBXBitsGeo.mem_img'.mpr ⟨i,hr (mem_filter.mpr ⟨mem_univ _,?_⟩),rfl⟩
    rw [QR3P.locAt_of hp]
    exact QR3P.usubF_sub_loc _ _ hx

theorem no_cross (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t)
    {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t))
      (QPBXTC.texShellAtC F γ ω L j i t))
    {p r : Path} {a b : QPBXT.LEx L} {W : Finset (Fin L)}
    (hp : QPBXEncG.atP τ.toL p = some a) (hr : QPBXEncG.atP τ.toL r = some b) (hd : Apart p r)
    (hw : Extent.Within W a) (hb : Begins b)
    (ha : QPBXEncF.usubF a ≠ ∅) (hn : QPBXEncF.usubF b ≠ ∅) :
    ¬ QPBXT.img W ⊆ QREBGuide.hullI (QPBXEncF.usubF b) := by
  intro hx
  obtain ⟨u,T,S,z,z',c,hu,he,hm⟩ := hw ha
  obtain ⟨v,V,R,y,y',d,hv,he'⟩ := hb hn
  let P₁ := p ++ u
  let P₂ := r ++ v
  let B : Finset Path := {P₁,P₂}
  have hp' := (QPBXEncG.atP_append _ _ _ _ hp).trans hu
  have hr' := (QPBXEncG.atP_append _ _ _ _ hr).trans hv
  have hne : Apart P₁ P₂ := hd.extend (List.prefix_append _ _) (List.prefix_append _ _)
  have hd' : P₁ ≠ P₂ := fun h => hne.1 (h ▸ List.prefix_refl _)
  have h₁ : P₁ ∈ B := mem_insert_self _ _
  have h₂ : P₂ ∈ B := mem_insert_of_mem (mem_singleton_self _)
  have hrot : ∀ s ∈ B, ∃ T S z z' b, QPBXEncG.atP τ.toL s = some (.un (.conj T) S z z' b) := by
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact ⟨_,_,_,_,_,hp'⟩
    · rw [mem_singleton.mp hs]
      exact ⟨_,_,_,_,_,hr'⟩
  have hanti : ∀ s ∈ B, ∀ t ∈ B, s <+: t → s = t := by
    intro s hs t ht hst
    simp only [B,mem_insert,mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      first | rfl | exact (hne.1 hst).elim | exact (hne.2 hst).elim
  obtain ⟨f,hf₁,hf₂⟩ := Coordinates.tree_map hγ hf hτ B hrot hanti
  obtain ⟨m,A,hmc,hs,hk,hcut,_,hproj,_⟩ := stamp hγ hf hτ hp' (by rwa [he]) (hf₂ _ h₁)
  obtain ⟨n,_,_,_,_,_,_,hproj',hsub⟩ := stamp hγ hf hτ hr' (by rwa [he']) (hf₂ _ h₂)
  rw [he'] at hsub
  let root := QPBXY.rootT F γ L ω j i
  let X := QPT2Cover.St F γ ω L j
  have hmn : m.ext ⊆ n.ext := by
    intro x hx'
    obtain ⟨y,hy,hy'⟩ := QPBXBitsGeo.mem_img'.mp
      (hsub (hx (QPBXBitsGeo.mem_img'.mpr ⟨x,hm m hmc hx',rfl⟩)))
    have : y = x := Fin.ext (by exact_mod_cast hy')
    exact this ▸ hy
  have hdis := QUY1Tree.below_disjoint root (hf₁ _ h₁ _ h₂ hd') (hf₁ _ h₂ _ h₁ hd'.symm)
  have hcover : QUY1Frontier.Covered (QUY1Tree.lpos root)
      (QUY1Tree.leafCells root (QUY1Tree.rootCell X)) (QUY1Tree.below root (f P₁)) := by
    intro l hl x hx'
    have hy : x ∈ QPCodex.windowCells X m.ext := by
      rw [← hproj]
      exact mem_biUnion.mpr ⟨l,hl,hx'⟩
    have hz : x ∈ QPCodex.windowCells X n.ext := image_mono _ hmn hy
    rw [← hproj'] at hz
    obtain ⟨k,hk,hk'⟩ := mem_biUnion.mp hz
    exact ⟨k,QUY1Tree.below_sub _ _ hk,fun hh => disjoint_left.mp hdis hh hk,hk'⟩
  have hpos := QUBxTreeRun.good_runTrees (QXFinal.legal_X P.densityBound hγ) hf.1 L j
  have hex : (QUY1Tree.below root (f P₂)).Nonempty := by
    obtain ⟨x,hx'⟩ := nonempty_iff_ne_empty.mpr hn
    obtain ⟨z,hz,_⟩ := QPBXBitsGeo.mem_img'.mp (hsub (hull_of_between hx' hx' le_rfl le_rfl))
    have hh : QUY1Tree.rootCell X z.val ∈ QPCodex.windowCells X n.ext := mem_image_of_mem _ hz
    rw [← hproj'] at hh
    obtain ⟨l,hl,_⟩ := mem_biUnion.mp hh
    exact ⟨l,hl⟩
  have hlt := smaller (QPBXTCLink.pos_of_sh _ _ (hpos.sord i)) hs hdis hex
  have hg : m.grade < QPT2Cover.grade F γ ω L j i :=
    (QPBXTCLink.atKey_mass hk).trans_lt (hlt.trans_eq (hpos.mord i))
  have hc : QPBXTCLink.StopNoteO F γ (2/3) L ω j i m :=
    Or.inl ⟨hg, f P₁,A,hs,hk,Or.inr (Or.inl hcover)⟩
  exact Bool.false_ne_true (hcut.symm.trans (decide_eq_true hc))

end QAEncoder.Launch
