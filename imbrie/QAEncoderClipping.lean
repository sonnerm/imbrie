import imbrie.QAEncoderExtent
import imbrie.QAEncoderBits
import imbrie.QAEncoderSlots

/-! # The physical content of connector jumps

Each actual numerator samples its own connector, not an arbitrary atom.
On all sites tracked in that connector the sampling operation is simply
replacement by the common plus configuration outside the reading window.
Thus a jump is precisely the set of nonplus tracked labels outside that
window. Opaque outer connectors have no such labels.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW

namespace QAEncoder.Thread
variable {L : ℕ}

/-- The connector index is the same in the reading point and in its child. -/
theorem own_depths (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx)
    (k : Fin t.conns.length) (q : ℝ × (Config L → Config L)) (hq : q ∈ QPBXTC.numD X i t k) :
    ∃ l r, q.2 = QLShell.zc X (t.conns.get k) (QPBXTC.wd X i l r) := by
  cases t <;> obtain ⟨k,hk⟩ := k <;>
    simp [ShellIx.conns] at hk <;> (first | subst k | interval_cases k) <;>
    simp only [QPBXTC.numD, QPBXTC.numDs, QPBXTC.dPair, QPBXTC.dQuad, List.getD_cons_zero,
      List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
    first
      | (rcases hq with rfl | rfl <;> exact ⟨_,_,rfl⟩)
      | (rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨_,_,rfl⟩)

private theorem interval (X : State L) (i : X.ord.idx) (l r : ℕ) :
    PKOutputs.IsInterval (QPBXTC.wd X i l r) := by
  intro x y z hx hy hz hz'
  rw [QPBXTC.wd,QLWin.mem_winS] at hx hy ⊢
  have h₁ := Fin.le_def.mp (QPBXW3.cellOf_mono X.part hz)
  have h₂ := Fin.le_def.mp (QPBXW3.cellOf_mono X.part hz')
  omega

def Clipped (p : Config L) : QPBXTC.CLEx L → Prop
  | .opq _ => True
  | .un _ _ _ _ a => Clipped p a
  | .word _ _ _ _ a _ _ _ _ as => Clipped p a ∧ ∀ i, Clipped p (as i)
  | .shell _ _ _ _ _ _ a _ nums _ _ _ as =>
    Clipped p a ∧ ∀ i, Clipped p (as i) ∧ ∀ q ∈ nums i, ∃ W : Finset (Fin L),
      PKOutputs.IsInterval W ∧ Extent.Within W a.toL ∧
      (∀ u (x : Fin L), (x.val : ℤ) ∈ QPBXEncF.usubF (as i).toL → x ∉ W → q.2 u x = p x) ∧
      ∀ u, changeSet u (q.2 u) ∩ QPBXEncF.usubF (as i).toL =
        (changeSet u p ∩ QPBXEncF.usubF (as i).toL) \ QPBXT.img W

private def Reads (p : Config L) : QPBXTC.CEx L → Prop
  | .tex _ | .leaf .. | .res .. => True
  | .note _ e | .conj _ e | .offd e | .pinch e => Reads p e
  | .word _ a _ as => Reads p a ∧ ∀ i, Reads p (as i)
  | .shell _ _ _ a _ nums as =>
    Reads p a ∧ ∀ i, Reads p (as i) ∧ ∀ q ∈ nums i, ∃ B W : Finset (Fin L),
      QPBXEncFNest.DIn B (as i) ∧ PKOutputs.IsInterval W ∧
      (∀ cut b, b ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) a → Extent.Within W b.toL) ∧
      ∀ u : Config L, ∀ x ∈ B, q.2 u x = if x ∈ W then u x else p x

private theorem mem_change (u v : Config L) (x : Fin L) :
    (x.val : ℤ) ∈ changeSet u v ↔ u x ≠ v x := by
  rw [changeSet, QPBXBitsGeo.mem_img']
  constructor
  · rintro ⟨y,hy,he⟩
    have : y = x := Fin.ext (by exact_mod_cast he)
    exact this ▸ (mem_filter.mp hy).2
  · exact fun h => ⟨x, mem_filter.mpr ⟨mem_univ _,h⟩, rfl⟩

private theorem clipped_change {B W : Finset (Fin L)} {D : Finset ℤ} {p u v : Config L}
    (h : D ⊆ QPBXT.img B) (hv : ∀ x ∈ B, v x = if x ∈ W then u x else p x) :
    changeSet u v ∩ D = (changeSet u p ∩ D) \ QPBXT.img W := by
  ext z
  by_cases hz : z ∈ D
  · obtain ⟨x, hx, rfl⟩ := QPBXBitsGeo.mem_img'.mp (h hz)
    have hw : (x.val : ℤ) ∈ QPBXT.img W ↔ x ∈ W := by
      rw [QPBXBitsGeo.mem_img']
      constructor
      · rintro ⟨y,hy,he⟩
        have : y = x := Fin.ext (by exact_mod_cast he)
        exact this ▸ hy
      · exact fun hh => ⟨x, hh, rfl⟩
    by_cases hh : x ∈ W <;> simp [mem_change, hz, hv x hx, hw, hh]
  · simp [hz]

private def Good (p : Config L) (e : QPBXTC.CEx L) (a : QPBXTC.CLEx L) : Prop :=
  Clipped p a ∧ ∀ B, QPBXEncFNest.DIn B e → QPBXEncF.usubF a.toL ⊆ QPBXT.img B

private theorem un_good {p : Config L} {e e' : QPBXTC.CEx L} {a : QPBXTC.CLEx L}
    {k : QPBXT.UKind L} {S : Finset (Fin L)} {z z' : Config L}
    (h : Good p e a) (hs : S = ∅) (he : ∀ B, QPBXEncFNest.DIn B e' → QPBXEncFNest.DIn B e) :
    Good p e' (.un k S z z' a) := by
  refine ⟨h.1, fun B hb => ?_⟩
  rw [QPBXTC.CLEx.toL, QPBXEncF.usubF, hs, QPBXBitsGeo.img_empty, empty_union]
  exact h.2 B (he B hb)

private theorem labels_good (p : Config L) (cut : QPBXM.Note L → Bool) :
    ∀ (e : QPBXTC.CEx L), Reads p e → ∀ a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) e,
      Slots a → Good p e a
  | .tex _, _, _, ha, _ | .leaf .., _, _, ha, _ | .res .., _, _, ha, _ => by
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨trivial, fun _ _ => empty_subset _⟩
  | .pinch e, hr, _, ha, hs | .offd e, hr, _, ha, hs | .conj _ e, hr, _, ha, hs => by
    obtain ⟨_, _, b, hb, rfl⟩ := QPBXLabInj.mem_unItems ha
    exact un_good (labels_good p cut e hr b hb hs.2) hs.1 (fun _ h => h)
  | .note d e, hr, _, ha, hs => by
    rw [QPBXTC.labelingsC] at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨trivial, fun _ _ => empty_subset _⟩
    · obtain ⟨_, _, b, hb, rfl⟩ := QPBXLabInj.mem_unItems ha
      exact un_good (labels_good p cut e hr b hb hs.2) hs.1 (fun _ h => h)
  | .word c a m as, hr, _, ha, hs => by
    obtain ⟨_, b, _, _, bs, _, hb, _, hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_word ha
    have h₀ := labels_good p cut a hr.1 b hb hs.2.1
    have h₁ (i : Fin m) := labels_good p cut (as i) (hr.2 i) (bs i) (hbs i) (hs.2.2 i).2.2
    refine ⟨⟨h₀.1, fun i => (h₁ i).1⟩,fun B hB => ?_⟩
    rw [QPBXTC.CLEx.toL, QPBXEncF.usubF, hs.1, QPBXBitsGeo.img_empty, empty_union]
    refine union_subset (h₀.2 B hB.1) (biUnion_subset.mpr fun i _ => ?_)
    have hki : (QPBXTC.stdPlanC cut).kidSites (QPBXTC.CEx.word c a m as) (i.val+1) = ∅ := (hs.2.2 i).1
    rw [hki, QPBXBitsGeo.img_empty, empty_union]
    exact (h₁ i).2 B (hB.2 i)
  | .shell σ c κ a m nums as, hr, _, ha, hs => by
    obtain ⟨_, b, _, _, bs, _, hb, _, hbs, rfl⟩ := QPBXLabInj.mem_labelingsC_shell ha
    have h₀ := labels_good p cut a hr.1 b hb hs.2.1
    have h₁ (i : Fin m) := labels_good p cut (as i) (hr.2 i).1 (bs i) (hbs i) (hs.2.2 i).2.2
    refine ⟨⟨h₀.1,fun i => ⟨(h₁ i).1,fun q hq => ?_⟩⟩,fun B hB => ?_⟩
    · obtain ⟨B,W,hB,hi,hp,hw⟩ := (hr.2 i).2 q hq
      refine ⟨W,hi,hp cut b hb,?_,fun u => clipped_change ((h₁ i).2 _ hB) (hw u)⟩
      intro u x hx hn
      obtain ⟨y,hy,he⟩ := QPBXBitsGeo.mem_img'.mp ((h₁ i).2 _ hB hx)
      have : y = x := Fin.ext (by exact_mod_cast he)
      subst y
      rw [hw u _ hy,ite_eq_right hn]
    · rw [QPBXTC.CLEx.toL, QPBXEncF.usubF, QPBXEncF.usubF, QPBXBitsGeo.img_empty, empty_union]
      refine union_subset (union_subset (QPBXBitsInv.img_mono hB.1) (h₀.2 B hB.2.1))
        (biUnion_subset.mpr fun i _ => ?_)
      change QPBXT.img (∅ : Finset (Fin L)) ∪ QPBXEncF.usubF (bs i).toL ⊆ QPBXT.img B
      rw [QPBXBitsGeo.img_empty, empty_union]
      exact (h₁ i).2 B (hB.2.2 i)

private structure ReadingLedger (p : Config L) {Y : GState L} (e : QPBXTC.CExP Y) : Prop where
  ord : ∀ i, Reads p (e.ord i)
  pend : ∀ i, Reads p (e.pend i)
  atom : ∀ i, Reads p (e.atom i)

private theorem reading_pass (P : Params) (j : ℕ) {Y : GState L} {e : QPBXTC.CExP Y}
    (h : ReadingLedger Y.st.plus e) (hd : QPBXEncFNest.DInv e)
    (hp : ∀ i cut b, b ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (.offd (e.ord i)) →
      Extent.Within (Y.st.part.phys (Y.st.ord.entry i).book) b.toL) :
    ReadingLedger Y.st.plus (e.pass P j) := by
  have sh (x : Weak.AccIx P Y.st) : Reads Y.st.plus (QPBXTC.cshellEx P j e x) := by
    refine ⟨h.ord _, fun i => ⟨h.atom _, fun q hq => ?_⟩⟩
    obtain ⟨l,r,hw⟩ := own_depths Y.st x.1.1 x.1.2 i q hq
    refine ⟨_, QPBXTC.wd Y.st x.1.1 l r, hd.atom _, interval _ _ _ _, ?_, fun u k hk => ?_⟩
    · exact fun cut b hb => (hp _ cut b hb).mono (QPBXEncFNest.phys_sub_winS _ _ _ _)
    rw [hw]
    simp only [QLShell.zc, MBL.splice, hk, ↓reduceIte]
  have seed (s : Weak.Seed P Y.st) : Reads Y.st.plus (QPBXTC.cseedEx P j e s) := by
    obtain ⟨⟨i, k⟩, _⟩ := s
    cases k <;> first | exact h.ord i | exact True.intro
  have work (w : Weak.Word P Y.st) : Reads Y.st.plus (QPBXTC.cwordEx P j e w) :=
    ⟨seed _, fun _ => sh _⟩
  constructor
  · rintro (i | w)
    · exact h.ord _
    · exact work _
  · rintro ((q | i | w | w) | z)
    · exact h.pend _
    · exact True.intro
    · exact work _
    · exact ⟨h.pend _,fun _ => sh _⟩
    · exact ⟨True.intro,fun _ => sh _⟩
  · rintro (a | i)
    · exact h.atom _
    · exact h.ord _

private theorem reading_step {p : Config L} {Z : GState L} {e : QPBXTC.CExP Z} (g : GData Z)
    (h : ReadingLedger p e) : ReadingLedger p (e.step g) where
  ord := by
    rintro (i | q)
    · exact h.ord _
    · exact h.pend _
  pend _ := h.pend _
  atom := by
    rintro (a | t)
    · exact h.atom _
    · exact True.intro

private theorem reading_run (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ)
    (hb : ∀ j, I1RPShell.Book (F.runAt γ ω L j).1) :
    ∀ j, ReadingLedger (F.plus L) (QPBXTC.texCAt F γ ω L j)
  | 0 => ⟨fun _ => True.intro,fun _ => True.intro,fun _ => True.intro⟩
  | j+1 => by
    apply reading_step
    have hp := reading_run F γ ω L hb j
    have he : (F.runAt γ ω L j).1.st.plus = F.plus L := Trace.plus_constant F γ ω L j
    rw [← he] at hp
    have hh := reading_pass (F.Pr γ ω) j hp (QPBXEncFNest.dinv_texCAt F γ ω L hb j)
      (Extent.principal F γ ω L j)
    rw [he] at hh
    exact hh

theorem atom_footprint {F : QPRun.RuleFam} {γ C θ β : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K)
    {ω : Disorder} (hω : AJGood.UnitBox ω) {j : ℕ} {i : (QPT2Cover.St F γ ω L j).aIdx}
    {cut : QPBXM.Note L → Bool} {a : QPBXTC.CLEx L}
    (ha : a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) ((QPBXTC.texCAt F γ ω L j).atom i))
    (hs : Slots a) :
    ∀ B, QPBXEncFNest.DIn B ((QPBXTC.texCAt F γ ω L j).atom i) →
      QPBXEncF.usubF a.toL ⊆ QPBXT.img B := by
  have hb := fun k => QPBXTCRows.book_of_wf (QPFacts.run_inv h hω L k).1.wf
  exact (labels_good _ _ _ ((reading_run F γ ω L hb j).atom i) a ha hs).2

theorem physical_clipped {F : QPRun.RuleFam} {γ C θ β : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K)
    {ω : Disorder} (hω : AJGood.UnitBox ω) {j : ℕ}
    {i : (QPT2Cover.St F γ ω L j).ord.idx} {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx}
    {cut : QPBXM.Note L → Bool} {τ : QPBXTC.CLEx L}
    (ha : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTC.texShellAtC F γ ω L j i t)) :
    Clipped (F.plus L) τ := by
  have hb := fun k => QPBXTCRows.book_of_wf (QPFacts.run_inv h hω L k).1.wf
  have hr : Reads (F.plus L) (QPBXTC.texShellAtC F γ ω L j i t) :=
    ⟨(reading_run F γ ω L hb j).ord i, fun _ => ⟨True.intro,fun _ _ =>
      ⟨∅,univ,True.intro,fun _ _ _ _ _ _ _ => mem_univ _,
        fun cut b hb => (Extent.principal F γ ω L j _ cut b hb).mono (subset_univ _),
        fun _ _ hx => (notMem_empty _ hx).elim⟩⟩⟩
  exact (labels_good _ _ _ hr τ ha (physical_slots ha)).1

end QAEncoder.Thread
