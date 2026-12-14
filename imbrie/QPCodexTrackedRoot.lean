import imbrie.QPCpLiveRed
import imbrie.QPLiveMBorn
import imbrie.QPLiveMChron
import imbrie.QPLiveMF3
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXEncG

/-! # Tracked sites and rotation reaches at a physical root

The root shell labels its entire window. All other slots on the actual
expression lie inside it. In particular, the reference-word contact slot
in the general plan never occurs in the exposed part of this run. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover
open QPBXM QPBXT QPBXTC QPBXEncF QPBXEncG QPCpLive QPLiveM

namespace QPCodex

variable {L : ℕ}

/-- An opaque expression hides its contents. Every visible leaf of a physical
record comes from the start state or a table. -/
private def NoRefLeaf : CEx L → Prop
  | .tex _ | .res .. => True
  | .leaf k _ => k ≠ .ref
  | .pinch e | .offd e | .conj _ e | .note _ e => NoRefLeaf e
  | .word _ s _ sh => NoRefLeaf s ∧ ∀ k, NoRefLeaf (sh k)
  | .shell _ _ _ p _ _ cs => NoRefLeaf p ∧ ∀ k, NoRefLeaf (cs k)

private structure NoRefLedger {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, NoRefLeaf (e.ord i)
  pend : ∀ q, NoRefLeaf (e.pend q)
  atom : ∀ a, NoRefLeaf (e.atom a)

private theorem noRef_pass (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}
    (h : NoRefLedger e) : NoRefLedger (e.pass P j) := by
  have shell (a : Weak.AccIx P Y.st) : NoRefLeaf (cshellEx P j e a) :=
    ⟨h.ord _, fun _ => h.atom _⟩
  have seed (s : Weak.Seed P Y.st) : NoRefLeaf (cseedEx P j e s) := by
    obtain ⟨⟨i, k⟩, _⟩ := s
    cases k <;> first | exact h.ord i | trivial
  have word (w : Weak.Word P Y.st) : NoRefLeaf (cwordEx P j e w) :=
    ⟨seed _, fun k => shell (w.2.1.2 k)⟩
  constructor
  · rintro (i | w)
    · exact h.ord i.1
    · exact word w.1
  · rintro ((q | i | w | w) | z)
    · exact h.pend q
    · trivial
    · exact word w.1
    · exact ⟨h.pend _, fun k => shell (w.shells k)⟩
    · exact ⟨trivial, fun k => shell (z.shells k)⟩
  · rintro (a | i)
    · exact h.atom a
    · exact h.ord i.1

private theorem noRef_step {Z : GState L} {e : CExP Z} (g : GData Z)
    (h : NoRefLedger e) : NoRefLedger (e.step g) where
  ord := by
    rintro (i | q)
    · exact h.ord i
    · exact h.pend q.1
  pend q := h.pend q.1
  atom := by
    rintro (a | q)
    · exact h.atom a.1
    · exact fun h => nomatch h

private theorem noRef_run (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    ∀ j, NoRefLedger (texCAt F γ ω L j)
  | 0 => by constructor <;> intro i <;> exact fun h => nomatch h
  | j + 1 => noRef_step _ (noRef_pass _ j (noRef_run F γ ω L j))

private theorem word_slot_empty (cut : Note L → Bool) (c : ℝ) (s : CEx L) {m : ℕ}
    (sh : Fin m → CEx L) (hs : NoRefLeaf s) (k : ℕ) :
    (stdPlanC cut).kidSites (.word c s m sh) k = ∅ := by
  cases s <;> try rfl
  rename_i lk X
  cases lk <;> first | rfl | exact False.elim (hs rfl)

private theorem tracked_subset (cut : Note L → Bool) (W : Finset (Fin L)) :
    ∀ e : CEx L, NoRefLeaf e → QPBXEncFNest.DIn W e → usC (stdPlanC cut) e ⊆ img W
  | .tex _, _, _ | .leaf .., _, _ | .res .., _, _ => empty_subset _
  | .pinch e, hr, hw | .offd e, hr, hw | .conj _ e, hr, hw => by
    change img ∅ ∪ usC (stdPlanC cut) e ⊆ img W
    rw [QPBXBitsGeo.img_empty, empty_union]
    exact tracked_subset cut W e hr hw
  | .note m e, hr, hw => by
    change (if cut m then ∅ else img ∅ ∪ usC (stdPlanC cut) e) ⊆ img W
    cases hm : cut m
    · simpa only [Bool.false_eq_true, ↓reduceIte, QPBXBitsGeo.img_empty, empty_union] using
        tracked_subset cut W e hr hw
    · exact empty_subset _
  | .word c s m sh, hr, hw => by
    simp only [usC, word_slot_empty cut c s sh hr.1, QPBXBitsGeo.img_empty, empty_union, union_subset_iff]
    exact ⟨tracked_subset cut W s hr.1 hw.1,
      biUnion_subset.mpr fun k _ => tracked_subset cut W (sh k) (hr.2 k) (hw.2 k)⟩
  | .shell σ c κ p n nums cs, hr, hw => by
    change img ∅ ∪ (img σ.S ∪ usC (stdPlanC cut) p) ∪
      univ.biUnion (fun k : Fin n => img ∅ ∪ usC (stdPlanC cut) (cs k)) ⊆ img W
    simp only [QPBXBitsGeo.img_empty, empty_union, union_subset_iff]
    exact ⟨⟨QPBXBitsInv.img_mono hw.1, tracked_subset cut W p hr.1 hw.2.1⟩,
      biUnion_subset.mpr fun k _ => tracked_subset cut W (cs k) (hr.2 k) (hw.2.2 k)⟩

/-- Under any cut, all global tracked sites at a legal physical root are
exactly its largest window. This covers every labelling, including zero terms. -/
theorem tracked_eq_rootWindow {F : RuleFam} {γ C θ β : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    usubF (CLEx.toL τ) = img (rootS (texShellAtC F γ ω L j i t)) := by
  rw [(usubF_cpF2_toL _ _ _ hτ).1]
  have hb := fun k => QPBXTCRows.book_of_wf (QPFacts.run_inv h hω L k).1.wf
  have hn := (noRef_run F γ ω L j).ord i
  have hw := (QPBXEncFNest.dinv_texCAt F γ ω L hb j).ord i
  have hp := tracked_subset cut _ _ hn hw
  let S := (sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t).S
  have hsub : usC (stdPlanC cut) ((texCAt F γ ω L j).ord i) ⊆ img S :=
    hp.trans (QPBXBitsInv.img_mono (QPBXEncFNest.phys_sub_winS _ _ (QLWin.dl t) (QLWin.dr t)))
  change img ∅ ∪ (img S ∪ (img ∅ ∪ usC (stdPlanC cut) ((texCAt F γ ω L j).ord i))) ∪
    univ.biUnion (fun _ : Fin t.conns.length => img ∅ ∪ (∅ : Finset ℤ)) = img S
  simp only [QPBXBitsGeo.img_empty, empty_union, union_eq_left.mpr hsub]
  exact union_eq_left.mpr (biUnion_subset.mpr fun _ _ => empty_subset _)

/-- Opaque factors and rotations contribute only where the global tracked
set allows them to act. Slot labels are included separately. -/
private theorem reach_subset {U : Finset ℤ} :
    ∀ a : LEx L, usubF a ⊆ U → reachF U a ⊆ U
  | .opq _, _ => inter_subset_left
  | .un k S _ _ a, h => by
    have hS : img S ⊆ U := subset_union_left.trans h
    have ha : usubF a ⊆ U := subset_union_right.trans h
    refine union_subset (union_subset hS (reach_subset a ha)) ?_
    cases k <;> first | exact inter_subset_left | exact empty_subset _
  | .word _ _ _ _ a m S _ _ sh, h => by
    have hs := subset_union_left.trans h
    have hk (k : Fin m) : img (S k) ∪ usubF (sh k) ⊆ U :=
      (subset_biUnion_of_mem (fun l => img (S l) ∪ usubF (sh l)) (mem_univ k)).trans
        (subset_union_right.trans h)
    exact union_subset (union_subset (subset_union_left.trans hs)
        (reach_subset a (subset_union_right.trans hs)))
      (biUnion_subset.mpr fun k _ => union_subset (subset_union_left.trans (hk k))
        (reach_subset (sh k) (subset_union_right.trans (hk k))))

private theorem tracked_at {a : LEx L} : ∀ (p : List ℕ) (τ : LEx L),
    atP τ p = some a → usubF a ⊆ usubF τ
  | [], τ, hp => by rw [atP_nil] at hp; cases hp; exact subset_rfl
  | _ :: _, .opq _, hp | (_ + 1) :: _, .un .., hp => by cases hp
  | 0 :: p, .un _ _ _ _ b, hp => (tracked_at p b hp).trans subset_union_right
  | 0 :: p, .word _ _ _ _ b _ _ _ _ _, hp =>
      (tracked_at p b hp).trans (subset_union_right.trans subset_union_left)
  | (k + 1) :: p, .word _ _ _ _ _ m S _ _ cs, hp => by
    simp only [atP] at hp
    split at hp
    · rename_i h
      exact (tracked_at p (cs ⟨k,h⟩) hp).trans (subset_union_right.trans
        ((subset_biUnion_of_mem (fun l => img (S l) ∪ usubF (cs l))
          (mem_univ (⟨k,h⟩ : Fin m))).trans subset_union_right))
    · cases hp

/-- At every rotation of a physically labelled root, the third encoder's
full child reach lies inside the root window. -/
theorem rotation_reach_sub_rootWindow {F : RuleFam} {γ C θ β : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (cut : Note L → Bool) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t))
    (p : List ℕ) {V : Op L} {S : Finset (Fin L)} {z z' : Config L} {a : LEx L}
    (hp : atP (CLEx.toL τ) p = some (.un (.conj V) S z z' a)) :
    img S ∪ reachF (usubF (CLEx.toL τ)) a ⊆ img (rootS (texShellAtC F γ ω L j i t)) := by
  rw [← tracked_eq_rootWindow h hω j i t cut hτ]
  have hsub := tracked_at p _ hp
  exact union_subset (subset_union_left.trans hsub) (reach_subset a (subset_union_right.trans hsub))

/-- The entire physical universe available for whole-run rotation charges
costs at most 309 per unit of grade across all earlier clocks, counting
each site once per clock. Multiplicity of the rotations is a separate input. -/
theorem tracked_birth_mass_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder} (j : ℕ)
    (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx) (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) :
    ((∑ s ∈ range j, (QPBXEncFChk.runsMeet (newCells (QXFinal3.F3 P q) γ ω L s)
      (rootS (texShellAtC (QXFinal3.F3 P q) γ ω L j i t))).card : ℕ) : ℝ) ≤
      309 * grade (QXFinal3.F3 P q) γ ω L j i := by
  have hb := bornRunR_F3 hγ L ω hf.1 hf.2.1 j (rootS (texShellAtC (QXFinal3.F3 P q) γ ω L j i t))
  have hs := scaleR_F3 hγ L ω j i t hf
  have hw := rootWinR_F3_549 hγ L ω j i t hf
  have hn : (0 : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := Nat.cast_nonneg _
  linarith

end QPCodex

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPCodex
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {L : ℕ}

theorem tracked_birth_mass_F3g {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ω : Disorder} (j : ℕ)
    (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx) (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t) :
    ((∑ s ∈ range j, (QPBXEncFChk.runsMeet (newCells (QXFinal3.F3g Crec P q) γ ω L s)
      (rootS (texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t))).card : ℕ) : ℝ) ≤
      309 * grade (QXFinal3.F3g Crec P q) γ ω L j i := by
  have hb := bornRunR_F3g hγ L ω hf.1 hf.2.1 j (rootS (texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t))
  have hs := scaleR_F3g hγ L ω j i t hf
  have hw := rootWinR_F3_549g hγ L ω j i t hf
  have hn : (0 : ℝ) ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := Nat.cast_nonneg _
  linarith

end QPCodex
