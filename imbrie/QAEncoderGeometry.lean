import imbrie.QAEncoderStamp
import imbrie.QPCodexPrivateWindow
import imbrie.QPT2Cover
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXEncF
import imbrie.QPBXEncG
import imbrie.QPBXTCLinkCore
import imbrie.QUBxTree
import imbrie.QUY1Tree
import imbrie.QPCodexCellRule
import imbrie.QR3PCells

/-!
# Geometry of a 3Q ply from tree positions and reach containment

Use the cells below the actual tree vertex as its window. The creation note
identifies this window, and projecting a newborn run adds no new root cells.
A second disjoint window forces a strict grade drop, so the weak-stop clause
gives a private cell.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX QPT2Cover QPBXM QPBXT QPBXTC
open QPBXEncF QPBXEncG QPBXTCLink QUBxTree QUY1Tree
open QPCodex QPCodex.CellRule QR3P

namespace QAEncoder
variable {L : ℕ}

/-- The elementary correspondence still needed at each encoder path.
Only its vertex and its labelled operand enter. -/
def Aligned (root : AT) (cut : Note L → Bool) (a : LEx L) (p v : List ℕ) : Prop :=
  ∃ (V : Op L) (S : Finset (Fin L)) (z z' : Config L) (b : CLEx L) (e : CEx L) (y : AT),
    atP a p = some (.un (.conj V) S z z' b.toL) ∧ sub root v = some y ∧ TM y e ∧
      b ∈ labelingsC (stdPlanC cut) e

/-- Containment is needed only for the tracked opaque footprints and slots. -/
def ReachInside (a : LEx L) (p : List ℕ) : Prop :=
  ∀ V S z z' b, atP a p = some (.un (.conj V) S z z' b) →
    ∀ m, Mark m b → sites L (locAt (usubF a) a p) ⊆ m.ext

private theorem mass_lt_of_second {root y : AT} {v w : List ℕ}
    (hpos : ∀ l ∈ lpos root, 1 ≤ leafMass root l)
    (hv : sub root v = some y) (hd : Disjoint (below root v) (below root w))
    (hw : (below root w).Nonempty) : y.mass < root.mass := by
  obtain ⟨l, hl⟩ := hw
  have hl' := below_sub root w hl
  have hlt : 1 ≤ ∑ r ∈ (lpos root) \ below root v, leafMass root r := by
    refine (hpos _ hl').trans (single_le_sum (f := leafMass root) (fun _ _ => Nat.zero_le _) ?_)
    exact mem_sdiff.mpr ⟨hl', fun h => disjoint_left.mp hd h hl⟩
  have hv' := msub_eq_sum hv
  have he : msub root v = y.mass := by unfold msub; rw [hv]
  have hs := sum_sdiff (below_sub root v) (f := leafMass root)
  rw [mass_eq_sum root]
  omega

variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts} {ω : Disorder}
variable {j : ℕ}

/-- Every site strictly between two exposed footprints of the operand is
included. Sites sharing a root cell with a footprint are included as well. -/
def Seen (X : State L) (a : LEx L) (y : ℕ) (p : List ℕ) : Prop :=
  locAt ∅ a p ≠ ∅ ∧
    ∃ u ∈ sites L (locAt (usubF a) a p), ∃ v ∈ sites L (locAt (usubF a) a p),
      rootCell X u.val ≤ y ∧ y ≤ rootCell X v.val

/-- A matched rotation is charged inside the interval that is exactly its
tree vertex's projection. -/
private theorem matched_window (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {cut : Note L → Bool} {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t))
    {d : ℕ} {p v : List ℕ} (hp : Seen (St F γ ω L j) τ.toL d p)
    (hm : Aligned (QPBXY.rootT F γ L ω j i) cut τ.toL p v) (hr : ReachInside τ.toL p) :
    let root := QPBXY.rootT F γ L ω j i
    let X := St F γ ω L j
    ∃ (m : Note L) (y : AT), sub root v = some y ∧ QPBXY.atKey y = some (QPBXY.noteKey m) ∧
      cut m = false ∧ PKOutputs.IsInterval m.ext ∧
      (below root v).biUnion (leafCells root (rootCell X)) = windowCells X m.ext ∧
      d ∈ windowCells X m.ext := by
  intro root X
  obtain ⟨V, S, z, z', b, e, y, hrot, hy, ht, hb⟩ := hm
  obtain ⟨hslot, u, hu, w, hw, h1, h2⟩ := hp
  obtain ⟨m, hmark, hc, hiv⟩ := creation_note h hω hτ hrot hslot
  have hk := mark_key ht hb hmark
  refine ⟨m, y, hy, hk, hc, hiv, ?_, ?_⟩
  · have he := QPBXTCCover.nodeCover_of_legal h L ω hω j i v y m.k m.grade (QPBXY.natSites m.ext) hy hk
    have hsites : QPBXY.natSites m.ext = m.ext.image (fun x : Fin L => x.val) := by
      ext x
      simp [QPBXY.natSites]
    rw [hsites, Finset.image_image] at he
    exact he
  · have hs := hr V S z z' b.toL hrot m hmark
    exact windowCells_interval X hiv _ (mem_image_of_mem _ (hs hu)) _
      (mem_image_of_mem _ (hs hw)) _ h1 h2

/-- The 3Q windows have the required geometry once their positions are
matched to incomparable tree vertices and the local reach stays inside the
marked creation interval. No grade, private-cell or interval hypothesis is
required. -/
theorem geometry_on (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC (cutYO F γ (2/3) L ω j i t)) (texShellAtC F γ ω L j i t))
    (d : ℕ) (B : Finset (List ℕ)) (tp : List ℕ → List ℕ) :
    let root := QPBXY.rootT F γ L ω j i
    let cut := cutYO F γ (2/3) L ω j i t
    (∀ p ∈ B, Seen (St F γ ω L j) τ.toL d p) →
    (∀ p ∈ B, ∀ q ∈ B, p ≠ q → ¬ tp p <+: tp q) →
    (∀ p ∈ B, Aligned root cut τ.toL p (tp p)) →
    (∀ p ∈ B, ReachInside τ.toL p) →
    let ρ := rootCell (St F γ ω L j)
    ∃ W : List ℕ → Finset ℕ,
      (∀ p ∈ B, W p ⊆ (below root (tp p)).biUnion (leafCells root ρ)) ∧
      (∀ p ∈ B, ∀ a ∈ W p, ∀ b ∈ W p, ∀ d, a ≤ d → d ≤ b → d ∈ W p) ∧
      (∀ p ∈ B, (∃ q ∈ B, q ≠ p) →
        ∃ u ∈ W p, u ∉ QUY1Frontier.rep (lpos root) (leafCells root ρ)) ∧
      (∀ p ∈ B, d ∈ W p) := by
  intro root cut hseen hanti hm hr ρ
  let X := St F γ ω L j
  let W (p : List ℕ) := (below root (tp p)).biUnion (leafCells root (rootCell X))
  have geom p (hp : p ∈ B) := matched_window h hω hτ (hseen p hp) (hm p hp) (hr p hp)
  have hmem (p : List ℕ) (hp : p ∈ B) : d ∈ W p := by
    obtain ⟨m, _, _, _, _, _, he, hx⟩ := geom p hp
    have hw : W p = windowCells X m.ext := he
    rw [hw]
    exact hx
  refine ⟨W, (fun _ _ => le_rfl), ?_, ?_, hmem⟩
  · intro p hp
    obtain ⟨m, _, _, _, _, hi, he, _⟩ := geom p hp
    have hw : W p = windowCells X m.ext := he
    rw [hw]
    exact windowCells_interval X hi
  · intro p hp hq
    obtain ⟨q, hq, hne⟩ := hq
    obtain ⟨m, y, hy, hk, hc, _, _, _⟩ := geom p hp
    obtain ⟨l, hl, _⟩ := mem_biUnion.mp (hmem q hq)
    have hgood := QUBxTreeRun.good_runTrees h hω L j
    have hpos : ∀ l ∈ lpos root, 1 ≤ leafMass root l := pos_of_sh _ _ (hgood.sord i)
    have hd := below_disjoint root (hanti p hp q hq hne.symm) (hanti q hq p hp hne)
    have hv := mass_lt_of_second hpos hy hd ⟨l, hl⟩
    have hn : m.grade < QPT2Cover.grade F γ ω L j i :=
      (atKey_mass hk).trans_lt (hv.trans_eq (hgood.mord i))
    have hnstop : ¬ QPBXY.StopAt F γ (2/3) L ω j i (tp p) := by
      intro hstop
      have hcut : StopNoteO F γ (2/3) L ω j i m := Or.inl ⟨hn, tp p, y, hy, hk, hstop⟩
      exact Bool.false_ne_true (hc.symm.trans (decide_eq_true hcut))
    exact privateCell_of_noStop hnstop

end QAEncoder
