import imbrie.QRM7W9G0
import imbrie.QRM7W9G
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPBXTCStopRule
import imbrie.QPBXTermsC
import imbrie.QPClsWin
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QRL6
import imbrie.QRM7
import imbrie.QRM7W9S

/-! # QFClsW9 · the re-frozen W9 leaf of the `cls` field: coefficient 15, zero-span leaf groups

QA workflow, lead `cls`, round 1 (2026-12-10). Log: `QF_CLS_log.md`. New file; nothing existing edited.

**Why a re-freeze.** `QRM7.TailBridgeStmt` (`QRM7W9G.lean`) asks, at every qualifying thin node, for a passive
tail of the root of projected length `≥ (5/33)·s·grade`. At a crowded principal the paid mass can be close to
half the original grade (`QR_M7_W9B_log.md` §2); the node's own principal then spans `≥ grade/2` projected cells,
and after removing the thin active hull (`< grade/12`) one side has length `> 5·grade/24` only, while `33/5`
needs `5·grade/11`. Nothing in the hypotheses controls the root beyond the node, so the statement is judged very
likely false there [J]; it is not refuted (no concrete run). The consumer needs much less: `ThinAnchorR … 43`
(`QRM7W9.lean`) is met at coefficient `15` (two gap ends: `30 n`; zero-span groups: `(78/19)(n/10)`; boundary
anchor: `n`; total `≤ 32 n`), and `5·grade/24 ≥ grade/5 = s·grade/15` at `s = 3` (`side15` below).

**Second change: the `E` split.** `QRM7.EGeo` reads the maximal zero-span positions `maxZ` of `rootT`. These
include `gcons`/`ccons` list suffixes (the rest of a generator list, the rest of a connector list), whose leaf cells
need not form an interval, so `pt0` (projection of the least cell) need not be the point where such an operand
meets a node; and the operands of CP2-B §5 (complete current generators, partial words, seeds, principals,
connectors) are not single positions of `rootT` (a partial word is the seed plus a prefix of the generator list).
The re-frozen leaf lets the proof choose the zero-span groups: any family of pairwise disjoint sets of leaves of
`rootT`, each of projected length `0`, priced at `(78/19)·mass`. Their total mass is `≤ D′ ≤ n/10` by the
argument of G4 (`QUY1Budget.zspan_cells` takes arbitrary disjoint leaf sets; `QFClsW9C.g4grp_F3g`).

* `gMass`, `ZGroupFam`: zero-span leaf-group families and their masses.
* **`TailCover15 F γ cut Z`** (the W9 leaf of `cls`): per surviving term, a gap family in `π I_root` and a zero-span
  group family, such that every qualifying thin node (hypotheses of `QRM7.G1Stmt`) has a gap end in its projected
  hull with `grade·s ≤ 15·|g|`, or a group point in its projected hull with `grade ≤ (78/19)·mass`.
* **`TailOrGroup15 F γ cut Z`** (route (b) target): the gap alternative in the root-activity form of
  `QRM7.TailBridgeStmt` (left or right passive tail of the root, coefficient `15`), or a group anchor; no `EGeo`.
* `tailCover15_of_tailOrGroup15 : RootIvStmt → TailOrGroup15 → TailCover15` (`QRM7.gapPure`).
* **`NodeSpan2Stmt`** (route sub-leaf B1): at every occurrence, the principal of a qualifying node has two
  non-repeated cells whose projections lie in its projected hull and differ by at least half its grade.
* **`ActProjStmt`** (route sub-leaf B1b): the projected active hull of a thin row is shorter than `grade/12`.
* `side15` (proved, pure): B1 and B1b leave one side of length `≥ grade/5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cover QPBXTC QPBXTCStop

namespace QFClsW9

open CLEx QPBXTCCert QPBXTCCertYC QPBXTCCls QPClsWin QRL6 QRM7

section Defs
variable (F : RuleFam) (γ : ℝ)

/-- The mass of a set of leaf positions of the root's tree. -/
def gMass (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (A : Finset (List ℕ)) : ℕ :=
  ∑ l ∈ A, QUY1Tree.leafMass (QPBXY.rootT F γ L ω j i) l

/-- **A zero-span leaf-group family** of the root's tree: pairwise disjoint sets of leaf positions, each of
projected length `0` (all its cells repeated). -/
def ZGroupFam (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (S : Finset (Finset (List ℕ))) : Prop :=
  (∀ A ∈ S, A ⊆ QUY1Tree.lpos (QPBXY.rootT F γ L ω j i)) ∧
    (↑S : Set (Finset (List ℕ))).PairwiseDisjoint id ∧
    ∀ A ∈ S, QUY1Frontier.plen (QUY1Tree.lpos (QPBXY.rootT F γ L ω j i))
      (QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j))) A = 0

/-- **`TailCover15` (the W9 leaf of `cls`, re-frozen 2026-12-10).** At every surviving term of every capped
shell there are a gap family `G` inside `π I_root`, a zero-span leaf-group family `S` and a point `pt A` for each
group, such that every tagged entry that is non-root, not `Z`, not projected-prebirth, of grade `> 144`, with a
thin row (`ThinRow (1/12)`) and footprint below `L`, has either an end `p` of a gap `g ∈ G` in its projected hull
with `grade·s ≤ 15·|g|`, or a group `A ∈ S` with `pt A` in its projected hull and `grade ≤ (78/19)·mass A`. -/
def TailCover15 (cut : CutFam F γ) (Z : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ (G : Finset (ℕ × ℕ)) (S : Finset (Finset (List ℕ))) (pt : Finset (List ℕ) → ℕ),
          GapFam (projRoot F γ L ω j i) G ∧ ZGroupFam F γ L ω j i S ∧
          ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 → ¬ Z L ω j i t τ x.1 →
            ¬ psProj F γ L ω j i t τ x.1 → 144 < x.1.grade →
            (∃ h ∈ rowsAt (tagF (F := F) (γ := γ) ω τ) x.1, ThinRow (1 / 12) x.1.grade h) →
            (∀ y, FootN x.1 y → y < (L : ℤ)) →
              (∃ g ∈ G, ∃ p ∈ ({g.1, g.2} : Finset ℕ),
                ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1 p ∧
                  (x.1.grade : ℝ) * (F.P γ).s ≤ 15 * ((Finset.Ico g.1 g.2).card : ℝ)) ∨
              (∃ A ∈ S, ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1 (pt A) ∧
                (x.1.grade : ℝ) ≤ 78 / 19 * (gMass F γ L ω j i A : ℝ))

/-- **`TailOrGroup15` (route (b) target).** Per surviving term a zero-span leaf-group family with points, such
that every qualifying entry (as in `TailCover15`) has a left passive tail `(p, e)` of the root (`p` root-active or
the root's left end, `p` in its projected hull, no root-active point strictly inside) or a right one `(e, r)`, of
projected length `≥ s·grade/15`, or a group anchor as in `TailCover15`. -/
def TailOrGroup15 (cut : CutFam F γ) (Z : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ (S : Finset (Finset (List ℕ))) (pt : Finset (List ℕ) → ℕ), ZGroupFam F γ L ω j i S ∧
          ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 → ¬ Z L ω j i t τ x.1 →
            ¬ psProj F γ L ω j i t τ x.1 → 144 < x.1.grade →
            (∃ h ∈ rowsAt (tagF (F := F) (γ := γ) ω τ) x.1, ThinRow (1 / 12) x.1.grade h) →
            (∀ y, FootN x.1 y → y < (L : ℤ)) →
              (∃ p e, ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1 p ∧
                  p ∈ projRoot F γ L ω j i ∧ e ∈ projRoot F γ L ω j i ∧ p < e ∧
                  (p ∈ rootActP F γ L ω j i τ ∨ ∀ u ∈ projRoot F γ L ω j i, p ≤ u) ∧
                  (∀ u, p < u → u < e → u ∉ rootActP F γ L ω j i τ) ∧
                  (x.1.grade : ℝ) * (F.P γ).s ≤ 15 * ((e - p : ℕ) : ℝ)) ∨
              (∃ e r, ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1 r ∧
                  e ∈ projRoot F γ L ω j i ∧ r ∈ projRoot F γ L ω j i ∧ e < r ∧
                  (r ∈ rootActP F γ L ω j i τ ∨ ∀ u ∈ projRoot F γ L ω j i, u ≤ r) ∧
                  (∀ u, e < u → u < r → u ∉ rootActP F γ L ω j i τ) ∧
                  (x.1.grade : ℝ) * (F.P γ).s ≤ 15 * ((r - e : ℕ) : ℝ)) ∨
              (∃ A ∈ S, ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1 (pt A) ∧
                (x.1.grade : ℝ) ≤ 78 / 19 * (gMass F γ L ω j i A : ℝ))

/-- **B1 (`NodeSpan2Stmt`, route sub-leaf).** At every occurrence `q` of a non-root tagged entry outside `Z`, of
grade `> 144`, the principal `q ++ [0]` has two non-repeated cells `a ≤ b` whose projections lie in the entry's
projected hull and differ by at least half its grade. (At F3g with `Z = zsQ₀`: non-dense principal, `plen > m`,
and paid mass `m ≥ grade/2` also at a crowded principal.) -/
def NodeSpan2Stmt (cut : CutFam F γ) (Z : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 →
        ¬ Z L ω j i t τ x.1 → 144 < x.1.grade →
          ∀ q, ShO (QPBXTCLink.rootE F γ L ω j i) [] q x.1 →
            ∃ a ∈ zcells F γ L ω j i (q ++ [0]), ∃ b ∈ zcells F γ L ω j i (q ++ [0]),
              a ∉ repF F γ L ω j i ∧ b ∉ repF F γ L ω j i ∧ a ≤ b ∧
              ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1
                (projC (repF F γ L ω j i) a) ∧
              ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1
                (projC (repF F γ L ω j i) b) ∧
              x.1.grade ≤ 2 * (projC (repF F γ L ω j i) b - projC (repF F γ L ω j i) a)

/-- **B1b (`ActProjStmt`, route sub-leaf).** For a thin row of a tagged entry, the projections of any two active
sites `y₁ ≤ y₂` differ by less than `grade/12` (the projection does not stretch site distances). -/
def ActProjStmt (cut : CutFam F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, ∀ x ∈ tagF (F := F) (γ := γ) ω τ,
        ∀ h ∈ rowsAt (tagF (F := F) (γ := γ) ω τ) x.1, ThinRow (1 / 12) x.1.grade h →
          ∀ y₁ ∈ act h, ∀ y₂ ∈ act h, y₁ ≤ y₂ →
            ((piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) y₂ -
              piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) y₁ : ℕ) : ℝ) <
                1 / 12 * (x.1.grade : ℝ)

end Defs

/-! ## The reduction `TailOrGroup15 → TailCover15` -/

section Red
variable {F : RuleFam} {γ : ℝ}

/-- **`TailCover15` from the route target** and the interval property of `π I_root` (gaps = consecutive
root-active points, `QRM7.gapPure`; as `QRM7.g1_of_tailBridge`). -/
theorem tailCover15_of_tailOrGroup15 {cut : CutFam F γ} {Z : ZsO F γ} (hI : RootIvStmt F γ)
    (hB : TailOrGroup15 F γ cut Z) : TailCover15 F γ cut Z := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨S, pt, hS, hx⟩ := hB L ω j i t hf τ hτ hne
  obtain ⟨G, hG, hL, hR⟩ := gapPure (projRoot F γ L ω j i) (rootActP F γ L ω j i τ) (hI L ω j i t hf)
  refine ⟨G, S, pt, hG, hS, ?_⟩
  intro x hxm h1 h2 h3 h4 h5 h6
  rcases hx x hxm h1 h2 h3 h4 h5 h6 with
    ⟨p, e, hp, hpR, heR, hpe, hpA, hgap, hm⟩ | ⟨e, r, hr, heR, hrR, her, hrA, hgap, hm⟩ | hz
  · obtain ⟨g, hg, hg1, hlen⟩ := hL p e hpR heR hpe hpA hgap
    refine Or.inl ⟨g, hg, p, by simp [hg1], hp, ?_⟩
    rw [Nat.card_Ico]
    have : ((e - p : ℕ) : ℝ) ≤ ((g.2 - g.1 : ℕ) : ℝ) := by exact_mod_cast hlen
    linarith
  · obtain ⟨g, hg, hg2, hlen⟩ := hR e r heR hrR her hrA hgap
    refine Or.inl ⟨g, hg, r, by simp [hg2], hr, ?_⟩
    rw [Nat.card_Ico]
    have : ((r - e : ℕ) : ℝ) ≤ ((g.2 - g.1 : ℕ) : ℝ) := by exact_mod_cast hlen
    linarith
  · exact Or.inr hz

end Red

/-! ## B1′: the side arithmetic (pure) -/

/-- **B1′ (pure).** If the principal's projected span `r - p` is at least half the grade `n` and the projected
active hull `[x, x']` is shorter than `n/12`, then the left part `x - p` or the right part `r - x'` (truncated
subtraction) has `3 n ≤ 15 ·` its length, i.e. length `≥ s·n/15` at `s = 3`. -/
theorem side15 {n p r x x' : ℕ} (hn : n ≤ 2 * (r - p)) (hxx : x ≤ x')
    (hact : ((x' - x : ℕ) : ℝ) < 1 / 12 * (n : ℝ)) :
    (n : ℝ) * 3 ≤ 15 * ((x - p : ℕ) : ℝ) ∨ (n : ℝ) * 3 ≤ 15 * ((r - x' : ℕ) : ℝ) := by
  obtain ⟨d, hd⟩ : ∃ d, d = x' - x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = x - p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = r - x' := ⟨_, rfl⟩
  rw [← hd] at hact
  rw [← ha, ← hb]
  have hact' : 12 * d < n := by
    have h12 : ((12 * d : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact_mod_cast h12
  have key : 3 * n ≤ 15 * a ∨ 3 * n ≤ 15 * b := by omega
  rcases key with hk | hk
  · left
    have hc : ((3 * n : ℕ) : ℝ) ≤ ((15 * a : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at hc
    linarith
  · right
    have hc : ((3 * n : ℕ) : ℝ) ≤ ((15 * b : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at hc
    linarith

end QFClsW9
