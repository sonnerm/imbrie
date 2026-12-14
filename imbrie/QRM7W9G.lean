import imbrie.QRM7W9S
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRL6

/-! # QRM7W9G · M7 W9 G1/G2: the concrete split `EGeo`, G2 proved, the G1 bridge statement

Round of 2026-12-09 (night), Opus. Log: `QR_M7_W9G_log.md`. New file; no existing file edited.

* `maxZ`, `pt0`: the maximal zero-span positions of the root's tree (prefixes of leaves, projected length `0`,
  every proper prefix of positive projected length, with a cell) and a canonical projected point of each.
* **`EGeo F γ : ZsO F γ`**: no maximal zero-span position with its point in the node's projected hull and
  `grade ≤ (78/19)·mass`. This replaces CP2-B §7.2's activity hypothesis `E` (not a function of the labeled term);
  the activity part ((5.1)) moves inside G1 (log §2.1, B3).
* **`g2_EGeo`**: `G2Stmt F γ cut Z (EGeo F γ)` for every family (`Zs = maxZ`, `pt = pt0`).
* `rootActP` (projected root-active points of a labeled term), `RootIvStmt`, **`TailBridgeStmt`** (the open
  content of G1: a left or right passive tail of the node, anchored at a root-active point or a root end). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cover QPBXT QPBXTC QPBXTCStop

namespace QRM7

open QPBXTCCertYC QPBXTCCls QPClsWin QRL6

section EGeo
variable (F : RuleFam) (γ : ℝ)

/-- The projected length of a position of the root's tree. -/
def zpl (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (p : List ℕ) : ℕ :=
  QUY1Frontier.plen (QUY1Tree.lpos (QPBXY.rootT F γ L ω j i))
    (QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j)))
    (QUY1Tree.below (QPBXY.rootT F γ L ω j i) p)

/-- The root cells of a position (union of its leaves' cells). -/
def zcells (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (p : List ℕ) : Finset ℕ :=
  (QUY1Tree.below (QPBXY.rootT F γ L ω j i) p).biUnion
    (QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j)))

/-- **The maximal zero-span positions** of the root's tree: prefixes of leaves, of projected length `0`, with a
cell, every proper prefix of positive projected length. -/
def maxZ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) : Finset (List ℕ) :=
  ((QUY1Tree.lpos (QPBXY.rootT F γ L ω j i)).biUnion fun l => l.inits.toFinset).filter fun p =>
    zpl F γ L ω j i p = 0 ∧ (zcells F γ L ω j i p).Nonempty ∧
      ∀ p', p' <+: p → p' ≠ p → 0 < zpl F γ L ω j i p'

/-- **The canonical projected point** of a position: the projection of its least cell (`0` if none). -/
def pt0 (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (p : List ℕ) : ℕ :=
  if h : (zcells F γ L ω j i p).Nonempty then projC (repF F γ L ω j i) ((zcells F γ L ω j i p).min' h) else 0

/-- **`EGeo`** (the concrete split of G1/G2): no maximal zero-span position of the root's tree has its point in
the node's projected hull and mass at least `(19/78)·grade`. -/
def EGeo : ZsO F γ := fun L ω j i _ _ σ =>
  ¬ ∃ q ∈ maxZ F γ L ω j i,
    ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) σ (pt0 F γ L ω j i q) ∧
      (σ.grade : ℝ) ≤ 78 / 19 * (QUY1Tree.msub (QPBXY.rootT F γ L ω j i) q : ℝ)

variable {F γ}

theorem mem_maxZ {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {p : List ℕ} :
    p ∈ maxZ F γ L ω j i ↔ (∃ l ∈ QUY1Tree.lpos (QPBXY.rootT F γ L ω j i), p <+: l) ∧
      zpl F γ L ω j i p = 0 ∧ (zcells F γ L ω j i p).Nonempty ∧
        ∀ p', p' <+: p → p' ≠ p → 0 < zpl F γ L ω j i p' := by
  unfold maxZ
  simp only [Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]

/-- A prefix of a leaf position is a valid position. -/
theorem valid_of_prefix_leaf {t : QUBxTree.AT} {p l : List ℕ} (hl : l ∈ QUY1Tree.lpos t) (hp : p <+: l) :
    ∃ y, QUY1Tree.sub t p = some y := by
  obtain ⟨y, hy, -⟩ := (QUY1Tree.mem_lpos t l).mp hl
  obtain ⟨r, rfl⟩ := hp
  rw [QUY1Tree.sub_append] at hy
  cases h : QUY1Tree.sub t p with
  | none => rw [h] at hy; cases hy
  | some s => exact ⟨s, rfl⟩

variable (F γ)

/-- **G2 at `E = EGeo`**, for every family, cut and `Z`. -/
theorem g2_EGeo (cut : CutFam F γ) (Z : ZsO F γ) : G2Stmt F γ cut Z (EGeo F γ) := by
  intro L ω j i t _ τ _ _
  refine ⟨maxZ F γ L ω j i, pt0 F γ L ω j i, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨l, hl, hpl⟩, -⟩ := mem_maxZ.mp hp
    exact valid_of_prefix_leaf hl hpl
  · intro p hp q hq hpq hpre
    have h1 := (mem_maxZ.mp hp).2.1
    have h2 := (mem_maxZ.mp hq).2.2.2 p hpre hpq
    exact absurd h1 (Nat.pos_iff_ne_zero.mp h2)
  · intro p hp
    exact (mem_maxZ.mp hp).2.1
  · intro q hq
    have hne := (mem_maxZ.mp hq).2.2.1
    refine ⟨(zcells F γ L ω j i q).min' hne, Finset.min'_mem _ _, ?_⟩
    unfold pt0
    simp only [hne, ↓reduceDIte]
  · intro x _ _ _ _ _ _ _ hE
    obtain ⟨q, hq, hh, hg⟩ := Classical.not_not.mp hE
    exact ⟨q, hq, hh, hg⟩

end EGeo

/-! ## The G1 bridge statement -/

section Bridge
variable (F : RuleFam) (γ : ℝ)

/-- **The projected root-active points of a labeled term**: projections of the root shell's label sites where its
two labels differ (`∅` if the term is not a shell). -/
def rootActP (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) : CLEx L → Finset ℕ
  | .shell _ _ _ S0 z0 z0' _ _ _ _ _ _ _ => (S0.filter fun x => z0 x ≠ z0' x).image fun x =>
      projC (repF F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j) (x : ℕ))
  | _ => ∅

/-- **`π I_root` is an interval** (open; from `QRL6V2C2`'s cover: root cells form an interval and `projC`
moves by at most one per cell). -/
def RootIvStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ a b u, a ∈ projRoot F γ L ω j i → b ∈ projRoot F γ L ω j i → a ≤ u → u ≤ b →
        u ∈ projRoot F γ L ω j i

/-- **The G1 bridge (open; log §2.2, B0–B6)**: every qualifying thin node with `EGeo` has a left passive tail
`(p, e)` of the root (`p` root-active or the root's left end, no root-active point strictly inside, `p` in the
node's projected hull) or a right one `(e, r)`, of projected length `≥ (5/33)·s·grade`. -/
def TailBridgeStmt (cut : CutFam F γ) (Z : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, QPBXTC.CLEx.lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 → ¬ Z L ω j i t τ x.1 →
          ¬ psProj F γ L ω j i t τ x.1 → 144 < x.1.grade →
          (∃ h ∈ rowsAt (tagF (F := F) (γ := γ) ω τ) x.1, ThinRow (1 / 12) x.1.grade h) →
          (∀ y, FootN x.1 y → y < (L : ℤ)) → EGeo F γ L ω j i t τ x.1 →
            (∃ p e, ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1 p ∧
                p ∈ projRoot F γ L ω j i ∧ e ∈ projRoot F γ L ω j i ∧ p < e ∧
                (p ∈ rootActP F γ L ω j i τ ∨ ∀ u ∈ projRoot F γ L ω j i, p ≤ u) ∧
                (∀ u, p < u → u < e → u ∉ rootActP F γ L ω j i τ) ∧
                (x.1.grade : ℝ) * (F.P γ).s ≤ 33 / 5 * ((e - p : ℕ) : ℝ)) ∨
            (∃ e r, ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1 r ∧
                e ∈ projRoot F γ L ω j i ∧ r ∈ projRoot F γ L ω j i ∧ e < r ∧
                (r ∈ rootActP F γ L ω j i τ ∨ ∀ u ∈ projRoot F γ L ω j i, u ≤ r) ∧
                (∀ u, e < u → u < r → u ∉ rootActP F γ L ω j i τ) ∧
                (x.1.grade : ℝ) * (F.P γ).s ≤ 33 / 5 * ((r - e : ℕ) : ℝ))

end Bridge

end QRM7
