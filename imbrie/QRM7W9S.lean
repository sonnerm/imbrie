import imbrie.QRM7W9
import imbrie.QUY1Budget
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRL6

/-! # QRM7W9S · M7 W9: G3, G4 (counting) and the reduction of `ThinAnchorR … zsQ₀ 43` to G1, G2

Round of 2026-12-09 (night). Log: `QR_M7_W9S_log.md`. New file; no existing file edited.

* `GapFam` (disjoint projected gap interiors inside `π I_root`), `ZsFam` (valid pairwise incomparable positions of
  projected length `0`).
* **G3** `G3Stmt`: `Σ_G |G| ≤ s n`. Proved (`g3_of_legal`), from `defT ≥ 0` (leaf cells `≤ s·mass`).
* **G4** `G4Stmt D`: zero-span families have mass `≤ D n`. Proved at `D = 1/10` (`g4_F3g`: `zspan_AT`, `D' ≤ 2Δ`,
  `Δ ≤ n/20`), not the log's `n/20 + 2` (which used `D' ≤ 2Δ` with a different `Δ` bound).
* **G1** `G1Stmt`, **G2** `G2Stmt` (open leaves; statements here, generic in the hypothesis `E` of CP2-B §7.2).
* `thinAnchorInR_of_G`, `thinAnchorR_of_G`, `thinAnchorR_F3g_of_G` (`C = 43`), `w9_budThinR_F3g_of_G`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRM7

open PX.FH QPBXTC.CLEx QPBXTCCertYC QPBXTCCls QPClsWin QRL6

/-! ## 1. Objects -/

section Objects
variable (F : RuleFam) (γ : ℝ)

/-- **The projected root set `π I_root`**: projections of the root cells of the root's tree. -/
def projRoot (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) : Finset ℕ :=
  (QUY1Tree.rootCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j))).image
    (projC (repF F γ L ω j i))

variable {F γ}

/-- **A family of gaps**: pairs `(a, b)` of projected points (the gap is the projected interval `[a, b]`, interior
`[a, b)` of `b - a` cells) with pairwise disjoint interiors, all inside `π I_root`. -/
def GapFam (PR : Finset ℕ) (G : Finset (ℕ × ℕ)) : Prop :=
  (↑G : Set (ℕ × ℕ)).PairwiseDisjoint (fun g => Finset.Ico g.1 g.2) ∧
    ∀ g ∈ G, Finset.Ico g.1 g.2 ⊆ PR

/-- **A zero-span family** of the root's tree: valid, pairwise incomparable positions of projected length `0`
(CP2-B §5's maximal zero-span children form such a family). -/
def ZsFam (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (Zs : Finset (List ℕ)) : Prop :=
  (∀ p ∈ Zs, ∃ y, QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p = some y) ∧
    (∀ p ∈ Zs, ∀ q ∈ Zs, p ≠ q → ¬ p <+: q) ∧
    ∀ p ∈ Zs, QUY1Frontier.plen (QUY1Tree.lpos (QPBXY.rootT F γ L ω j i))
      (QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j)))
      (QUY1Tree.below (QPBXY.rootT F γ L ω j i) p) = 0

variable (F γ)

/-- **G3** (`Σ_G |G| ≤ s n`): the gaps of any gap family have total length `≤ s · grade` (cells). -/
def G3Stmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ G : Finset (ℕ × ℕ), GapFam (projRoot F γ L ω j i) G →
        (∑ g ∈ G, ((Finset.Ico g.1 g.2).card : ℝ)) ≤ (F.P γ).s * grade F γ ω L j i

/-- **G4** (`Σ m_Z ≤ D' ≤ 2Δ`): every zero-span family of the root's tree has mass `≤ D · grade`. -/
def G4Stmt (D : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ Zs : Finset (List ℕ), ZsFam L ω j i Zs →
        (QUY1Tree.wMass (QPBXY.rootT F γ L ω j i) Zs : ℝ) ≤ D * grade F γ ω L j i

end Objects

/-! ## 2. G3, G4 -/

section Count

theorem rootCells_card_le {t : QUBxTree.AT} {ρ : ℕ → ℕ} {s : ℕ}
    (hlen : ∀ l ∈ QUY1Tree.lpos t, (QUY1Tree.leafCells t ρ l).card ≤ s * QUY1Tree.leafMass t l) :
    (QUY1Tree.rootCells t ρ).card ≤ s * t.mass := by
  unfold QUY1Tree.rootCells
  rw [QUY1Tree.mass_eq_sum t, Finset.mul_sum]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum hlen)

/-- **G3 proved** (generic family, under the run hypothesis): disjoint interiors inside `π I_root`, whose size is
`≤ |I_root| ≤ s · mass`. -/
theorem g3_of_legal {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) : G3Stmt F γ := by
  intro L ω j i t hcap G hG
  have hleaf := QUTreeLeaf.leaf_run h hcap.1 L j i
  have hm := (QUBxTreeRun.good_runTrees h hcap.1 L j).mord i
  have hc := rootCells_card_le hleaf
  have h1 : (∑ g ∈ G, (Finset.Ico g.1 g.2).card) = (G.biUnion fun g => Finset.Ico g.1 g.2).card :=
    (Finset.card_biUnion hG.1).symm
  have h2 : (G.biUnion fun g => Finset.Ico g.1 g.2).card ≤ (projRoot F γ L ω j i).card :=
    Finset.card_le_card (Finset.biUnion_subset.mpr hG.2)
  have h3 : (projRoot F γ L ω j i).card ≤
      (QUY1Tree.rootCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j))).card :=
    Finset.card_image_le
  have h4 : (∑ g ∈ G, (Finset.Ico g.1 g.2).card) ≤ (F.P γ).s * grade F γ ω L j i := by
    have hm' : ((QUBxTree.runTrees F γ ω L j).ord i).mass = grade F γ ω L j i := hm
    rw [hm'] at hc
    exact h1 ▸ h2.trans (h3.trans hc)
  have : (((∑ g ∈ G, (Finset.Ico g.1 g.2).card : ℕ)) : ℝ) ≤ (((F.P γ).s * grade F γ ω L j i : ℕ) : ℝ) := by
    exact_mod_cast h4
  simpa using this

/-- **G4 proved at `F3g`, `D = 1/10`**: `zspan_AT` (`Σ m_Z ≤ D'`), `D' ≤ 2Δ`, `Δ ≤ n/20`. -/
theorem g4_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) : G4Stmt (F3g Crec P QUConst.qStar) γ (1 / 10) := by
  intro L ω j i t hcap Zs hZ
  have h := QXFinal.legal_X P.densityBound hγ
  have hs : 0 < ((F3g Crec P QUConst.qStar).P γ).s := by
    have := (QUY1F3.s_F3g (Crec := Crec)) P QUConst.qStar γ; omega
  have hleaf := QUTreeLeaf.leaf_run h hcap.1 L j i
  have hz := QUY1Budget.zspan_AT _ _ hs hleaf hZ.1 hZ.2.1 hZ.2.2
  have hd := QUY1Budget.dprimeT_le _ _ hs hleaf
  have hΔ := QUTreeF3.defT_F3g (Crec := Crec) P QUConst.qStar hγ hcap
  have : (QUY1Tree.wMass (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) Zs : ℝ) ≤
      2 * (1 / 20 * grade (F3g Crec P QUConst.qStar) γ ω L j i) := by
    refine hz.trans (hd.trans ?_)
    exact mul_le_mul_of_nonneg_left hΔ (by norm_num)
  linarith

end Count

/-! ## 3. G1, G2 (open leaves) and the reduction -/

section Reduction
variable (F : RuleFam) (γ : ℝ)

/-- **G1 (gap anchoring, hypothesis `E` of CP2-B §7.2 holds).** Per surviving term there is a gap family inside
`π I_root` (the root principal's active-free gaps; their activity is the content of this leaf) such that every
qualifying thin node (non-root, not `Z`, not projected-prebirth, grade `> 144`, a thin row, footprint below `L`)
satisfying `E` has, at an end `p` of one of the gaps `[a, b]`, the projected point `p` in its projected hull and
`m ≤ 6.6 (b - a)/s`. `E` is the paper's hypothesis (no active zero-span off-path child projects into the closed
`π I_h`); it is a parameter here, as the log leaves its Lean form to G1. -/
def G1Stmt (cut : CutFam F γ) (Z E : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ G : Finset (ℕ × ℕ), GapFam (projRoot F γ L ω j i) G ∧
          ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 → ¬ Z L ω j i t τ x.1 →
            ¬ psProj F γ L ω j i t τ x.1 → 144 < x.1.grade →
            (∃ h ∈ rowsAt (tagF (F := F) (γ := γ) ω τ) x.1, ThinRow (1 / 12) x.1.grade h) →
            (∀ y, FootN x.1 y → y < (L : ℤ)) → E L ω j i t τ x.1 →
              ∃ g ∈ G, ∃ p ∈ ({g.1, g.2} : Finset ℕ),
                ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1 p ∧
                  (x.1.grade : ℝ) * (F.P γ).s ≤ 33 / 5 * ((Finset.Ico g.1 g.2).card : ℝ)

/-- **G2 ((55) anchoring, `E` fails).** Per surviving term there is a zero-span family `Zs` of the root's tree
(the maximal zero-span children), with a projected point `pt q` of each (a projection of one of its cells; a
zero-span node projects to one point), such that every qualifying thin node (as in G1) for which `E` fails has
`pt q` in its projected hull and `m ≤ C_ch m_q`, `C_ch = 78/19`, for some `q ∈ Zs`. -/
def G2Stmt (cut : CutFam F γ) (Z E : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ (Zs : Finset (List ℕ)) (pt : List ℕ → ℕ), ZsFam L ω j i Zs ∧
          (∀ q ∈ Zs, ∃ c ∈ (QUY1Tree.below (QPBXY.rootT F γ L ω j i) q).biUnion
            (QUY1Tree.leafCells (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j))),
              pt q = projC (repF F γ L ω j i) c) ∧
          ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 → ¬ Z L ω j i t τ x.1 →
            ¬ psProj F γ L ω j i t τ x.1 → 144 < x.1.grade →
            (∃ h ∈ rowsAt (tagF (F := F) (γ := γ) ω τ) x.1, ThinRow (1 / 12) x.1.grade h) →
            (∀ y, FootN x.1 y → y < (L : ℤ)) → ¬ E L ω j i t τ x.1 →
              ∃ q ∈ Zs, ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1 (pt q) ∧
                (x.1.grade : ℝ) ≤ 78 / 19 * (QUY1Tree.msub (QPBXY.rootT F γ L ω j i) q : ℝ)

variable {F γ}

theorem sum_union_le_nat {A B : Finset (ℕ × ℕ)} :
    (∑ a ∈ A ∪ B, (a.2 : ℝ)) ≤ (∑ a ∈ A, (a.2 : ℝ)) + ∑ a ∈ B, (a.2 : ℝ) := by
  have hui := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun a : ℕ × ℕ => (a.2 : ℝ))
  have hi : (0 : ℝ) ≤ ∑ a ∈ A ∩ B, (a.2 : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

theorem sum_image_le_nat {ι : Type} (S : Finset ι) (f : ι → ℕ × ℕ) :
    (∑ a ∈ S.image f, (a.2 : ℝ)) ≤ ∑ v ∈ S, ((f v).2 : ℝ) :=
  Finset.sum_image_le_of_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- **The reduction (footprints below `L`)**: `ThinAnchorInR … 14` from G1, G2, G3 and G4 (`D = 1/10`), `s > 0`.
Anchors: both ends of every gap with cap `⌊6.6 |G|/s⌋` (total `≤ 13.2 n` by G3), and `(pt q, ⌊C_ch m_q⌋)` for the
zero-span children (total `≤ (78/19)(n/10) < 0.42 n` by G4). -/
theorem thinAnchorInR_of_G {cut : CutFam F γ} {Z E : ZsO F γ} (hs : 0 < (F.P γ).s)
    (h3 : G3Stmt F γ) (h4 : G4Stmt F γ (1 / 10)) (h1 : G1Stmt F γ cut Z E) (h2 : G2Stmt F γ cut Z E) :
    ThinAnchorInR F γ cut Z 14 := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨G, hG, hx1⟩ := h1 L ω j i t hf τ hτ hne
  obtain ⟨Zs, pt, hZ, hpt, hx2⟩ := h2 L ω j i t hf τ hτ hne
  have hsR : (0 : ℝ) < (F.P γ).s := by exact_mod_cast hs
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  let cap : ℕ × ℕ → ℕ := fun g => ⌊33 / 5 * ((Finset.Ico g.1 g.2).card : ℝ) / (F.P γ).s⌋₊
  let capZ : List ℕ → ℕ := fun q => ⌊78 / 19 * (QUY1Tree.msub (QPBXY.rootT F γ L ω j i) q : ℝ)⌋₊
  refine ⟨(G.image fun g => (g.1, cap g)) ∪ (G.image fun g => (g.2, cap g)) ∪
    (Zs.image fun q => (pt q, capZ q)), ?_, ?_⟩
  · have e1 := sum_image_le_nat G (fun g => (g.1, cap g))
    have e2 := sum_image_le_nat G (fun g => (g.2, cap g))
    have e3 := sum_image_le_nat Zs (fun q => (pt q, capZ q))
    have u1 := sum_union_le_nat (A := (G.image fun g => (g.1, cap g)) ∪ (G.image fun g => (g.2, cap g)))
      (B := Zs.image fun q => (pt q, capZ q))
    have u2 := sum_union_le_nat (A := G.image fun g => (g.1, cap g)) (B := G.image fun g => (g.2, cap g))
    have hcap : ∀ g ∈ G, ((cap g : ℕ) : ℝ) ≤ 33 / 5 * ((Finset.Ico g.1 g.2).card : ℝ) / (F.P γ).s :=
      fun g _ => Nat.floor_le (by positivity)
    have hcG : (∑ g ∈ G, ((cap g : ℕ) : ℝ)) ≤ 33 / 5 * grade F γ ω L j i := by
      calc (∑ g ∈ G, ((cap g : ℕ) : ℝ))
          ≤ ∑ g ∈ G, 33 / 5 * ((Finset.Ico g.1 g.2).card : ℝ) / (F.P γ).s := Finset.sum_le_sum hcap
        _ = 33 / 5 * (∑ g ∈ G, ((Finset.Ico g.1 g.2).card : ℝ)) / (F.P γ).s := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ 33 / 5 * ((F.P γ).s * grade F γ ω L j i) / (F.P γ).s := by
            gcongr
            exact h3 L ω j i t hf G hG
        _ = 33 / 5 * grade F γ ω L j i := by field_simp
    have hcZ : (∑ q ∈ Zs, ((capZ q : ℕ) : ℝ)) ≤ 78 / 19 * (1 / 10 * grade F γ ω L j i) := by
      calc (∑ q ∈ Zs, ((capZ q : ℕ) : ℝ))
          ≤ ∑ q ∈ Zs, 78 / 19 * (QUY1Tree.msub (QPBXY.rootT F γ L ω j i) q : ℝ) :=
            Finset.sum_le_sum fun q _ => Nat.floor_le (by positivity)
        _ = 78 / 19 * (QUY1Tree.wMass (QPBXY.rootT F γ L ω j i) Zs : ℝ) := by
            rw [← Finset.mul_sum]; unfold QUY1Tree.wMass; push_cast; rfl
        _ ≤ 78 / 19 * (1 / 10 * grade F γ ω L j i) :=
            mul_le_mul_of_nonneg_left (h4 L ω j i t hf Zs hZ) (by norm_num)
    simp only at e1 e2 e3
    linarith
  · intro x hx r1 r2 r3 r4 r5 r6
    by_cases hE : E L ω j i t τ x.1
    · obtain ⟨g, hg, p, hp, hph, hm⟩ := hx1 x hx r1 r2 r3 r4 r5 r6 hE
      refine ⟨(p, cap g), ?_, hph, ?_⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩))
        · rw [Finset.mem_singleton] at hp'
          subst hp'
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩))
      · show x.1.grade ≤ ⌊33 / 5 * ((Finset.Ico g.1 g.2).card : ℝ) / (F.P γ).s⌋₊
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hsR]
        exact hm
    · obtain ⟨q, hq, hph, hm⟩ := hx2 x hx r1 r2 r3 r4 r5 r6 hE
      refine ⟨(pt q, capZ q), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩), hph, ?_⟩
      exact Nat.le_floor hm

/-- **The reduction**: `ThinAnchorR … 15` (boundary anchor `(0, n)` added: `thinAnchorR_of_in`). -/
theorem thinAnchorR_of_G {cut : CutFam F γ} {Z E : ZsO F γ} (hG : W11Grade F γ cut) (hs : 0 < (F.P γ).s)
    (h3 : G3Stmt F γ) (h4 : G4Stmt F γ (1 / 10)) (h1 : G1Stmt F γ cut Z E) (h2 : G2Stmt F γ cut Z E) :
    ThinAnchorR F γ cut Z 15 := by
  have := thinAnchorR_of_in hG (thinAnchorInR_of_G hs h3 h4 h1 h2)
  norm_num at this
  exact this

/-- **Weakening of the constant.** -/
theorem thinAnchorR_weaken {cut : CutFam F γ} {Z : ZsO F γ} {C C' : ℝ} (hC : C ≤ C')
    (h : ThinAnchorR F γ cut Z C) : ThinAnchorR F γ cut Z C' := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨A, hA, hx⟩ := h L ω j i t hf τ hτ hne
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  exact ⟨A, hA.trans (mul_le_mul_of_nonneg_right hC hn), hx⟩

end Reduction

/-! ## 4. At `F3g` -/

section Consumer
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`ThinAnchorR … zsQ₀ 43` from G1 and G2 only** (G3, G4, W2 proved). -/
theorem thinAnchorR_F3g_of_G (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (E : ZsO (F3g Crec P QUConst.qStar) γ)
    (h1 : G1Stmt (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) E)
    (h2 : G2Stmt (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) E) :
    ThinAnchorR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) 43 := by
  have hs : 0 < ((F3g Crec P QUConst.qStar).P γ).s := by
    have := (QUY1F3.s_F3g (Crec := Crec)) P QUConst.qStar γ; omega
  exact thinAnchorR_weaken (by norm_num)
    (thinAnchorR_of_G (w6_grade_F3g _) hs (g3_of_legal (QXFinal.legal_X P.densityBound hγ))
      (g4_F3g P hγ) h1 h2)

/-- **M7 W9: `BudThinR` at F3g from G1 and G2 only.** -/
theorem w9_budThinR_F3g_of_G (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (KA p' : ℝ)
    (E : ZsO (F3g Crec P QUConst.qStar) γ)
    (h1 : G1Stmt (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) E)
    (h2 : G2Stmt (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) E) :
    BudThinR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
        (psProj (F3g Crec P QUConst.qStar) γ)) :=
  w9_budThinR_F3g P hγ KA p' (thinAnchorR_F3g_of_G P hγ E h1 h2)

end Consumer

end QRM7
