import imbrie.QRM7W6b
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRL6

/-! # QRM7W9 · M7 W9: `BudThinR` at F3g from an anchor family (`T = 72·43 = 3096 ≤ 3105`)

Round of 2026-12-09 (night). Log: `QR_M7_W9_log.md`. New file; no existing file edited.

**Truth check** (log §1): `BudThinR` at `(zsQ₀, psProj)` is true on paper with slack ≈ 3. The thin class does not
read `coresW`/`bstar` (they come after thin in `clsNW`), so repair (R) does not change it, and dead or nested cores
in `histF` only shrink it. The work order's gap anchoring alone is incomplete at `zsQ₀` (no (55) erasure: CP2-B
§7.2's hypothesis `E`, `TB.Tree.W2_E_needed`); the missing rows are anchored at maximal zero-span children (CP2-B
(5.1)). Both families, and the boundary anchor `(0, n)`, are anchors `(point, cap)` with total cap `≈ 14.5 n`.

**§1 The leaf `ThinAnchorR F γ cut Z C`** (frozen): an anchor set `A ⊆ ℕ × ℕ` of total cap `≤ C n`, and every
non-root, non-`Z`, non-`psProj` entry of grade `> 144` with a thin row has an anchor `(u, c)` inside its projected
hull with grade `≤ c`. `thinAnchorR_of_none` shows satisfiability.

**§2 Counting** `w9_sumBound_thin`: `ThinAnchorR … C` + point ply (W4) + grade bound (W2) ⇒ `SumBoundR … .thin (72 C)`
at `clsW pr Z (psProj F γ)` for any `pr` with `δ = 1/12`.

**§3 Consumer** `w9_budThinR_F3g`: at `F3g Crec P qStar`, `cutYO (2/3)`, `kTg`, `prPaper KA p'`, `zsQ₀`, `psProj`,
from `ThinAnchorR … 43` alone.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRM7

open PX.FH CLEx QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6

/-! ## 1. The leaf -/

section Leaf
variable (F : RuleFam) (γ : ℝ)

/-- **`ThinAnchorR` (frozen leaf of W9; CP2-B §5, §7.3)**: at every surviving term of every capped shell there is
a finite anchor set `A` of pairs `(u, c)` (projected point `u`, cap `c`) of total cap `≤ C n`, such that every
tagged entry that is non-root, not `Z`, not projected-prebirth, of grade `> 144`, and has a thin row
(`ThinRow (1/12)`) among the rows of its node, has an anchor `(u, c) ∈ A` with `u` in its projected hull and grade
`≤ c`. Paper: gap ends of the root's activity (cap `≈ 6.6|G|/s`), maximal zero-span children (cap `C_ch m_Z`),
and `(0, n)` for footprints leaving `Λ`; total `≈ 14.5 n`. -/
def ThinAnchorR (cut : CutFam F γ) (Z : ZsO F γ) (C : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ A : Finset (ℕ × ℕ), (∑ a ∈ A, (a.2 : ℝ)) ≤ C * grade F γ ω L j i ∧
          ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 → ¬ Z L ω j i t τ x.1 →
            ¬ psProj F γ L ω j i t τ x.1 → 144 < x.1.grade →
            (∃ h ∈ rowsAt (tagF (F := F) (γ := γ) ω τ) x.1, ThinRow (1 / 12) x.1.grade h) →
              ∃ a ∈ A, ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1 a.1 ∧
                x.1.grade ≤ a.2

variable {F γ}

/-- **Satisfiability**: where no entry qualifies, the empty anchor set works (any `C ≥ 0`). -/
theorem thinAnchorR_of_none {cut : CutFam F γ} {Z : ZsO F γ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
          ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 → ¬ Z L ω j i t τ x.1 →
            ¬ psProj F γ L ω j i t τ x.1 → 144 < x.1.grade →
            ¬ ∃ h ∈ rowsAt (tagF (F := F) (γ := γ) ω τ) x.1, ThinRow (1 / 12) x.1.grade h) :
    ThinAnchorR F γ cut Z C := by
  intro L ω j i t hf τ hτ hne
  refine ⟨∅, by simpa using mul_nonneg hC (Nat.cast_nonneg _), ?_⟩
  intro x hx h1 h2 h3 h4 h5
  exact absurd h5 (h L ω j i t hf τ hτ hne x hx h1 h2 h3 h4)

variable (F γ) in
/-- **The leaf left of `L`**: `ThinAnchorR` only for entries whose footprint lies below `L`. The others are
anchored at `(0, n)` (`thinAnchorR_of_in`): a site `≥ L` has root cell `0` and projection `0`. -/
def ThinAnchorInR (cut : CutFam F γ) (Z : ZsO F γ) (C : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ A : Finset (ℕ × ℕ), (∑ a ∈ A, (a.2 : ℝ)) ≤ C * grade F γ ω L j i ∧
          ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 → ¬ Z L ω j i t τ x.1 →
            ¬ psProj F γ L ω j i t τ x.1 → 144 < x.1.grade →
            (∃ h ∈ rowsAt (tagF (F := F) (γ := γ) ω τ) x.1, ThinRow (1 / 12) x.1.grade h) →
            (∀ y, FootN x.1 y → y < (L : ℤ)) →
              ∃ a ∈ A, ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) x.1 a.1 ∧
                x.1.grade ≤ a.2

/-- **The boundary anchor**: from the leaf inside `Λ` at `C` and the grade bound (W2), `ThinAnchorR` at `C + 1`. -/
theorem thinAnchorR_of_in {cut : CutFam F γ} {Z : ZsO F γ} {C : ℝ} (hG : QRM7.W11Grade F γ cut)
    (h : ThinAnchorInR F γ cut Z C) : ThinAnchorR F γ cut Z (C + 1) := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨A, hA, hx⟩ := h L ω j i t hf τ hτ hne
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  refine ⟨A ∪ {(0, grade F γ ω L j i)}, ?_, ?_⟩
  · have hui := Finset.sum_union_inter (s₁ := A) (s₂ := {(0, grade F γ ω L j i)})
      (f := fun a : ℕ × ℕ => (a.2 : ℝ))
    have hi : (0 : ℝ) ≤ ∑ a ∈ A ∩ {(0, grade F γ ω L j i)}, (a.2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    simp only [Finset.sum_singleton] at hui
    nlinarith
  · intro x hxm h1 h2 h3 h4 h5
    by_cases hin : ∀ y, FootN x.1 y → y < (L : ℤ)
    · obtain ⟨a, ha, hp, hg⟩ := hx x hxm h1 h2 h3 h4 h5 hin
      exact ⟨a, Finset.mem_union_left _ ha, hp, hg⟩
    · obtain ⟨y, hy⟩ := not_forall.mp hin
      obtain ⟨hy, hyo⟩ := not_imp.mp hy
      refine ⟨(0, grade F γ ω L j i), Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_,
        hG L ω j i t hf τ hτ hne x hxm⟩
      have hπ : piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) y = 0 := by
        have hρ0 : QUY1Tree.rootCell (St F γ ω L j) y.toNat = 0 := by
          have hn' : ¬ y.toNat < L := by omega
          simp [QUY1Tree.rootCell, hn']
        simp [piS, hρ0, projC]
      exact ⟨y, y, hy, hy, by simp [hπ], Nat.zero_le _⟩

end Leaf

/-! ## 2. Counting -/

section Count
variable {L : ℕ} {H : List PX.FH.BirthRec} {rt : Option (SInfo L)} {tl : List (SInfo L × KRow)}
  {rs : List KRow} {zs ps : Prop} {pr : ClsPar} {tg : PX.FH.BirthRec → ℕ} {σ : SInfo L}

/-- **A thin node** is not the root, not prebirth (physical or projected), not zero span, and has a thin row. -/
theorem w9_clsNW_thin (h : clsNW H rt tl rs zs ps pr tg σ = some .thin) :
    rt ≠ some σ ∧ ¬ (PrebN H σ ∨ ps) ∧ ¬ zs ∧ ∃ h ∈ rs, ThinRow pr.δ σ.grade h := by
  unfold clsNW at h
  split_ifs at h with h1 h2 h3 h4 <;> simp_all

variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {k : YConsts}

/-- **W9 counting (generic family, oracle `Z`, `ps = psProj`)**: the anchor leaf, the point ply (18 per projected
point and dyadic bin) and the grade bound give total thin grade `≤ 72 C n`. -/
theorem w9_sumBound_thin {pr : ClsPar} {Z : ZsO F γ} {C : ℝ} (hn0 : 144 ≤ k.n0) (hδ : pr.δ = 1 / 12)
    (hPP : QRL6V2.PointPlyZ F γ cut Z) (hG : W11Grade F γ cut) (hA : ThinAnchorR F γ cut Z C) :
    SumBoundR F γ cut k (clsW F γ pr Z (psProj F γ)) .thin (72 * C) := by
  intro L ω j i t hf τ hτ hne
  set tl := tagF (F := F) (γ := γ) ω τ with htl
  set S := clsSet tl (effF (i := i) (t := t) k (clsW F γ pr Z (psProj F γ)) τ) .thin with hS
  set ρ := QUY1Tree.rootCell (St F γ ω L j) with hρ
  set O := repF F γ L ω j i with hO
  obtain ⟨A, hAsum, hAx⟩ := hA L ω j i t hf τ hτ hne
  have key : ∀ v ∈ S, rootInfo τ ≠ some (tl.get v).1 ∧ ¬ Z L ω j i t τ (tl.get v).1 ∧
      144 < (tl.get v).1.grade ∧ ∃ a ∈ A, ProjHull ρ O (tl.get v).1 a.1 ∧ (tl.get v).1.grade ≤ a.2 := by
    intro v hv
    have hv' : effC k (clsW F γ pr Z (psProj F γ) L ω j i t τ (tl.get v).1) (tl.get v).1 = some .thin :=
      (Finset.mem_filter.mp hv).2
    obtain ⟨-, h2, h3⟩ := (effC_some_iff k (by decide)).mp hv'
    obtain ⟨h1, hp, hz, hth⟩ := w9_clsNW_thin h3
    have h144 : 144 < (tl.get v).1.grade := by omega
    rw [hδ] at hth
    exact ⟨h1, hz, h144,
      hAx _ (List.get_mem _ _) h1 hz (fun hq => hp (Or.inr hq)) h144 hth⟩
  have hgn : ∀ v : Fin tl.length, (gr tl v : ℝ) ≤ grade F γ ω L j i := fun v => by
    exact_mod_cast hG L ω j i t hf τ hτ hne _ (List.get_mem _ _)
  refine ⟨fun v _ => hgn v, ?_⟩
  -- choose an anchor for every thin copy
  let f : Fin tl.length → ℕ × ℕ := fun v =>
    if h : v ∈ S then Classical.choose (key v h).2.2.2 else (0, 0)
  have hf_spec : ∀ v ∈ S, f v ∈ A ∧ ProjHull ρ O (tl.get v).1 (f v).1 ∧ (tl.get v).1.grade ≤ (f v).2 := by
    intro v hv
    have := Classical.choose_spec (key v hv).2.2.2
    simpa [f, hv] using this
  have hmaps : ∀ v ∈ S, f v ∈ A := fun v hv => (hf_spec v hv).1
  have hfib : ∑ a ∈ A, ∑ v ∈ S.filter (fun v => f v = a), (gr tl v : ℝ) = ∑ v ∈ S, (gr tl v : ℝ) :=
    Finset.sum_fiberwise_of_maps_to hmaps _
  have hend : ∀ a ∈ A, ∑ v ∈ S.filter (fun v => f v = a), (gr tl v : ℝ) ≤ 72 * (a.2 : ℝ) := by
    intro a _
    refine w6_bins (S.filter (fun v => f v = a)) (gr tl) a.2 ?_ ?_
    · intro v hv
      obtain ⟨hvS, hfv⟩ := Finset.mem_filter.mp hv
      have h144 := (key v hvS).2.2.1
      have hsp := (hf_spec v hvS).2.2
      rw [hfv] at hsp
      exact ⟨by have : gr tl v = (tl.get v).1.grade := rfl; omega, hsp⟩
    · intro b
      refine le_trans (Finset.card_le_card ?_) (hPP L ω j i t hf τ hτ hne a.1 b)
      intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvS, hfv⟩ := Finset.mem_filter.mp hv1
      have hph := (hf_spec v hvS).2.1
      rw [hfv] at hph
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key v hvS).1, (key v hvS).2.1, hv2, hph⟩
  rw [← hfib]
  calc ∑ a ∈ A, ∑ v ∈ S.filter (fun v => f v = a), (gr tl v : ℝ)
      ≤ ∑ a ∈ A, 72 * (a.2 : ℝ) := Finset.sum_le_sum hend
    _ = 72 * ∑ a ∈ A, (a.2 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 72 * (C * grade F γ ω L j i) := by linarith
    _ = 72 * C * grade F γ ω L j i := by ring

end Count

/-! ## 3. The consumer at `F3g Crec P qStar` -/

section Consumer
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- The thin row at `kTg`: `1 + 2·(72·43)/270 = 23.93… ≤ 24 = 8 C_θ` (and `T = 3096 ≤ 3105`). -/
theorem w9_kTg_row (Crec : QRPC.ConstRec) :
    1 + 2 / ((QPBXY.kTg Crec).P0 : ℝ) * (72 * 43) ≤ 8 * (QPBXY.kTg Crec).Cθ ∧ (72 * 43 : ℝ) ≤ 3105 := by
  constructor <;> norm_num [QPBXY.kTg, QPBXY.kT]

/-- **M7 W9: `SumBoundR … .thin 3096` at the consumer's objects**, from the anchor leaf at `C = 43`. Proved
inputs: the point ply `QRFootW.pointPlyV2_final` (W4) and the grade bound `w6_grade_F3g` (W2). -/
theorem w9_sumBoundR_F3g (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (KA p' : ℝ)
    (hA : ThinAnchorR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) 43) :
    SumBoundR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
        (psProj (F3g Crec P QUConst.qStar) γ)) .thin (72 * 43) :=
  w9_sumBound_thin (by norm_num [QPBXY.kTg, QPBXY.kT]) rfl (QRFootW.pointPlyV2_final P γ hγ)
    (w6_grade_F3g _) hA

/-- **M7 W9: `BudThinR` at the consumer's objects** (`budThinR_of_sum` at `T = 72·43 = 3096 ≤ 3105`). Only leaf:
`ThinAnchorR … 43` (paper: CP2-B §5, §7.2–7.3; log §1–2 of `QR_M7_W9_log.md`, needs `C ≈ 14.5`). -/
theorem w9_budThinR_F3g (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (KA p' : ℝ)
    (hA : ThinAnchorR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) 43) :
    BudThinR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ)
        (psProj (F3g Crec P QUConst.qStar) γ)) :=
  budThinR_of_sum (kTg_rows Crec).1 (w9_kTg_row Crec).1 (w9_sumBoundR_F3g P hγ KA p' hA)

end Consumer

end QRM7
