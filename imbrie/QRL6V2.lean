import imbrie.QRL6B
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPClsWinAsm
import imbrie.QPBXTCLinkF3
import imbrie.QRYCDist
import imbrie.QRCI
import imbrie.QRL6

/-! # QRL6V2 · L6 v2: the principal-stop oracle `zsStop₀`, the bounded `K_A`, and the frozen v2 statements

Round of 2026-12-09 (Michael's decisions in `7fa15a27`: `QA_ROADMAP.md` "Later the same day (M7, L6)").
Log: `QR_L6V2_log.md`. Work order: `QRL6V2_workorder.md`. New file; no existing file edited.
**FROZEN after the message "L6 v2 frozen": do not edit the statements below; add new files.**

**(1) The oracle.** `zsStop₀ F γ θ` says the node occurs as a shell of `rootE` at a `gcons` position `q`
and its OWN PRINCIPAL `q ++ [0]` is a weak stop (`StopAt`). Unlike `zsStop`, it does not catch the rows
below a stop. `Dense` is not hereditary, so under a `Dense` gcons stop `zsStop` makes the whole exposed
sub-hierarchy zero-span. `zsStop₀ ≤ zsStop` (`zsLe_zs0`).

The pieces are generic in the excluded set `Z` (`AntiChain2Z`, `ClockPlyZ`, `PointPlyZ`). The frozen
v1 pieces are the instances `Z = zsStop`, by `rfl`. A piece at `Z₀` gives the piece at every `Z ⊇ Z₀`
(`antiChain2Z_mono` and friends), so the v2 L6c gives the frozen L6c (`l6c_of_v2`).

**(2) The bound on `K_A`.** `KmaxL6 = 331000`. This covers `cQneed = 1784109/7 ≈ 254873`, the top's
choice `K_A = 320000` (`QR_YC_log.md` §2) and the short-clause window `K_A ≤ ≈ 331300` at `p' = 1.012`
(`cQneed_le_Kmax`, `top_KA_le_Kmax`). The v2 statements of L6b and L6e assume `K_A ≤ KmaxL6`.

**(3) H1 at that bound.** `H1StmtV2` is the component-diameter statement `QRL6B.CompDiamStmt` for
`cQneed ≤ K_A ≤ KmaxL6`. `l6bV2_of_H1` (proved) gives L6b v2 from it.

**Fallback for L6c (Fable 2):** `AntiChainWZ Z w` is a width-`w` antichain on the projected hull: any
`w + 1` qualifying entries at distinct positions contain a `NodeIn` pair. `w = 2` is `AntiChain2Z`; the
review estimates `w ≈ 4–5` fits the `18/270` and `504/12960` slack. Frozen as a definition only. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRL6V2

open PX.FH QPBXTC.CLEx QPBXTCCertYC QPBXTCCls QPClsWin QPBXTCLink QRYCDist QRCI QRL6

/-! ## 1. The oracle `zsStop₀` -/

section Oracle
variable (F : RuleFam) (γ θ : ℝ)

/-- **The principal-stop oracle (`zs` of M7-D1)**: the node occurs as a shell of the root expression at a
`gcons` position `q` of `rootT`, and its own principal vertex `q ++ [0]` is a weak stop at `θ`. -/
def zsStop₀ : ZsO F γ := fun L ω j i _t _τ σ =>
  ∃ q : List ℕ, ShO (rootE F γ L ω j i) [] q σ ∧ QPBXY.StopAt F γ θ L ω j i (q ++ [0])

/-- `zsStop₀ ≤ zsStop` (take `p = q ++ [0]`). -/
theorem zsLe_zs0 : QRM7.ZsLe (zsStop₀ F γ θ) (zsStop F γ θ) := by
  intro L ω j i t τ σ h
  obtain ⟨q, hq, hs⟩ := h
  exact ⟨q, q ++ [0], hq, hs, List.prefix_refl _⟩

end Oracle

/-! ## 2. The pieces, generic in the excluded set `Z` -/

section Pieces
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (Z : ZsO F γ)

/-- **L6c, generic in `Z`**: `AntiChain2R` with `¬ Z` in place of `¬ zsStop`. -/
def AntiChain2Z : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ (u : ℕ) (e₁ e₂ e₃ : List ℕ × SInfo L × KRow),
          e₁ ∈ tagPF F γ ω τ → e₂ ∈ tagPF F γ ω τ → e₃ ∈ tagPF F γ ω τ →
          e₁.1 ≠ e₂.1 → e₁.1 ≠ e₃.1 → e₂.1 ≠ e₃.1 →
          (∀ e ∈ [e₁, e₂, e₃], rootInfo τ ≠ some e.2.1 ∧ ¬ Z L ω j i t τ e.2.1 ∧
            ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i) e.2.1 u) →
          NodeIn e₁.1 e₂.1 ∨ NodeIn e₂.1 e₁.1 ∨ NodeIn e₁.1 e₃.1 ∨ NodeIn e₃.1 e₁.1 ∨
            NodeIn e₂.1 e₃.1 ∨ NodeIn e₃.1 e₂.1

/-- **Fallback (Fable 2): width-`w` antichain on the projected hull.** Among the qualifying entries
(non-root, not `Z`, projected hull through `u`), any `w + 1` at pairwise distinct positions contain a
`NodeIn` pair. -/
def AntiChainWZ (w : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ (u : ℕ) (es : List (List ℕ × SInfo L × KRow)),
          (∀ e ∈ es, e ∈ tagPF F γ ω τ ∧ rootInfo τ ≠ some e.2.1 ∧ ¬ Z L ω j i t τ e.2.1 ∧
            ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i) e.2.1 u) →
          (es.map (·.1)).Nodup → w < es.length →
          ∃ e₁ ∈ es, ∃ e₂ ∈ es, NodeIn e₁.1 e₂.1

/-- **`ClockPlyR`, generic in `Z`.** -/
def ClockPlyZ : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 → ∀ (u c : ℕ),
        (Finset.univ.filter fun v : Fin (tagF (F := F) (γ := γ) ω τ).length =>
          rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
          ¬ Z L ω j i t τ ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
          ((tagF (F := F) (γ := γ) ω τ).get v).2.t = c ∧
          ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i)
            ((tagF (F := F) (γ := γ) ω τ).get v).1 u).card ≤ 6

/-- **`PointPlyR`, generic in `Z`.** -/
def PointPlyZ : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 → ∀ (u b : ℕ),
        (Finset.univ.filter fun v : Fin (tagF (F := F) (γ := γ) ω τ).length =>
          rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
          ¬ Z L ω j i t τ ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
          Nat.log 2 ((tagF (F := F) (γ := γ) ω τ).get v).1.grade = b ∧
          ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i)
            ((tagF (F := F) (γ := γ) ω τ).get v).1 u).card ≤ 18

variable {F γ cut}

/-- **Monotonicity**: L6c at `Z₀` gives L6c at every `Z ⊇ Z₀` (fewer qualifying entries). -/
theorem antiChain2Z_mono {Z₀ Z : ZsO F γ} (hz : QRM7.ZsLe Z₀ Z) (h : AntiChain2Z F γ cut Z₀) :
    AntiChain2Z F γ cut Z := by
  intro L ω j i t hf τ hτ hne u e₁ e₂ e₃ h₁ h₂ h₃ d₁ d₂ d₃ hq
  refine h L ω j i t hf τ hτ hne u e₁ e₂ e₃ h₁ h₂ h₃ d₁ d₂ d₃ ?_
  intro e he
  obtain ⟨a, b, c⟩ := hq e he
  exact ⟨a, fun hz₀ => b (hz _ _ _ _ _ _ _ hz₀), c⟩

/-- **Monotonicity** of `ClockPlyZ`. -/
theorem clockPlyZ_mono {Z₀ Z : ZsO F γ} (hz : QRM7.ZsLe Z₀ Z) (h : ClockPlyZ F γ cut Z₀) :
    ClockPlyZ F γ cut Z := by
  intro L ω j i t hf τ hτ hne u c
  refine le_trans (Finset.card_le_card ?_) (h L ω j i t hf τ hτ hne u c)
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  obtain ⟨a, b, c', d⟩ := hv
  exact ⟨a, fun hz₀ => b (hz _ _ _ _ _ _ _ hz₀), c', d⟩

/-- **Monotonicity** of `PointPlyZ`. -/
theorem pointPlyZ_mono {Z₀ Z : ZsO F γ} (hz : QRM7.ZsLe Z₀ Z) (h : PointPlyZ F γ cut Z₀) :
    PointPlyZ F γ cut Z := by
  intro L ω j i t hf τ hτ hne u b
  refine le_trans (Finset.card_le_card ?_) (h L ω j i t hf τ hτ hne u b)
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  obtain ⟨a, b', c, d⟩ := hv
  exact ⟨a, fun hz₀ => b' (hz _ _ _ _ _ _ _ hz₀), c, d⟩

end Pieces

/-! ## 3. The frozen v2 statements at the consumer's objects -/

section F3g
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- The principal-stop oracle at the consumer's family (`θ = 2/3`). -/
abbrev zsQ₀ (P : DisorderLaw) (γ : ℝ) : ZsO (F3q Crec P) γ := zsStop₀ (F3q Crec P) γ (2 / 3)

/-- **The bound on `K_A`** (Michael, `7fa15a27`). -/
def KmaxL6 : ℝ := 331000

/-- **L6c v2** (`¬ zsStop₀`). -/
def L6cStmtV2 (P : DisorderLaw) (γ : ℝ) : Prop :=
  (F3q Crec P).InRange γ → AntiChain2Z (F3q Crec P) γ (cutQ Crec P γ) (zsQ₀ Crec P γ)

/-- **`ClockPlyR` v2** (`¬ zsStop₀`; from L6c v2 + L6d). -/
def ClockPlyStmtV2 (P : DisorderLaw) (γ : ℝ) : Prop :=
  (F3q Crec P).InRange γ → ClockPlyZ (F3q Crec P) γ (cutQ Crec P γ) (zsQ₀ Crec P γ)

/-- **`PointPlyR` v2** (`¬ zsStop₀`; M7 W4 at `zs = zsStop₀`). -/
def PointPlyStmtV2 (P : DisorderLaw) (γ : ℝ) : Prop :=
  (F3q Crec P).InRange γ → PointPlyZ (F3q Crec P) γ (cutQ Crec P γ) (zsQ₀ Crec P γ)

/-- **H1 v2**: the component diameter `d_U ≤ 4 K_A M_U` for `cQneed ≤ K_A ≤ KmaxL6`. -/
def H1StmtV2 (P : DisorderLaw) (γ : ℝ) (KA : ℝ) : Prop :=
  (F3q Crec P).InRange γ → QPDRP9.cQneed (F3q Crec P) ≤ KA → KA ≤ KmaxL6 →
    QRL6B.CompDiamStmt (F3q Crec P) γ (cutQ Crec P γ) KA

/-- **L6b v2** (`cQneed ≤ K_A ≤ KmaxL6`, `p' > 1`, every pair of oracles). -/
def L6bStmtV2 (P : DisorderLaw) (γ : ℝ) (KA p' : ℝ) : Prop :=
  (F3q Crec P).InRange γ → QPDRP9.cQneed (F3q Crec P) ≤ KA → KA ≤ KmaxL6 → 1 < p' →
    ∀ zs ps : ZsO (F3q Crec P) γ,
      MovedLenR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps

/-- **L6e v2**: for every oracle `zs ⊇ zsStop₀` and every `ps`, at `cQneed ≤ K_A ≤ KmaxL6`, the class
budgets give the length-bin ply `12960` of the kept record. -/
def L6eStmtV2 (P : DisorderLaw) (γ : ℝ) (KA p' : ℝ) : Prop :=
  (F3q Crec P).InRange γ → QPDRP9.cQneed (F3q Crec P) ≤ KA → KA ≤ KmaxL6 → 1 < p' →
    L6aStmt Crec P γ KA p' → L6bStmtV2 Crec P γ KA p' → L6cStmtV2 Crec P γ → L6dStmt Crec P γ →
    ∀ zs ps : ZsO (F3q Crec P) γ, QRM7.ZsLe (zsQ₀ Crec P γ) zs →
      ClsBudgetsW (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps →
      HallPlyR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps 12960

variable {Crec}

/-! ### Proved glue -/

/-- `cQneed ≤ KmaxL6`. -/
theorem cQneed_le_Kmax (P : DisorderLaw) : QPDRP9.cQneed (F3q Crec P) ≤ KmaxL6 := by
  rw [QUConst.cQneed_F3g]; norm_num [KmaxL6]

/-- The top's choice `K_A = 320000` (`QR_YC_log.md` §2) is admissible: `cQneed ≤ 320000 ≤ KmaxL6`. -/
theorem top_KA_le_Kmax (P : DisorderLaw) :
    QPDRP9.cQneed (F3q Crec P) ≤ 320000 ∧ (320000 : ℝ) ≤ KmaxL6 := by
  rw [QUConst.cQneed_F3g]; norm_num [KmaxL6]

/-- Witness of L6e v2's oracle hypothesis: `zs = zsStop₀`. -/
theorem zsLe_zsQ₀_refl (P : DisorderLaw) (γ : ℝ) : QRM7.ZsLe (zsQ₀ Crec P γ) (zsQ₀ Crec P γ) :=
  fun _ _ _ _ _ _ _ h => h

/-- `zsStop` itself also satisfies L6e v2's oracle hypothesis. -/
theorem zsLe_zsQ₀_zsQ (P : DisorderLaw) (γ : ℝ) : QRM7.ZsLe (zsQ₀ Crec P γ) (zsQ Crec P γ) :=
  zsLe_zs0 _ _ _

/-- **The frozen L6c from L6c v2.** -/
theorem l6c_of_v2 {P : DisorderLaw} {γ : ℝ} (h : L6cStmtV2 Crec P γ) : L6cStmt Crec P γ := fun hγ =>
  antiChain2Z_mono (zsLe_zsQ₀_zsQ P γ) (h hγ)

/-- The frozen `ClockPlyStmt` from its v2. -/
theorem clockPly_of_v2 {P : DisorderLaw} {γ : ℝ} (h : ClockPlyStmtV2 Crec P γ) : ClockPlyStmt Crec P γ :=
  fun hγ => clockPlyZ_mono (zsLe_zsQ₀_zsQ P γ) (h hγ)

/-- The frozen `PointPlyStmt` from its v2. -/
theorem pointPly_of_v2 {P : DisorderLaw} {γ : ℝ} (h : PointPlyStmtV2 Crec P γ) : PointPlyStmt Crec P γ :=
  fun hγ => pointPlyZ_mono (zsLe_zsQ₀_zsQ P γ) (h hγ)

/-- The frozen L6b implies L6b v2. -/
theorem l6bV2_of_v1 {P : DisorderLaw} {γ KA p' : ℝ} (h : L6bStmt Crec P γ KA p') :
    L6bStmtV2 Crec P γ KA p' := fun hγ hK _ hp => h hγ hK hp

/-- **L6b v2 from H1 v2** (via `QRL6B.l6b_of_H1`). -/
theorem l6bV2_of_H1 {P : DisorderLaw} {γ KA p' : ℝ} (hH : H1StmtV2 Crec P γ KA) :
    L6bStmtV2 Crec P γ KA p' := fun hγ hK hKm hp =>
  QRL6B.l6b_of_H1 (p' := p') (hH hγ hK hKm) hγ hK hp

/-- **`HallCapR` from L6e v2 (proved)**: `D' = 38880 = 3·12960`, `2D' = G_H`. -/
theorem hallCapR_of_L6eV2 {P : DisorderLaw} {γ : ℝ} {KA p' : ℝ} (hE : L6eStmtV2 Crec P γ KA p')
    (hγ : (F3q Crec P).InRange γ) (hK : QPDRP9.cQneed (F3q Crec P) ≤ KA) (hKm : KA ≤ KmaxL6)
    (hp : 1 < p') (hA : L6aStmt Crec P γ KA p') (hB : L6bStmtV2 Crec P γ KA p')
    (hC : L6cStmtV2 Crec P γ) (hD : L6dStmt Crec P γ) {zs ps : ZsO (F3q Crec P) γ}
    (hz : QRM7.ZsLe (zsQ₀ Crec P γ) zs)
    (hBud : ClsBudgetsW (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps) :
    HallCapR (F3q Crec P) γ (cutQ Crec P γ) (T3g Crec P QUConst.qStar) (QPBXY.kTg Crec) (prPaper KA p')
      zs ps :=
  hallCapR_of_ply (D' := 38880) (by norm_num) (by norm_num) (by rw [GH_F3q])
    (hE hγ hK hKm hp hA hB hC hD zs ps hz hBud)

end F3g

end QRL6V2
