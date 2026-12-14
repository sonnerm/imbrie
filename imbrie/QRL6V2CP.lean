import imbrie.QRL6V2
import imbrie.QRL6F
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPPiv9bRun
import imbrie.QRL6

/-! # QRL6V2CP · V2-cp: `ClockPlyZ` / `PointPlyZ` at a generic excluded set `Z`, and the v2 statements

Round of 2026-12-09, L6 v2, piece V2-cp (`QRL6V2_workorder.md`). New file; `QRL6V2.lean` is not touched.
The counting is that of `QRL6F` (`pfTagP_*`, `pfCount_le`, `pfCard_fin`) with `Z` in place of `zsStop`:

* `clockPlyZ_of_cdZ : AntiChain2Z … Z → ChainClockR … → ClockPlyZ … Z` (generic family, cut and `Z`);
* `pointPlyZ_of_Z : ClockPlyZ … Z → RowClockWinR … → PointPlyZ … Z` (at the consumer's family `F3q`);
* `clockPly_of_cdV2 : L6cStmtV2 → L6dStmt → ClockPlyStmtV2`, `pointPly_ofV2 : ClockPlyStmtV2 → L6aStmt →
  PointPlyStmtV2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT QPBXTCStop

namespace QRL6V2CP

open QPBXTCCertYC QPBXTCCls QPClsWin QPPiv9b QRL6 QRL6V2
  QRL6F

section Generic
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {Z : ZsO F γ}

/-- **`ClockPlyZ` from `AntiChain2Z` and `ChainClockR`** (generic family, cut and excluded set). -/
theorem clockPlyZ_of_cdZ (hC : AntiChain2Z F γ cut Z) (hD : ChainClockR F γ cut) :
    ClockPlyZ F γ cut Z := by
  intro L ω j i t hf τ hτ hne u c
  have hc := hC L ω j i t hf τ hτ hne
  have hd := hD L ω j i t hf τ hτ hne
  have hmap : (tagPF F γ ω τ).map Prod.snd = tagF (F := F) (γ := γ) ω τ :=
    pfTagP_map_snd _ _ τ []
  have h0 := pfCard_fin (tagF (F := F) (γ := γ) ω τ)
    (fun x => rootInfo τ ≠ some x.1 ∧ ¬ Z L ω j i t τ x.1 ∧ x.2.t = c ∧
      ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i) x.1 u)
  suffices h : List.countP (fun x => @decide (rootInfo τ ≠ some x.1 ∧
      ¬ Z L ω j i t τ x.1 ∧ x.2.t = c ∧
      ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i) x.1 u)
        (Classical.propDecidable _)) (tagF (F := F) (γ := γ) ω τ) ≤ 6 by
    convert h0.trans_le h
  rw [← hmap, List.countP_map]
  refine pfCount_le (tagPF F γ ω τ) (fun e => e.1)
    (fun e => rootInfo τ ≠ some e.2.1 ∧ ¬ Z L ω j i t τ e.2.1 ∧ e.2.2.t = c ∧
      ProjHull (QUY1Tree.rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i) e.2.1 u) ?_ ?_
  · intro q
    convert pfTagP_cnt _ _ τ [] hd.1 q
  · intro e₁ h₁ e₂ h₂ e₃ h₃ r₁ r₂ r₃ n12 n13 n23
    have hcl : ∀ e ∈ tagPF F γ ω τ, e.2.2.t = e.2.1.clock := pfTagP_clock _ _ τ []
    have k1 := hcl _ h₁
    have k2 := hcl _ h₂
    have k3 := hcl _ h₃
    have := hc u e₁ e₂ e₃ h₁ h₂ h₃ n12 n13 n23 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨r₁.1, r₁.2.1, r₁.2.2.2⟩
      · exact ⟨r₂.1, r₂.2.1, r₂.2.2.2⟩
      · exact ⟨r₃.1, r₃.2.1, r₃.2.2.2⟩)
    have c1 := r₁.2.2.1
    have c2 := r₂.2.2.1
    have c3 := r₃.2.2.1
    rcases this with h | h | h | h | h | h
    · have := hd.2 _ h₁ _ h₂ h; omega
    · have := hd.2 _ h₂ _ h₁ h; omega
    · have := hd.2 _ h₁ _ h₃ h; omega
    · have := hd.2 _ h₃ _ h₁ h; omega
    · have := hd.2 _ h₂ _ h₃ h; omega
    · have := hd.2 _ h₃ _ h₂ h; omega

end Generic

section Consumer
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}

/-- **`PointPlyZ` from `ClockPlyZ` and the bracket of L6a**, at the consumer's family (any `Z`). -/
theorem pointPlyZ_of_Z {Z : ZsO (F3q Crec P) γ} {KA p' : ℝ} {zs ps : ZsO (F3q Crec P) γ}
    (hCl : ClockPlyZ (F3q Crec P) γ (cutQ Crec P γ) Z)
    (hA : RowClockWinR (F3q Crec P) γ (cutQ Crec P γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps 10000) :
    PointPlyZ (F3q Crec P) γ (cutQ Crec P γ) Z := by
  intro L ω j i t hf τ hτ hne u b
  have hcl := hCl L ω j i t hf τ hτ hne u
  have hbr := hA L ω j i t hf τ hτ hne
  set tl := tagF (F := F3q Crec P) (γ := γ) ω τ with htl
  set S := Finset.univ.filter fun v : Fin tl.length =>
    rootInfo τ ≠ some (tl.get v).1 ∧
      ¬ Z L ω j i t τ (tl.get v).1 ∧
      Nat.log 2 (tl.get v).1.grade = b ∧
      ProjHull (QUY1Tree.rootCell (St (F3q Crec P) γ ω L j)) (QRM7.repF (F3q Crec P) γ L ω j i)
        (tl.get v).1 u with hS
  have hbracket : ∀ v ∈ S, 2 ^ b ≤ (tl.get v).1.grade ∧ (tl.get v).1.grade < 2 ^ (b + 1) ∧
      QPPiv9b.aF P QUConst.qStar (tl.get v).2.t ≤ (tl.get v).1.grade ∧
      (tl.get v).1.grade < QPPiv9b.aF P QUConst.qStar ((tl.get v).2.t + 1) := by
    intro v hv
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hr, _, hlog, _⟩ := hv
    have h := hbr _ (List.get_mem _ _) hr
    have hpos : 0 < (tl.get v).1.grade :=
      lt_of_lt_of_le (QPPiv9b.aF_pos (P := P) (q := QUConst.qStar) (tl.get v).2.t) h.1
    refine ⟨?_, ?_, h.1, h.2.1⟩
    · rw [← hlog]; exact Nat.pow_log_le_self 2 hpos.ne'
    · rw [← hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hratio : ∀ k k', k < k' → 17 * QPPiv9b.aF P QUConst.qStar k ≤
      10 * QPPiv9b.aF P QUConst.qStar k' := fun k k' h => QPPiv9b.aF_ratio k' k h
  have himg : (S.image fun v => (tl.get v).2.t).card ≤ 3 := by
    rcases (S.image fun v => (tl.get v).2.t).eq_empty_or_nonempty with he | hne'
    · rw [he]; simp
    · set m := (S.image fun v => (tl.get v).2.t).min' hne' with hm
      have hsub : (S.image fun v => (tl.get v).2.t) ⊆ Finset.Icc m (m + 2) := by
        intro t ht
        refine Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ ht, ?_⟩
        have hmm : m ∈ S.image fun v => (tl.get v).2.t := Finset.min'_mem _ _
        obtain ⟨v1, hv1, e1⟩ := Finset.mem_image.mp hmm
        obtain ⟨v2, hv2, e2⟩ := Finset.mem_image.mp ht
        obtain ⟨a1, a2, a3, a4⟩ := hbracket v1 hv1
        obtain ⟨b1, b2, b3, b4⟩ := hbracket v2 hv2
        rw [e1] at a3 a4
        rw [e2] at b3 b4
        exact pfSpread (QPPiv9b.aF P QUConst.qStar) hratio a4 a1 b3 (by rw [pow_succ] at b2; omega)
      calc _ ≤ (Finset.Icc m (m + 2)).card := Finset.card_le_card hsub
        _ = 3 := by simp only [Nat.card_Icc]; omega
  have hfib : ∀ c ∈ S.image (fun v => (tl.get v).2.t),
      (S.filter fun x => (tl.get x).2.t = c).card ≤ 6 := by
    intro c _
    refine le_trans (Finset.card_le_card ?_) (hcl c)
    intro v hv
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨hv.1.1, hv.1.2.1, hv.2, hv.1.2.2.2⟩
  have h1 := Finset.card_le_mul_card_image S 6 hfib
  calc S.card ≤ 6 * (S.image fun v => (tl.get v).2.t).card := h1
    _ ≤ 6 * 3 := Nat.mul_le_mul_left _ himg
    _ = 18 := by norm_num

/-- **`ClockPlyStmtV2` from L6c v2 and L6d.** -/
theorem clockPly_of_cdV2 (hC : L6cStmtV2 Crec P γ) (hD : L6dStmt Crec P γ) :
    ClockPlyStmtV2 Crec P γ := fun hγ => clockPlyZ_of_cdZ (hC hγ) (hD hγ)

/-- **`PointPlyStmtV2` from `ClockPlyStmtV2` and L6a.** -/
theorem pointPly_ofV2 {KA p' : ℝ} (hCl : ClockPlyStmtV2 Crec P γ) (hA : L6aStmt Crec P γ KA p') :
    PointPlyStmtV2 Crec P γ := fun hγ =>
  pointPlyZ_of_Z (hCl hγ) (hA hγ (zsQ₀ Crec P γ) (zsQ₀ Crec P γ))

end Consumer

end QRL6V2CP
