import imbrie.QPBXTCWeightDefs
import imbrie.QPBXTerms
import imbrie.QPBXTermsC

/-! # QPBXTCWeightEq · `wN (toL τ) = wCut` for every labeling (WNEQ) -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPBXT QPBXTC QPBXTCWeight

namespace QPBXTCWeightEq

open CLEx

theorem wN_eq {L : ℕ} (K : ℝ) (pl : PlanC L) (e : CEx L) :
    ∀ τ ∈ labelingsC pl e, QPBXY.wN K (toL τ) = wCut K pl.cut e := by
  induction e with
  | tex e =>
      intro τ hτ
      simp only [labelingsC, List.mem_singleton] at hτ
      subst hτ
      simp [toL, QPBXY.wN, wCut, CEx.ceval]
  | leaf k X =>
      intro τ hτ
      simp only [labelingsC, List.mem_singleton] at hτ
      subst hτ
      simp [toL, QPBXY.wN, wCut, CEx.ceval]
  | res lg e n sh D =>
      intro τ hτ
      simp only [labelingsC, List.mem_singleton] at hτ
      subst hτ
      simp [toL, QPBXY.wN, wCut, CEx.ceval]
  | pinch e ih =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, b, hb, rfl⟩ := hτ
      simp [toL, QPBXY.wN, QPBXY.nodeN, QPBXW2.kB, wCut, ih b hb]
  | offd e ih =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, b, hb, rfl⟩ := hτ
      simp [toL, QPBXY.wN, QPBXY.nodeN, QPBXW2.kB, wCut, ih b hb]
  | conj T e ih =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, b, hb, rfl⟩ := hτ
      simp [toL, QPBXY.wN, QPBXY.nodeN, QPBXW2.kB, wCut, ih b hb]
  | note m e ih =>
      intro τ hτ
      by_cases hc : pl.cut m = true
      · simp only [labelingsC, hc, ↓reduceIte, List.mem_singleton] at hτ
        subst hτ
        simp [wCut, hc, toL, QPBXY.wN, CEx.ceval]
      · simp only [labelingsC, hc, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_map] at hτ
        obtain ⟨w, -, b, hb, rfl⟩ := hτ
        simp [toL, QPBXY.wN, QPBXY.nodeN, QPBXW2.kB, wCut, hc, ih b hb]
  | word c0 s m sh ihs ihsh =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := hτ
      have hk : ∀ k, QPBXY.wN K (toL (f k).2) = wCut K pl.cut (sh k) := by
        intro k
        have hk := mem_choices_iff hf k
        simp only [List.mem_flatMap, List.mem_map] at hk
        obtain ⟨w, -, b, hb, hfk⟩ := hk
        rw [← hfk]
        exact ihsh k b hb
      simp only [toL, QPBXY.wN, hk, ihs a0 ha0, wCut]
  | shell σ c0 κ0 p n nums cs ihp ihcs =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := hτ
      have hk : ∀ k, QPBXY.wN K (toL (f k).2) = wCut K pl.cut (cs k) := by
        intro k
        have hk := mem_choices_iff hf k
        simp only [List.mem_flatMap, List.mem_map] at hk
        obtain ⟨w, -, b, hb, hfk⟩ := hk
        rw [← hfk]
        exact ihcs k b hb
      rw [QPBXTCStruct.wN_toL_shell]
      simp only [hk, ihp a0 ha0, wCut]
      ring

theorem wNEq : QPBXTCWeight.WNEqStmt := by
  intro L K cut e τ hτ
  exact wN_eq K (stdPlanC cut) e τ hτ

end QPBXTCWeightEq
