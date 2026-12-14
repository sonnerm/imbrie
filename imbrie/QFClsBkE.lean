import imbrie.QFClsR3S

/-! # QFClsBkE · `NodeOKStmt` at F3g (cls round 3, worker `cls-r3-bk`, part (e))

New file. Term-level: a node reached by a frame path in a labeling of a `ShOKO` expression comes from a `ShOKO`
subexpression (`path_lemma`, by induction on the frame list with `frame_step`); at that subexpression the shell
data and the absence of unary-shell nodes are read off (`leaf_shell`, `leaf_un`). Run-level: `shOKO_root`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QFClsBkE

open PP PX.FH CLEx CEx QUCovWeight QPBXTCSel QPBXTCCert QPBXTCCertB QPBXTCCertP QPBXTCCertY QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6 QRM7 QFClsTrS QFClsB0

variable {L : ℕ}

/-- **One frame down**: a labeling of `e` of the form `f.plug a` has `a` a labeling of a subexpression `e'`, which is
`ShOKO` when `e` is. -/
theorem frame_step (pl : PlanC L) (f : Frame L) (a : CLEx L) (e : CEx L)
    (h : f.plug a ∈ labelingsC pl e) :
    ∃ e', (ShOKO e → ShOKO e') ∧ a ∈ labelingsC pl e' := by
  cases f with
  | un k S z z' =>
      cases e
      case pinch e' =>
        simp only [labelingsC, Frame.plug, List.mem_flatMap, List.mem_map, CLEx.un.injEq] at h
        obtain ⟨w, -, a', ha', -, -, -, -, rfl⟩ := h
        exact ⟨e', fun he => by simpa only [ShOKO] using he, ha'⟩
      case offd e' =>
        simp only [labelingsC, Frame.plug, List.mem_flatMap, List.mem_map, CLEx.un.injEq] at h
        obtain ⟨w, -, a', ha', -, -, -, -, rfl⟩ := h
        exact ⟨e', fun he => by simpa only [ShOKO] using he, ha'⟩
      case conj T e' =>
        simp only [labelingsC, Frame.plug, List.mem_flatMap, List.mem_map, CLEx.un.injEq] at h
        obtain ⟨w, -, a', ha', -, -, -, -, rfl⟩ := h
        exact ⟨e', fun he => by simpa only [ShOKO] using he, ha'⟩
      case note m e' =>
        by_cases hc : pl.cut m = true
        · simp [-exists_const, -IsEmpty.exists_iff, labelingsC, Frame.plug, hc] at h
        · simp only [labelingsC, hc, Bool.false_eq_true, ↓reduceIte, Frame.plug, List.mem_flatMap,
            List.mem_map, CLEx.un.injEq] at h
          obtain ⟨w, -, a', ha', -, -, -, -, rfl⟩ := h
          exact ⟨e', fun he => by simpa only [ShOKO] using he, ha'⟩
      all_goals simp [-exists_const, -IsEmpty.exists_iff, labelingsC, Frame.plug] at h
  | wseed c S0 z0 z0' m S z z' as =>
      cases e
      case note m e' =>
        by_cases hc : pl.cut m = true <;> simp [-exists_const, -IsEmpty.exists_iff, labelingsC, Frame.plug, hc] at h
      case word c' s m' sh =>
        simp only [labelingsC, Frame.plug, List.mem_flatMap, List.mem_map, CLEx.word.injEq] at h
        obtain ⟨w0, -, a0, ha0, g, -, -, -, -, -, rfl, -⟩ := h
        exact ⟨s, fun he => he.1, ha0⟩
      all_goals simp [-exists_const, -IsEmpty.exists_iff, labelingsC, Frame.plug] at h
  | wgen c S0 z0 z0' a0 m S z z' as k =>
      cases e
      case note m e' =>
        by_cases hc : pl.cut m = true <;> simp [-exists_const, -IsEmpty.exists_iff, labelingsC, Frame.plug, hc] at h
      case word c' s m' sh =>
        simp only [labelingsC, Frame.plug, List.mem_flatMap, List.mem_map, CLEx.word.injEq] at h
        obtain ⟨w0, -, a0', ha0', g, hg, -, -, -, -, -, hm, -, -, -, has⟩ := h
        subst hm
        have has' := eq_of_heq has
        have hk : (g k).2 = a := by
          simpa using congrFun has' k
        refine ⟨sh k, fun he => he.2 k, ?_⟩
        have hfk := mem_choices_iff hg k
        obtain ⟨w, -, hw⟩ := List.mem_flatMap.1 hfk
        obtain ⟨a', ha, he'⟩ := List.mem_map.1 hw
        rw [← hk, ← he']
        exact ha
      all_goals simp [-exists_const, -IsEmpty.exists_iff, labelingsC, Frame.plug] at h
  | sprin σ c κ0 S0 z0 z0' n nums S z z' as =>
      cases e
      case note m e' =>
        by_cases hc : pl.cut m = true <;> simp [-exists_const, -IsEmpty.exists_iff, labelingsC, Frame.plug, hc] at h
      case shell σ' c' κ0' p n' nums' cs =>
        simp only [labelingsC, Frame.plug, List.mem_flatMap, List.mem_map, CLEx.shell.injEq] at h
        obtain ⟨w0, -, a0, ha0, g, -, -, -, -, -, -, -, rfl, -⟩ := h
        exact ⟨p, fun he => he.2.1, ha0⟩
      all_goals simp [-exists_const, -IsEmpty.exists_iff, labelingsC, Frame.plug] at h
  | sconn σ c κ0 S0 z0 z0' a0 n nums S z z' as k =>
      cases e
      case note m e' =>
        by_cases hc : pl.cut m = true <;> simp [-exists_const, -IsEmpty.exists_iff, labelingsC, Frame.plug, hc] at h
      case shell σ' c' κ0' p n' nums' cs =>
        simp only [labelingsC, Frame.plug, List.mem_flatMap, List.mem_map, CLEx.shell.injEq] at h
        obtain ⟨w0, -, a0', ha0', g, hg, -, -, -, -, -, -, -, hn, -, -, -, -, has⟩ := h
        subst hn
        have has' := eq_of_heq has
        have hk : (g k).2 = a := by
          simpa using congrFun has' k
        refine ⟨cs k, fun he => he.2.2 k, ?_⟩
        have hfk := mem_choices_iff hg k
        obtain ⟨w, -, hw⟩ := List.mem_flatMap.1 hfk
        obtain ⟨a', ha, he'⟩ := List.mem_map.1 hw
        rw [← hk, ← he']
        exact ha
      all_goals simp [-exists_const, -IsEmpty.exists_iff, labelingsC, Frame.plug] at h

/-- **A node reached by a frame path comes from a `ShOKO` subexpression.** -/
theorem path_lemma (pl : PlanC L) :
    ∀ (fs : List (Frame L)) (e : CEx L) (N : CLEx L), ShOKO e → plugAll fs N ∈ labelingsC pl e →
      ∃ e', ShOKO e' ∧ N ∈ labelingsC pl e'
  | [], e, N, he, h => ⟨e, he, h⟩
  | f :: fs, e, N, he, h => by
      obtain ⟨e', hs, ha⟩ := frame_step pl f (plugAll fs N) e h
      exact path_lemma pl fs e' N (hs he) ha

/-- **The shell data of a labeled shell node of a `ShOKO` expression.** -/
theorem leaf_shell (cut : Note L → Bool) (e : CEx L) (he : ShOKO e)
    (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : CLEx L) (n : ℕ) (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L))
    (z z' : Fin n → Config L) (as : Fin n → CLEx L)
    (h : CLEx.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ∈ labelingsC (stdPlanC cut) e) :
    S0 = σ.S ∧ z0 ∈ labs σ.S ∧ z0' ∈ labs σ.S ∧
      ∃ B : Finset (Fin L), B ⊆ σ.S ∧
        (∀ I ∈ σ.wins, ∀ s ∈ B, I.lo ≤ ((s : ℕ) : ℤ) ∧ ((s : ℕ) : ℤ) ≤ I.hi) ∧
        MFI.SupportedOn B (lEvalC a0) ∧ ∀ u, lEvalC a0 u u = 0 := by
  cases e with
  | tex _ => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | leaf _ _ => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | res _ _ _ _ _ => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | pinch e' => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | offd e' => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | conj T e' => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | note m e' =>
      by_cases hc : (stdPlanC cut).cut m = true
      · simp [-exists_const, -IsEmpty.exists_iff, labelingsC, hc] at h
      · simp [-exists_const, -IsEmpty.exists_iff, labelingsC, hc] at h
  | word c' s m' sh => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | shell σ' c' κ0' p n' nums' cs =>
      simp only [labelingsC, List.mem_flatMap, List.mem_map, CLEx.shell.injEq] at h
      obtain ⟨w0, hw0, a0', ha0', g, hg, rfl, -, -, rfl, rfl, rfl, rfl, -⟩ := h
      have hS0 : (stdPlanC cut).kidSites (.shell σ' c' κ0' p n' nums' cs) 0 = σ'.S := rfl
      rw [hS0] at hw0
      obtain ⟨hz0, hz0'⟩ := w8_mem_pairs hw0
      obtain ⟨⟨B, p', hpeq, hBS, hB, hSB⟩, hp, hcs⟩ := he
      have ha0'' : a0' ∈ labelingsC (stdPlanC cut) (.offd p') := hpeq ▸ ha0'
      exact ⟨hS0, hz0, hz0', B, hBS, hB, hSB cut a0' ha0', lEvalC_offd_diag cut p' a0' ha0''⟩

/-- **No unary-shell node** in a labeling of any expression. -/
theorem leaf_un (cut : Note L → Bool) (e : CEx L) (k : UKind L) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a : CLEx L) (h : CLEx.un k S0 z0 z0' a ∈ labelingsC (stdPlanC cut) e) :
    ∀ (σ : SInfo L) (c : ℝ) (κ : Config L → Config L → ℝ) (n : ℕ) (cs : Fin n → TEx L),
      k ≠ .shell σ c κ n cs := by
  intro σ c κ n cs hk
  subst hk
  cases e with
  | tex _ => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | leaf _ _ => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | res _ _ _ _ _ => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | pinch e' => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | offd e' => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | conj T e' => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | note m e' =>
      by_cases hc : (stdPlanC cut).cut m = true
      · simp [-exists_const, -IsEmpty.exists_iff, labelingsC, hc] at h
      · simp [-exists_const, -IsEmpty.exists_iff, labelingsC, hc] at h
  | word c' s m' sh => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h
  | shell σ' c' κ0' p n' nums' cs' => simp [-exists_const, -IsEmpty.exists_iff, labelingsC] at h

/-- **`NodeOKStmt` at F3g, every cut family.** -/
theorem nodeOK_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) :
    QFClsR3S.NodeOKStmt (F3g Crec P q) γ cut := by
  intro L ω j i t hf τ hτ
  have hL := QRM7.lj2Run_of_legal (QUDRFin.legal_F3g P q hγ)
  have he : ShOKO (texShellAtC (F3g Crec P q) γ ω L j i t) :=
    shOKO_root (F3g Crec P q) γ ω L j (hL L ω hf.1) i t
  have hτ' : τ ∈ labelingsC (stdPlanC (cut L ω j i t)) (texShellAtC (F3g Crec P q) γ ω L j i t) := hτ
  refine ⟨?_, ?_⟩
  · intro fs σ c κ0 S0 z0 z0' a0 n nums S z z' as hτN
    rw [hτN] at hτ'
    obtain ⟨e', he', hN⟩ := path_lemma _ fs _ _ he hτ'
    exact leaf_shell _ e' he' σ c κ0 S0 z0 z0' a0 n nums S z z' as hN
  · intro fs k S0 z0 z0' a hτN
    rw [hτN] at hτ'
    obtain ⟨e', he', hN⟩ := path_lemma _ fs _ _ he hτ'
    exact leaf_un _ e' k S0 z0 z0' a hN

end QFClsBkE
