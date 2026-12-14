import imbrie.QPBXEncGRun
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXEncG
import imbrie.QPBXEncGOps
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPT2Cover

/-! # QPCpLiveRed · M1: the `conj` count is a functional of the run expression

Roadmap item M1; log `QP_CPLIVE_log.md`. New file.

* `usC pl e`, `cpC pl e`: the tracked sites and the rule-2 `conj` count of an expression `e : CEx L`
  under a plan `pl`, read off `e` alone (no labels, no guide).
* **`usubF_cpF2_toL` (proved, every plan):** every labelling `τ ∈ labelingsC pl e` has
  `usubF (toL τ) = usC pl e` and `cpF2 (toL τ) = cpC pl e`. So `cpF2` is the same on all
  labellings of one expression.
* **`cpLive_iff_C`:** `CpLiveStmt Y Ka` is equivalent to the labelling-free `CpLiveCStmt Y Ka`
  (`cpC` of the root `texShellAtC` against `2 · liveRunCnt + Ka n`, at every capped shell with a
  surviving term). This is the run-side target with the encoder removed.
* **`cpC_conj_terminal` / `liveRunCnt_conj_terminal` (term-side exhibit, not a run term):** a root
  whose principal is `conj Tpar` over a terminal shell has `cpC = 2` and `liveRunCnt = 0` for every
  `N`. The bridge's content is therefore entirely run-side: `liveRunCnt` does not see `conj` nodes
  above terminal shells (and fresh connector shells), so `Ka n` must pay them; see the log. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPBXM QPBXEncF QPBXEncG QPBXEncGOps QPBXT QPBXTC CLEx

namespace QPCpLive

variable {L : ℕ}

/-- **The tracked sites of an expression under a plan** (`usubF ∘ toL` of any labelling). -/
def usC (pl : PlanC L) : CEx L → Finset ℤ
  | .tex _ => ∅
  | .leaf _ _ => ∅
  | .res .. => ∅
  | .pinch e => img (pl.kidSites (.pinch e) 0) ∪ usC pl e
  | .offd e => img (pl.kidSites (.offd e) 0) ∪ usC pl e
  | .conj T e => img (pl.kidSites (.conj T e) 0) ∪ usC pl e
  | .note m e => if pl.cut m then ∅ else img (pl.kidSites (.note m e) 0) ∪ usC pl e
  | .word c s m sh =>
      img (pl.kidSites (.word c s m sh) 0) ∪ usC pl s ∪
        (Finset.univ : Finset (Fin m)).biUnion fun k =>
          img (pl.kidSites (.word c s m sh) (k.val + 1)) ∪ usC pl (sh k)
  | .shell σ c κ0 p n nums cs =>
      img (∅ : Finset (Fin L)) ∪ (img (pl.kidSites (.shell σ c κ0 p n nums cs) 0) ∪ usC pl p) ∪
        (Finset.univ : Finset (Fin n)).biUnion fun k =>
          img (pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1)) ∪ usC pl (cs k)

/-- **The rule-2 `conj` count of an expression under a plan** (`cpF2 ∘ toL` of any labelling). -/
def cpC (pl : PlanC L) : CEx L → ℕ
  | .tex _ => 0
  | .leaf _ _ => 0
  | .res .. => 0
  | .pinch e => cpC pl e
  | .offd e => cpC pl e
  | .conj T e =>
      2 * (grp (ndS T) (A2 T (img (pl.kidSites (.conj T e) 0) ∪ usC pl e))).card + cpC pl e
  | .note m e => if pl.cut m then 0 else cpC pl e
  | .word _ s m sh => cpC pl s + ∑ k : Fin m, cpC pl (sh k)
  | .shell _ _ _ p n _ cs => cpC pl p + ∑ k : Fin n, cpC pl (cs k)

/-- **`usubF` and `cpF2` of every labelling are read off the expression.** -/
theorem usubF_cpF2_toL (pl : PlanC L) :
    ∀ (e : CEx L), ∀ τ ∈ labelingsC pl e, usubF (toL τ) = usC pl e ∧ cpF2 (toL τ) = cpC pl e := by
  intro e
  induction e with
  | tex e =>
      intro τ hτ
      simp only [labelingsC, List.mem_singleton] at hτ
      subst hτ; exact ⟨rfl, rfl⟩
  | leaf k X =>
      intro τ hτ
      simp only [labelingsC, List.mem_singleton] at hτ
      subst hτ; exact ⟨rfl, rfl⟩
  | res lg e n sh D _ _ =>
      intro τ hτ
      simp only [labelingsC, List.mem_singleton] at hτ
      subst hτ; exact ⟨rfl, rfl⟩
  | pinch e ih =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨_, _, a, ha, rfl⟩ := hτ
      obtain ⟨h1, h2⟩ := ih a ha
      refine ⟨?_, ?_⟩
      · show img _ ∪ usubF (toL a) = _; rw [h1]; rfl
      · show conjPorts2 _ UKind.pinch + cpF2 (toL a) = _; rw [h2]; simp [cpC, conjPorts2]
  | offd e ih =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨_, _, a, ha, rfl⟩ := hτ
      obtain ⟨h1, h2⟩ := ih a ha
      refine ⟨?_, ?_⟩
      · show img _ ∪ usubF (toL a) = _; rw [h1]; rfl
      · show conjPorts2 _ UKind.offd + cpF2 (toL a) = _; rw [h2]; simp [cpC, conjPorts2]
  | conj T e ih =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨_, _, a, ha, rfl⟩ := hτ
      obtain ⟨h1, h2⟩ := ih a ha
      refine ⟨?_, ?_⟩
      · show img _ ∪ usubF (toL a) = _; rw [h1]; rfl
      · show conjPorts2 (img _ ∪ usubF (toL a)) (UKind.conj T) + cpF2 (toL a) = _
        rw [h1, h2]; rfl
  | note m e ih =>
      intro τ hτ
      by_cases hc : pl.cut m
      · simp only [labelingsC, hc, ↓reduceIte, List.mem_singleton] at hτ
        subst hτ
        refine ⟨?_, ?_⟩
        · show (∅ : Finset ℤ) = _; simp [usC, hc]
        · show 0 = _; simp [cpC, hc]
      · simp only [labelingsC, hc, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_map] at hτ
        obtain ⟨_, _, a, ha, rfl⟩ := hτ
        obtain ⟨h1, h2⟩ := ih a ha
        refine ⟨?_, ?_⟩
        · show img _ ∪ usubF (toL a) = _; rw [h1]; simp [usC, hc]
        · show conjPorts2 _ (UKind.note m) + cpF2 (toL a) = _; rw [h2]; simp [cpC, hc, conjPorts2]
  | word c s m sh ihs ihsh =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w0, _, a0, ha0, f, hf, rfl⟩ := hτ
      have hfk := QPBXT.mem_choices_iff hf
      have hk : ∀ k, (f k).1.1 = pl.kidSites (.word c s m sh) (k.val + 1) ∧
          (f k).2 ∈ labelingsC pl (sh k) := by
        intro k
        have h := hfk k
        simp only [List.mem_flatMap, List.mem_map] at h
        obtain ⟨_, _, a, ha, hfa⟩ := h
        rw [← hfa]; exact ⟨rfl, ha⟩
      obtain ⟨h01, h02⟩ := ihs a0 ha0
      refine ⟨?_, ?_⟩
      · show img _ ∪ usubF (toL a0) ∪ (Finset.univ : Finset (Fin m)).biUnion
          (fun k => img (f k).1.1 ∪ usubF (toL (f k).2)) = _
        rw [h01]
        have hb : ((Finset.univ : Finset (Fin m)).biUnion
            fun k => img (f k).1.1 ∪ usubF (toL (f k).2)) =
            (Finset.univ : Finset (Fin m)).biUnion fun k =>
              img (pl.kidSites (.word c s m sh) (k.val + 1)) ∪ usC pl (sh k) := by
          refine Finset.biUnion_congr rfl fun k _ => ?_
          rw [(hk k).1, (ihsh k _ (hk k).2).1]
        rw [hb]; rfl
      · show cpF2 (toL a0) + ∑ k : Fin m, cpF2 (toL (f k).2) = _
        rw [h02]
        have hs : ∑ k : Fin m, cpF2 (toL (f k).2) = ∑ k : Fin m, cpC pl (sh k) :=
          Finset.sum_congr rfl fun k _ => (ihsh k _ (hk k).2).2
        rw [hs]; rfl
  | shell σ c κ0 p n nums cs ihp ihcs =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w0, _, a0, ha0, f, hf, rfl⟩ := hτ
      have hfk := QPBXT.mem_choices_iff hf
      have hk : ∀ k, (f k).1.1 = pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1) ∧
          (f k).2 ∈ labelingsC pl (cs k) := by
        intro k
        have h := hfk k
        simp only [List.mem_flatMap, List.mem_map] at h
        obtain ⟨_, _, a, ha, hfa⟩ := h
        rw [← hfa]; exact ⟨rfl, ha⟩
      obtain ⟨h01, h02⟩ := ihp a0 ha0
      refine ⟨?_, ?_⟩
      · show img (∅ : Finset (Fin L)) ∪ (img _ ∪ usubF (toL a0)) ∪ (Finset.univ : Finset (Fin n)).biUnion
          (fun k => img (f k).1.1 ∪ usubF (toL (f k).2)) = _
        rw [h01]
        have hb : ((Finset.univ : Finset (Fin n)).biUnion
            fun k => img (f k).1.1 ∪ usubF (toL (f k).2)) =
            (Finset.univ : Finset (Fin n)).biUnion fun k =>
              img (pl.kidSites (.shell σ c κ0 p n nums cs) (k.val + 1)) ∪ usC pl (cs k) := by
          refine Finset.biUnion_congr rfl fun k _ => ?_
          rw [(hk k).1, (ihcs k _ (hk k).2).1]
        rw [hb]; rfl
      · show (conjPorts2 _ (UKind.shell σ c κ0 0 fun k => k.elim0) + cpF2 (toL a0)) +
          ∑ k : Fin n, cpF2 (toL (f k).2) = _
        rw [h02]
        have hs : ∑ k : Fin n, cpF2 (toL (f k).2) = ∑ k : Fin n, cpC pl (cs k) :=
          Finset.sum_congr rfl fun k _ => (ihcs k _ (hk k).2).2
        rw [hs]; simp [cpC, conjPorts2]

/-- `cpF2` of a labelling is `cpC` of the expression. -/
theorem cpF2_toL (pl : PlanC L) (e : CEx L) (τ : CLEx L) (hτ : τ ∈ labelingsC pl e) :
    cpF2 (toL τ) = cpC pl e :=
  (usubF_cpF2_toL pl e τ hτ).2

section Stmt
variable {F : RuleFam} {γ : ℝ}
open QPT2Cover QPBXEncGRun

/-- **The bridge without labellings** (equivalent to `CpLiveStmt`, `cpLive_iff_C`): at every capped
shell with a surviving rule-2 term, `cpC` of the root expression is at most twice the live run
count plus `Ka` per grade unit. -/
def CpLiveCStmt (Y : YRuleC F γ) (Ka : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ltsC (QPBXEncGRec.toLExpF2 Y) L ω j i t ≠ [] →
        (cpC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) : ℝ) ≤
          2 * (QPBXEncFNest.liveRunCnt (Y.cut L ω j i t) (QPBXEncF.newCells F γ ω L) true (j + 1)
            (texShellAtC F γ ω L j i t) : ℝ) + Ka * grade F γ ω L j i

/-- **`CpLiveStmt` is the labelling-free statement `CpLiveCStmt`.** -/
theorem cpLive_iff_C (Y : YRuleC F γ) (Ka : ℝ) : CpLiveStmt Y Ka ↔ CpLiveCStmt Y Ka := by
  constructor
  · intro h L ω j i t hf hne
    obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil _ hne
    have h1 := h L ω j i t hf τ hτ
    rwa [cpF2_toL _ _ τ (List.mem_of_mem_filter hτ)] at h1
  · intro h L ω j i t hf τ hτ
    have hne : ltsC (QPBXEncGRec.toLExpF2 Y) L ω j i t ≠ [] := List.ne_nil_of_mem hτ
    rw [cpF2_toL _ _ τ (List.mem_of_mem_filter hτ)]
    exact h L ω j i t hf hne

end Stmt

/-! ## Term-side exhibit: a `conj` node over a terminal shell is invisible to `liveRunCnt` -/

section Exhibit

/-- A tag with window `{0}` on two sites (other fields arbitrary). -/
def sg0 : SInfo 2 := ⟨0, .base, 0, 0, {0}, [], ∅⟩

/-- A terminal shell (principal a leaf, no connectors). -/
def shT : CEx 2 := .shell sg0 1 (fun _ _ => 1) (.leaf .start 0) 0 (fun k => k.elim0) (fun k => k.elim0)

/-- The root: a shell whose principal is `conj Tpar` over the terminal shell. -/
def rootT : CEx 2 :=
  .shell sg0 1 (fun _ _ => 1) (.conj (QPBXEncFPort.Tpar 2) shT) 0 (fun k => k.elim0) (fun k => k.elim0)

/-- **`liveRunCnt` of the root is `0`** for every cut, every `N` and every clock. -/
theorem liveRunCnt_conj_terminal (cut : Note 2 → Bool) (N : ℕ → Finset (Fin 2)) (b : ℕ) :
    QPBXEncFNest.liveRunCnt cut N true b rootT = 0 := by
  simp [rootT, shT, QPBXEncFNest.liveRunCnt, QPBXTCSel.nSh]

/-- **`cpC` of the root is `2`** under the canonical plan (one run of `ndS Tpar = {0}`, two sides). -/
theorem cpC_conj_terminal (cut : Note 2 → Bool) : cpC (stdPlanC cut) rootT = 2 := by
  have hus : usC (stdPlanC cut) shT = {0} := by
    simp [usC, shT, stdPlanC, sg0, img]
  have hN : ndS (QPBXEncFPort.Tpar 2) = {0} := by
    rw [QPBXEncFPort.ndS_Tpar]; decide
  have hA : A2 (QPBXEncFPort.Tpar 2) (img (∅ : Finset (Fin 2)) ∪ {0}) = {0} := by
    rw [A2, hN]
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, 0, by simp, sameRun_self' (Finset.mem_singleton_self _)⟩
  have hk : (stdPlanC cut).kidSites (.conj (QPBXEncFPort.Tpar 2) shT) 0 = ∅ := rfl
  have hc : cpC (stdPlanC cut) shT = 0 := by simp [cpC, shT]
  show 2 * (grp (ndS (QPBXEncFPort.Tpar 2)) (A2 (QPBXEncFPort.Tpar 2)
    (img ((stdPlanC cut).kidSites (.conj (QPBXEncFPort.Tpar 2) shT) 0) ∪
      usC (stdPlanC cut) shT))).card + cpC (stdPlanC cut) shT + ∑ k : Fin 0, cpC (stdPlanC cut) _ = 2
  rw [hk, hus, hA, hc, hN]
  simp [grp]

end Exhibit

end QPCpLive
