import imbrie.QPEncL1Term
import imbrie.QPBXMEx
import imbrie.QPBXWO
import imbrie.QPBXTerms
import imbrie.QPBXTermsC

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPBXM QPBXW QPBXT
open QPBXTC

namespace QPEncL1

private theorem choices_mem {α : Type} : ∀ {m : ℕ} {ls : Fin m → List α} {f : Fin m → α},
    (∀ i, f i ∈ ls i) → f ∈ choices m ls
  | 0, _, f, _ => by simp [choices, Subsingleton.elim f Fin.elim0]
  | m + 1, ls, f, h => by
    simp only [choices, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, h 0, fun i => f i.succ, choices_mem (fun i => h i.succ), ?_⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem pair_mem {L : ℕ} (S : Finset (Fin L)) (a b : Config L)
    (ha : a ∈ labs S) (hb : b ∈ labs S) : (a,b) ∈ pairs S := by
  simp [pairs, ha, hb]

private theorem shell_mem {L : ℕ} (cut : Note L → Bool) (σ : SInfo L)
    (c : ℝ) (κ : Config L → Config L → ℝ) (e : CEx L) (a : CLEx L)
    (z z' : Config L) (hz : z ∈ labs σ.S) (hz' : z' ∈ labs σ.S)
    (h : a ∈ labelingsC (stdPlanC cut) e) :
    CLEx.shell σ c κ σ.S z z' a 0 (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) ∈
      labelingsC (stdPlanC cut) (.shell σ c κ e 0 (fun i => i.elim0) (fun i => i.elim0)) := by
  simp only [labelingsC, stdPlanC, List.mem_flatMap, List.mem_map]
  refine ⟨(z,z'), pair_mem _ _ _ hz hz', a, h, Fin.elim0, ?_, ?_⟩
  · simp [choices]
  · congr 1 <;> funext i <;> exact i.elim0

variable {n k : ℕ}

theorem tT_mem (cut : Note (n + 3) → Bool) (cL : Fin (n + 3)) (y' : Config (n + 3))
    (hy : y' ∈ labs {s1 n}) : tT n cL y' ∈ labelingsC (stdPlanC cut) (eT n cL) := by
  apply shell_mem
  · simp [sI, labs]
  · exact hy
  · simp [labelingsC]

theorem tP_mem (cut : Note (n + 3) → Bool) (cL : Fin (n + 3)) (X : ℕ → Op (n + 3))
    (y' : Config (n + 3)) (hy : y' ∈ labs {s1 n}) (i : ℕ) :
    tP n cL X y' i ∈ labelingsC (stdPlanC cut) (eP n cL X i) := by
  apply shell_mem
  · simp [sI, labs]
  · simp [sI, labs]
  · simp only [labelingsC, stdPlanC, List.mem_flatMap, List.mem_map]
    refine ⟨(0,0), ?_, tT n cL y', tT_mem cut cL y' hy, rfl⟩
    apply pair_mem <;> simp [labs]

theorem tW_mem (cut : Note (n + 3) → Bool) (cL : Fin (n + 3)) (X : ℕ → Op (n + 3))
    (y' : Config (n + 3)) (hy : y' ∈ labs {s1 n}) :
    tW n k cL X y' ∈ labelingsC (stdPlanC cut) (eW n k cL X) := by
  simp only [tW, eW, labelingsC, stdPlanC, List.mem_flatMap, List.mem_map]
  refine ⟨(0,0), ?_, .opq (.leaf .start (seedO n)), by simp,
    (fun i => ((∅, (0, 0)), tP n cL X y' i.val)), ?_, rfl⟩
  · apply pair_mem <;> simp [labs]
  · apply choices_mem
    intro i
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨(0,0), ?_, tP n cL X y' i.val, tP_mem cut cL X y' hy i.val, rfl⟩
    apply pair_mem <;> simp [labs]

theorem tR_mem (cut : Note (n + 3) → Bool) (cL : Fin (n + 3)) (X : ℕ → Op (n + 3))
    (cR : ℕ) (y' : Config (n + 3)) (hy : y' ∈ labs {s1 n}) :
    tR n k cL X cR y' ∈ labelingsC (stdPlanC cut) (eR n k cL X cR) := by
  apply shell_mem
  · simp [sI, labs]
  · simp [sI, labs]
  · exact tW_mem cut cL X y' hy

/-- The concrete counterexample uses the zero label and works for every cut. -/
theorem tR_zero_mem (cut : Note (n + 3) → Bool) (cL : Fin (n + 3))
    (X : ℕ → Op (n + 3)) (cR : ℕ) :
    tR n k cL X cR 0 ∈ labelingsC (stdPlanC cut) (eR n k cL X cR) := by
  apply tR_mem
  simp [labs]

end QPEncL1
