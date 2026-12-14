import imbrie.QFGeoSumStep
import imbrie.QFGeoSumPass
import imbrie.I1RLDefs
import imbrie.QFEgEnd
import imbrie.QFGeoSum
import imbrie.QFGeoPB
import imbrie.QPFRow
import imbrie.QUNearDef
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QFEgBr · round four, `enggeo`, worker `eg-br`: proofs of `QFEgEnd.BirthReadStmt` and `QFEgEnd.SumFrz`

New file; no existing file edited. Statements are those of `QFEgEnd`, verbatim. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace QFEgBr

open PX.RS I1RLDefs QUNear QUO2aRun QUO2a QPFRow

/-- **(A) The read of a birth matrix from the frozen invariant.** -/
theorem birthRead (L : ℕ) : QFEgEnd.BirthReadStmt L := by
  intro Z Z' P P' hm e hne hne' C B W ε us κ S φ dv σ tb ent hdv hs hs' hInv hEnt
  obtain ⟨ua, uo, up, hua, huo, hup, hI1a, hI1o, hI1p, hI2a, hI2o, hI2p, hI3a, hI3o, hI3p⟩ := hInv
  have h := QFGeoPB.birthOp_sub_le_T (P := P) (P' := P') hm e hne hne' C B (fun _ => 0) hs hs'
  rw [Finset.sum_const_zero, sub_zero] at h
  -- the dominating pending term
  let pq : Z.st.pend.idx → PSub (UL L) Z := fun q => ⟨q, Finset.subset_univ _, hne q⟩
  let F : Finset Z.st.aIdx := Finset.univ.filter (fun j => AsgAtom Z B j)
  let A : ℝ := ∑ j ∈ F, ∑ c ∈ S, ua c j * dv c
  let g : Z.st.pend.idx → ℝ := fun q => ∑ c ∈ S, up c (pq q) * dv c
  have hatom : ∑ j ∈ F, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op - 0‖ ≤ A := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [sub_zero]
    exact hI1a j
  have hsum := QFGeoPB.summable_sub_norm (P := P) e hne hne' C hs hs'
  have hterm : ∀ q, (if AsgPend P Z C q
      then ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ else 0) ≤
      (if AsgPend P Z C q then g q else 0) := by
    intro q
    by_cases hq : AsgPend P Z C q
    · rw [QUNear.ite_pos' hq, QUNear.ite_pos' hq]
      exact hI1p (pq q)
    · rw [QUNear.ite_neg' hq, QUNear.ite_neg' hq]
  have hg0 : ∀ q, 0 ≤ g q := fun q =>
    Finset.sum_nonneg fun c hc => mul_nonneg (hup c _) (hdv c hc)
  have htsum : (∑' q, if AsgPend P Z C q
      then ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ else 0) ≤
      ∑ c ∈ S, ent c * dv c - A := by
    refine hsum.tsum_le_of_sum_le fun s => ?_
    have h1 : (∑ q ∈ s, if AsgPend P Z C q
        then ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ else 0) ≤
        ∑ q ∈ s.filter (fun q => AsgPend P Z C q), g q := by
      rw [Finset.sum_filter]
      exact Finset.sum_le_sum fun q _ => hterm q
    have h2 : A + ∑ q ∈ s.filter (fun q => AsgPend P Z C q), g q =
        ∑ c ∈ S, (∑ j ∈ F, ua c j + ∑ q ∈ s.filter (fun q => AsgPend P Z C q), up c (pq q)) * dv c := by
      simp only [A, g]
      rw [Finset.sum_comm (s := F), Finset.sum_comm (s := s.filter (fun q => AsgPend P Z C q))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    have h3 : ∑ c ∈ S, (∑ j ∈ F, ua c j + ∑ q ∈ s.filter (fun q => AsgPend P Z C q), up c (pq q)) * dv c ≤
        ∑ c ∈ S, ent c * dv c := by
      refine Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right ?_ (hdv c hc)
      refine le_trans ?_ (hEnt c hc s)
      refine add_le_add (Finset.sum_le_sum fun j _ => hI2a c hc j) ?_
      exact Finset.sum_le_sum fun q _ => hI2p c hc (pq q)
    linarith
  linarith

/-- **(B) Summable pending norms after the pass of the all-frozen run.** -/
theorem summable_runG (ρ : FormalRow) (cn : TabMode) (p : Bix → Frm ρ.L) (y : ρ.κ → ℝ) :
    ∀ j : ℕ, Summable fun q => ‖((QPFRow.runG ρ (frzProv p) cn y j).Y.st.pend.entry q).op‖
  | 0 => QFGeoSum.summable_start y
  | j + 1 => by
    have ih := QFGeoSumPass.summable_pend_wPassC ρ.par' (QPFRow.W ρ y) _ (summable_runG ρ cn p y j)
    exact QFGeoSumStep.summable_pend_stepDataT (QPFRow.W ρ y).P _ _ _ _ ih

theorem sumFrz (ρ : FormalRow) : QFEgEnd.SumFrz ρ := by
  intro cn p y j
  exact QFGeoSumPass.summable_pend_wPassC ρ.par' (QPFRow.W ρ y) _ (summable_runG ρ cn p y j)

end QFEgBr
