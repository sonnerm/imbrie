import imbrie.ext.bounded_mbl.SecondHistory
import imbrie.ext.bounded_mbl.SecondIslands

/-! # Exponential range control after diagonalizing second-sweep defects -/

open MBL Matrix MBL.Imbrie MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

theorem LLA.law_secondIsland_radius {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0 < ν)
    (o L : ℕ) (i : Fin L) (m : ℕ) :
    let g := secondHistoryGap ν C
    law {ω | let c := guardPartition (Finset.univ \ secondGood J Δ ω o L g g) 81
             ¬ HeavyTail.blockSites c (c.index i) ⊆ ball i (163*m)} ≤
      2*(ENNReal.ofReal (163/512))^m := by
  classical
  let g := secondHistoryGap ν C
  let B ω := Finset.univ \ secondGood J Δ ω o L g g
  let event (a : ℕ) := {ω | ∃ k : Fin L, k.val = a ∧ k ∉ secondGood J Δ ω o L g g}
  have cost := law_block_radius_of_defects (show 81 < 163 by decide) (fun ω => guardPartition (B ω) 81)
    event (ENNReal.ofReal (1/512)) (lla.law_secondFailures_historyGap_le hν o L) (by
      intro ω p h he
      have fail : ¬ guardCut (B ω) 81 (p+81) := fun cut => (guardPartition_cuts _ _ _ h).mpr cut he
      simp only [guardCut,not_forall,not_or,not_lt] at fail
      obtain ⟨k,hk,hl,hr⟩ := fail
      exact ⟨⟨k.val-p,by omega⟩,k,by dsimp; omega,(Finset.mem_sdiff.mp hk).2⟩) i m
  have he : (163:ℝ≥0∞)*ENNReal.ofReal (1/512) = ENNReal.ofReal (163/512) := by
    rw [← ENNReal.ofReal_ofNat (n := 163),← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  simpa only [Nat.cast_ofNat,he] using cost

/-- At the explicit small-hopping threshold the physical Hamiltonian has a
diagonal background and quartic Hermitian interactions with exponentially
bounded range. The same physical dressing controls all three Paulis at every
site, including sites where either sweep failed. -/
theorem LLA.second_island_normal_form {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0 < ν)
    (hJ : |J| ≤ secondHopping (secondHistoryGap ν C) (secondHistoryGap ν C)) (o L : ℕ) :
    let g := secondHistoryGap ν C
    ∃ (W : Disorder → unitaryGroup (Config L) ℂ) (D : Disorder → Op L) (R : Disorder → Fin L → Op L),
      (∀ ω, inEigenbasis (W ω) (boxHam J Δ ω o L) = D ω+∑ k, R ω k ∧
        (D ω).IsDiag ∧ (D ω).IsHermitian ∧ ∀ k, ‖R ω k‖ ≤ secondError J g g ∧ (R ω k).IsHermitian) ∧
      (∀ k m, law {ω | ¬ MFI.SupportedOn (ball k (163*m+2629)) (R ω k)} ≤
        10518*(ENNReal.ofReal (163/512))^m) ∧
      ∀ i m, law {ω | (∃ a, ¬ MFI.SupportedOn (ball i (163*m+2629)) (lbit (W ω) i a)) ∨
        2*((2*(163*m+2629)+1 : ℕ) : ℝ)*secondError J g g <
          ‖boxHam J Δ ω o L*lbit (W ω) i 2-lbit (W ω) i 2*boxHam J Δ ω o L‖} ≤
        2*(ENNReal.ofReal (163/512))^m := by
  classical
  let g := secondHistoryGap ν C
  have hg : 0 < g := by dsimp [g,secondHistoryGap]; positivity
  let c ω := guardPartition (Finset.univ \ secondGood J Δ ω o L g g) 81
  choose W D R he hd hh hr hs using fun ω => physical_second_island_form (Δ := Δ) hg hg hJ ω o L
  refine ⟨W,D,R,fun ω => ⟨he ω,hd ω,hh ω,fun k => (hr ω k).2⟩,?_,?_⟩
  · intro k m
    have h := law_closure_radius c k 2629 (163*m) _ (fun j => lla.law_secondIsland_radius hν o L j m)
    refine ((measure_mono ?_).trans h).trans_eq ?_
    · intro ω hbad hin
      exact hbad ((hr ω k).1.mono hin)
    · push_cast; ring
  · intro i m
    refine (measure_mono ?_).trans (lla.law_secondIsland_radius hν o L i m)
    rintro ω (⟨a,hm⟩ | hm) hb
    · exact hm ((hs ω i (163*m) hb).1 a)
    · exact hm.not_ge (hs ω i (163*m) hb).2

end BoundedMBL
