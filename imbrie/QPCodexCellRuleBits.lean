import imbrie.QPCodexCellRule
import imbrie.QPBXEncFBits
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXFlowBits
import imbrie.QPBXEncF

/-! # Numeric bits of the cell-rule code
On a rotation side, price each group of changeable tracked sites inside the
kept cell runs at the actual cursor. On a word, price the gaps in the order
used by the guide. The proof follows the spine estimate for QPEncL1.bitsH. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPT2Code QPBXT
open QPBXFlowBits QPBXEncFBits
open QPBXEncF hiding bitsF

namespace QPCodex.CellRule
variable {L : ℕ}

/-- The two rotation sides at the cursor. -/
def conjBits3 (N : Finset (Fin L)) (U R : Finset ℤ) : UKind L → ℤ → ℕ
  | .conj T, c => 2 * ∑ G ∈ grp (ndS T) (mask T N U R), lb c G
  | _, _ => 0

theorem bitsL_unF3_le (k : UKind L) (N : Finset (Fin L)) (U R chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (X : ℕ)
    (hs : ∀ r, bitsL (slot r).1 + bitsL (slot r).2.1 ≤ X) :
    bitsL (unF3 k N U R chI chO c r slot).1 + bitsL (unF3 k N U R chI chO c r slot).2.1 ≤
      X + 2 * conjBits3 N U R k c := by
  cases k with
  | conj T =>
      unfold unF3
      simp only
      have ha := bitsL_portsG_le c (A := ndS T) (A' := mask T N U R) (ch := chI ∩ mask T N U R)
        Finset.inter_subset_right (Finset.inter_subset_left.trans Finset.inter_subset_right)
      have hb := bitsL_portsG_le c (A := ndS T) (A' := mask T N U R) (ch := chO ∩ mask T N U R)
        Finset.inter_subset_right (Finset.inter_subset_left.trans Finset.inter_subset_right)
      have hx := hs (flipSet r (chI ∩ mask T N U R))
      simp only [conjBits3]
      rw [bitsL_append, bitsL_append, bitsL_append, bitsL_append]
      omega
  | _ =>
      have := hs r
      simp only [unF3, conjBits3]
      omega

/-- The rotation groups, labelled slots, opaque leaves and ordered word gaps of one pass. -/
def bits3 (cells : Cells L) (U : Finset ℤ) (g : Gd) : LEx L → List ℕ → ℤ → ℕ
  | .opq e, _, c => lb c (U ∩ ndS (TEx.teval e))
  | .un k S _ _ a, pos, c =>
      conjBits3 (cells pos) U (img S ∪ reachF U a) k c +
        QPBXFlow.slotB (img S) (fun c' => 3 * QPBXFlow.rowBits k c')
          (fun c' => bits3 cells U g a (pos ++ [0]) c') c
  | .word _ S0 _ _ a0 m S _ _ as, pos, c =>
      2 * m +
        QPBXFlow.gapsZ c
          ((topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) (QPBXEncFInj.rchW U S0 a0 S as))
            (QPBXEncFInj.ancW c S0 a0 S as)).map (QPBXEncFInj.ancW c S0 a0 S as)) +
        QPBXFlow.slotB (img S0) (fun _ => 0) (fun c' => bits3 cells U g a0 (pos ++ [0]) c')
          (QPBXEncFInj.ancW c S0 a0 S as 0) +
        ∑ k : Fin m,
          (2 * lb (QPBXEncFInj.ancW c S0 a0 S as k.succ) (img (S k) ∪ usubF (as k)) +
            QPBXFlow.slotB (img (S k)) (fun _ => 0)
              (fun c' => bits3 cells U g (as k) (pos ++ [k.val + 1]) c')
              (QPBXEncFInj.ancW c S0 a0 S as k.succ))

/-- **The bits of both passes of `flF3` along `g` are at most `2 · bits3 + opsB`.** -/
theorem bits_flF3 (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      bitsL (flF3 cells plusAt val keep U g τ pos c r).1 + bitsL (flF3 cells plusAt val keep U g τ pos c r).2.1 ≤
        2 * bits3 cells U g τ pos c + QPBXFlow.opsB τ
  | .opq e, pos, c, r => by
      rw [flF3, bits3, QPBXFlow.opsB]
      have h := bitsF_portOf_le_lb c (ch := g.chI pos ∩ (U ∩ ndS (TEx.teval e)))
        (W := U ∩ ndS (TEx.teval e)) Finset.inter_subset_right
      simp only [bitsL_cons, bitsL_nil]
      omega
  | .un k S z z' a, pos, c, r => by
      rw [flF3, bits3, QPBXFlow.opsB]
      have hs : ∀ r0, bitsL (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
            (tgt S z' (slotPlus plusAt k))
            (fun c' r' => flF3 cells plusAt val keep U g a (pos ++ [0]) c' r')
            (nodeRows plusAt val keep k z z')).1 +
          bitsL (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
            (tgt S z' (slotPlus plusAt k))
            (fun c' r' => flF3 cells plusAt val keep U g a (pos ++ [0]) c' r')
            (nodeRows plusAt val keep k z z')).2.1 ≤
          2 * QPBXFlow.slotB (img S) (fun c' => 3 * QPBXFlow.rowBits k c')
            (fun c' => bits3 cells U g a (pos ++ [0]) c') c + QPBXFlow.opsB a + 2 := fun r0 =>
        bitsL_slotF_le (g.ori pos) c r0 (img S) _ _ _ _ (fun c' => 3 * QPBXFlow.rowBits k c')
          (fun c' => bits3 cells U g a (pos ++ [0]) c') (QPBXFlow.opsB a)
          (fun c' => QPBXFlowBits.rbits_nodeRows_le plusAt val keep k z z' c')
          (fun c' r' => bits_flF3 cells plusAt val keep U g a _ c' r')
      have := bitsL_unF3_le k (cells pos) U (img S ∪ reachF U a) (g.chI pos) (g.chO pos) c r _ _ hs
      omega
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flF3_word, bits3, QPBXFlow.opsB]
      simp only
      set anc : Fin (m + 1) → ℤ := QPBXEncFInj.ancW c S0 a0 S as with hanc
      set B : Fin (m + 1) → ℕ := fun j =>
        Fin.cases (motive := fun _ => ℕ)
          (2 * QPBXFlow.slotB (img S0) (fun _ => 0) (fun c' => bits3 cells U g a0 (pos ++ [0]) c')
            (anc 0) + QPBXFlow.opsB a0 + 2)
          (fun k => 2 * (2 * lb (anc k.succ) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0)
                (fun c' => bits3 cells U g (as k) (pos ++ [k.val + 1]) c') (anc k.succ)) +
            QPBXFlow.opsB (as k) + 2) j with hB
      have hBj : ∀ (j : Fin (m + 1)) (r' : ℤ → Bool),
          bitsL (facW3 plusAt val keep cells U g pos S0 z0 z0' a0 S z z' as j (anc j) r').1 +
            bitsL (facW3 plusAt val keep cells U g pos S0 z0 z0' a0 S z z' as j (anc j) r').2.1 ≤
              B j := by
        intro j r'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [facW3, hB, Fin.cases_zero]
          exact bitsL_slotF_le _ _ _ _ _ _ _ _ (fun _ => 0)
            (fun c' => bits3 cells U g a0 (pos ++ [0]) c') (QPBXFlow.opsB a0) (fun _ => by simp [rbits])
            (fun c' r'' => bits_flF3 cells plusAt val keep U g a0 _ c' r'')
        · simp only [facW3, hB, Fin.cases_succ]
          unfold collF
          simp only
          have hs := bitsL_slotF_le (g.ori (pos ++ [k.val + 1])) (anc k.succ)
            (flipSet r' ((g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩
              (img (S k) ∪ usubF (as k)))) (img (S k))
            (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flF3 cells plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'')
            (fun _ => []) (fun _ => 0) (fun c' => bits3 cells U g (as k) (pos ++ [k.val + 1]) c')
            (QPBXFlow.opsB (as k)) (fun _ => by simp [rbits])
            (fun c'' r'' => bits_flF3 cells plusAt val keep U g (as k) _ c'' r'')
          have hj := bitsF_portOf_le_lb (anc k.succ)
            (ch := (g.chI (pos ++ [k.val + 1]) \ dropped (cells (pos ++ [k.val + 1])) U (as k)) ∩ (img (S k) ∪ usubF (as k)))
            (W := img (S k) ∪ usubF (as k)) Finset.inter_subset_right
          rw [bitsL_append, bitsL_append, bitsL_append, bitsL_append]
          simp only [bitsL_cons, bitsL_nil]
          omega
      have hsp := QPBXLabCO.bitsL_spineO_le
        (facW3 plusAt val keep cells U g pos S0 z0 z0' a0 S z z' as) B anc hBj
        (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
          (QPBXEncFInj.rchW U S0 a0 S as)) anc) c r
      rw [((QPBXEncFBits.topoF_perm _ _).map B).sum_eq, ← Fin.sum_univ_def] at hsp
      have hS1 : ∑ j, B j = (2 * QPBXFlow.slotB (img S0) (fun _ => 0)
            (fun c' => bits3 cells U g a0 (pos ++ [0]) c') (anc 0) + QPBXFlow.opsB a0 + 2) +
          ∑ k : Fin m, (2 * (2 * lb (anc k.succ) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0)
                (fun c' => bits3 cells U g (as k) (pos ++ [k.val + 1]) c') (anc k.succ)) +
            QPBXFlow.opsB (as k) + 2) := by
        rw [Fin.sum_univ_succ]
        simp [hB]
      have hS2 : ∑ k : Fin m, (2 * (2 * lb (anc k.succ) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0)
                (fun c' => bits3 cells U g (as k) (pos ++ [k.val + 1]) c') (anc k.succ)) +
            QPBXFlow.opsB (as k) + 2) ≤
          2 * ∑ k : Fin m, (2 * lb (anc k.succ) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0)
                (fun c' => bits3 cells U g (as k) (pos ++ [k.val + 1]) c') (anc k.succ)) +
            ∑ k : Fin m, (16 + QPBXFlow.opsB (as k)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => by omega
      have hh := bitsL_hdrF_le g pos m
      rw [bitsL_append, bitsL_append]
      omega

/-- The actual code writes the first pass and the reversal of the second pass. -/
theorem writtenBits_eq_passes (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    ((QPT2Code.compile (toTermF3 cells plusAt val keep q piv τ).flow).map fbits).sum =
      bitsL (flF3 cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) τ [] q fun _ => false).1 +
        bitsL (flF3 cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) τ [] q
          fun _ => false).2.1 := by
  change QPBXFlowBits.bitsF (.node 0 .word _ []) = _
  rw [bitsF_node_word, bitsL_append, QPBXLabCO.bitsL_revL]
  simp [rbits, nbits]

/-- Numeric bits in the compiled code, with the minimizing guide of rule 3. -/
theorem bitsCF3 (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    ((QPT2Code.compile (toTermF3 cells plusAt val keep q piv τ).flow).map fbits).sum ≤
      2 * bits3 cells (usubF τ) (gOpt3 cells plusAt val keep q τ) τ [] q + QPBXFlow.opsB τ := by
  rw [writtenBits_eq_passes]
  exact bits_flF3 cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) τ [] q _

end QPCodex.CellRule
