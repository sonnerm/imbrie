import imbrie.QPCodexCellRuleRuns
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXFlowWO
import imbrie.QPBXLabEnc
import imbrie.QPBXFlowOps
import imbrie.QPBXLabCO
import imbrie.QPBXEncF
import imbrie.QPBXEncFChkFix
import imbrie.QPBXEncFOps

/-! # Operation count for the cell rule
Each side of a rotation pays the number of changeable-site groups inside the
kept cell runs. Word and opaque-leaf costs are the original costs. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPT2Code QPBXT
open QPBXFlow QPBXLab QPBXFlowOps QPBXLabCO QPBXEncF QPBXEncFChk QPBXEncFOps

namespace QPCodex.CellRule
variable {L : ℕ}

private def pairPorts (N : Finset (Fin L)) (U R : Finset ℤ) : UKind L → ℕ
  | .conj T => 2 * portGroups T N U R
  | _ => 0

/-- Per-pass port budget, with physical cell masks at the guide positions. -/
def portF3 (cells : Cells L) (U : Finset ℤ) : LEx L → List ℕ → ℕ
  | .opq _, _ => 1
  | .un k S _ _ a, pos =>
      pairPorts (cells pos) U (img S ∪ reachF U a) k + portF3 cells U a (pos ++ [0])
  | .word _ _ _ _ a0 m _ _ _ as, pos =>
      3 * m + 1 + portF3 cells U a0 (pos ++ [0]) +
        ∑ k : Fin m, portF3 cells U (as k) (pos ++ [k.val + 1])

theorem lenL_flF3_le (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      lenL (flF3 cells plusAt val keep U g τ pos c r).1 + lenL (flF3 cells plusAt val keep U g τ pos c r).2.1 ≤
        3 * opsB τ + 8 * portF3 cells U τ pos
  | .opq _, pos, c, r => by
      simp [flF3, lenL_cons, lenL_nil, len_portOf, opsB, portF3]
  | .un k S z z' a, pos, c, r => by
      rw [flF3, opsB, portF3]
      have hs : ∀ r0, lenL (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
            (tgt S z' (slotPlus plusAt k))
            (fun c' r' => flF3 cells plusAt val keep U g a (pos ++ [0]) c' r')
            (nodeRows plusAt val keep k z z')).1 +
          lenL (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
            (tgt S z' (slotPlus plusAt k))
            (fun c' r' => flF3 cells plusAt val keep U g a (pos ++ [0]) c' r')
            (nodeRows plusAt val keep k z z')).2.1 ≤
          32 + rowsMax k + (3 * opsB a + 8 * portF3 cells U a (pos ++ [0])) := fun r0 =>
        QPBXEncFOps.lenL_slotF_le _ c r0 _ _ _ _ _ (rowsMax k) (3 * opsB a + 8 * portF3 cells U a (pos ++ [0]))
          (fun c' => nodeRows_len plusAt val keep k z z' c')
          (fun c' r' => lenL_flF3_le cells plusAt val keep U g a _ c' r')
      cases k with
      | conj T =>
          unfold unF3
          simp only
          have h1 := hs (flipSet r (g.chI pos ∩ mask T (cells pos) U (img S ∪ reachF U a)))
          have c1 := QPBXEncFOps.card_grp_le (ndS T) (g.chI pos ∩ mask T (cells pos) U (img S ∪ reachF U a))
            (mask T (cells pos) U (img S ∪ reachF U a))
            Finset.inter_subset_right
          have c2 := QPBXEncFOps.card_grp_le (ndS T) (g.chO pos ∩ mask T (cells pos) U (img S ∪ reachF U a))
            (mask T (cells pos) U (img S ∪ reachF U a))
            Finset.inter_subset_right
          rw [lenL_append, lenL_append, lenL_append, lenL_append, QPBXEncFOps.lenL_portsG,
            QPBXEncFOps.lenL_portsG] at *
          simp only [pairPorts, portGroups, rowsMax] at *
          omega
      | _ =>
          have := hs r
          simp only [unF3, pairPorts, rowsMax] at *
          omega
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flF3_word, opsB, portF3]
      simp only
      rw [lenL_append, lenL_append]
      have hh : lenL (hdrF g pos m) = 4 * m := by
        unfold hdrF
        have : ∀ l : List Flow, (∀ f ∈ l, lenL [f] = 4) → lenL l = 4 * l.length := by
          intro l
          induction l with
          | nil => intro _; simp [lenL_nil]
          | cons f fs ih =>
              intro hl
              have h1 := hl f List.mem_cons_self
              have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
              rw [show f :: fs = [f] ++ fs from rfl, lenL_append, h1, h2]
              simp; ring
        rw [this _ (by
          intro f hf
          obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hf
          split_ifs <;> simp [lenL_cons, lenL_nil, mkA, mkB, len_port]), List.length_ofFn]
      have hsp := QPBXEncFOps.lenL_spine_perm
        (facW3 plusAt val keep cells U g pos S0 z0 z0' a0 S z z' as)
        (fun j => Fin.cases (32 + 0 + (3 * opsB a0 + 8 * portF3 cells U a0 (pos ++ [0])))
          (fun k => 48 + (3 * opsB (as k) + 8 * portF3 cells U (as k) (pos ++ [k.val + 1]))) j)
        (by
          intro j c' r'
          refine Fin.cases ?_ (fun k => ?_) j
          · simp only [facW3, Fin.cases_zero]
            exact QPBXEncFOps.lenL_slotF_le _ _ _ _ _ _ _ _ 0 _ (fun _ => by simp)
              fun c'' r'' => lenL_flF3_le cells plusAt val keep U g a0 _ c'' r''
          · simp only [facW3, Fin.cases_succ]
            exact QPBXEncFOps.lenL_collF_le _ _ _ _ _ _ _ _ _
              fun c'' r'' => lenL_flF3_le cells plusAt val keep U g (as k) _ c'' r'')
        (QPBXEncFInj.ancW c S0 a0 S as)
        (topoF (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i]))
          (QPBXEncFInj.rchW U S0 a0 S as)) (QPBXEncFInj.ancW c S0 a0 S as))
        (QPBXEncFOps.topoF_perm _ _) c r
      rw [Fin.sum_univ_succ] at hsp
      simp only [Fin.cases_zero, Fin.cases_succ] at hsp
      have e1 : ∑ k : Fin m, (8 + (48 + (3 * opsB (as k) + 8 * portF3 cells U (as k) (pos ++ [k.val + 1])))) =
          56 * m + 3 * ∑ k : Fin m, opsB (as k) + 8 * ∑ k : Fin m, portF3 cells U (as k) (pos ++ [k.val + 1]) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
        ring
      have e2 : ∑ k : Fin m, (16 + opsB (as k)) = 16 * m + ∑ k : Fin m, opsB (as k) := by
        simp [Finset.sum_add_distrib]
        ring
      omega

/-- Length of the compiled code with its own operation budget. -/
theorem opsCF3 (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) :
    (QPT2Code.compile (toTermF3 cells plusAt val keep q piv τ).flow).length ≤
      4 + 3 * opsB τ + 8 * portF3 cells (usubF τ) τ [] := by
  have h := lenL_flF3_le cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) τ [] q fun _ => false
  have h' : (QPT2Code.compile (toTermF3 cells plusAt val keep q piv τ).flow).length =
      4 + (lenL (flF3 cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) τ [] q fun _ => false).1 +
        lenL (revL (flF3 cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) τ [] q
          fun _ => false).2.1)) + 0 := by
    show (QPT2Code.compile (.node 0 .word
      ((flF3 cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) τ [] q fun _ => false).1 ++
        revL (flF3 cells plusAt val keep (usubF τ) (gOpt3 cells plusAt val keep q τ) τ [] q
          fun _ => false).2.1) [])).length = _
    rw [len_node_word, lenL_append]
    simp
  rw [h', lenL_revL]
  omega

/-- Sum a price over rotation occurrences, retaining the position and full node reach. -/
def rotationCharge (price : List ℕ → Op L → Finset ℤ → ℕ) (U : Finset ℤ) :
    LEx L → List ℕ → ℕ
  | .opq _, _ => 0
  | .un k S _ _ a, pos =>
      (match k with
        | .conj T => price pos T (img S ∪ reachF U a)
        | _ => 0) + rotationCharge price U a (pos ++ [0])
  | .word _ _ _ _ a0 _ _ _ _ as, pos =>
      rotationCharge price U a0 (pos ++ [0]) +
        ∑ k, rotationCharge price U (as k) (pos ++ [k.val + 1])

/-- Rotation contribution to the port budget, counting both sides. -/
def cpF3 (cells : Cells L) (U : Finset ℤ) :=
  rotationCharge (fun p T R => 2 * portGroups T (cells p) U R) U

/-- Both sides of every rotation are paid by the sites of the kept runs at its own position. -/
theorem cpF3_le_wholeRunSites (cells : Cells L) (U : Finset ℤ) :
    ∀ (τ : LEx L) (p : List ℕ), cpF3 cells U τ p ≤
      rotationCharge (fun pos _ R => 2 * (runsMeet (cells pos) (sites L R)).card) U τ p
  | .opq _, _ => le_rfl
  | .un k S _ _ a, p => by
      refine Nat.add_le_add ?_ (cpF3_le_wholeRunSites cells U a (p ++ [0]))
      cases k with
      | conj T => exact Nat.mul_le_mul_left 2 (portGroups_le_runsMeet ..)
      | _ => exact le_rfl
  | .word _ _ _ _ a0 _ _ _ _ as, p => by
      exact Nat.add_le_add (cpF3_le_wholeRunSites cells U a0 _)
        (Finset.sum_le_sum fun k _ => cpF3_le_wholeRunSites cells U (as k) _)

/-- The structural operations cover the remaining word and leaf ports. -/
theorem portF3_le_cpF3 (cells : Cells L) (U : Finset ℤ) :
    ∀ (τ : LEx L) (p : List ℕ), 4 * portF3 cells U τ p ≤
      opsB τ + 4 + 4 * cpF3 cells U τ p
  | .opq _, _ => by simp [portF3, cpF3, rotationCharge, opsB]
  | .un k S z z' a, p => by
      have ih := portF3_le_cpF3 cells U a (p ++ [0])
      cases k <;> simp only [portF3, cpF3, rotationCharge, pairPorts, opsB] at * <;> omega
  | .word _ _ _ _ a0 m _ _ _ as, p => by
      have h0 := portF3_le_cpF3 cells U a0 (p ++ [0])
      have hk := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin m) _ =>
        portF3_le_cpF3 cells U (as k) (p ++ [k.val + 1])
      simp only [portF3, cpF3, rotationCharge, opsB] at *
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hk
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega

end QPCodex.CellRule
