import imbrie.QPBXEncG
import imbrie.QPBXEncFBits
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXFlowBits
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun

/-! # QPBXEncGBits · BITS-CF2 with the rule-2 functional `bitsG`

Round of 2026-12-08; log `QP_ENCG_log.md`. No existing file is edited.

`QPBXEncGRun.bitsCF2` bounds the bits of `toTermF2` by the rule-1 functional `QPBXEncF.bitsF`,
whose `conj` term sums over the runs of `ndS T` meeting the GLOBAL `U` (quadratic-prone like
`portF`). Here the sharper functional `bitsG`: identical to `bitsF` except that a `conj T` node
with reach `R` pays `2 Σ_{runs G of ndS T meeting R} lb c G` (`conjBits2`). Proof: the induction of
`QPBXEncFBits.bits_flF`, on `flF2` directly.

* `bits_flF2`, `bitsCF2G` (BITS-CF2): fbits `≤ 2 bitsG + opsB`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPT2Code QPBXT
open QPBXFlowBits QPBXEncFBits QPBXEncG
open QPBXEncF hiding bitsF

namespace QPBXEncGBits

variable {L : ℕ}

/-- The bits of the rule-2 `conj` ports at cursor `c`: one port per run of `ndS T` meeting the
reach `R`, both sides. -/
def conjBits2 (R : Finset ℤ) : UKind L → ℤ → ℕ
  | .conj T, c => 2 * ∑ G ∈ grp (ndS T) (A2 T R), lb c G
  | _, _ => 0

/-- **The numeric bits of one pass of `toTermF2`, guide-free** (`QPBXEncF.bitsF` with
`conjBits2`). -/
def bitsG (U : Finset ℤ) : LEx L → ℤ → ℕ
  | .opq e, c => lb c (U ∩ ndS (TEx.teval e))
  | .un k S _ _ a, c =>
      conjBits2 (img S ∪ usubF a) k c +
        QPBXFlow.slotB (img S) (fun c' => 3 * QPBXFlow.rowBits k c') (fun c' => bitsG U a c') c
  | .word _ S0 _ _ a0 m S _ _ as, c =>
      2 * m +
        (m + 1) * nbits (QPBXFlow.hullLen (insert c (Finset.univ.image fun j : Fin (m + 1) =>
          Fin.cases (if h : (img S0).Nonempty then (img S0).min' h else (QPBXW3.anch a0).getD c)
            (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
              else (QPBXW3.anch (as k)).getD c) j))) +
        QPBXFlow.slotB (img S0) (fun _ => 0) (fun c' => bitsG U a0 c')
          (if h : (img S0).Nonempty then (img S0).min' h else (QPBXW3.anch a0).getD c) +
        ∑ k : Fin m,
          (2 * lb (if h : (img (S k)).Nonempty then (img (S k)).min' h
              else (QPBXW3.anch (as k)).getD c) (img (S k) ∪ usubF (as k)) +
            QPBXFlow.slotB (img (S k)) (fun _ => 0) (fun c' => bitsG U (as k) c')
              (if h : (img (S k)).Nonempty then (img (S k)).min' h
                else (QPBXW3.anch (as k)).getD c))

theorem bitsL_unF2_le (k : UKind L) (U R chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (X : ℕ)
    (hs : ∀ r, bitsL (slot r).1 + bitsL (slot r).2.1 ≤ X) :
    bitsL (unF2 k U R chI chO c r slot).1 + bitsL (unF2 k U R chI chO c r slot).2.1 ≤
      X + 2 * conjBits2 R k c := by
  cases k with
  | conj T =>
      unfold unF2 conjF2
      simp only
      have ha := bitsL_portsG_le c (A := ndS T) (A' := A2 T R) (ch := chI ∩ (U ∩ A2 T R))
        (Finset.inter_subset_right.trans Finset.inter_subset_right) (A2_sub T R)
      have hb := bitsL_portsG_le c (A := ndS T) (A' := A2 T R) (ch := chO ∩ (U ∩ A2 T R))
        (Finset.inter_subset_right.trans Finset.inter_subset_right) (A2_sub T R)
      have hx := hs (flipSet r (chI ∩ (U ∩ A2 T R)))
      simp only [conjBits2]
      rw [bitsL_append, bitsL_append, bitsL_append, bitsL_append]
      omega
  | _ =>
      have := hs r
      simp only [unF2, conjBits2]
      omega

theorem bits_flF2 (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      bitsL (flF2 plusAt val keep U g τ pos c r).1 + bitsL (flF2 plusAt val keep U g τ pos c r).2.1 ≤
        2 * bitsG U τ c + QPBXFlow.opsB τ
  | .opq e, pos, c, r => by
      rw [flF2, bitsG, QPBXFlow.opsB]
      have h := bitsF_portOf_le_lb c (ch := g.chI pos ∩ (U ∩ ndS (TEx.teval e)))
        (W := U ∩ ndS (TEx.teval e)) Finset.inter_subset_right
      simp only [bitsL_cons, bitsL_nil]
      omega
  | .un k S z z' a, pos, c, r => by
      rw [flF2, bitsG, QPBXFlow.opsB]
      have hs : ∀ r0, bitsL (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
            (tgt S z' (slotPlus plusAt k))
            (fun c' r' => flF2 plusAt val keep U g a (pos ++ [0]) c' r')
            (nodeRows plusAt val keep k z z')).1 +
          bitsL (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k))
            (tgt S z' (slotPlus plusAt k))
            (fun c' r' => flF2 plusAt val keep U g a (pos ++ [0]) c' r')
            (nodeRows plusAt val keep k z z')).2.1 ≤
          2 * QPBXFlow.slotB (img S) (fun c' => 3 * QPBXFlow.rowBits k c')
            (fun c' => bitsG U a c') c + QPBXFlow.opsB a + 2 := fun r0 =>
        bitsL_slotF_le (g.ori pos) c r0 (img S) _ _ _ _ (fun c' => 3 * QPBXFlow.rowBits k c')
          (fun c' => bitsG U a c') (QPBXFlow.opsB a)
          (fun c' => QPBXFlowBits.rbits_nodeRows_le plusAt val keep k z z' c')
          (fun c' r' => bits_flF2 plusAt val keep U g a _ c' r')
      have := bitsL_unF2_le k U (img S ∪ usubF a) (g.chI pos) (g.chO pos) c r _ _ hs
      omega
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flF2, bitsG, QPBXFlow.opsB]
      simp only
      set a0' : ℤ := (if h : (img S0).Nonempty then (img S0).min' h
        else (QPBXW3.anch a0).getD c) with ha0'
      set a1 : Fin m → ℤ := fun k => (if h : (img (S k)).Nonempty then (img (S k)).min' h
        else (QPBXW3.anch (as k)).getD c) with ha1
      set H : Finset ℤ := insert c (Finset.univ.image fun j : Fin (m + 1) => Fin.cases a0' a1 j)
        with hH
      set fac : Fin (m + 1) → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool) := fun j =>
        Fin.cases
          (motive := fun _ => ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
          (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0))
            (fun c'' r'' => flF2 plusAt val keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
          (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
            ((g.chI (pos ++ [k.val + 1]) \ dropN U (as k)) ∩ (img (S k) ∪ usubF (as k))) c' r'
            (img (S k)) (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flF2 plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'')) j
        with hfac
      set e : Fin (m + 1) → Fin (m + 1) → Bool := fun j j' =>
        decide (j ≠ j') &&
          decide ((Fin.cases (motive := fun _ => Finset ℤ) (img S0 ∪ reachF U a0)
              (fun k => img (S k) ∪ reachF U (as k)) j ∩
            Fin.cases (motive := fun _ => Finset ℤ) (img S0 ∪ reachF U a0)
              (fun k => img (S k) ∪ reachF U (as k)) j').Nonempty) &&
          pbF (fun i => g.side (pos ++ [i])) j.val j'.val with he
      set B : Fin (m + 1) → ℕ := fun j =>
        Fin.cases (motive := fun _ => ℕ)
          (2 * QPBXFlow.slotB (img S0) (fun _ => 0) (fun c' => bitsG U a0 c') a0' +
            QPBXFlow.opsB a0 + 2)
          (fun k => 2 * (2 * lb (a1 k) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0) (fun c' => bitsG U (as k) c')
                (a1 k)) + QPBXFlow.opsB (as k) + 2) j with hB
      have hHmem : ∀ j, (Fin.cases a0' a1 j : ℤ) ∈ H := fun j =>
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hcH : c ∈ H := Finset.mem_insert_self _ _
      have hBj : ∀ (j : Fin (m + 1)) (r' : ℤ → Bool),
          bitsL (fac j (Fin.cases a0' a1 j) r').1 + bitsL (fac j (Fin.cases a0' a1 j) r').2.1 ≤
            B j := by
        intro j r'
        refine Fin.cases ?_ (fun k => ?_) j
        · simp only [hfac, hB, Fin.cases_zero]
          exact bitsL_slotF_le _ _ _ _ _ _ _ _ (fun _ => 0)
            (fun c' => bitsG U a0 c') (QPBXFlow.opsB a0) (fun _ => by simp [rbits])
            (fun c' r'' => bits_flF2 plusAt val keep U g a0 _ c' r'')
        · simp only [hfac, hB, Fin.cases_succ]
          unfold collF
          simp only
          have hs := bitsL_slotF_le (g.ori (pos ++ [k.val + 1])) (a1 k)
            (flipSet r' ((g.chI (pos ++ [k.val + 1]) \ dropN U (as k)) ∩
              (img (S k) ∪ usubF (as k)))) (img (S k))
            (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flF2 plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'')
            (fun _ => []) (fun _ => 0) (fun c' => bitsG U (as k) c')
            (QPBXFlow.opsB (as k)) (fun _ => by simp [rbits])
            (fun c'' r'' => bits_flF2 plusAt val keep U g (as k) _ c'' r'')
          have hj := bitsF_portOf_le_lb (a1 k)
            (ch := (g.chI (pos ++ [k.val + 1]) \ dropN U (as k)) ∩ (img (S k) ∪ usubF (as k)))
            (W := img (S k) ∪ usubF (as k)) Finset.inter_subset_right
          rw [bitsL_append, bitsL_append, bitsL_append, bitsL_append]
          simp only [bitsL_cons, bitsL_nil]
          omega
      have hsp := bits_spine_topo fac B (fun j => Fin.cases a0' a1 j) e H hHmem hBj c hcH r
      have hS1 : ∑ j, B j = (2 * QPBXFlow.slotB (img S0) (fun _ => 0)
            (fun c' => bitsG U a0 c') a0' + QPBXFlow.opsB a0 + 2) +
          ∑ k : Fin m, (2 * (2 * lb (a1 k) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0) (fun c' => bitsG U (as k) c')
                (a1 k)) + QPBXFlow.opsB (as k) + 2) := by
        rw [Fin.sum_univ_succ]
        simp [hB]
      have hS2 : ∑ k : Fin m, (2 * (2 * lb (a1 k) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0) (fun c' => bitsG U (as k) c')
                (a1 k)) + QPBXFlow.opsB (as k) + 2) ≤
          2 * ∑ k : Fin m, (2 * lb (a1 k) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0) (fun c' => bitsG U (as k) c')
                (a1 k)) + ∑ k : Fin m, (16 + QPBXFlow.opsB (as k)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => by omega
      have hh := bitsL_hdrF_le g pos m
      have key : bitsL (hdrF g pos m ++ (QPBXLab.spineO fac (fun j => Fin.cases a0' a1 j)
              (topoF e fun j => Fin.cases a0' a1 j) c r).1) +
          bitsL (hdrF g pos m ++ (QPBXLab.spineO fac (fun j => Fin.cases a0' a1 j)
              (topoF e fun j => Fin.cases a0' a1 j) c r).2.1) ≤
          2 * (2 * m + (m + 1) * nbits (QPBXFlow.hullLen H) +
            QPBXFlow.slotB (img S0) (fun _ => 0) (fun c' => bitsG U a0 c') a0' +
            ∑ k : Fin m, (2 * lb (a1 k) (img (S k) ∪ usubF (as k)) +
              QPBXFlow.slotB (img (S k)) (fun _ => 0) (fun c' => bitsG U (as k) c')
                (a1 k))) + (12 + QPBXFlow.opsB a0 + ∑ k, (16 + QPBXFlow.opsB (as k))) := by
        rw [bitsL_append, bitsL_append]
        omega
      exact key

/-- **BITS-CF2 with `bitsG`** (frozen form). -/
def BitsCF2GStmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L),
      ((QPT2Code.compile (toTermF2 plusAt val keep q piv τ).flow).map fbits).sum ≤
        2 * bitsG (usubF τ) τ q + QPBXFlow.opsB τ

/-- **BITS-CF2 with `bitsG` (proved).** -/
theorem bitsCF2G : BitsCF2GStmt := by
  intro L plusAt val keep q piv τ
  have h := bitsF_node_word 0 ((flF2 plusAt val keep (usubF τ)
        (gOpt2 plusAt val keep q τ) τ [] q fun _ => false).1 ++
      QPBXLab.revL (flF2 plusAt val keep (usubF τ) (gOpt2 plusAt val keep q τ) τ [] q
        fun _ => false).2.1) []
  have h' : ((QPT2Code.compile (toTermF2 plusAt val keep q piv τ).flow).map fbits).sum =
      bitsL (flF2 plusAt val keep (usubF τ) (gOpt2 plusAt val keep q τ) τ [] q fun _ => false).1 +
        bitsL (flF2 plusAt val keep (usubF τ) (gOpt2 plusAt val keep q τ) τ [] q
          fun _ => false).2.1 := by
    have : ((QPT2Code.compile (toTermF2 plusAt val keep q piv τ).flow).map fbits).sum =
        QPBXFlowBits.bitsF (.node 0 .word ((flF2 plusAt val keep (usubF τ)
          (gOpt2 plusAt val keep q τ) τ [] q fun _ => false).1 ++ QPBXLab.revL (flF2 plusAt val keep
            (usubF τ) (gOpt2 plusAt val keep q τ) τ [] q fun _ => false).2.1) []) := rfl
    rw [this, h, bitsL_append, QPBXLabCO.bitsL_revL]
    simp [rbits, nbits]
  rw [h']
  exact bits_flF2 plusAt val keep (usubF τ) (gOpt2 plusAt val keep q τ) τ [] q _

end QPBXEncGBits
