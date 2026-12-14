import imbrie.QPBXFlowWO
import imbrie.QPBXTerms
import imbrie.QPT2CatCode
import imbrie.QPT2Code

/-! # QPBXFlowOps · OPS-C: the program of `toTermC` has at most `4 + opsB τ` operations -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPT2Cat QPT2Code QPBXT

namespace QPBXFlowOps

def lenL (fs : List Flow) : ℕ := (QPT2Code.compileL fs).length

theorem lenL_nil : lenL [] = 0 := by simp [lenL, QPT2Code.compileL]

theorem lenL_cons (f : Flow) (fs : List Flow) :
    lenL (f :: fs) = (QPT2Code.compile f).length + lenL fs := by
  simp [lenL, QPT2Code.compileL]

theorem lenL_append : ∀ fs fs' : List Flow, lenL (fs ++ fs') = lenL fs + lenL fs'
  | [], fs' => by simp [lenL_nil]
  | f :: fs, fs' => by
    rw [List.cons_append, lenL_cons, lenL_cons, lenL_append fs fs']
    ring

theorem len_port (d : ℤ) (q : List Bool) : (QPT2Code.compile (.port d q)).length = 4 := by
  simp [QPT2Code.compile]

theorem len_portOf (c : ℤ) (ch : Finset ℤ) : (QPT2Code.compile (QPBXT.portOf c ch)).length = 4 := by
  unfold QPBXT.portOf
  split_ifs <;> exact len_port _ _

theorem len_node_word (d : ℤ) (kids : List Flow) (rows : List (ℕ × ℤ × ℕ)) :
    (QPT2Code.compile (.node d .word kids rows)).length = 4 + lenL kids + rows.length := by
  simp [QPT2Code.compile, lenL, QPT2Code.Kind.pre, QPT2Code.Kind.post, QPT2Code.rowOps]
  ring

theorem mtrans_len (val : KRow → ℝ) (l : List (KRow)) :
    (QPBXT.mtrans val l).length ≤ l.length := by
  match l with
  | [] => simp [QPBXT.mtrans]
  | [a] => simp only [QPBXT.mtrans]; split_ifs <;> simp
  | [a, b] => simp only [QPBXT.mtrans]; split_ifs <;> simp
  | [a, b, c] =>
    simp only [QPBXT.mtrans]
    split
    all_goals try simp
    exact (List.length_filter_le _ _).trans (by simp)
  | _ :: _ :: _ :: _ :: _ => simp [QPBXT.mtrans]


theorem nodeRows_len {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (k : UKind L) (z z' : Config L) (c : ℤ) :
    (QPBXT.nodeRows plusAt val keep k z z' c).length ≤ QPBXFlow.rowsMax k := by
  cases k with
  | shell σ a b d e =>
    simp only [QPBXT.nodeRows, QPBXFlow.rowsMax, List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    refine (mtrans_len val _).trans ?_
    simp [QPBXT.krows]
  | _ => simp [QPBXT.nodeRows, QPBXFlow.rowsMax]

theorem lenL_slotFlow_le (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) (R B : ℕ)
    (hR : ∀ c, (rows c).length ≤ R) (hB : ∀ c r, lenL (inner c r).1 ≤ B) :
    lenL (QPBXT.slotFlow c r W T T' inner rows).1 ≤ 12 + R + B := by
  unfold QPBXT.slotFlow
  simp only
  rw [lenL_cons, lenL_cons, lenL_nil, len_node_word, lenL_append, lenL_cons, lenL_nil,
    len_portOf, len_portOf]
  have h3 := hB (if h : W.Nonempty then W.min' h else c) (QPBXT.flipSet r (QPBXT.chargeOf r W T))
  have h4 := hR (if h : W.Nonempty then W.min' h else c)
  omega

theorem lenL_spine_le {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool))
    (B : Fin m → ℕ) (hB : ∀ k c r, lenL (g k c r).1 ≤ B k) (a : Fin m → ℤ) :
    ∀ (ord : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      lenL (QPBXW3.spine g a ord p r).1 ≤ (ord.map fun k => 4 + B k).sum
  | [], _, _ => by simp [QPBXW3.spine, lenL_nil]
  | k :: ks, p, r => by
    simp only [QPBXW3.spine, List.map_cons, List.sum_cons]
    rw [lenL_cons, lenL_nil, len_node_word, lenL_append]
    have h1 := hB k (a k) r
    have h2 := lenL_spine_le g B hB a ks (a k) (g k (a k) r).2
    simp only [List.length_nil]
    omega

variable {L : ℕ}

theorem lenL_flC_le (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) :
    ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool),
      lenL (QPBXW3.flC plusAt val keep τ c r).1 ≤ QPBXFlow.opsB τ
  | .opq _, c, r => by simp [QPBXW3.flC, lenL_nil]
  | .un k S z z' a, c, r => by
    rw [QPBXW3.flC, QPBXFlow.opsB]
    have := lenL_slotFlow_le c r (QPBXT.img S) (QPBXT.tgt S z (QPBXT.slotPlus plusAt k))
      (QPBXT.tgt S z' (QPBXT.slotPlus plusAt k))
      (fun c' r' => QPBXW3.flC plusAt val keep a c' r') (QPBXT.nodeRows plusAt val keep k z z')
      (QPBXFlow.rowsMax k) (QPBXFlow.opsB a)
      (fun c' => nodeRows_len plusAt val keep k z z' c')
      (fun c' r' => lenL_flC_le plusAt val keep a c' r')
    omega
  | .word cc S0 z0 z0' a0 m S z z' as, c, r => by
    rw [QPBXW3.flC, QPBXFlow.opsB]
    simp only
    rw [lenL_append]
    have h0 := lenL_slotFlow_le c r (QPBXT.img S0) (QPBXT.tgt S0 z0 (plusAt 0))
      (QPBXT.tgt S0 z0' (plusAt 0)) (fun c' r' => QPBXW3.flC plusAt val keep a0 c' r')
      (fun _ => []) 0 (QPBXFlow.opsB a0) (fun _ => by simp)
      (fun c' r' => lenL_flC_le plusAt val keep a0 c' r')
    have hsp := lenL_spine_le
      (fun k c' r' => QPBXT.slotFlow c' r' (QPBXT.img (S k)) (QPBXT.tgt (S k) (z k) (plusAt 0))
        (QPBXT.tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => QPBXW3.flC plusAt val keep (as k) c'' r'') (fun _ => []))
      (fun k => 12 + 0 + QPBXFlow.opsB (as k))
      (fun k c' r' => lenL_slotFlow_le c' r' _ _ _ _ _ 0 (QPBXFlow.opsB (as k))
        (fun _ => by simp) (fun c'' r'' => lenL_flC_le plusAt val keep (as k) c'' r''))
    have hperm : ∀ ord : List (Fin m), ord.Perm (List.finRange m) →
        (ord.map fun k => 4 + (12 + 0 + QPBXFlow.opsB (as k))).sum =
          ∑ k : Fin m, (16 + QPBXFlow.opsB (as k)) := by
      intro ord h
      rw [(h.map _).sum_eq, ← Fin.sum_univ_def]
      exact Finset.sum_congr rfl fun k _ => by ring
    refine le_trans (add_le_add h0 (le_trans (hsp _ _ _ _) (le_of_eq (hperm _ ?_)))) ?_
    · exact List.mergeSort_perm _ _
    · omega

theorem opsC : QPBXFlow.OpsCStmt := by
  intro L plusAt val keep q piv τ
  have h := len_node_word 0 (QPBXW3.flC plusAt val keep τ q fun _ => false).1 []
  have h' : (QPT2Code.compile (QPBXW3.toTermC plusAt val keep q piv τ).flow).length =
      4 + lenL (QPBXW3.flC plusAt val keep τ q fun _ => false).1 + 0 := by
    show (QPT2Code.compile (.node 0 .word (QPBXW3.flC plusAt val keep τ q fun _ => false).1 [])).length = _
    simpa using h
  rw [h']
  have := lenL_flC_le plusAt val keep τ q fun _ => false
  omega

end QPBXFlowOps
