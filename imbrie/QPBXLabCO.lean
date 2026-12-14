import imbrie.QPBXLabEnc
import imbrie.QPBXFlowOps
import imbrie.QPBXFlowBits
import imbrie.QPBXLabAsm
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXFlowWO
import imbrie.QPBXFlowWin

/-! # QPBXLabCO · OPS-CO and BITS-CO: the operation count and numeric bits of `toTermO`

Mirrors `QPBXFlowOps.opsC` and `QPBXFlowBits.bitsC`, with the two-pass encoder `flO`. Invariants (per
labeled term, cursor and running label):

* ops: `len(pass 1) + len(pass 2) ≤ 3 · opsB τ`;
* bits: `bits(pass 1) + bits(pass 2) ≤ 2 · bitsB τ c + opsB τ`.

Reversal `revL` does not change any additive measure of the compiled code. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cat QPT2Code QPBXT
open QPBXFlow QPBXLab QPBXFlowOps QPBXFlowBits

namespace QPBXLabCO

/-! ## Reversal keeps every additive measure -/

/-- An additive measure of the compiled code of a list of flows. -/
def mL (g : QPT2Cat.Op → ℕ) (fs : List Flow) : ℕ := ((QPT2Code.compileL fs).map g).sum

theorem mL_nil (g : QPT2Cat.Op → ℕ) : mL g [] = 0 := by simp [mL, QPT2Code.compileL]

theorem mL_cons (g : QPT2Cat.Op → ℕ) (f : Flow) (fs : List Flow) :
    mL g (f :: fs) = ((QPT2Code.compile f).map g).sum + mL g fs := by
  simp [mL, QPT2Code.compileL]

theorem mL_append (g : QPT2Cat.Op → ℕ) : ∀ fs fs' : List Flow, mL g (fs ++ fs') = mL g fs + mL g fs'
  | [], fs' => by simp [mL_nil]
  | f :: fs, fs' => by
    rw [List.cons_append, mL_cons, mL_cons, mL_append g fs fs']
    ring

mutual
theorem mF_revF (g : QPT2Cat.Op → ℕ) :
    ∀ f : Flow, ((QPT2Code.compile (revF f)).map g).sum = ((QPT2Code.compile f).map g).sum
  | .port d q => rfl
  | .node d k kids rows => by
      have h := mL_revL g kids
      unfold mL at h
      simp only [revF, QPT2Code.compile, List.map_append, List.sum_append, h]
theorem mL_revL (g : QPT2Cat.Op → ℕ) : ∀ fs : List Flow, mL g (revL fs) = mL g fs
  | [] => rfl
  | f :: fs => by
      rw [revL, mL_append, mL_cons, mL_cons, mL_revL g fs, mF_revF g f]
      simp [mL_nil]
      ring
end

theorem lenL_eq_mL (fs : List Flow) : lenL fs = mL (fun _ => 1) fs := by
  simp [lenL, mL]

theorem lenL_revL (fs : List Flow) : lenL (revL fs) = lenL fs := by
  rw [lenL_eq_mL, lenL_eq_mL, mL_revL]

theorem bitsL_revL (fs : List Flow) : bitsL (revL fs) = bitsL fs :=
  mL_revL fbits fs

/-! ## OPS -/

section Ops
variable {L : ℕ}

theorem lenL_mk (o : Bool) : lenL (if o then [mkO] else []) ≤ 4 := by
  cases o <;> simp [lenL_cons, lenL_nil, mkO, len_port]

theorem lenL_slotO_le (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (R B : ℕ) (hR : ∀ c, (rows c).length ≤ R)
    (hB : ∀ c r, lenL (inner c r).1 + lenL (inner c r).2.1 ≤ B) :
    lenL (slotO c r W T T' inner rows).1 + lenL (slotO c r W T T' inner rows).2.1 ≤ 32 + R + B := by
  unfold slotO
  simp only
  generalize adjO r W T T' = o
  have h4 := hR (if h : W.Nonempty then W.min' h else c)
  cases o
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    have h3 := hB (if h : W.Nonempty then W.min' h else c) (flipSet r (chargeOf r W T))
    simp only [lenL_cons, lenL_nil, len_node_word, lenL_append, len_portOf, List.length_nil] at *
    omega
  · simp only [↓reduceIte]
    have h3 := hB (if h : W.Nonempty then W.min' h else c) (flipSet r (chargeOf r W T'))
    simp only [lenL_cons, lenL_nil, len_node_word, lenL_append, len_portOf, List.length_nil,
      mkO, len_port, List.length_nil] at *
    omega

theorem lenL_spineO_le {m : ℕ}
    (g : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (B : Fin m → ℕ) (hB : ∀ k c r, lenL (g k c r).1 + lenL (g k c r).2.1 ≤ B k) (a : Fin m → ℤ) :
    ∀ (ord : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      lenL (spineO g a ord p r).1 + lenL (spineO g a ord p r).2.1 ≤ (ord.map fun k => 8 + B k).sum
  | [], _, _ => by simp [spineO, lenL_nil]
  | k :: ks, p, r => by
    simp only [spineO, List.map_cons, List.sum_cons]
    rw [lenL_cons, lenL_nil, lenL_cons, lenL_nil, len_node_word, len_node_word, lenL_append,
      lenL_append]
    have h1 := hB k (a k) r
    have h2 := lenL_spineO_le g B hB a ks (a k) (g k (a k) r).2.2
    simp only [List.length_nil]
    omega

theorem lenL_flO_le (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) :
    ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool),
      lenL (flO plusAt val keep τ c r).1 + lenL (flO plusAt val keep τ c r).2.1 ≤ 3 * opsB τ
  | .opq _, c, r => by simp [flO, lenL_nil]
  | .un k S z z' a, c, r => by
    rw [flO, opsB]
    have := lenL_slotO_le c r (img S) (tgt S z (slotPlus plusAt k))
      (tgt S z' (slotPlus plusAt k))
      (fun c' r' => flO plusAt val keep a c' r') (nodeRows plusAt val keep k z z')
      (rowsMax k) (3 * opsB a)
      (fun c' => nodeRows_len plusAt val keep k z z' c')
      (fun c' r' => lenL_flO_le plusAt val keep a c' r')
    omega
  | .word cc S0 z0 z0' a0 m S z z' as, c, r => by
    rw [flO, opsB]
    simp only
    rw [lenL_append, lenL_append]
    have h0 := lenL_slotO_le c r (img S0) (tgt S0 z0 (plusAt 0))
      (tgt S0 z0' (plusAt 0)) (fun c' r' => flO plusAt val keep a0 c' r')
      (fun _ => []) 0 (3 * opsB a0) (fun _ => by simp)
      (fun c' r' => lenL_flO_le plusAt val keep a0 c' r')
    have hsp := lenL_spineO_le
      (fun k c' r' => slotO c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
        (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => flO plusAt val keep (as k) c'' r'') (fun _ => []))
      (fun k => 32 + 0 + 3 * opsB (as k))
      (fun k c' r' => lenL_slotO_le c' r' _ _ _ _ _ 0 (3 * opsB (as k))
        (fun _ => by simp) (fun c'' r'' => lenL_flO_le plusAt val keep (as k) c'' r''))
    have hperm : ∀ ord : List (Fin m), ord.Perm (List.finRange m) →
        (ord.map fun k => 8 + (32 + 0 + 3 * opsB (as k))).sum ≤
          3 * ∑ k : Fin m, (16 + opsB (as k)) := by
      intro ord h
      rw [(h.map _).sum_eq, ← Fin.sum_univ_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by omega
    have h2 := hperm _ (List.mergeSort_perm (List.finRange m) fun k k' => idxLe
      (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
          else (QPBXW3.anch (as k)).getD c) k k')
    have h3 := hsp (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
          else (QPBXW3.anch (as k)).getD c) ((List.finRange m).mergeSort fun k k' => idxLe
      (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
          else (QPBXW3.anch (as k)).getD c) k k') c
      (slotO c r (img S0) (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c' r' => flO plusAt val keep a0 c' r') (fun _ => [])).2.2
    omega

theorem opsCO : OpsCOStmt := by
  intro L plusAt val keep q piv τ
  have h := lenL_flO_le plusAt val keep τ q fun _ => false
  have h' : (QPT2Code.compile (toTermO plusAt val keep q piv τ).flow).length =
      4 + (lenL (flO plusAt val keep τ q fun _ => false).1 +
        lenL (revL (flO plusAt val keep τ q fun _ => false).2.1)) + 0 := by
    show (QPT2Code.compile (.node 0 .word ((flO plusAt val keep τ q fun _ => false).1 ++
      revL (flO plusAt val keep τ q fun _ => false).2.1) [])).length = _
    rw [len_node_word, lenL_append]
    simp
  rw [h', lenL_revL]
  omega

end Ops

/-! ## BITS -/

section Bits
variable {L : ℕ}

/-- The cursor of a slot with sites `W`: the least site, or the old cursor if there is none. -/
def cp (W : Finset ℤ) (c : ℤ) : ℤ := if h : W.Nonempty then W.min' h else c

theorem bitsL_mk (o : Bool) : bitsL (if o then [mkO] else []) ≤ 1 := by
  cases o <;> simp [bitsL_cons, bitsL_nil, mkO, bitsF_port, nbits]

theorem bitsL_slot_aux (c : ℤ) (W ch1 ch2 : Finset ℤ) (h1 : ch1 ⊆ W) (h2 : ch2 ⊆ W)
    (mk K1 K2 : List Flow) (rows1 rows2 : List (ℕ × ℤ × ℕ)) (R I : ℤ → ℕ) (J : ℕ)
    (hmk : bitsL mk ≤ 1) (hr : rbits rows1 + rbits rows2 ≤ R (cp W c))
    (hK : bitsL K1 + bitsL K2 ≤ 2 * I (cp W c) + J) :
    bitsL [portOf c ch1, .node (cp W c - c) .word (mk ++ K1 ++ [portOf (cp W c) ch2]) rows1] +
      bitsL [portOf c ch1, .node (cp W c - c) .word (mk ++ K2 ++ [portOf (cp W c) ch2]) rows2] ≤
      2 * slotB W R I c + J + 2 := by
  by_cases hW : W.Nonempty
  · have hcp : cp W c = W.min' hW := by simp [cp, hW]
    rw [hcp] at hr hK ⊢
    simp only [slotB, hW, dite_true]
    have e1 := bitsF_portOf_le c h1 hW
    have e2 := bitsF_portOf_le (W.min' hW) h2 hW
    have h5 : nbits ((W.min' hW - W.min' hW).natAbs + hullLen W) ≤
        nbits ((W.min' hW - c).natAbs + hullLen W) := nbits_mono (by omega)
    have h6 : nbits (W.min' hW - c).natAbs ≤ nbits ((W.min' hW - c).natAbs + hullLen W) :=
      nbits_mono (by omega)
    simp only [bitsL_cons, bitsL_nil, bitsF_node_word, bitsL_append]
    omega
  · have hW' : W = ∅ := Finset.not_nonempty_iff_eq_empty.1 hW
    have hcp : cp W c = c := by simp [cp, hW]
    rw [hcp] at hr hK ⊢
    have e1 : ch1 = ∅ := Finset.subset_empty.1 (hW' ▸ h1)
    have e2 : ch2 = ∅ := Finset.subset_empty.1 (hW' ▸ h2)
    subst e1 e2
    simp only [slotB, hW, dite_false]
    simp only [bitsL_cons, bitsL_nil, bitsF_node_word, bitsL_append, portOf_empty_bits, sub_self,
      Int.natAbs_zero, nbits]
    omega

theorem bitsL_slotO_le (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (R I : ℤ → ℕ) (J : ℕ) (hR : ∀ c, rbits (rows c) ≤ R c)
    (hI : ∀ c r, bitsL (inner c r).1 + bitsL (inner c r).2.1 ≤ 2 * I c + J) :
    bitsL (slotO c r W T T' inner rows).1 + bitsL (slotO c r W T T' inner rows).2.1 ≤
      2 * slotB W R I c + J + 2 := by
  unfold slotO
  simp only
  generalize adjO r W T T' = o
  have h4 := hR (cp W c)
  cases o
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact bitsL_slot_aux c W _ _ (chargeOf_sub _ _ _) (chargeOf_sub _ _ _) _ _ _ _ _ R I J
      (by simpa using bitsL_mk false)
      (by
        have e : rbits ([] : List (ℕ × ℤ × ℕ)) = 0 := by simp [rbits]
        change rbits (rows (cp W c)) + rbits [] ≤ R (cp W c)
        omega) (hI _ _)
  · simp only [↓reduceIte]
    exact bitsL_slot_aux c W _ _ (chargeOf_sub _ _ _) (chargeOf_sub _ _ _) _ _ _ _ _ R I J
      (by simpa using bitsL_mk true)
      (by
        have e : rbits ([] : List (ℕ × ℤ × ℕ)) = 0 := by simp [rbits]
        change rbits [] + rbits (rows (cp W c)) ≤ R (cp W c)
        omega) (hI _ _)

theorem idxLe_total {m : ℕ} (a : Fin m → ℤ) (x y : Fin m) :
    (idxLe a x y || idxLe a y x) = true := by
  simp only [idxLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem idxLe_trans {m : ℕ} (a : Fin m → ℤ) (x y z : Fin m) :
    idxLe a x y = true → idxLe a y z = true → idxLe a x z = true := by
  simp only [idxLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem idxLe_le {m : ℕ} (a : Fin m → ℤ) (x y : Fin m) (h : idxLe a x y = true) : a x ≤ a y := by
  simp only [idxLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem bitsL_spineO_le {m : ℕ}
    (g : Fin m → ℤ → (ℤ → Bool) → List Flow × List Flow × (ℤ → Bool))
    (B : Fin m → ℕ) (a : Fin m → ℤ)
    (hB : ∀ k r, bitsL (g k (a k) r).1 + bitsL (g k (a k) r).2.1 ≤ B k) :
    ∀ (ord : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      bitsL (spineO g a ord p r).1 + bitsL (spineO g a ord p r).2.1 ≤
        2 * gapsZ p (ord.map a) + (ord.map B).sum
  | [], _, _ => by simp [spineO, bitsL_nil, gapsZ]
  | k :: ks, p, r => by
    simp only [spineO, List.map_cons, List.sum_cons, gapsZ]
    rw [bitsL_cons, bitsL_nil, bitsL_cons, bitsL_nil, bitsF_node_word, bitsF_node_word,
      bitsL_append, bitsL_append]
    have h1 := hB k r
    have h2 := bitsL_spineO_le g B a hB ks (a k) (g k (a k) r).2.2
    simp only [rbits, List.map_nil, List.sum_nil]
    omega

theorem bitsL_flO_le (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) :
    ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool),
      bitsL (flO plusAt val keep τ c r).1 + bitsL (flO plusAt val keep τ c r).2.1 ≤
        2 * bitsB τ c + opsB τ
  | .opq _, c, r => by simp [flO, bitsL_nil]
  | .un k S z z' a, c, r => by
    rw [flO, bitsB, opsB]
    have := bitsL_slotO_le c r (img S) (tgt S z (slotPlus plusAt k))
      (tgt S z' (slotPlus plusAt k))
      (fun c' r' => flO plusAt val keep a c' r') (nodeRows plusAt val keep k z z')
      (fun c' => 3 * rowBits k c') (fun c' => bitsB a c') (opsB a)
      (fun c' => rbits_nodeRows_le plusAt val keep k z z' c')
      (fun c' r' => bitsL_flO_le plusAt val keep a c' r')
    omega
  | .word cc S0 z0 z0' a0 m S z z' as, c, r => by
    rw [flO, bitsB, opsB]
    simp only
    rw [bitsL_append, bitsL_append]
    have h0 := bitsL_slotO_le c r (img S0) (tgt S0 z0 (plusAt 0))
      (tgt S0 z0' (plusAt 0)) (fun c' r' => flO plusAt val keep a0 c' r')
      (fun _ => []) (fun _ => 0) (fun c' => bitsB a0 c') (opsB a0) (fun _ => by simp [rbits])
      (fun c' r' => bitsL_flO_le plusAt val keep a0 c' r')
    have hsp := bitsL_spineO_le
      (fun k c' r' => slotO c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
        (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => flO plusAt val keep (as k) c'' r'') (fun _ => []))
      (fun k => 2 * slotB (img (S k)) (fun _ => 0) (fun c' => bitsB (as k) c')
        (if h : (img (S k)).Nonempty then (img (S k)).min' h
          else (QPBXW3.anch (as k)).getD c) + opsB (as k) + 2)
      (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
          else (QPBXW3.anch (as k)).getD c)
      (fun k r' => bitsL_slotO_le _ r' _ _ _ _ _ (fun _ => 0) (fun c' => bitsB (as k) c')
        (opsB (as k)) (fun _ => by simp [rbits])
        (fun c'' r'' => bitsL_flO_le plusAt val keep (as k) c'' r''))
    have hord := ord_anchors (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
          else (QPBXW3.anch (as k)).getD c) (idxLe _) (idxLe_trans _) (idxLe_total _) (idxLe_le _)
    have hsum : ∀ ord : List (Fin m), ord.Perm (List.finRange m) →
        (ord.map fun k => 2 * slotB (img (S k)) (fun _ => 0) (fun c' => bitsB (as k) c')
          (if h : (img (S k)).Nonempty then (img (S k)).min' h
            else (QPBXW3.anch (as k)).getD c) + opsB (as k) + 2).sum =
        ∑ k : Fin m, (2 * slotB (img (S k)) (fun _ => 0) (fun c' => bitsB (as k) c')
          (if h : (img (S k)).Nonempty then (img (S k)).min' h
            else (QPBXW3.anch (as k)).getD c) + opsB (as k) + 2) := by
      intro ord h
      rw [(h.map _).sum_eq, ← Fin.sum_univ_def]
    have h2 := hsum _ (List.mergeSort_perm (List.finRange m) fun k k' => idxLe
      (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
          else (QPBXW3.anch (as k)).getD c) k k')
    have h3 := hsp ((List.finRange m).mergeSort fun k k' => idxLe
      (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
          else (QPBXW3.anch (as k)).getD c) k k') c
      (slotO c r (img S0) (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c' r' => flO plusAt val keep a0 c' r') (fun _ => [])).2.2
    rw [hord] at h3
    have h4 : ∑ k : Fin m, (2 * slotB (img (S k)) (fun _ => 0) (fun c' => bitsB (as k) c')
          (if h : (img (S k)).Nonempty then (img (S k)).min' h
            else (QPBXW3.anch (as k)).getD c) + opsB (as k) + 2) ≤
        2 * ∑ k : Fin m, slotB (img (S k)) (fun _ => 0) (fun c' => bitsB (as k) c')
          (if h : (img (S k)).Nonempty then (img (S k)).min' h
            else (QPBXW3.anch (as k)).getD c) + ∑ k : Fin m, (16 + opsB (as k)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => by omega
    omega

theorem bitsCO : BitsCOStmt := by
  intro L plusAt val keep q piv τ
  have h := bitsF_node_word 0 ((flO plusAt val keep τ q fun _ => false).1 ++
      revL (flO plusAt val keep τ q fun _ => false).2.1) []
  have h' : ((QPT2Code.compile (toTermO plusAt val keep q piv τ).flow).map fbits).sum =
      bitsL (flO plusAt val keep τ q fun _ => false).1 +
        bitsL (flO plusAt val keep τ q fun _ => false).2.1 := by
    have : ((QPT2Code.compile (toTermO plusAt val keep q piv τ).flow).map fbits).sum =
        bitsF (.node 0 .word ((flO plusAt val keep τ q fun _ => false).1 ++
          revL (flO plusAt val keep τ q fun _ => false).2.1) []) := rfl
    rw [this, h, bitsL_append, bitsL_revL]
    simp [rbits, nbits]
  rw [h']
  exact bitsL_flO_le plusAt val keep τ q _

end Bits

end QPBXLabCO
