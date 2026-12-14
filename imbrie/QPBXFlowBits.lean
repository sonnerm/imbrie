import imbrie.QPBXFlowWO
import imbrie.QPBXFlowWin
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPT2CatCode
import imbrie.QPT2Code

/-! # QPBXFlowBits · BITS-C: the numeric bits of `toTermC` are at most `bitsB τ q`

Induction on the labeled term (the skeleton of `QPBXFlowWin.winL_flC_le`): `nbits` is monotone;
an adjusting port's charge lies in the slot's sites; a node's rows are `σ.wins` rows with
multiplicity `≤ 3` (`mtrans`); the spine visits the anchors in `keyLe` order, which is the sorted
order of the anchors (`keyLe` is total and transitive). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPT2Cat QPT2Code QPBXT QPBXFlow

namespace QPBXFlowBits

/-! ## Bits of flows -/

/-- The numeric bits of one flow. -/
def bitsF (f : Flow) : ℕ := ((QPT2Code.compile f).map fbits).sum

/-- The numeric bits of a list of flows. -/
def bitsL (fs : List Flow) : ℕ := ((QPT2Code.compileL fs).map fbits).sum

/-- The numeric bits of the rows of a node. -/
def rbits (rows : List (ℕ × ℤ × ℕ)) : ℕ :=
  (rows.map fun r => nbits r.1 + nbits r.2.1.natAbs + nbits r.2.2).sum

theorem bitsL_nil : bitsL [] = 0 := by simp [bitsL, QPT2Code.compileL]

theorem bitsL_cons (f : Flow) (fs : List Flow) : bitsL (f :: fs) = bitsF f + bitsL fs := by
  simp [bitsL, bitsF, QPT2Code.compileL]

theorem bitsL_append : ∀ fs fs' : List Flow, bitsL (fs ++ fs') = bitsL fs + bitsL fs'
  | [], fs' => by simp [bitsL_nil]
  | f :: fs, fs' => by
    rw [List.cons_append, bitsL_cons, bitsL_cons, bitsL_append fs fs']
    ring

theorem bitsF_port (d : ℤ) (q : List Bool) : bitsF (.port d q) = nbits d.natAbs := by
  simp [bitsF, QPT2Code.compile, fbits]

theorem rowOps_bits (rows : List (ℕ × ℤ × ℕ)) :
    ((rowOps rows).map fbits).sum = rbits rows := by
  induction rows with
  | nil => simp [rowOps, rbits]
  | cons r rs ih =>
    simp only [rowOps, rbits, List.map_cons, List.sum_cons, fbits] at ih ⊢
    rw [ih]

theorem bitsF_node_word (d : ℤ) (kids : List Flow) (rows : List (ℕ × ℤ × ℕ)) :
    bitsF (.node d .word kids rows) = nbits d.natAbs + bitsL kids + rbits rows := by
  have := rowOps_bits rows
  simp [bitsF, bitsL, QPT2Code.compile, Kind.pre, Kind.post, fbits, this]
  ring

/-! ## `nbits` -/

theorem lt_pow_nbits : ∀ n : ℕ, n < 2 ^ nbits n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [nbits]
    | succ m =>
      rw [nbits]
      have := ih ((m + 1) / 2) (by omega)
      rw [pow_succ]
      omega

theorem nbits_mono {m n : ℕ} (h : m ≤ n) : nbits m ≤ nbits n :=
  nbits_le_of_lt_pow (lt_of_le_of_lt h (lt_pow_nbits n))

/-! ## Ports -/

theorem bitsF_portOf_le (c : ℤ) {ch W : Finset ℤ} (hs : ch ⊆ W) (hW : W.Nonempty) :
    bitsF (QPBXT.portOf c ch) ≤ nbits ((W.min' hW - c).natAbs + hullLen W) := by
  unfold QPBXT.portOf
  split_ifs with h
  · rw [bitsF_port]
    apply nbits_mono
    have h1 : W.min' hW ≤ ch.min' h := Finset.min'_subset h hs
    have h2 : ch.max' h ≤ W.max' hW := Finset.max'_subset h hs
    have h3 : ch.min' h ≤ ch.max' h := Finset.min'_le_max' ch h
    unfold hullLen
    simp only [hW, dite_true]
    omega
  · rw [bitsF_port]; simp [nbits]

theorem portOf_empty_bits (c : ℤ) : bitsF (QPBXT.portOf c ∅) = 0 := by
  simp [QPBXT.portOf, bitsF_port, nbits]

/-! ## One slot -/

theorem bitsL_slotFlow_le (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (R I : ℤ → ℕ) (hR : ∀ c, rbits (rows c) ≤ R c) (hI : ∀ c r, bitsL (inner c r).1 ≤ I c) :
    bitsL (QPBXT.slotFlow c r W T T' inner rows).1 ≤ QPBXFlow.slotB W R I c := by
  unfold QPBXT.slotFlow QPBXFlow.slotB
  simp only
  by_cases hW : W.Nonempty
  · simp only [hW, dite_true]
    rw [bitsL_cons, bitsL_cons, bitsL_nil, bitsF_node_word, bitsL_append, bitsL_cons, bitsL_nil]
    have h1 := bitsF_portOf_le c (chargeOf_sub r W T) hW
    have h2 := bitsF_portOf_le (W.min' hW)
      (chargeOf_sub (inner (W.min' hW) (QPBXT.flipSet r (QPBXT.chargeOf r W T))).2 W T') hW
    have h3 := hI (W.min' hW) (QPBXT.flipSet r (QPBXT.chargeOf r W T))
    have h4 := hR (W.min' hW)
    have h5 : nbits ((W.min' hW - W.min' hW).natAbs + hullLen W) ≤
        nbits ((W.min' hW - c).natAbs + hullLen W) := nbits_mono (by omega)
    have h6 : nbits (W.min' hW - c).natAbs ≤ nbits ((W.min' hW - c).natAbs + hullLen W) :=
      nbits_mono (by omega)
    omega
  · simp only [hW, dite_false]
    have hch : ∀ (r : ℤ → Bool) (T : Finset ℤ), QPBXT.chargeOf r W T = ∅ := by
      intro r T
      have := chargeOf_sub r W T
      have hW' : W = ∅ := Finset.not_nonempty_iff_eq_empty.1 hW
      rw [hW'] at this ⊢
      exact Finset.subset_empty.1 this
    rw [hch, hch]
    rw [bitsL_cons, bitsL_cons, bitsL_nil, bitsF_node_word, bitsL_append, bitsL_cons, bitsL_nil,
      portOf_empty_bits]
    have h3 := hI c (QPBXT.flipSet r ∅)
    have h4 := hR c
    simp only [sub_self, Int.natAbs_zero, nbits]
    omega

/-! ## Rows -/

theorem mtrans_sum_le (val : KRow → ℝ) (f : KRow → ℕ) :
    ∀ l : List KRow, ((mtrans val l).map f).sum ≤ 3 * (l.map f).sum
  | [] => by simp [mtrans]
  | [a] => by
    by_cases ha : val a = 0
    · simp [mtrans, ha]
    · simp [mtrans, ha]; omega
  | [a, b] => by
    by_cases ha : val a = 0 <;> by_cases hb : val b = 0 <;> simp [mtrans, ha, hb] <;> omega
  | [a, b, c] => by
    by_cases ha : val a = 0 <;> by_cases hb : val b = 0 <;> by_cases hc : val c = 0 <;>
      simp [mtrans, ha, hb, hc]
    all_goals (try split_ifs)
    all_goals omega
  | a :: b :: c :: d :: l => by
    simp only [mtrans]; omega

theorem filter_sum_le {α : Type} (p : α → Bool) (g : α → ℕ) :
    ∀ l : List α, ((l.filter p).map g).sum ≤ (l.map g).sum
  | [] => by simp
  | x :: xs => by
    have := filter_sum_le p g xs
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs <;> simp <;> omega

theorem rbits_nodeRows_le {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (k : UKind L) (z z' : Config L) (c' : ℤ) :
    rbits (QPBXT.nodeRows plusAt val keep k z z' c') ≤ 3 * rowBits k c' := by
  cases k with
  | shell σ a b c d =>
    simp only [QPBXT.nodeRows, rbits, rowBits]
    set g : KRow → ℕ := fun h => nbits h.t + nbits (h.I.lo - c').natAbs +
      nbits (h.I.hi - h.I.lo).toNat with hg
    have h1 := filter_sum_le (keep σ) g (mtrans val (QPBXT.krows σ plusAt z z'))
    have h2 := mtrans_sum_le val g (QPBXT.krows σ plusAt z z')
    have h3 : ((QPBXT.krows σ plusAt z z').map g).sum =
        (σ.wins.map fun I => nbits σ.clock + nbits (I.lo - c').natAbs +
          nbits (I.hi - I.lo).toNat).sum := by
      simp [QPBXT.krows, List.map_map, Function.comp_def, hg]
    have h4 : ((((mtrans val (QPBXT.krows σ plusAt z z')).filter (keep σ)).map
        fun h => (h.t, h.I.lo - c', (h.I.hi - h.I.lo).toNat)).map
          fun r => nbits r.1 + nbits r.2.1.natAbs + nbits r.2.2).sum =
        (((mtrans val (QPBXT.krows σ plusAt z z')).filter (keep σ)).map g).sum := by
      simp [List.map_map, Function.comp_def, hg]
    rw [h4]
    rw [h3] at h2
    omega
  | pinch => simp [QPBXT.nodeRows, rbits, rowBits]
  | offd => simp [QPBXT.nodeRows, rbits, rowBits]
  | conj T => simp [QPBXT.nodeRows, rbits, rowBits]
  | note m => simp [QPBXT.nodeRows, rbits, rowBits]

/-! ## The sort order -/

theorem ble_total : ∀ xs ys : List Bool, (QPBXW3.ble xs ys || QPBXW3.ble ys xs) = true
  | [], _ => by simp [QPBXW3.ble]
  | _ :: _, [] => by simp [QPBXW3.ble]
  | x :: xs, y :: ys => by
    have := ble_total xs ys
    cases x <;> cases y <;> simp_all [QPBXW3.ble]

theorem ble_trans : ∀ xs ys zs : List Bool,
    QPBXW3.ble xs ys = true → QPBXW3.ble ys zs = true → QPBXW3.ble xs zs = true
  | [], _, _ => by simp [QPBXW3.ble]
  | _ :: _, [], _ => by simp [QPBXW3.ble]
  | _ :: _, _ :: _, [] => by simp [QPBXW3.ble]
  | x :: xs, y :: ys, z :: zs => by
    intro h1 h2
    have ih := ble_trans xs ys zs
    cases x <;> cases y <;> cases z <;> simp_all [QPBXW3.ble]

theorem keyLe_total (p q : ℤ × List Bool) : (QPBXW3.keyLe p q || QPBXW3.keyLe q p) = true := by
  have := ble_total p.2 q.2
  unfold QPBXW3.keyLe
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · simp [h]
  · simp [h, this]
  · simp [h]

theorem keyLe_trans (p q s : ℤ × List Bool) :
    QPBXW3.keyLe p q = true → QPBXW3.keyLe q s = true → QPBXW3.keyLe p s = true := by
  have := ble_trans p.2 q.2 s.2
  unfold QPBXW3.keyLe
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  intro h1 h2
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, this h1' h2'⟩

theorem keyLe_le {p q : ℤ × List Bool} (h : QPBXW3.keyLe p q = true) : p.1 ≤ q.1 := by
  unfold QPBXW3.keyLe at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- The anchor sequence of the sorted spine is the insertion sort of the anchors. -/
theorem ord_anchors {m : ℕ} (a : Fin m → ℤ) (le : Fin m → Fin m → Bool)
    (htr : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (htot : ∀ x y, (le x y || le y x) = true) (hle : ∀ x y, le x y = true → a x ≤ a y) :
    ((List.finRange m).mergeSort le).map a = (List.ofFn a).insertionSort (· ≤ ·) := by
  have hp := List.mergeSort_perm (List.finRange m) le
  have hs := List.pairwise_mergeSort (l := List.finRange m) (le := le) htr htot
  have hs' : (((List.finRange m).mergeSort le).map a).Pairwise (· ≤ ·) :=
    List.pairwise_map.2 (hs.imp fun h => hle _ _ h)
  have hperm : (((List.finRange m).mergeSort le).map a).Perm
      ((List.ofFn a).insertionSort (· ≤ ·)) :=
    ((hp.map a).trans (by rw [List.ofFn_eq_map])).trans (List.perm_insertionSort _ _).symm
  exact List.Perm.eq_of_pairwise' hs' (List.pairwise_insertionSort _ _) hperm

theorem sum_mergeSort {m : ℕ} (le : Fin m → Fin m → Bool) (B : Fin m → ℕ) :
    (((List.finRange m).mergeSort le).map B).sum = ∑ k, B k := by
  rw [((List.mergeSort_perm _ _).map B).sum_eq, ← Fin.sum_univ_def]

/-! ## The spine -/

theorem bitsL_spine_le {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool))
    (B : Fin m → ℕ) (a : Fin m → ℤ) (hB : ∀ k r, bitsL (g k (a k) r).1 ≤ B k) :
    ∀ (ord : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      bitsL (QPBXW3.spine g a ord p r).1 ≤ gapsZ p (ord.map a) + (ord.map B).sum
  | [], _, _ => by simp [QPBXW3.spine, bitsL_nil, gapsZ]
  | k :: ks, p, r => by
    simp only [QPBXW3.spine, List.map_cons, List.sum_cons, gapsZ]
    rw [bitsL_cons, bitsL_nil, bitsF_node_word, bitsL_append]
    have h1 := hB k r
    have h2 := bitsL_spine_le g B a hB ks (a k) (g k (a k) r).2
    simp only [rbits, List.map_nil, List.sum_nil]
    omega

/-! ## The bound -/

section Main
variable {L : ℕ}

theorem bitsL_flC_le (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) :
    ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool),
      bitsL (QPBXW3.flC plusAt val keep τ c r).1 ≤ QPBXFlow.bitsB τ c
  | .opq _, c, r => by simp [QPBXW3.flC, bitsL_nil]
  | .un k S z z' a, c, r => by
    rw [QPBXW3.flC, QPBXFlow.bitsB]
    exact bitsL_slotFlow_le c r (QPBXT.img S) (QPBXT.tgt S z (QPBXT.slotPlus plusAt k))
      (QPBXT.tgt S z' (QPBXT.slotPlus plusAt k))
      (fun c' r' => QPBXW3.flC plusAt val keep a c' r') (QPBXT.nodeRows plusAt val keep k z z')
      (fun c' => 3 * rowBits k c') (fun c' => QPBXFlow.bitsB a c')
      (fun c' => rbits_nodeRows_le plusAt val keep k z z' c')
      (fun c' r' => bitsL_flC_le plusAt val keep a c' r')
  | .word cc S0 z0 z0' a0 m S z z' as, c, r => by
    rw [QPBXW3.flC, QPBXFlow.bitsB]
    simp only
    rw [bitsL_append]
    have h0 := bitsL_slotFlow_le c r (QPBXT.img S0) (QPBXT.tgt S0 z0 (plusAt 0))
      (QPBXT.tgt S0 z0' (plusAt 0)) (fun c' r' => QPBXW3.flC plusAt val keep a0 c' r')
      (fun _ => []) (fun _ => 0) (fun c' => QPBXFlow.bitsB a0 c') (fun _ => by simp [rbits])
      (fun c' r' => bitsL_flC_le plusAt val keep a0 c' r')
    have hsp := bitsL_spine_le
      (fun k c' r' => QPBXT.slotFlow c' r' (QPBXT.img (S k)) (QPBXT.tgt (S k) (z k) (plusAt 0))
        (QPBXT.tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => QPBXW3.flC plusAt val keep (as k) c'' r'') (fun _ => []))
      (fun k => QPBXFlow.slotB (QPBXT.img (S k)) (fun _ => 0)
        (fun c' => QPBXFlow.bitsB (as k) c')
        (if h : (QPBXT.img (S k)).Nonempty then (QPBXT.img (S k)).min' h
          else (QPBXW3.anch (as k)).getD c))
      (fun k => if h : (QPBXT.img (S k)).Nonempty then (QPBXT.img (S k)).min' h
          else (QPBXW3.anch (as k)).getD c)
      (fun k r' => bitsL_slotFlow_le _ r' _ _ _ _ _ (fun _ => 0) (fun c' => QPBXFlow.bitsB (as k) c')
        (fun _ => by simp [rbits]) (fun c'' r'' => bitsL_flC_le plusAt val keep (as k) c'' r''))
    refine le_trans (add_le_add h0 (hsp _ _ _)) ?_
    rw [ord_anchors, sum_mergeSort]
    · omega
    · intro x y z; exact keyLe_trans _ _ _
    · intro x y; exact keyLe_total _ _
    · intro x y h; exact keyLe_le h

end Main

/-- **BITS-C**: the numeric bits of `toTermC τ` are at most `bitsB τ q`. -/
theorem bitsC : QPBXFlow.BitsCStmt := by
  intro L plusAt val keep q piv τ
  have h := bitsF_node_word 0 (QPBXW3.flC plusAt val keep τ q fun _ => false).1 []
  have h' : (((QPT2Code.compile (QPBXW3.toTermC plusAt val keep q piv τ).flow).map fbits).sum) =
      bitsL (QPBXW3.flC plusAt val keep τ q fun _ => false).1 := by
    have : (((QPT2Code.compile (QPBXW3.toTermC plusAt val keep q piv τ).flow).map fbits).sum) =
        bitsF (.node 0 .word (QPBXW3.flC plusAt val keep τ q fun _ => false).1 []) := rfl
    rw [this, h]
    simp [rbits, nbits]
  rw [h']
  exact bitsL_flC_le plusAt val keep τ q _

end QPBXFlowBits
