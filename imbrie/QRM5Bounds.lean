import imbrie.QRM5Split
import imbrie.QPT2CatCode
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXFlowBits
import imbrie.QPBXEncFInjDec
import imbrie.QPCodexShellAddress

/-! # QRM5 · linear bounds for three of the seven residual components (M5, milestone 2)

On every labelled term:

* `hdr_le_opsB`  : `4 · hdr  ≤ opsB τ` (a header writes two bits per colleague in each pass);
* `mark_le_opsB` : `6 · mark ≤ opsB τ` (one marker bit per retained slot and pass).

On every term with the slot shape of the canonical plan (`NPSlots`: non-shell unary
slots and word seed slots unlabelled; proved for every labelling under `stdPlanC`,
`npSlots_labelingsC`):

* `slot_le_bitsB` : `3 · slot ≤ 4 · bitsB τ c₀` for every cursor `c₀`.

The colleague slots are entered at their own least site, so their ports cost at most
the hull bits that `bitsB` already charges three times. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL QPT2Cat QPBXT
open QPBXEncF hiding bitsF
open QPBXFlowBits QPBXEncFInj QPCodex.ShellAddress

namespace QRM5
variable {L : ℕ}

/-! ## Generic field estimates -/

/-- A weighted component: additive, and blind to the anchor-move record. -/
structure Field (X : Parts → ℕ) : Prop where
  add : ∀ x y, X (x + y) = X x + X y
  anc : ∀ n, X { (0 : Parts) with anc := n } = 0

theorem Field.zero {X : Parts → ℕ} (hX : Field X) : X 0 = 0 := hX.anc 0

theorem spine_field {X : Parts → ℕ} (hX : Field X) {m : ℕ} (f : Fin m → ℤ → (ℤ → Bool) → Pass)
    (pf : Fin m → ℤ → (ℤ → Bool) → Parts) (a : Fin m → ℤ) (B : Fin m → ℕ)
    (h : ∀ k r, X (pf k (a k) r) ≤ B k) :
    ∀ ks p r, X (spineParts f pf a ks p r) ≤ (ks.map B).sum
  | [], _, _ => by simp [spineParts, hX.zero]
  | k :: ks, p, r => by
    have h1 := h k r
    have h2 := spine_field hX f pf a B h ks (a k) (f k (a k) r).2.2
    simp only [spineParts, hX.add, hX.anc, List.map_cons, List.sum_cons]
    omega

theorem visit_sum {m : ℕ} (e : Fin (m + 1) → Fin (m + 1) → Bool) (a : Fin (m + 1) → ℤ)
    (x : ℕ) (xs : Fin m → ℕ) :
    ((topoF e a).map (Fin.cases x xs)).sum = x + ∑ i, xs i := by
  rw [((QPBXEncFBits.topoF_perm e a).map (Fin.cases x xs)).sum_eq,
    ← Fin.sum_univ_def, Fin.sum_univ_succ]
  rfl

/-- The word case for any field: header record plus the visited factors. -/
theorem word_field {X : Parts → ℕ} (hX : Field X) {m : ℕ} (hd : Parts)
    (f : Fin (m + 1) → ℤ → (ℤ → Bool) → Pass) (pf : Fin (m + 1) → ℤ → (ℤ → Bool) → Parts)
    (a : Fin (m + 1) → ℤ) (e : Fin (m + 1) → Fin (m + 1) → Bool) (c : ℤ) (r : ℤ → Bool)
    (x : ℕ) (xs : Fin m → ℕ) (h : ∀ k r, X (pf k (a k) r) ≤ Fin.cases x xs k) :
    X (hd + spineParts f pf a (topoF e a) c r) ≤ X hd + (x + ∑ i, xs i) := by
  rw [hX.add, ← visit_sum e a x xs]
  have := spine_field hX f pf a (Fin.cases x xs) h (topoF e a) c r
  omega

theorem un_field {X : Parts → ℕ} (hX : Field X) (k : UKind L) (U I O : Finset ℤ) (c : ℤ)
    (r : ℤ → Bool) (sp : (ℤ → Bool) → Parts) (B : ℕ) (hrot : ∀ n, X { (0 : Parts) with rot := n } = 0)
    (h : ∀ r0, X (sp r0) ≤ B) : X (unParts k U I O c r sp) ≤ B := by
  cases k with
  | conj T =>
    simp only [unParts, hX.add, hrot, Nat.zero_add]
    exact h _
  | pinch => exact h r
  | offd => exact h r
  | note _ => exact h r
  | shell σ c0 κ n cs => exact h r

theorem slot_hdr (o : Bool) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f : ℤ → (ℤ → Bool) → Pass) (pi : ℤ → (ℤ → Bool) → Parts) (rows : ℤ → List (ℕ × ℤ × ℕ))
    {K : ℕ} (h : ∀ c' r', 4 * (pi c' r').hdr ≤ K) : 4 * (slotParts o c r W A B f pi rows).hdr ≤ K := by
  simp only [slotParts, Parts.add_hdr, Parts.zero_hdr, Nat.add_zero]
  exact h _ _

theorem slot_mark (o : Bool) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f : ℤ → (ℤ → Bool) → Pass) (pi : ℤ → (ℤ → Bool) → Parts) (rows : ℤ → List (ℕ × ℤ × ℕ))
    {K : ℕ} (h : ∀ c' r', 6 * (pi c' r').mark ≤ K) :
    6 * (slotParts o c r W A B f pi rows).mark ≤ 12 + K := by
  simp only [slotParts, Parts.add_mark]
  have := h (entry W c) (flipSet r (chargeOf r W (if o then B else A)))
  have hm := QPBXLabCO.bitsL_mk o
  omega

/-! ## Headers and markers -/

theorem hdr_field : Field fun x => 4 * x.hdr := ⟨fun _ _ => by simp only [Parts.add_hdr]; ring,
  fun _ => rfl⟩

theorem mark_field : Field fun x => 6 * x.mark := ⟨fun _ _ => by simp only [Parts.add_mark]; ring,
  fun _ => rfl⟩

theorem slot_field : Field fun x => 3 * x.slot := ⟨fun _ _ => by simp only [Parts.add_slot]; ring,
  fun _ => rfl⟩

/-- **Headers**: `4 · hdr ≤ opsB`. -/
theorem hdr_le_opsB (plusAt : ℕ → Config L) (v : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ τ pos c r, 4 * (partsPass plusAt v keep U g τ pos c r).hdr ≤ QPBXFlow.opsB τ
  | .opq _, _, _, _ => by simp [partsPass]
  | .un k S z z' a, pos, c, r => by
    have ih := fun c' r' => hdr_le_opsB plusAt v keep U g a (pos ++ [0]) c' r'
    rw [partsPass, QPBXFlow.opsB]
    by_cases hk : isShell k = true
    · simp only [hk, ite_true]
      have := ih (entry (img S) c) (flipSet r (chargeOf r (img S)
        (if g.ori pos then tgt S z' (slotPlus plusAt k) else tgt S z (slotPlus plusAt k))))
      omega
    · simp only [hk, Bool.false_eq_true, ite_false]
      refine un_field hdr_field k U _ _ c r _ _ (fun _ => rfl) fun r0 => ?_
      simp only [slotParts, Parts.add_hdr, Parts.zero_hdr, Nat.add_zero]
      have := ih (entry (img S) c) (flipSet r0 (chargeOf r0 (img S)
        (if g.ori pos then tgt S z' (slotPlus plusAt k) else tgt S z (slotPlus plusAt k))))
      omega
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
    have ih0 := fun c' r' => hdr_le_opsB plusAt v keep U g a0 (pos ++ [0]) c' r'
    have ihs := fun (k : Fin m) c' r' => hdr_le_opsB plusAt v keep U g (as k) (pos ++ [k.val + 1]) c' r'
    rw [partsPass, QPBXFlow.opsB]
    dsimp only
    refine (word_field hdr_field _ _ _ _ _ c r (QPBXFlow.opsB a0)
      (fun k => QPBXFlow.opsB (as k)) fun k r' => ?_).trans ?_
    · refine Fin.cases ?_ (fun i => ?_) k
      · simp only [Fin.cases_zero]
        exact slot_hdr _ _ _ _ _ _ _ _ _ ih0
      · simp only [Fin.cases_succ, collParts, Parts.add_hdr]
        simp only [Parts.zero_hdr, Nat.zero_add]
        exact slot_hdr _ _ _ _ _ _ _ _ _ (ihs i)
    have hh := QPBXEncFBits.bitsL_hdrF_le g pos m
    dsimp only
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega

/-- **Markers**: `6 · mark ≤ opsB`. -/
theorem mark_le_opsB (plusAt : ℕ → Config L) (v : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ τ pos c r, 6 * (partsPass plusAt v keep U g τ pos c r).mark ≤ QPBXFlow.opsB τ
  | .opq _, _, _, _ => by simp [partsPass]
  | .un k S z z' a, pos, c, r => by
    have ih := fun c' r' => mark_le_opsB plusAt v keep U g a (pos ++ [0]) c' r'
    rw [partsPass, QPBXFlow.opsB]
    by_cases hk : isShell k = true
    · simp only [hk, ite_true]
      have := ih (entry (img S) c) (flipSet r (chargeOf r (img S)
        (if g.ori pos then tgt S z' (slotPlus plusAt k) else tgt S z (slotPlus plusAt k))))
      omega
    · simp only [hk, Bool.false_eq_true, ite_false]
      refine un_field mark_field k U _ _ c r _ _ (fun _ => rfl) fun r0 => ?_
      simp only [slotParts, Parts.add_mark]
      have := ih (entry (img S) c) (flipSet r0 (chargeOf r0 (img S)
        (if g.ori pos then tgt S z' (slotPlus plusAt k) else tgt S z (slotPlus plusAt k))))
      have hm := QPBXLabCO.bitsL_mk (g.ori pos)
      omega
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
    have ih0 := fun c' r' => mark_le_opsB plusAt v keep U g a0 (pos ++ [0]) c' r'
    have ihs := fun (k : Fin m) c' r' => mark_le_opsB plusAt v keep U g (as k) (pos ++ [k.val + 1]) c' r'
    rw [partsPass, QPBXFlow.opsB]
    dsimp only
    refine (word_field mark_field _ _ _ _ _ c r (12 + QPBXFlow.opsB a0)
      (fun k => 16 + QPBXFlow.opsB (as k)) fun k r' => ?_).trans ?_
    · refine Fin.cases ?_ (fun i => ?_) k
      · simp only [Fin.cases_zero]
        exact slot_mark _ _ _ _ _ _ _ _ _ ih0
      · simp only [Fin.cases_succ, collParts, Parts.add_mark]
        simp only [Parts.zero_mark, Nat.zero_add]
        have := slot_mark (g.ori (pos ++ [i.val + 1])) (ancW c S0 a0 S as i.succ)
          (flipSet r' (g.chI (pos ++ [i.val + 1]) ∩ (img (S i) ∪ usubF (as i)))) (img (S i))
          (tgt (S i) (z i) (plusAt 0)) (tgt (S i) (z' i) (plusAt 0))
          (fun c'' r'' => residualPass plusAt v keep U g (as i) (pos ++ [i.val + 1]) c'' r'')
          (fun c'' r'' => partsPass plusAt v keep U g (as i) (pos ++ [i.val + 1]) c'' r'')
          (fun _ => []) (ihs i)
        omega
    simp only [Parts.zero_mark]
    omega

/-! ## Retained slot ports -/

/-- **The slot shape of the canonical plan**: non-shell unary slots and word seed slots
are unlabelled. Colleague slots are arbitrary. -/
def NPSlots : LEx L → Prop
  | .opq _ => True
  | .un k S _ _ a => (isShell k = false → S = ∅) ∧ NPSlots a
  | .word _ S0 _ _ a0 _ _ _ _ as => S0 = ∅ ∧ NPSlots a0 ∧ ∀ i, NPSlots (as i)

private theorem slotB_child_le (W : Finset ℤ) (rows f : ℤ → ℕ) (c : ℤ) :
    f (entry W c) ≤ QPBXFlow.slotB W rows f c := by
  unfold entry QPBXFlow.slotB
  split <;> omega

/-- The own slot record of an unlabelled slot is zero. -/
private theorem own_empty (o : Bool) (c : ℤ) (r : ℤ → Bool) (A B : Finset ℤ)
    (f : ℤ → (ℤ → Bool) → Pass) (pi : ℤ → (ℤ → Bool) → Parts) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (hr : rows c = []) :
    (slotParts o c r ∅ A B f pi rows).slot = (pi c (flipSet r (chargeOf r ∅ (if o then B else A)))).slot := by
  have he : entry (∅ : Finset ℤ) c = c := by simp [entry]
  have hch : ∀ (s : ℤ → Bool) (T : Finset ℤ), chargeOf s ∅ T = ∅ := fun _ _ => rfl
  have hp : bitsF (portOf c ∅) = 0 := by simp [portOf, bitsF_port, nbits]
  have hb : rbits [] = 0 := rfl
  simp only [slotParts, Parts.add_slot, he, hch, hp, sub_self, Int.natAbs_zero, hr, hb]
  simp [nbits]

/-- The own slot record of a slot entered at its least site. -/
private theorem own_min (o : Bool) {W : Finset ℤ} (hW : W.Nonempty) (r : ℤ → Bool) (A B : Finset ℤ)
    (f : ℤ → (ℤ → Bool) → Pass) (pi : ℤ → (ℤ → Bool) → Parts) :
    (slotParts o (W.min' hW) r W A B f pi fun _ => []).slot ≤
      (pi (W.min' hW) (flipSet r (chargeOf r W (if o then B else A)))).slot +
        4 * nbits (QPBXFlow.hullLen W) := by
  have he : entry W (W.min' hW) = W.min' hW := by simp [entry, hW]
  have hp (s : ℤ → Bool) (T : Finset ℤ) :
      bitsF (portOf (W.min' hW) (chargeOf s W T)) ≤ nbits (QPBXFlow.hullLen W) := by
    simpa only [sub_self, Int.natAbs_zero, zero_add] using
      bitsF_portOf_le (W.min' hW) (QPBXFlow.chargeOf_sub s W T) hW
  have h1 := hp r (if o then B else A)
  have h2 := hp (f (W.min' hW) (flipSet r (chargeOf r W (if o then B else A)))).2.2 (if o then A else B)
  have hb : rbits [] = 0 := rfl
  simp only [slotParts, Parts.add_slot, he, sub_self, Int.natAbs_zero, hb]
  have h0 : nbits 0 = 0 := by simp [nbits]
  rw [h0]
  omega

private theorem own_empty' (o : Bool) (c : ℤ) (r : ℤ → Bool) (A B : Finset ℤ)
    (f : ℤ → (ℤ → Bool) → Pass) (pi : ℤ → (ℤ → Bool) → Parts) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (hr : rows c = []) {K : ℕ} (h : ∀ c' r', 3 * (pi c' r').slot ≤ K) :
    3 * (slotParts o c r ∅ A B f pi rows).slot ≤ K := by
  rw [own_empty o c r A B f pi rows hr]
  exact h _ _

private theorem own_min' (o : Bool) {W : Finset ℤ} (hW : W.Nonempty) (r : ℤ → Bool) (A B : Finset ℤ)
    (f : ℤ → (ℤ → Bool) → Pass) (pi : ℤ → (ℤ → Bool) → Parts) {K : ℕ}
    (h : ∀ c' r', 3 * (pi c' r').slot ≤ K) :
    3 * (slotParts o (W.min' hW) r W A B f pi fun _ => []).slot ≤
      K + 12 * nbits (QPBXFlow.hullLen W) := by
  have h1 := own_min o hW r A B f pi
  have h2 := h (W.min' hW) (flipSet r (chargeOf r W (if o then B else A)))
  omega

/-- **Retained slots**: `3 · slot ≤ 4 · bitsB τ c₀` for every cursor `c₀`. -/
theorem slot_le_bitsB (plusAt : ℕ → Config L) (v : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ τ, NPSlots τ → ∀ pos c r c₀, 3 * (partsPass plusAt v keep U g τ pos c r).slot ≤
      4 * QPBXFlow.bitsB τ c₀
  | .opq _, _, _, _, _, _ => by simp [partsPass]
  | .un k S z z' a, hs, pos, c, r, c₀ => by
    have ih := slot_le_bitsB plusAt v keep U g a hs.2 (pos ++ [0])
    rw [partsPass, QPBXFlow.bitsB]
    have hB := slotB_child_le (img S) (fun c' => 3 * QPBXFlow.rowBits k c')
      (fun c' => QPBXFlow.bitsB a c') c₀
    by_cases hk : isShell k = true
    · simp only [hk, ite_true]
      have := ih (entry (img S) c) (flipSet r (chargeOf r (img S)
        (if g.ori pos then tgt S z' (slotPlus plusAt k) else tgt S z (slotPlus plusAt k))))
        (entry (img S) c₀)
      omega
    · have hS : S = ∅ := hs.1 (by simpa using hk)
      subst hS
      have hk' : isShell k = false := by simpa using hk
      simp only [hk, Bool.false_eq_true, ite_false]
      refine un_field slot_field k U _ _ c r _ _ (fun _ => rfl) fun r0 => ?_
      have hrows : nodeRows plusAt v keep k z z' c = [] := by
        cases k <;> first | rfl | simp [isShell] at hk'
      rw [QPBXBitsGeo.img_empty] at hB ⊢
      exact own_empty' _ c r0 _ _ _ _ _ hrows fun c' r' =>
        (ih c' r' (entry ∅ c₀)).trans (Nat.mul_le_mul_left 4 hB)
  | .word cc S0 z0 z0' a0 m S z z' as, hs, pos, c, r, c₀ => by
    obtain ⟨hS0, hs0, hss⟩ := hs
    subst hS0
    rw [partsPass, QPBXFlow.bitsB]
    dsimp only
    refine (word_field (X := fun x => 3 * x.slot) slot_field _ _ _ _ _ c r
      (4 * QPBXFlow.bitsB a0 c₀)
      (fun i => 4 * QPBXFlow.slotB (img (S i)) (fun _ => 0) (fun c' => QPBXFlow.bitsB (as i) c')
        (if h : (img (S i)).Nonempty then (img (S i)).min' h else (QPBXW3.anch (as i)).getD c₀))
      fun k r' => ?_).trans ?_
    · refine Fin.cases ?_ (fun i => ?_) k
      · simp only [Fin.cases_zero]
        rw [QPBXBitsGeo.img_empty]
        exact own_empty' _ _ r' _ _ _ _ _ rfl fun c' r'' =>
          slot_le_bitsB plusAt v keep U g a0 hs0 _ c' r'' c₀
      · simp only [Fin.cases_succ, collParts, Parts.add_slot]
        by_cases hW : (img (S i)).Nonempty
        · have ha : ancW c ∅ a0 S as i.succ = (img (S i)).min' hW := by simp [ancW, hW]
          rw [ha]
          have h3 := own_min' (g.ori (pos ++ [i.val + 1])) hW
            (flipSet r' (g.chI (pos ++ [i.val + 1]) ∩ (img (S i) ∪ usubF (as i))))
            (tgt (S i) (z i) (plusAt 0)) (tgt (S i) (z' i) (plusAt 0))
            (fun c'' r'' => residualPass plusAt v keep U g (as i) (pos ++ [i.val + 1]) c'' r'')
            (fun c'' r'' => partsPass plusAt v keep U g (as i) (pos ++ [i.val + 1]) c'' r'')
            (K := 4 * QPBXFlow.bitsB (as i) ((img (S i)).min' hW))
            (fun c'' r'' => slot_le_bitsB plusAt v keep U g (as i) (hss i) _ c'' r'' _)
          simp only [QPBXFlow.slotB, hW, dite_true, sub_self, Int.natAbs_zero, zero_add]
          simp only [Parts.zero_slot, Nat.zero_add]
          omega
        · have hE : img (S i) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
          simp only [QPBXFlow.slotB, hW, dite_false, Nat.zero_add, Parts.zero_slot]
          rw [hE]
          exact own_empty' _ _ _ _ _ _ _ _ rfl fun c'' r'' =>
            slot_le_bitsB plusAt v keep U g (as i) (hss i) _ c'' r'' _
    · simp only [Parts.zero_slot, Nat.mul_zero, Nat.zero_add, QPBXBitsGeo.img_empty, QPBXFlow.slotB,
        Finset.not_nonempty_empty, dite_false]
      rw [← Finset.mul_sum]
      omega

end QRM5
