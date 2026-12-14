import imbrie.QPBXTermsCAsm
import imbrie.QPBXTCStopRule
import imbrie.QPBXTermsC
import imbrie.QPBXRec
import imbrie.QPBXWO
import imbrie.QPBXWO3
import imbrie.QPT2Code
import imbrie.QPT2CatCode

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel QPBXW QPT2Cat QPT2Code QPBXT

namespace QPBXTCFiber

section Slot
variable {L : ℕ}

theorem portOf_inj (c : ℤ) {ch ch' : Finset ℤ} (h : portOf c ch = portOf c ch') : ch = ch' := by
  by_cases hn : ch.Nonempty <;> by_cases hn' : ch'.Nonempty
  · simp only [portOf, hn, hn', ↓reduceDIte, Flow.port.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hmin : ch.min' hn = ch'.min' hn' := by omega
    have hlen := congrArg List.length h2
    simp only [List.length_ofFn] at hlen
    ext x
    have key : ∀ (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty), A.min' hA = B.min' hB →
        (A.max' hA - A.min' hA).toNat = (B.max' hB - B.min' hB).toNat →
        List.ofFn (n := (A.max' hA - A.min' hA).toNat + 1) (fun i => decide (A.min' hA + i ∈ A)) =
        List.ofFn (n := (B.max' hB - B.min' hB).toNat + 1) (fun i => decide (B.min' hB + i ∈ B)) →
        ∀ x, x ∈ A → x ∈ B := by
      intro A B hA hB hm hl hl2 x hx
      have h1 := A.min'_le x hx
      have h2 := A.le_max' x hx
      have hi : (x - A.min' hA).toNat < (A.max' hA - A.min' hA).toNat + 1 := by omega
      have := congrArg (fun l => l[(x - A.min' hA).toNat]?) hl2
      simp only [List.getElem?_ofFn] at this
      have hi' : (x - A.min' hA).toNat < (B.max' hB - B.min' hB).toNat + 1 := by omega
      simp only [hi, hi', dite_true] at this
      have e : A.min' hA + ((x - A.min' hA).toNat : ℤ) = x := by omega
      have e' : B.min' hB + ((x - A.min' hA).toNat : ℤ) = x := by omega
      simp only [e, e', hx, decide_true, Option.some.injEq] at this
      simpa using this.symm
    constructor
    · exact key ch ch' hn hn' hmin (by omega) h2 x
    · exact key ch' ch hn' hn hmin.symm (by omega) h2.symm x
  · exfalso
    simp only [portOf, hn, hn', ↓reduceDIte, Flow.port.injEq] at h
    have := congrArg List.length h.2
    simp at this
  · exfalso
    simp only [portOf, hn, hn', ↓reduceDIte, Flow.port.injEq] at h
    have := congrArg List.length h.2
    simp at this
  · rw [Finset.not_nonempty_iff_eq_empty] at hn hn'
    rw [hn, hn']

theorem img_mem (S : Finset (Fin L)) (x : ℤ) : x ∈ img S ↔ ∃ s ∈ S, ((s : ℕ) : ℤ) = x := by
  simp [img]

theorem mem_tgt_iff(S : Finset (Fin L)) (z plus : Config L) (s : Fin L) :
    ((s : ℕ) : ℤ) ∈ tgt S z plus ↔ s ∈ S ∧ z s ≠ plus s := by
  simp only [tgt, img_mem, Finset.mem_filter]
  constructor
  · rintro ⟨s', ⟨hs', hz⟩, h⟩
    have : s' = s := Fin.ext (by exact_mod_cast h)
    subst this
    exact ⟨hs', hz⟩
  · rintro ⟨hs, hz⟩
    exact ⟨s, ⟨hs, hz⟩, rfl⟩

theorem tgt_inj (S : Finset (Fin L)) (plus z z' : Config L) (hz : z ∈ labs S) (hz' : z' ∈ labs S)
    (h : tgt S z plus = tgt S z' plus) : z = z' := by
  simp only [labs, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
  funext s
  by_cases hs : s ∈ S
  · have := Finset.ext_iff.mp h ((s : ℕ) : ℤ)
    rw [mem_tgt_iff, mem_tgt_iff] at this
    simp only [hs, true_and] at this
    revert this
    generalize z s = a
    generalize z' s = b
    generalize plus s = p
    fin_cases a <;> fin_cases b <;> fin_cases p <;> simp
  · rw [hz s hs, hz' s hs]

theorem tgt_sub (S : Finset (Fin L)) (z plus : Config L) : tgt S z plus ⊆ img S := by
  intro x hx
  simp only [tgt, img_mem, Finset.mem_filter] at hx
  rw [img_mem]
  obtain ⟨s, ⟨hs, _⟩, h⟩ := hx
  exact ⟨s, hs, h⟩

theorem eq_of_chargeOf (r : ℤ → Bool) (W T T' : Finset ℤ) (hT : T ⊆ W) (hT' : T' ⊆ W)
    (h : chargeOf r W T = chargeOf r W T') : T = T' := by
  ext x
  by_cases hx : x ∈ W
  · have := Finset.ext_iff.mp h x
    simp only [chargeOf, Finset.mem_filter, hx, true_and] at this
    revert this
    by_cases h1 : x ∈ T <;> by_cases h2 : x ∈ T' <;> cases hr : r x <;> simp_all
  · exact ⟨fun h => absurd (hT h) hx, fun h => absurd (hT' h) hx⟩

theorem countP_le_one_of_unique {α : Type} (p : α → Bool) :
    ∀ ws : List α, ws.Nodup → (∀ w ∈ ws, ∀ w' ∈ ws, p w = true → p w' = true → w = w') →
      ws.countP p ≤ 1
  | [], _, _ => by simp
  | w :: ws, hn, hu => by
      rw [List.nodup_cons] at hn
      by_cases hp : p w = true
      · have h0 : ws.countP p = 0 := by
          rw [List.countP_eq_zero]
          intro w' hw' hp'
          have := hu w' (List.mem_cons_of_mem _ hw') w List.mem_cons_self hp' hp
          exact hn.1 (this ▸ hw')
        simp [hp, h0]
      · have := countP_le_one_of_unique p ws hn.2
          (fun a ha b hb => hu a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        simpa [List.countP_cons, hp] using this

theorem sum_ite_one {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.map fun a => if p a = true then 1 else 0).sum = l.countP p
  | [] => by simp
  | a :: l => by
      simp only [List.map_cons, List.sum_cons, List.countP_cons, sum_ite_one p l]
      by_cases h : p a = true <;> simp [h]; omega

theorem sum_countP_comm {α β : Type} (P : β → α → Bool) :
    ∀ (ws : List β) (l : List α),
      (ws.map fun w => l.countP (P w)).sum = (l.map fun a => ws.countP (fun w => P w a)).sum
  | ws, [] => by simp
  | ws, a :: l => by
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      rw [← sum_countP_comm P ws l, List.sum_map_add, sum_ite_one (fun w => P w a)]
      omega

/-- The slot items: a label pair on `S` and a child. -/
def slotL {β : Type} (S : Finset (Fin L)) (l : List β) :
    List ((Finset (Fin L) × Config L × Config L) × β) :=
  (pairs S).flatMap fun w => l.map fun a => ((S, w), a)

theorem mem_pairs_labs {S : Finset (Fin L)} {w : Config L × Config L} (h : w ∈ pairs S) :
    w.1 ∈ labs S ∧ w.2 ∈ labs S := by
  simp only [pairs, Finset.mem_toList, Finset.mem_product] at h
  exact h

/-- The first flow of a slot, unfolded. -/
theorem slotFlow_fst (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    (slotFlow c r W T T' inner rows).1 =
      [portOf c (chargeOf r W T),
        .node ((if h : W.Nonempty then W.min' h else c) - c) .word
          ((inner (if h : W.Nonempty then W.min' h else c) (flipSet r (chargeOf r W T))).1 ++
            [portOf (if h : W.Nonempty then W.min' h else c)
              (chargeOf (inner (if h : W.Nonempty then W.min' h else c)
                (flipSet r (chargeOf r W T))).2 W T')])
          (rows (if h : W.Nonempty then W.min' h else c))] := rfl

/-- The inner flow of a slot flow. -/
def innerOf : List Flow → List Flow
  | [_, .node _ _ K _] => K.dropLast
  | _ => []

end Slot

/-! ## Choices -/

section Choices
variable {ι : Type}

theorem sum_comm_list {α β : Type} (f : α → β → ℕ) :
    ∀ (l1 : List α) (l2 : List β),
      (l1.map fun a => (l2.map fun x => f a x).sum).sum =
        (l2.map fun x => (l1.map fun a => f a x).sum).sum
  | [], l2 => by simp
  | a :: l1, l2 => by
      simp only [List.map_cons, List.sum_cons]
      rw [sum_comm_list f l1 l2, List.sum_map_add]

theorem choices_length : ∀ (m : ℕ) (ls : Fin m → List ι),
    (choices m ls).length = ∏ k, (ls k).length := by
  intro m ls
  have := QPBXTC.sum_choices_prod (R := ℕ) m ls (fun _ _ => 1)
  simpa using this

theorem choices_count_peel : ∀ (m : ℕ) (ls : Fin m → List ι) (k0 : Fin m)
    (P : (Fin m → ι) → Bool),
    (choices m ls).countP P =
      ((ls k0).map fun x => (choices m (Function.update ls k0 [x])).countP P).sum
  | 0, _, k0, _ => Fin.elim0 k0
  | m + 1, ls, k0, P => by
      refine Fin.cases ?_ (fun k => ?_) k0
      · simp only [choices, List.countP_flatMap, List.countP_map, Function.comp_def]
        congr 1
      · simp only [choices, List.countP_flatMap, List.countP_map, Function.comp_def]
        have h1 : ∀ a : ι, (choices m fun k => ls k.succ).countP (fun f => P (Fin.cons a f)) =
            ((ls k.succ).map fun x => (choices m (Function.update (fun k => ls k.succ) k [x])).countP
              (fun f => P (Fin.cons a f))).sum := fun a =>
          choices_count_peel m (fun k => ls k.succ) k (fun f => P (Fin.cons a f))
        simp only [h1]
        rw [sum_comm_list]
        congr 1
        apply List.map_congr_left
        intro x _
        have e0 : Function.update ls k.succ [x] 0 = ls 0 :=
          Function.update_of_ne (Fin.succ_ne_zero k).symm _ _
        have e1 : (fun k' : Fin m => Function.update ls k.succ [x] k'.succ) =
            Function.update (fun k => ls k.succ) k [x] := by
          funext k'
          by_cases h : k' = k
          · subst h; simp
          · rw [Function.update_of_ne h, Function.update_of_ne]
            intro h'
            exact h (Fin.succ_injective _ h')
        rw [e0, e1]

end Choices

/-! ## The spine -/

section SpineCount
variable {m : ℕ} {ι : Type}

theorem sum_ite_mul (l : List ι) (c : ι → Bool) (V : ℕ) :
    (l.map fun x => if c x = true then V else 0).sum = l.countP c * V := by
  rw [← sum_ite_one, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro x _
  by_cases h : c x = true <;> simp [h]

theorem countP_or_le {α : Type} (p q : α → Bool) :
    ∀ l : List α, l.countP (fun a => p a || q a) ≤ l.countP p + l.countP q
  | [] => by simp
  | a :: l => by
      have := countP_or_le p q l
      by_cases hp : p a = true <;> by_cases hq : q a = true <;>
        simp [hp, hq] <;> omega

theorem countP_exists_le {α β : Type} (Q : β → α → Bool) (l : List α) :
    ∀ Ps : List β, l.countP (fun a => decide (∃ π ∈ Ps, Q π a = true)) ≤
      (Ps.map fun π => l.countP (Q π)).sum
  | [] => by simp
  | π :: Ps => by
      have ih := countP_exists_le Q l Ps
      have h1 : l.countP (fun a => decide (∃ π' ∈ π :: Ps, Q π' a = true)) ≤
          l.countP (fun a => Q π a || decide (∃ π' ∈ Ps, Q π' a = true)) := by
        apply List.countP_mono_left
        intro a _ h
        have h := of_decide_eq_true h
        obtain ⟨π', hπ', hq⟩ := h
        rcases List.mem_cons.mp hπ' with rfl | h'
        · simp [hq]
        · simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inr ⟨π', h', hq⟩
      refine h1.trans ((countP_or_le _ _ l).trans ?_)
      simp only [List.map_cons, List.sum_cons]
      omega

end SpineCount

/-! ## The count over the labelings -/

section Main
variable {L : ℕ}
open QPBXTC CLEx QPBXW3

theorem slotL_fst {β : Type} (S : Finset (Fin L)) (l : List β) :
    ∀ x ∈ slotL S l, x.1.1 = S := by
  intro x hx
  simp only [slotL, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨w, _, a, _, rfl⟩ := hx
  rfl

/-- The number of orderings: `Π m!` over the words (and carrier words) of the monomial. -/
def wf (pl : PlanC L) : CEx L → ℕ
  | .tex _ => 1
  | .leaf _ _ => 1
  | .pinch e => wf pl e
  | .offd e => wf pl e
  | .res _ _ _ _ _ => 1
  | .conj _ e => wf pl e
  | .word _ s m sh => m.factorial * wf pl s * ∏ k : Fin m, wf pl (sh k)
  | .shell _ _ _ p n _ cs => n.factorial * wf pl p * ∏ k : Fin n, wf pl (cs k)
  | .note m e => if pl.cut m = true then 1 else wf pl e

/-- Slot flow of a connector or colleague item. -/
def gSlot (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (x : (Finset (Fin L) × Config L × Config L) × CLEx L) (c : ℤ) (r : ℤ → Bool) :
    List Flow × (ℤ → Bool) :=
  slotFlow c r (img x.1.1) (tgt x.1.1 x.1.2.1 (plusAt 0)) (tgt x.1.1 x.1.2.2 (plusAt 0))
    (fun c'' r'' => flC plusAt val keep (toL x.2) c'' r'') (fun _ => [])

/-- Anchor of a slot item. -/
def aSlot (c : ℤ) (x : (Finset (Fin L) × Config L × Config L) × CLEx L) : ℤ :=
  if h : (img x.1.1).Nonempty then (img x.1.1).min' h else (anch (toL x.2)).getD c

end Main

/-! ## Labels are a function of the flow -/

section Lab
variable {L : ℕ}

def portSet (c d : ℤ) (q : List Bool) : Finset ℤ :=
  ((Finset.range q.length).filter fun i : ℕ => q.getD i false = true).image
    fun i : ℕ => c + d + (i : ℤ)

mutual
/-- The running label after a flow, from the cursor `c`. -/
def labFlow (c : ℤ) (r : ℤ → Bool) : Flow → (ℤ → Bool)
  | .port d q => flipSet r (portSet c d q)
  | .node d _ kids _ => labList (c + d) r kids
def labList (c : ℤ) (r : ℤ → Bool) : List Flow → (ℤ → Bool)
  | [] => r
  | f :: fs => labList c (labFlow c r f) fs
end

theorem labFlow_portOf (c : ℤ) (r : ℤ → Bool) (ch : Finset ℤ) :
    labFlow c r (portOf c ch) = flipSet r ch := by
  by_cases hn : ch.Nonempty
  · simp only [portOf, hn, ↓reduceDIte, labFlow]
    congr 1
    ext x
    simp only [portSet, List.length_ofFn, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨hi, hb⟩, rfl⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some,
        decide_eq_true_eq] at hb
      have : c + (ch.min' hn - c) + (i : ℤ) = ch.min' hn + i := by ring
      rw [this]
      exact hb
    · intro hx
      have h1 := ch.min'_le x hx
      have h2 := ch.le_max' x hx
      have hi : (x - ch.min' hn).toNat < (ch.max' hn - ch.min' hn).toNat + 1 := by omega
      have e : ch.min' hn + ((x - ch.min' hn).toNat : ℤ) = x := by omega
      refine ⟨(x - ch.min' hn).toNat, ⟨hi, ?_⟩, by omega⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some,
        decide_eq_true_eq]
      rw [e]; exact hx
  · rw [Finset.not_nonempty_iff_eq_empty] at hn
    subst hn
    simp [portOf, labFlow, portSet]

theorem labList_append (c : ℤ) : ∀ (l1 l2 : List Flow) (r : ℤ → Bool),
    labList c r (l1 ++ l2) = labList c (labList c r l1) l2
  | [], l2, r => rfl
  | f :: l1, l2, r => by
      simp only [List.cons_append, labList]
      exact labList_append c l1 l2 _

theorem slotFlow_lab (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (hin : ∀ c r, (inner c r).2 = labList c r (inner c r).1) :
    (slotFlow c r W T T' inner rows).2 = labList c r (slotFlow c r W T T' inner rows).1 := by
  rw [slotFlow_fst]
  set c' : ℤ := if h : W.Nonempty then W.min' h else c with hc'
  have h1 := hin c' (flipSet r (chargeOf r W T))
  simp only [labList, labFlow, labFlow_portOf, labList_append, add_sub_cancel]
  rw [← h1]
  rfl

theorem spine_lab {m : ℕ} (g : Fin m → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (a : Fin m → ℤ)
    (hg : ∀ k c r, (g k c r).2 = labList c r (g k c r).1) :
    ∀ (π : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      (QPBXW3.spine g a π p r).2 = labList p r (QPBXW3.spine g a π p r).1
  | [], p, r => rfl
  | k :: ks, p, r => by
      have ih := spine_lab g a hg ks (a k) (g k (a k) r).2
      have h1 := hg k (a k) r
      show (QPBXW3.spine g a ks (a k) (g k (a k) r).2).2 =
        labList p r [Flow.node (a k - p) .word ((g k (a k) r).1 ++
          (QPBXW3.spine g a ks (a k) (g k (a k) r).2).1) []]
      simp only [labList, labFlow, labList_append, add_sub_cancel]
      rw [← h1]
      exact ih

theorem flC_lab (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) :
    ∀ (τ : LEx L) (c : ℤ) (r : ℤ → Bool),
      (QPBXW3.flC plusAt val keep τ c r).2 = labList c r (QPBXW3.flC plusAt val keep τ c r).1
  | .opq _, c, r => rfl
  | .un k S z z' a, c, r =>
      slotFlow_lab _ _ _ _ _ _ _ (fun c' r' => flC_lab plusAt val keep a c' r')
  | .word _ S0 z0 z0' a0 m S z z' as, c, r => by
      have hx0 := slotFlow_lab c r (img S0) (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c' r' => QPBXW3.flC plusAt val keep a0 c' r') (fun _ => [])
        (fun c' r' => flC_lab plusAt val keep a0 c' r')
      have hg : ∀ k c' r', (slotFlow c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
          (tgt (S k) (z' k) (plusAt 0)) (fun c'' r'' => QPBXW3.flC plusAt val keep (as k) c'' r'')
          (fun _ => [])).2 = labList c' r' (slotFlow c' r' (img (S k)) (tgt (S k) (z k) (plusAt 0))
          (tgt (S k) (z' k) (plusAt 0)) (fun c'' r'' => QPBXW3.flC plusAt val keep (as k) c'' r'')
          (fun _ => [])).1 :=
        fun k c' r' => slotFlow_lab _ _ _ _ _ _ _ (fun c'' r'' => flC_lab plusAt val keep (as k) c'' r'')
      simp only [QPBXW3.flC]
      rw [labList_append, ← hx0]
      exact spine_lab _ _ hg _ _ _

end Lab

/-! ## The relational slot -/

section Rel
variable {L : ℕ}

/-- The cursor of a slot. -/
def cur (c : ℤ) (W : Finset ℤ) : ℤ := if h : W.Nonempty then W.min' h else c

theorem slotFlow_fst' (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    (slotFlow c r W T T' inner rows).1 =
      [portOf c (chargeOf r W T),
        .node (cur c W - c) .word
          ((inner (cur c W) (flipSet r (chargeOf r W T))).1 ++
            [portOf (cur c W) (chargeOf (inner (cur c W) (flipSet r (chargeOf r W T))).2 W T')])
          (rows (cur c W))] := rfl

/-- **The flows of a slot whose child has an inner flow in the relation `Inner`** (rows free). -/
def slotRel (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (Inner : ℤ → (ℤ → Bool) → List Flow → Prop) (F : List Flow) : Prop :=
  ∃ (K : List Flow) (rows : List (ℕ × ℤ × ℕ)),
    Inner (cur c W) (flipSet r (chargeOf r W T)) K ∧
    F = [portOf c (chargeOf r W T),
      .node (cur c W - c) .word
        (K ++ [portOf (cur c W) (chargeOf (labList (cur c W) (flipSet r (chargeOf r W T)) K) W T')])
        rows]

theorem slotRel_length {c r W T T' Inner F} (h : slotRel c r W T T' Inner F) : F.length = 2 := by
  obtain ⟨K, rows, _, rfl⟩ := h
  rfl

theorem slot_sound (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (Inner : ℤ → (ℤ → Bool) → List Flow → Prop)
    (hin : ∀ c r, (inner c r).2 = labList c r (inner c r).1)
    (hI : ∀ c r, Inner c r (inner c r).1) (F : List Flow)
    (h : (slotFlow c r W T T' inner rows).1 = F) : slotRel c r W T T' Inner F := by
  rw [slotFlow_fst'] at h
  refine ⟨(inner (cur c W) (flipSet r (chargeOf r W T))).1, rows (cur c W), hI _ _, ?_⟩
  rw [← h, hin]

theorem slot_empty_rel (c : ℤ) (r : ℤ → Bool) (T T' : Finset ℤ)
    (Inner : ℤ → (ℤ → Bool) → List Flow → Prop) (F : List Flow)
    (h : slotRel c r ∅ T T' Inner F) : Inner c r (innerOf F) := by
  obtain ⟨K, rows, hK, rfl⟩ := h
  have h1 : ¬ (∅ : Finset ℤ).Nonempty := Finset.not_nonempty_empty
  have h0 : cur c ∅ = c := by simp [cur, h1]
  have h2 : flipSet r (chargeOf r ∅ T) = r := by
    funext x
    simp [flipSet, chargeOf]
  rw [h0, h2] at hK
  simp only [innerOf, List.dropLast_concat]
  exact hK

theorem slot_count_rel {β : Type} (S : Finset (Fin L)) (plus : Config L) (l : List β)
    (Inner : β → ℤ → (ℤ → Bool) → List Flow → Prop) (B : ℕ)
    (hB : ∀ c r K, l.countP (fun a => decide (Inner a c r K)) ≤ B) (c : ℤ) (r : ℤ → Bool)
    (F : List Flow) :
    (slotL S l).countP (fun x => decide (slotRel c r (img S) (tgt S x.1.2.1 plus)
      (tgt S x.1.2.2 plus) (Inner x.2) F)) ≤ B := by
  unfold slotL
  rw [List.countP_flatMap]
  simp only [Function.comp_def, List.countP_map]
  set M : Config L × Config L → β → Bool := fun w a => decide (slotRel c r (img S)
    (tgt S w.1 plus) (tgt S w.2 plus) (Inner a) F) with hM
  rw [show ((pairs S).map fun w => l.countP fun a => decide (slotRel c r (img S)
      (tgt S w.1 plus) (tgt S w.2 plus) (Inner a) F)) = (pairs S).map fun w => l.countP (M w)
      from rfl]
  rw [sum_countP_comm M]
  by_cases hex : ∃ w ∈ pairs S, ∃ a ∈ l, M w a = true
  · obtain ⟨w0, hw0, a0, ha0, h0⟩ := hex
    set r1 : ℤ → Bool := flipSet r (chargeOf r (img S) (tgt S w0.1 plus)) with hr1
    have shape : ∀ w ∈ pairs S, ∀ a, M w a = true → ∃ (K : List Flow) (rows : List (ℕ × ℤ × ℕ)),
        Inner a (cur c (img S)) (flipSet r (chargeOf r (img S) (tgt S w.1 plus))) K ∧
        F = [portOf c (chargeOf r (img S) (tgt S w.1 plus)),
          .node (cur c (img S) - c) .word
            (K ++ [portOf (cur c (img S)) (chargeOf (labList (cur c (img S))
              (flipSet r (chargeOf r (img S) (tgt S w.1 plus))) K) (img S) (tgt S w.2 plus))])
            rows] := by
      intro w _ a h
      exact of_decide_eq_true h
    have chg : ∀ w ∈ pairs S, ∀ a, M w a = true →
        chargeOf r (img S) (tgt S w.1 plus) = chargeOf r (img S) (tgt S w0.1 plus) := by
      intro w hw a h
      obtain ⟨K, rows, _, e1⟩ := shape w hw a h
      obtain ⟨K0, rows0, _, e2⟩ := shape w0 hw0 a0 h0
      rw [e1] at e2
      simp only [List.cons.injEq] at e2
      exact portOf_inj c e2.1
    have hA : ∀ w ∈ pairs S, ∀ a, M w a = true → Inner a (cur c (img S)) r1 (innerOf F) := by
      intro w hw a h
      obtain ⟨K, rows, hK, e1⟩ := shape w hw a h
      rw [← chg w hw a h] at hr1
      rw [hr1, e1]
      simp only [innerOf, List.dropLast_concat]
      exact hK
    have hB' : ∀ a, ∀ w ∈ pairs S, ∀ w' ∈ pairs S, M w a = true → M w' a = true → w = w' := by
      intro a w hw w' hw' h h'
      obtain ⟨K, rows, hK, e1⟩ := shape w hw a h
      obtain ⟨K', rows', hK', e2⟩ := shape w' hw' a h'
      have c1 := chg w hw a h
      have c2 := chg w' hw' a h'
      have c12 : chargeOf r (img S) (tgt S w.1 plus) = chargeOf r (img S) (tgt S w'.1 plus) :=
        c1.trans c2.symm
      have t1 := eq_of_chargeOf r _ _ _ (tgt_sub S _ _) (tgt_sub S _ _) c12
      have z1 := tgt_inj S plus _ _ (mem_pairs_labs hw).1 (mem_pairs_labs hw').1 t1
      rw [e1, ← c12] at e2
      simp only [List.cons.injEq, Flow.node.injEq, true_and, and_true] at e2
      obtain ⟨e3, -⟩ := e2
      have e4 := List.append_inj' e3 (by simp only [List.length_singleton])
      obtain ⟨hKK, e5⟩ := e4
      subst hKK
      simp only [List.cons.injEq, and_true] at e5
      have c3 := portOf_inj _ e5
      have t2 := eq_of_chargeOf _ _ _ _ (tgt_sub S _ _) (tgt_sub S _ _) c3
      have z2 := tgt_inj S plus _ _ (mem_pairs_labs hw).2 (mem_pairs_labs hw').2 t2
      exact Prod.ext z1 z2
    calc (l.map fun a => (pairs S).countP fun w => M w a).sum
        ≤ (l.map fun a => if decide (Inner a (cur c (img S)) r1 (innerOf F)) = true then 1
            else 0).sum := by
          apply List.sum_le_sum
          intro a _
          by_cases hc : Inner a (cur c (img S)) r1 (innerOf F)
          · simp only [hc, decide_true, ↓reduceIte]
            exact countP_le_one_of_unique _ _ (by unfold pairs; exact Finset.nodup_toList _)
              fun w hw w' hw' h h' => hB' a w hw w' hw' h h'
          · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, nonpos_iff_eq_zero,
              List.countP_eq_zero]
            intro w hw h
            exact hc (hA w hw a h)
      _ = l.countP (fun a => decide (Inner a (cur c (img S)) r1 (innerOf F))) := by
          rw [← sum_ite_one]
      _ ≤ B := hB _ _ _
  · simp only [not_exists, not_and] at hex
    have : (l.map fun a => (pairs S).countP fun w => M w a).sum = 0 := by
      apply List.sum_eq_zero
      intro n hn
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
      rw [List.countP_eq_zero]
      intro w hw
      simpa using hex w hw a ha
    rw [this]
    exact Nat.zero_le _

end Rel

/-! ## The relational spine -/

section RelSpine
variable {m : ℕ} {ι : Type}

/-- **The chain of slots in the order `π`**, each slot's flow in the relation `SR`. -/
def spRel (SR : Fin m → ℤ → (ℤ → Bool) → List Flow → Prop) (a : Fin m → ℤ) :
    List (Fin m) → ℤ → (ℤ → Bool) → List Flow → Prop
  | [], _, _, R => R = []
  | k :: ks, p, r, R => ∃ X Y, R = [Flow.node (a k - p) .word (X ++ Y) []] ∧ SR k (a k) r X ∧
      spRel SR a ks (a k) (labList (a k) r X) Y

theorem spine_sound (g : Fin m → ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (a : Fin m → ℤ)
    (SR : Fin m → ℤ → (ℤ → Bool) → List Flow → Prop)
    (hg : ∀ k c r, (g k c r).2 = labList c r (g k c r).1)
    (hS : ∀ k c r, SR k c r (g k c r).1) :
    ∀ (π : List (Fin m)) (p : ℤ) (r : ℤ → Bool), spRel SR a π p r (QPBXW3.spine g a π p r).1
  | [], p, r => rfl
  | k :: ks, p, r => by
      have ih := spine_sound g a SR hg hS ks (a k) (g k (a k) r).2
      refine ⟨_, _, rfl, hS k _ _, ?_⟩
      rw [← hg k (a k) r]
      exact ih

theorem spine_count_rel (SR : Fin m → ι → ℤ → (ℤ → Bool) → List Flow → Prop)
    (av : Fin m → ι → ℤ) (B : Fin m → ℕ)
    (hlen : ∀ k x c r F, SR k x c r F → F.length = 2) (π : List (Fin m)) :
    π.Nodup → ∀ (ls : Fin m → List ι),
      (∀ k ∈ π, ∀ c r F, (ls k).countP (fun x => decide (SR k x c r F)) ≤ B k) →
      ∀ (p : ℤ) (r : ℤ → Bool) (R : List Flow),
        (choices m ls).countP (fun f => decide (spRel (fun k => SR k (f k))
          (fun k => av k (f k)) π p r R)) ≤ ∏ k, (if k ∈ π then B k else (ls k).length) := by
  induction π with
  | nil =>
      intro _ ls _ p r R
      calc _ ≤ (choices m ls).length := List.countP_le_length
        _ = _ := by rw [choices_length]; simp
  | cons k0 π' ih =>
      intro hn ls hB p r R
      rw [List.nodup_cons] at hn
      by_cases hR : ∃ d K, R = [Flow.node d .word K []]
      swap
      · have : (choices m ls).countP (fun f => decide (spRel (fun k => SR k (f k))
            (fun k => av k (f k)) (k0 :: π') p r R)) = 0 := by
          rw [List.countP_eq_zero]
          intro f _ h
          obtain ⟨X, Y, hR', -⟩ := of_decide_eq_true h
          exact hR ⟨_, _, hR'⟩
        rw [this]
        exact Nat.zero_le _
      obtain ⟨d, K, rfl⟩ := hR
      have hx : ∀ x : ι, (choices m (Function.update ls k0 [x])).countP (fun f =>
          decide (spRel (fun k => SR k (f k)) (fun k => av k (f k)) (k0 :: π') p r
            [Flow.node d .word K []])) ≤
          if (decide (av k0 x = p + d ∧ SR k0 x (p + d) r (K.take 2))) = true then
            ∏ k ∈ Finset.univ.erase k0, (if k ∈ k0 :: π' then B k else (ls k).length) else 0 := by
        intro x
        have unpack : ∀ f ∈ choices m (Function.update ls k0 [x]),
            spRel (fun k => SR k (f k)) (fun k => av k (f k)) (k0 :: π') p r
              [Flow.node d .word K []] →
            av k0 x = p + d ∧ SR k0 x (p + d) r (K.take 2) ∧
              spRel (fun k => SR k (f k)) (fun k => av k (f k)) π' (p + d)
                (labList (p + d) r (K.take 2)) (K.drop 2) := by
          intro f hf h
          have hf0 : f k0 = x := by
            have := mem_choices_iff hf k0
            simpa using this
          obtain ⟨X, Y, hR', hX, hY⟩ := h
          simp only [List.cons.injEq, Flow.node.injEq, true_and, and_true] at hR'
          obtain ⟨h1, h2⟩ := hR'
          have e : av k0 (f k0) = p + d := by omega
          have hl := hlen _ _ _ _ _ hX
          have hXK : X = K.take 2 := by rw [h2, List.take_left' hl]
          have hYK : Y = K.drop 2 := by rw [h2, List.drop_left' hl]
          rw [hXK] at hX hY
          rw [hYK] at hY
          simp only [e] at hX hY
          rw [hf0] at e hX
          exact ⟨e, hX, hY⟩
        split_ifs with hc
        · have hc := of_decide_eq_true hc
          calc _ ≤ (choices m (Function.update ls k0 [x])).countP (fun f =>
                decide (spRel (fun k => SR k (f k)) (fun k => av k (f k)) π' (p + d)
                  (labList (p + d) r (K.take 2)) (K.drop 2))) := by
                apply List.countP_mono_left
                intro f hf h
                exact decide_eq_true (unpack f hf (of_decide_eq_true h)).2.2
            _ ≤ ∏ k, (if k ∈ π' then B k else ((Function.update ls k0 [x]) k).length) := by
                refine ih hn.2 _ ?_ _ _ _
                intro k hk c r' F
                have hne : k ≠ k0 := fun h => hn.1 (h ▸ hk)
                rw [Function.update_of_ne hne]
                exact hB k (List.mem_cons_of_mem _ hk) c r' F
            _ = _ := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
                have e0 : (if k0 ∈ π' then B k0 else ((Function.update ls k0 [x]) k0).length) = 1 := by
                  simp [hn.1]
                rw [e0, one_mul]
                refine Finset.prod_congr rfl fun k hk => ?_
                have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
                rw [Function.update_of_ne hne]
                simp [hne]
        · rw [nonpos_iff_eq_zero, List.countP_eq_zero]
          intro f hf h
          have := unpack f hf (of_decide_eq_true h)
          exact hc (decide_eq_true ⟨this.1, this.2.1⟩)
      rw [choices_count_peel m ls k0]
      calc _ ≤ (((ls k0).map fun x => if (decide (av k0 x = p + d ∧
              SR k0 x (p + d) r (K.take 2))) = true then
            ∏ k ∈ Finset.univ.erase k0, (if k ∈ k0 :: π' then B k else (ls k).length) else 0)).sum := by
            apply List.sum_le_sum
            intro x _
            exact hx x
        _ = _ := sum_ite_mul _ _ _
        _ ≤ B k0 * ∏ k ∈ Finset.univ.erase k0, (if k ∈ k0 :: π' then B k else (ls k).length) := by
            apply Nat.mul_le_mul_right
            calc _ ≤ (ls k0).countP (fun x => decide (SR k0 x (p + d) r (K.take 2))) := by
                  apply List.countP_mono_left
                  intro x _ h
                  exact decide_eq_true (of_decide_eq_true h).2
              _ ≤ B k0 := hB k0 List.mem_cons_self _ _ _
        _ = _ := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
            simp

theorem word_count_rel {α0 ι : Type} {m : ℕ}
    (ls0 : List α0) (SD : α0 → ℤ → (ℤ → Bool) → List Flow → Prop) (B0 : ℕ)
    (hsd : ∀ c r X, ls0.countP (fun y => decide (SD y c r X)) ≤ B0)
    (hsdlen : ∀ y c r X, SD y c r X → X.length = 2)
    (ls : Fin m → List ι) (SR : Fin m → ι → ℤ → (ℤ → Bool) → List Flow → Prop)
    (av : Fin m → ι → ℤ) (B : Fin m → ℕ)
    (hlen : ∀ k x c r F, SR k x c r F → F.length = 2)
    (hB : ∀ k c r F, (ls k).countP (fun x => decide (SR k x c r F)) ≤ B k)
    (c : ℤ) (r : ℤ → Bool) (F : List Flow) (Q : α0 → (Fin m → ι) → Bool)
    (hQ : ∀ y f, Q y f = true → ∃ π : List (Fin m), π.Perm (List.finRange m) ∧
      ∃ X Y, F = X ++ Y ∧ SD y c r X ∧
        spRel (fun k => SR k (f k)) (fun k => av k (f k)) π c (labList c r X) Y) :
    (ls0.map fun y => (choices m ls).countP (Q y)).sum
      ≤ B0 * (m.factorial * ∏ k, B k) := by
  have hy : ∀ y : α0, (choices m ls).countP (Q y) ≤
      if decide (SD y c r (F.take 2)) = true then m.factorial * ∏ k, B k else 0 := by
    intro y
    have unpack : ∀ f : Fin m → ι, Q y f = true →
        SD y c r (F.take 2) ∧ ∃ π : List (Fin m), π.Perm (List.finRange m) ∧
          spRel (fun k => SR k (f k)) (fun k => av k (f k)) π c (labList c r (F.take 2))
            (F.drop 2) := by
      intro f hf
      obtain ⟨π, hπ, X, Y, hF, hX, hY⟩ := hQ y f hf
      have hl := hsdlen _ _ _ _ hX
      have hXF : X = F.take 2 := by rw [hF, List.take_left' hl]
      have hYF : Y = F.drop 2 := by rw [hF, List.drop_left' hl]
      subst hXF hYF
      exact ⟨hX, π, hπ, hY⟩
    split_ifs with hc
    · calc _ ≤ (choices m ls).countP (fun f => decide (∃ π ∈ (List.finRange m).permutations,
            decide (spRel (fun k => SR k (f k)) (fun k => av k (f k)) π c
              (labList c r (F.take 2)) (F.drop 2)) = true)) := by
            apply List.countP_mono_left
            intro f _ h
            obtain ⟨π, hπ, this⟩ := (unpack f h).2
            apply decide_eq_true
            exact ⟨π, List.mem_permutations.mpr hπ, decide_eq_true this⟩
        _ ≤ (((List.finRange m).permutations.map fun π => (choices m ls).countP (fun f =>
            decide (spRel (fun k => SR k (f k)) (fun k => av k (f k)) π c
              (labList c r (F.take 2)) (F.drop 2))))).sum :=
            countP_exists_le (fun (π : List (Fin m)) (f : Fin m → ι) =>
              decide (spRel (fun k => SR k (f k)) (fun k => av k (f k)) π c
              (labList c r (F.take 2)) (F.drop 2))) _ _
        _ ≤ (List.finRange m).permutations.length • ∏ k, B k := by
            rw [← List.length_map (f := fun π => (choices m ls).countP (fun f =>
              decide (spRel (fun k => SR k (f k)) (fun k => av k (f k)) π c
              (labList c r (F.take 2)) (F.drop 2)))) (as := (List.finRange m).permutations)]
            apply List.sum_le_length_nsmul
            intro n hn
            obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hn
            have hperm := List.mem_permutations.mp hπ
            have hnd : π.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange m)
            have hall : ∀ k, k ∈ π := fun k => hperm.mem_iff.mpr (List.mem_finRange k)
            refine (spine_count_rel SR av B hlen π hnd ls (fun k _ => hB k) c _ _).trans ?_
            apply le_of_eq
            refine Finset.prod_congr rfl fun k _ => ?_
            simp [hall k]
        _ = _ := by
            rw [List.length_permutations, List.length_finRange, smul_eq_mul]
    · rw [nonpos_iff_eq_zero, List.countP_eq_zero]
      intro f _ h
      exact hc (decide_eq_true (unpack f h).1)
  calc _ ≤ (ls0.map fun y => if decide (SD y c r (F.take 2)) = true then
        m.factorial * ∏ k, B k else 0).sum := List.sum_le_sum fun y _ => hy y
    _ = ls0.countP (fun y => decide (SD y c r (F.take 2))) * (m.factorial * ∏ k, B k) :=
        sum_ite_mul _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (hsd _ _ _)

end RelSpine

/-! ## The count over the labelings -/

section MainRel
variable {L : ℕ}
open QPBXTC CLEx QPBXW3

/-- `F` is the flow of `a` for some selection. -/
def Ex (plusAt : ℕ → Config L) (val : KRow → ℝ) (a : CLEx L) (c : ℤ) (r : ℤ → Bool)
    (F : List Flow) : Prop :=
  ∃ κ : SInfo L → KRow → Bool, (flC plusAt val κ (toL a) c r).1 = F

theorem word_abs_rel (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (c : ℤ) (r : ℤ → Bool) (F : List Flow)
    {α0 ι : Type} {m : ℕ}
    (ls0 : List α0) (SD : α0 → ℤ → (ℤ → Bool) → List Flow → Prop) (B0 : ℕ)
    (hsd : ∀ c r X, ls0.countP (fun y => decide (SD y c r X)) ≤ B0)
    (hsdlen : ∀ y c r X, SD y c r X → X.length = 2)
    (ls : Fin m → List ι) (SR : Fin m → ι → ℤ → (ℤ → Bool) → List Flow → Prop)
    (av : Fin m → ι → ℤ) (B : Fin m → ℕ)
    (hlen : ∀ k x c r F, SR k x c r F → F.length = 2)
    (hB : ∀ k c r F, (ls k).countP (fun x => decide (SR k x c r F)) ≤ B k)
    (mkW : α0 → (Fin m → ι) → CLEx L)
    (hflow : ∀ y f, Ex plusAt val (mkW y f) c r F →
      ∃ π : List (Fin m), π.Perm (List.finRange m) ∧
        ∃ X Y, F = X ++ Y ∧ SD y c r X ∧
          spRel (fun k => SR k (f k)) (fun k => av k (f k)) π c (labList c r X) Y) :
    (ls0.flatMap fun y => (choices m ls).map (mkW y)).countP
      (fun τ => decide (Ex plusAt val τ c r F)) ≤ B0 * (m.factorial * ∏ k, B k) := by
  rw [List.countP_flatMap]
  simp only [Function.comp_def, List.countP_map]
  exact word_count_rel ls0 SD B0 hsd hsdlen ls SR av B hlen hB c r F
    (fun y f => decide (Ex plusAt val (mkW y f) c r F))
    (fun y f h => hflow y f (of_decide_eq_true h))

theorem un_slot_count (plusAt : ℕ → Config L) (val : KRow → ℝ) (k : UKind L)
    (S : Finset (Fin L)) (l : List (CLEx L)) (B : ℕ)
    (hB : ∀ c r F, l.countP (fun a => decide (Ex plusAt val a c r F)) ≤ B)
    (c : ℤ) (r : ℤ → Bool) (F : List Flow) :
    (slotL S l).countP (fun x => decide (Ex plusAt val
      (CLEx.un k S x.1.2.1 x.1.2.2 x.2) c r F)) ≤ B := by
  refine (List.countP_mono_left ?_).trans
    (slot_count_rel S (slotPlus plusAt k) l (fun a c r K => Ex plusAt val a c r K) B hB c r F)
  intro x _ h
  obtain ⟨κ, hκ⟩ := of_decide_eq_true h
  exact decide_eq_true (slot_sound c r _ _ _ (fun c' r' => flC plusAt val κ (toL x.2) c' r')
    (fun c' => nodeRows plusAt val κ k x.1.2.1 x.1.2.2 c') (Ex plusAt val x.2)
    (fun c r => flC_lab plusAt val κ _ c r) (fun _ _ => ⟨κ, rfl⟩) F hκ)

theorem un_count_rel (plusAt : ℕ → Config L) (val : KRow → ℝ) (k : UKind L)
    (S : Finset (Fin L)) (l : List (CLEx L)) (B : ℕ)
    (hB : ∀ c r F, l.countP (fun a => decide (Ex plusAt val a c r F)) ≤ B)
    (c : ℤ) (r : ℤ → Bool) (F : List Flow) :
    ((pairs S).flatMap fun w => l.map fun a => CLEx.un k S w.1 w.2 a).countP
      (fun τ => decide (Ex plusAt val τ c r F)) ≤ B := by
  have e : ((pairs S).flatMap fun w => l.map fun a => CLEx.un k S w.1 w.2 a) =
      (slotL S l).map (fun x => CLEx.un k S x.1.2.1 x.1.2.2 x.2) := by
    simp only [slotL, List.map_flatMap, List.map_map, Function.comp_def]
  rw [e, List.countP_map]
  exact un_slot_count plusAt val k S l B hB c r F

/-- The slot relation of a connector or colleague item. -/
def SRel (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (x : (Finset (Fin L) × Config L × Config L) × CLEx L) (c : ℤ) (r : ℤ → Bool)
    (F : List Flow) : Prop :=
  slotRel c r (img x.1.1) (tgt x.1.1 x.1.2.1 (plusAt 0)) (tgt x.1.1 x.1.2.2 (plusAt 0))
    (Ex plusAt val x.2) F

theorem SRel_count (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (S : Finset (Fin L)) (l : List (CLEx L)) (B : ℕ)
    (hB : ∀ c r F, l.countP (fun a => decide (Ex plusAt val a c r F)) ≤ B)
    (c : ℤ) (r : ℤ → Bool) (F : List Flow) :
    (slotL S l).countP (fun x => decide (SRel plusAt val x c r F)) ≤ B := by
  calc _ = (slotL S l).countP (fun x => decide (slotRel c r (img S) (tgt S x.1.2.1 (plusAt 0))
        (tgt S x.1.2.2 (plusAt 0)) (Ex plusAt val x.2) F)) := by
        apply List.countP_congr
        intro x hx
        simp only [SRel, slotL_fst S l x hx]
    _ ≤ B := slot_count_rel S (plusAt 0) l (fun a c r K => Ex plusAt val a c r K) B hB c r F

theorem gSlot_rel (plusAt : ℕ → Config L) (val : KRow → ℝ) (κ : SInfo L → KRow → Bool)
    (x : (Finset (Fin L) × Config L × Config L) × CLEx L) (c : ℤ) (r : ℤ → Bool) :
    SRel plusAt val x c r (gSlot plusAt val κ x c r).1 :=
  slot_sound c r _ _ _ _ _ _ (fun c r => flC_lab plusAt val κ _ c r) (fun _ _ => ⟨κ, rfl⟩) _ rfl

theorem gSlot_lab (plusAt : ℕ → Config L) (val : KRow → ℝ) (κ : SInfo L → KRow → Bool)
    (x : (Finset (Fin L) × Config L × Config L) × CLEx L) (c : ℤ) (r : ℤ → Bool) :
    (gSlot plusAt val κ x c r).2 = labList c r (gSlot plusAt val κ x c r).1 :=
  slotFlow_lab c r _ _ _ _ _ (fun c r => flC_lab plusAt val κ _ c r)

theorem fl_count_rel (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (pl : PlanC L) (e : CEx L) : ∀ (c : ℤ) (r : ℤ → Bool) (F : List Flow),
    (labelingsC pl e).countP (fun τ => decide (Ex plusAt val τ c r F)) ≤ wf pl e := by
  induction e with
  | tex e => intro c r F; simp only [labelingsC, wf]; exact List.countP_le_length.trans (by simp)
  | leaf k X => intro c r F; simp only [labelingsC, wf]; exact List.countP_le_length.trans (by simp)
  | res lg e n sh D =>
      intro c r F; simp only [labelingsC, wf]; exact List.countP_le_length.trans (by simp)
  | pinch e ih => intro c r F; exact un_count_rel plusAt val .pinch _ _ _ ih c r F
  | offd e ih => intro c r F; exact un_count_rel plusAt val .offd _ _ _ ih c r F
  | conj T e ih => intro c r F; exact un_count_rel plusAt val (.conj T) _ _ _ ih c r F
  | note m e ih =>
      intro c r F
      by_cases hc : pl.cut m = true
      · simp only [labelingsC, wf, hc, ↓reduceIte]
        exact List.countP_le_length.trans (by simp)
      · simp only [labelingsC, wf, hc, Bool.false_eq_true, ↓reduceIte]
        exact un_count_rel plusAt val (.note m) _ _ _ ih c r F
  | word c0 s m sh ihs ihsh =>
      intro c r F
      have e : labelingsC pl (.word c0 s m sh) =
          (slotL (pl.kidSites (.word c0 s m sh) 0) (labelingsC pl s)).flatMap fun y =>
            (choices m fun k => slotL (pl.kidSites (.word c0 s m sh) (k.val + 1))
              (labelingsC pl (sh k))).map fun f =>
              CLEx.word c0 (pl.kidSites (.word c0 s m sh) 0) y.1.2.1 y.1.2.2 y.2 m
                (fun k => (f k).1.1) (fun k => (f k).1.2.1) (fun k => (f k).1.2.2)
                (fun k => (f k).2) := by
        simp only [labelingsC, slotL, List.flatMap_assoc, List.flatMap_map]
      rw [e]
      refine (word_abs_rel plusAt val c r F
        (slotL (pl.kidSites (.word c0 s m sh) 0) (labelingsC pl s))
        (fun y c r X => slotRel c r (img (pl.kidSites (.word c0 s m sh) 0))
          (tgt (pl.kidSites (.word c0 s m sh) 0) y.1.2.1 (plusAt 0))
          (tgt (pl.kidSites (.word c0 s m sh) 0) y.1.2.2 (plusAt 0)) (Ex plusAt val y.2) X)
        (wf pl s) ?_ (fun _ _ _ _ h => slotRel_length h)
        (fun k => slotL (pl.kidSites (.word c0 s m sh) (k.val + 1)) (labelingsC pl (sh k)))
        (fun k x c r F => SRel plusAt val x c r F) (fun k x => aSlot c x)
        (fun k => wf pl (sh k)) (fun k x c r F h => slotRel_length h)
        (fun k c r F => SRel_count plusAt val _ _ _ (ihsh k) c r F) _ ?_).trans
        (le_of_eq ?_)
      · intro c r X
        exact slot_count_rel _ (plusAt 0) _ (fun a c r K => Ex plusAt val a c r K) _ ihs c r X
      · intro y f h
        obtain ⟨κ, hκ⟩ := h
        obtain ⟨π, hπ, hF⟩ : ∃ π : List (Fin m), π.Perm (List.finRange m) ∧
            F = (slotFlow c r (img (pl.kidSites (.word c0 s m sh) 0))
              (tgt (pl.kidSites (.word c0 s m sh) 0) y.1.2.1 (plusAt 0))
              (tgt (pl.kidSites (.word c0 s m sh) 0) y.1.2.2 (plusAt 0))
              (fun c' r' => flC plusAt val κ (toL y.2) c' r') (fun _ => [])).1 ++
              (spine (fun k c r => gSlot plusAt val κ (f k) c r) (fun k => aSlot c (f k)) π c
                (slotFlow c r (img (pl.kidSites (.word c0 s m sh) 0))
                  (tgt (pl.kidSites (.word c0 s m sh) 0) y.1.2.1 (plusAt 0))
                  (tgt (pl.kidSites (.word c0 s m sh) 0) y.1.2.2 (plusAt 0))
                  (fun c' r' => flC plusAt val κ (toL y.2) c' r') (fun _ => [])).2).1 :=
          ⟨_, List.mergeSort_perm _ _, hκ.symm⟩
        have hsl := slotFlow_lab c r (img (pl.kidSites (.word c0 s m sh) 0))
          (tgt (pl.kidSites (.word c0 s m sh) 0) y.1.2.1 (plusAt 0))
          (tgt (pl.kidSites (.word c0 s m sh) 0) y.1.2.2 (plusAt 0))
          (fun c' r' => flC plusAt val κ (toL y.2) c' r') (fun _ => [])
          (fun c' r' => flC_lab plusAt val κ _ c' r')
        refine ⟨π, hπ, _, _, hF, ?_, ?_⟩
        · exact slot_sound c r _ _ _ _ _ _ (fun c r => flC_lab plusAt val κ _ c r)
            (fun c r => ⟨κ, rfl⟩) _ rfl
        · rw [← hsl]
          exact spine_sound _ _ (fun k c r F => SRel plusAt val (f k) c r F)
            (fun k c r => gSlot_lab plusAt val κ (f k) c r)
            (fun k c r => gSlot_rel plusAt val κ (f k) c r) π c _
      · simp only [wf]; ring
  | shell σ c0 κ0 p n nums cs ihp ihcs =>
      intro c r F
      have e : labelingsC pl (.shell σ c0 κ0 p n nums cs) =
          (slotL (pl.kidSites (.shell σ c0 κ0 p n nums cs) 0) (labelingsC pl p)).flatMap fun y =>
            (choices n fun k => slotL (pl.kidSites (.shell σ c0 κ0 p n nums cs) (k.val + 1))
              (labelingsC pl (cs k))).map fun f =>
              CLEx.shell σ c0 κ0 (pl.kidSites (.shell σ c0 κ0 p n nums cs) 0) y.1.2.1 y.1.2.2
                y.2 n nums (fun k => (f k).1.1) (fun k => (f k).1.2.1) (fun k => (f k).1.2.2)
                (fun k => (f k).2) := by
        simp only [labelingsC, slotL, List.flatMap_assoc, List.flatMap_map]
      rw [e]
      refine (word_abs_rel plusAt val c r F
        (slotL (pl.kidSites (.shell σ c0 κ0 p n nums cs) 0) (labelingsC pl p))
        (fun y c r X => slotRel c r (∅ : Finset ℤ) (tgt (∅ : Finset (Fin L)) 0 (plusAt 0))
          (tgt (∅ : Finset (Fin L)) 0 (plusAt 0))
          (Ex plusAt val (CLEx.un (.shell σ c0 κ0 0 (fun k => k.elim0))
            (pl.kidSites (.shell σ c0 κ0 p n nums cs) 0) y.1.2.1 y.1.2.2 y.2)) X)
        (wf pl p) ?_ (fun _ _ _ _ h => slotRel_length h)
        (fun k => slotL (pl.kidSites (.shell σ c0 κ0 p n nums cs) (k.val + 1)) (labelingsC pl (cs k)))
        (fun k x c r F => SRel plusAt val x c r F) (fun k x => aSlot c x)
        (fun k => wf pl (cs k)) (fun k x c r F h => slotRel_length h)
        (fun k c r F => SRel_count plusAt val _ _ _ (ihcs k) c r F) _ ?_).trans
        (le_of_eq ?_)
      · intro c r X
        refine (List.countP_mono_left ?_).trans
          (un_slot_count plusAt val (.shell σ c0 κ0 0 (fun k => k.elim0))
            (pl.kidSites (.shell σ c0 κ0 p n nums cs) 0) (labelingsC pl p) _ ihp c r (innerOf X))
        intro y _ h
        exact decide_eq_true (slot_empty_rel _ _ _ _ _ _ (of_decide_eq_true h))
      · intro y f h
        obtain ⟨κ, hκ⟩ := h
        obtain ⟨π, hπ, hF⟩ : ∃ π : List (Fin n), π.Perm (List.finRange n) ∧
            F = (slotFlow c r (img (∅ : Finset (Fin L))) (tgt (∅ : Finset (Fin L)) 0 (plusAt 0))
              (tgt (∅ : Finset (Fin L)) 0 (plusAt 0))
              (fun c' r' => flC plusAt val κ (.un (.shell σ c0 κ0 0 (fun k => k.elim0))
                (pl.kidSites (.shell σ c0 κ0 p n nums cs) 0) y.1.2.1 y.1.2.2 (toL y.2)) c' r')
              (fun _ => [])).1 ++
              (spine (fun k c r => gSlot plusAt val κ (f k) c r) (fun k => aSlot c (f k)) π c
                (slotFlow c r (img (∅ : Finset (Fin L))) (tgt (∅ : Finset (Fin L)) 0 (plusAt 0))
                  (tgt (∅ : Finset (Fin L)) 0 (plusAt 0))
                  (fun c' r' => flC plusAt val κ (.un (.shell σ c0 κ0 0 (fun k => k.elim0))
                    (pl.kidSites (.shell σ c0 κ0 p n nums cs) 0) y.1.2.1 y.1.2.2 (toL y.2)) c' r')
                  (fun _ => [])).2).1 :=
          ⟨_, List.mergeSort_perm _ _, hκ.symm⟩
        have hsl := slotFlow_lab c r (img (∅ : Finset (Fin L))) (tgt (∅ : Finset (Fin L)) 0 (plusAt 0))
          (tgt (∅ : Finset (Fin L)) 0 (plusAt 0))
          (fun c' r' => flC plusAt val κ (.un (.shell σ c0 κ0 0 (fun k => k.elim0))
            (pl.kidSites (.shell σ c0 κ0 p n nums cs) 0) y.1.2.1 y.1.2.2 (toL y.2)) c' r')
          (fun _ => [])
          (fun c' r' => flC_lab plusAt val κ _ c' r')
        refine ⟨π, hπ, _, _, hF, ?_, ?_⟩
        · exact slot_sound c r _ _ _ _ _ _ (fun c r => flC_lab plusAt val κ _ c r)
            (fun c r => ⟨κ, rfl⟩) _ rfl
        · rw [← hsl]
          exact spine_sound _ _ (fun k c r F => SRel plusAt val (f k) c r F)
            (fun k c r => gSlot_lab plusAt val κ (f k) c r)
            (fun k c r => gSlot_rel plusAt val κ (f k) c r) π c _
      · simp only [wf]; ring

theorem symW_toL (pl : PlanC L) (e : CEx L) :
    ∀ τ ∈ labelingsC pl e, QPBXY.symW (toL τ) = ((wf pl e : ℕ) : ℝ)⁻¹ := by
  induction e with
  | tex e => intro τ hτ; simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; simp [wf, toL, QPBXY.symW]
  | leaf k X => intro τ hτ; simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; simp [wf, toL, QPBXY.symW]
  | res lg e n sh D => intro τ hτ; simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; simp [wf, toL, QPBXY.symW]
  | pinch e ih =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, b, hb, rfl⟩ := hτ
      simpa [toL, QPBXY.symW, wf] using ih b hb
  | offd e ih =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, b, hb, rfl⟩ := hτ
      simpa [toL, QPBXY.symW, wf] using ih b hb
  | conj T e ih =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, b, hb, rfl⟩ := hτ
      simpa [toL, QPBXY.symW, wf] using ih b hb
  | note m e ih =>
      intro τ hτ
      by_cases hc : pl.cut m = true
      · simp only [labelingsC, hc, ↓reduceIte, List.mem_singleton] at hτ
        subst hτ
        simp [wf, hc, toL, QPBXY.symW]
      · simp only [labelingsC, hc, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_map] at hτ
        obtain ⟨w, -, b, hb, rfl⟩ := hτ
        simpa [toL, QPBXY.symW, wf, hc] using ih b hb
  | word c0 s m sh ihs ihsh =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := hτ
      have hk : ∀ k, QPBXY.symW (toL (f k).2) = ((wf pl (sh k) : ℕ) : ℝ)⁻¹ := by
        intro k
        have hk := mem_choices_iff hf k
        simp only [List.mem_flatMap, List.mem_map] at hk
        obtain ⟨w, -, b, hb, hfk⟩ := hk
        rw [← hfk]
        exact ihsh k b hb
      simp only [toL, QPBXY.symW, hk, ihs a0 ha0, wf, Nat.cast_mul, Nat.cast_prod, mul_inv,
        Finset.prod_inv_distrib]
  | shell σ c0 κ0 p n nums cs ihp ihcs =>
      intro τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := hτ
      have hk : ∀ k, QPBXY.symW (toL (f k).2) = ((wf pl (cs k) : ℕ) : ℝ)⁻¹ := by
        intro k
        have hk := mem_choices_iff hf k
        simp only [List.mem_flatMap, List.mem_map] at hk
        obtain ⟨w, -, b, hb, hfk⟩ := hk
        rw [← hfk]
        exact ihcs k b hb
      simp only [toL, QPBXY.symW, hk, ihp a0 ha0, wf, Nat.cast_mul, Nat.cast_prod, mul_inv,
        Finset.prod_inv_distrib]

end MainRel

/-! ## FIBERSYM -/

section Final
open QPBXTC CLEx QPBXW3
variable {F : QPRun.RuleFam} {γ : ℝ}

/-- **FIBERSYM for every rule over `CLEx`** (no hypothesis): the symmetry weights of one fiber sum
to at most `1`. All labeled terms of the shell are labelings of one `CEx` root, so `symW ∘ toL`
is the constant `1/wf` (the product of the factorials of the words and carrier words); the
code's flow determines the labels up to the ordering of the colleague slots of every word
(`fl_count_rel`), whatever the per-term selection `keep` is. -/
theorem fiberSym (Y : YRuleC F γ) : FiberSymStmtC Y := by
  intro L ω j i t _ T hT
  obtain ⟨τ0, hτ0, hc0⟩ := mem_codesC (toLExpC Y) L ω j i t hT
  set pl := stdPlanC (Y.cut L ω j i t) with hpl
  set root := texShellAtC F γ ω L j i t with hroot
  set q : ℤ := CD.lo (QPT2Cover.key F γ ω L j i) + 1 with hq
  set F0 : List Flow := (flC (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
    (fun σ _ => Y.keep L ω j i t τ0 σ) (toL τ0) q (fun _ => false)).1 with hF0
  have hflow : ∀ τ : CLEx L, (toLExpC Y).code L ω j i t τ = T →
      Ex (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) τ q (fun _ => false) F0 := by
    intro τ hτ
    have h := congrArg QPT2Code.Term.flow (hτ.trans hc0.symm)
    simp only [toLExpC, QPBXW3.toTermC, Flow.node.injEq, true_and, and_true] at h
    exact ⟨fun σ _ => Y.keep L ω j i t τ σ, h⟩
  set lst := (ltsC (toLExpC Y) L ω j i t).filter
    (fun τ => decide ((toLExpC Y).code L ω j i t τ = T)) with hlst
  have hlen : lst.length ≤ wf pl root := by
    calc lst.length = (ltsC (toLExpC Y) L ω j i t).countP
          (fun τ => decide ((toLExpC Y).code L ω j i t τ = T)) :=
          (List.countP_eq_length_filter).symm
      _ ≤ (labelingsC pl root).countP (fun τ => decide ((toLExpC Y).code L ω j i t τ = T)) :=
          List.Sublist.countP_le (List.filter_sublist)
      _ ≤ (labelingsC pl root).countP (fun τ => decide (Ex (plusRun F γ ω L)
          (QPT2RL.actRow F γ L ω) τ q (fun _ => false) F0)) := by
          apply List.countP_mono_left
          intro τ _ h
          exact decide_eq_true (hflow τ (of_decide_eq_true h))
      _ ≤ wf pl root := fl_count_rel _ _ pl root q _ F0
  have hsym : ∀ τ ∈ lst, QPBXY.symW (toL τ) = ((wf pl root : ℕ) : ℝ)⁻¹ := by
    intro τ hτ
    have h1 := (List.mem_filter.mp hτ).1
    have h2 := (List.mem_filter.mp h1).1
    exact symW_toL pl root τ h2
  rw [List.map_congr_left hsym, List.map_const', List.sum_replicate, nsmul_eq_mul]
  by_cases hw : ((wf pl root : ℕ) : ℝ) = 0
  · simp [hw]
  · have hle : (lst.length : ℝ) ≤ ((wf pl root : ℕ) : ℝ) := by exact_mod_cast hlen
    have hpos : 0 < ((wf pl root : ℕ) : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hw)
    calc (lst.length : ℝ) * ((wf pl root : ℕ) : ℝ)⁻¹
        ≤ ((wf pl root : ℕ) : ℝ) * ((wf pl root : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpos.le)
      _ = 1 := mul_inv_cancel₀ hw

end Final

section F3
variable (P : DisorderLaw) (q : QXFinal3.Par)

/-- **FIBERSYM at `YRuleF3C`** (the range condition is not needed). -/
theorem fiberSym_F3 (γ : ℝ) (_hγ : (QXFinal3.F3 P q).InRange γ) :
    QPBXTC.FiberSymStmtC (QPBXTC.YRuleF3C P q γ) :=
  fiberSym _

/-- **FIBERSYM at the corrected rule `YRuleF3CG`**. -/
theorem fiberSym_F3G (γ : ℝ) :
    QPBXTC.FiberSymStmtC (QPBXTCStop.YRuleF3CG P q γ) :=
  fiberSym _

end F3

end QPBXTCFiber
