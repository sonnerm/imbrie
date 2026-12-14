import imbrie.QREBAnc
import imbrie.QPCodexShellAddress

/-! # QREBAncB · W2-B: reordering a spine along a contact-respecting permutation

Proof of the frozen `QREBAnc.SpineReorderStmt` (`QREB_W2_workorder.md`, W2-B). New file only.

Route: induction on `l`. The head `k` of `l` sits in `l' = u ++ k :: v`; every element of `u` is
before `k` in `l'` and after it in `l`, hence out of contact with `k`, so the step of `k`
commutes with every step of `u`. -/

set_option autoImplicit false
open QPCodex.ShellAddress
open scoped List

namespace QREBAnc

section SpineB

variable {m : ℕ}

/-- The running label after visiting `u` in order. -/
def labB (fac : Fin m → ℤ → (ℤ → Bool) → Pass) (a : Fin m → ℤ) (r : ℤ → Bool)
    (u : List (Fin m)) : ℤ → Bool :=
  u.foldl (fun r k => (fac k (a k) r).2.2) r

@[simp] theorem labB_nil (fac : Fin m → ℤ → (ℤ → Bool) → Pass) (a : Fin m → ℤ) (r : ℤ → Bool) :
    labB fac a r [] = r := rfl

@[simp] theorem labB_cons (fac : Fin m → ℤ → (ℤ → Bool) → Pass) (a : Fin m → ℤ) (r : ℤ → Bool)
    (k : Fin m) (u : List (Fin m)) :
    labB fac a r (k :: u) = labB fac a (fac k (a k) r).2.2 u := rfl

theorem labB_append (fac : Fin m → ℤ → (ℤ → Bool) → Pass) (a : Fin m → ℤ) (r : ℤ → Bool)
    (u w : List (Fin m)) : labB fac a r (u ++ w) = labB fac a (labB fac a r u) w := by
  unfold labB; rw [List.foldl_append]

theorem spineFac_cons (fac : Fin m → ℤ → (ℤ → Bool) → Pass) (a : Fin m → ℤ) (k : Fin m)
    (ks : List (Fin m)) (r : ℤ → Bool) :
    spineFac fac a (k :: ks) r =
      (k, (fac k (a k) r).1, (fac k (a k) r).2.1) :: spineFac fac a ks (fac k (a k) r).2.2 := rfl

theorem spineFac_append (fac : Fin m → ℤ → (ℤ → Bool) → Pass) (a : Fin m → ℤ)
    (u w : List (Fin m)) :
    ∀ r, spineFac fac a (u ++ w) r = spineFac fac a u r ++ spineFac fac a w (labB fac a r u) := by
  induction u with
  | nil => intro r; rfl
  | cons k u ih => intro r; simp only [List.cons_append, spineFac_cons, ih, labB_cons]

theorem spineO_lab (fac : Fin m → ℤ → (ℤ → Bool) → Pass) (a : Fin m → ℤ) (u : List (Fin m)) :
    ∀ p r, (QPBXLab.spineO fac a u p r).2.2 = labB fac a r u := by
  induction u with
  | nil => intro p r; rfl
  | cons k u ih => intro p r; simp only [QPBXLab.spineO, labB_cons, ih]

variable {fac : Fin m → ℤ → (ℤ → Bool) → Pass} {R : Fin m → Finset ℤ} {a : Fin m → ℤ}

theorem lab_unchanged (hl : FacLocal fac R) (x : ℤ) (u : List (Fin m)) :
    (∀ j ∈ u, x ∉ R j) → ∀ r, labB fac a r u x = r x := by
  induction u with
  | nil => intro _ r; rfl
  | cons j u ih =>
    intro h r
    simp only [labB_cons]
    rw [ih (fun i hi => h i (List.mem_cons_of_mem _ hi)), hl.2 j (a j) r x (h j (by simp))]

theorem step_comm (hl : FacLocal fac R) (j k : Fin m) (hd : ∀ x ∈ R j, x ∉ R k) (r : ℤ → Bool) :
    (fac j (a j) (fac k (a k) r).2.2).2.2 = (fac k (a k) (fac j (a j) r).2.2).2.2 := by
  funext x
  have h1 : ∀ x ∈ R j, (fac k (a k) r).2.2 x = r x := fun x hx => hl.2 k (a k) r x (hd x hx)
  have h2 : ∀ x ∈ R k, (fac j (a j) r).2.2 x = r x := fun x hx =>
    hl.2 j (a j) r x (fun hj => hd x hj hx)
  have e1 := (hl.1 j (a j) _ _ h1).2.2 x
  have e2 := (hl.1 k (a k) _ _ h2).2.2 x
  have c1 : (fac j (a j) r).2.2 x = r x ∨ x ∈ R j := by
    by_cases hx : x ∈ R j
    · exact Or.inr hx
    · exact Or.inl (hl.2 j (a j) r x hx)
  generalize (fac j (a j) (fac k (a k) r).2.2).2.2 x = sj at *
  generalize (fac k (a k) (fac j (a j) r).2.2).2.2 x = sk at *
  generalize (fac j (a j) r).2.2 x = A at *
  generalize (fac k (a k) r).2.2 x = B at *
  generalize r x = C at *
  clear c1
  revert sj sk A B C
  decide

theorem lab_comm (hl : FacLocal fac R) (k : Fin m) (u : List (Fin m))
    (hd : ∀ j ∈ u, ∀ x ∈ R j, x ∉ R k) :
    ∀ r, labB fac a (fac k (a k) r).2.2 u = (fac k (a k) (labB fac a r u)).2.2 := by
  induction u with
  | nil => intro r; rfl
  | cons j u ih =>
    intro r
    simp only [labB_cons]
    rw [step_comm hl j k (hd j (by simp))]
    exact ih (fun i hi => hd i (List.mem_cons_of_mem _ hi)) _

theorem spineFac_shift (hl : FacLocal fac R) (k : Fin m) (u : List (Fin m))
    (hd : ∀ j ∈ u, ∀ x ∈ R j, x ∉ R k) :
    ∀ r, spineFac fac a u (fac k (a k) r).2.2 = spineFac fac a u r := by
  induction u with
  | nil => intro r; rfl
  | cons j u ih =>
    intro r
    have h1 : ∀ x ∈ R j, (fac k (a k) r).2.2 x = r x := fun x hx =>
      hl.2 k (a k) r x (hd j (by simp) x hx)
    have e := hl.1 j (a j) _ _ h1
    simp only [spineFac_cons]
    rw [e.1, e.2.1, step_comm hl j k (hd j (by simp)) r]
    rw [ih (fun i hi => hd i (List.mem_cons_of_mem _ hi))]


theorem idx_mid (u v : List (Fin m)) (k : Fin m) (x : Fin m)
    (hx : x ≠ k) :
    (u ++ k :: v).idxOf x = (u ++ v).idxOf x + (if x ∈ u then 0 else 1) := by
  by_cases h : x ∈ u
  · rw [List.idxOf_append, List.idxOf_append]
    simp only [h, ↓reduceIte, Nat.add_zero]
  · have hxk : (k == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hx)
    rw [List.idxOf_append, List.idxOf_append, List.idxOf_cons, hxk]
    simp only [h, ite_false, Bool.false_eq_true]
    omega


theorem spineReorder_aux (fac fac' : Fin m → ℤ → (ℤ → Bool) → Pass) (R : Fin m → Finset ℤ)
    (a : Fin m → ℤ) (hl' : FacLocal fac' R)
    (hs : ∀ j c r, (fac j c r).2.2 = (fac' j c r).2.2) :
    ∀ (l l' : List (Fin m)) (r : ℤ → Bool), l.Nodup → l.Perm l' →
    (∀ x ∈ l, ∀ y ∈ l, x ≠ y → (R x ∩ R y).Nonempty →
      (l.idxOf x < l.idxOf y ↔ l'.idxOf x < l'.idxOf y)) →
    ∃ ρ : Fin m → (ℤ → Bool),
      spineFac fac a l r = l.map (fun k => (k, (fac k (a k) (ρ k)).1, (fac k (a k) (ρ k)).2.1)) ∧
      (spineFac fac' a l' r).Perm
        (l.map fun k => (k, (fac' k (a k) (ρ k)).1, (fac' k (a k) (ρ k)).2.1)) ∧
      labB fac a r l = labB fac' a r l' := by
  intro l
  induction l with
  | nil =>
    intro l' r _ hp _
    have : l' = [] := (List.Perm.eq_nil hp.symm)
    subst this
    exact ⟨fun _ => r, rfl, List.Perm.refl _, rfl⟩
  | cons k ks ih =>
    intro l' r hnd hp hc
    have hk : k ∈ l' := hp.subset (by simp)
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hk
    have hnd' : (u ++ k :: v).Nodup := hp.nodup_iff.mp hnd
    have hkks : k ∉ ks := (List.nodup_cons.mp hnd).1
    have hks : ks.Nodup := (List.nodup_cons.mp hnd).2
    have hku : k ∉ u := fun h => by
      have := List.nodup_append.mp hnd'
      exact this.2.2 k h k (by simp) rfl
    have hkv : k ∉ v := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
    have hp2 : ks.Perm (u ++ v) := by
      have h1 : (k :: ks).Perm (k :: (u ++ v)) := hp.trans List.perm_middle
      exact List.Perm.cons_inv h1
    have hmemks : ∀ x, x ∈ ks ↔ x ∈ u ++ v := fun x => hp2.mem_iff
    have hjk : ∀ j ∈ u, ∀ x ∈ R j, x ∉ R k := by
      intro j hj x hxj hxk
      have hjks : j ∈ ks := (hmemks j).2 (List.mem_append_left _ hj)
      have hjk' : k ≠ j := fun h => hku (h ▸ hj)
      have := hc k (by simp) j (by simp [hjks]) hjk' ⟨x, Finset.mem_inter.mpr ⟨hxk, hxj⟩⟩
      have e1 : (k :: ks).idxOf k = 0 := by simp
      have e2 : (u ++ k :: v).idxOf k = u.length := by
        rw [List.idxOf_append]; simp [hku]
      have e3 : (u ++ k :: v).idxOf j < u.length := by
        rw [List.idxOf_append]; simp only [hj, ↓reduceIte]; exact List.idxOf_lt_length_of_mem hj
      have e4 : 0 < (k :: ks).idxOf j := by
        rw [List.idxOf_cons, beq_eq_false_iff_ne.mpr hjk']; simp
      rw [e1, e2] at this
      have := this.mp e4
      omega
    have hr1 : (fac' k (a k) r).2.2 = (fac k (a k) r).2.2 := (hs k (a k) r).symm
    have hbd : ∀ x, x ∈ u → (u ++ v).idxOf x < u.length := fun x hx => by
      rw [List.idxOf_append]; simp only [hx, ↓reduceIte]; exact List.idxOf_lt_length_of_mem hx
    have hbd' : ∀ x, x ∉ u → u.length ≤ (u ++ v).idxOf x := fun x hx => by
      rw [List.idxOf_append]; simp only [hx, ↓reduceIte]; omega
    have hc' : ∀ x ∈ ks, ∀ y ∈ ks, x ≠ y → (R x ∩ R y).Nonempty →
        (ks.idxOf x < ks.idxOf y ↔ (u ++ v).idxOf x < (u ++ v).idxOf y) := by
      intro x hx y hy hxy hne
      have hxk : x ≠ k := fun h => hkks (h ▸ hx)
      have hyk : y ≠ k := fun h => hkks (h ▸ hy)
      have := hc x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy hne
      rw [idx_mid u v k x hxk, idx_mid u v k y hyk, List.idxOf_cons, List.idxOf_cons,
        beq_eq_false_iff_ne.mpr (Ne.symm hxk), beq_eq_false_iff_ne.mpr (Ne.symm hyk)] at this
      by_cases hxu : x ∈ u <;> by_cases hyu : y ∈ u
      · have b1 := hbd x hxu
        have b2 := hbd y hyu
        simp only [hxu, hyu, ↓reduceIte, Nat.add_zero, Bool.false_eq_true, Nat.add_lt_add_iff_right] at this
        exact this
      · have b1 := hbd x hxu
        have b2 := hbd' y hyu
        simp only [hxu, hyu, ↓reduceIte, Nat.add_zero, Bool.false_eq_true, Nat.add_lt_add_iff_right] at this
        constructor <;> intro _ <;> omega
      · have b1 := hbd' x hxu
        have b2 := hbd y hyu
        simp only [hxu, hyu, ↓reduceIte, Nat.add_zero, Bool.false_eq_true, Nat.add_lt_add_iff_right] at this
        constructor <;> intro _ <;> omega
      · have b1 := hbd' x hxu
        have b2 := hbd' y hyu
        simp only [hxu, hyu, ↓reduceIte, Bool.false_eq_true, Nat.add_lt_add_iff_right] at this
        omega
    obtain ⟨ρ0, h1, h2, h3⟩ := ih (u ++ v) ((fac k (a k) r).2.2) hks hp2 hc'
    have hmapc : ∀ (F : Fin m → (ℤ → Bool) → Pass) (ρ : Fin m → (ℤ → Bool)),
        (k :: ks).map (fun j => (j, (F j (if j = k then r else ρ j)).1,
          (F j (if j = k then r else ρ j)).2.1)) =
        (k, (F k r).1, (F k r).2.1) :: ks.map (fun j => (j, (F j (ρ j)).1, (F j (ρ j)).2.1)) := by
      intro F ρ
      rw [List.map_cons]
      congr 1
      · simp
      · apply List.map_congr_left
        intro j hj
        have : j ≠ k := fun h => hkks (h ▸ hj)
        simp [this]
    have hY := lab_comm (a := a) hl' k u hjk r
    refine ⟨fun j => if j = k then r else ρ0 j, ?_, ?_, ?_⟩
    · have := hmapc (fun j r => fac j (a j) r) ρ0
      rw [this, spineFac_cons, h1]
    · have := hmapc (fun j r => fac' j (a j) r) ρ0
      rw [this]
      have hq : ∀ x ∈ R k, labB fac' a r u x = r x := fun x hx =>
        lab_unchanged hl' x u (fun j hj hxj => hjk j hj x hxj hx) r
      have e := hl'.1 k (a k) _ _ hq
      have hX := spineFac_shift (a := a) hl' k u hjk r
      have hE : spineFac fac' a (u ++ v) ((fac k (a k) r).2.2) =
          spineFac fac' a u r ++ spineFac fac' a v ((fac' k (a k) (labB fac' a r u)).2.2) := by
        rw [spineFac_append, ← hr1, hX, hY]
      calc (spineFac fac' a (u ++ k :: v) r)
          = spineFac fac' a u r ++ ((k, (fac' k (a k) (labB fac' a r u)).1,
              (fac' k (a k) (labB fac' a r u)).2.1) ::
              spineFac fac' a v ((fac' k (a k) (labB fac' a r u)).2.2)) := by
            rw [spineFac_append]; rfl
        _ = spineFac fac' a u r ++ ((k, (fac' k (a k) r).1, (fac' k (a k) r).2.1) ::
              spineFac fac' a v ((fac' k (a k) (labB fac' a r u)).2.2)) := by
            rw [e.1, e.2.1]
        _ ~ (k, (fac' k (a k) r).1, (fac' k (a k) r).2.1) ::
              (spineFac fac' a u r ++ spineFac fac' a v ((fac' k (a k) (labB fac' a r u)).2.2)) :=
            List.perm_middle
        _ = (k, (fac' k (a k) r).1, (fac' k (a k) r).2.1) ::
              spineFac fac' a (u ++ v) ((fac k (a k) r).2.2) := by rw [hE]
        _ ~ _ := List.Perm.cons _ h2
    · rw [labB_cons, h3, labB_append, labB_append, labB_cons, ← hr1, hY]

end SpineB

/-- **W2-B**: reordering a spine along a contact-respecting permutation. -/
theorem spineReorder : SpineReorderStmt := by
  intro m fac fac' R a l l' r _ hl' hs hnd hp hc
  obtain ⟨ρ, h1, h2, h3⟩ := spineReorder_aux fac fac' R a hl' hs l l' r hnd hp hc
  refine ⟨ρ, h1, h2, fun p p' => ?_⟩
  rw [spineO_lab, spineO_lab]
  exact h3

end QREBAnc
