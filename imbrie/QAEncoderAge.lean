import imbrie.QAEncoderLocate

/-! # Comparing shell clocks on a single address path

A birth is available at an address if some connector at or above that
address belongs to a shell that is no newer than the birth. Availability
persists with descent. Neither unary wrappers nor words consume any birth.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace QAEncoder.Age
open Launch
variable {L : ℕ} {τ : QPBXTC.CLEx L} {p q : Path} {k s : ℕ}

def owner (τ : QPBXTC.CLEx L) (p : Path) : Option ℕ :=
  match atC τ p with
  | some (.shell σ ..) => some σ.clock
  | _ => none

def Before (τ : QPBXTC.CLEx L) (q : Path) (s : ℕ) : Prop :=
  ∃ r i k, r ++ [i+1] <+: q ∧ owner τ r = some k ∧ k ≤ s

def High (τ : QPBXTC.CLEx L) (p : Path) (k : ℕ) : Prop :=
  ∀ r i s, r ++ [i+1] <+: p → owner τ r = some s → k ≤ s

theorem Before.down (h : Before τ p s) (hp : p <+: q) : Before τ q s := by
  obtain ⟨r,i,k,hr,ho,hk⟩ := h
  exact ⟨r,i,k,hr.trans hp,ho,hk⟩

theorem Before.mono (h : Before τ p k) (hk : k ≤ s) : Before τ p s := by
  obtain ⟨r,i,t,hr,ho,ht⟩ := h
  exact ⟨r,i,t,hr,ho,ht.trans hk⟩

theorem High.mono (h : High τ p k) (hs : s ≤ k) : High τ p s :=
  fun r i t hr ho => hs.trans (h r i t hr ho)

theorem High.excludes (h : High τ p (s+1)) (hp : q <+: p) : ¬ Before τ q s := by
  intro he
  obtain ⟨r,i,t,hr,ho,ht⟩ := he.down hp
  exact Nat.not_succ_le_self s ((h r i t hr ho).trans ht)

theorem root (τ : QPBXTC.CLEx L) (k : ℕ) : High τ [] k := by
  intro r i s h _
  have := h.length_le
  simp at this

theorem High.extend (h : High τ p k) (j : ℕ)
    (hj : ∀ i s, j = i+1 → owner τ p = some s → k ≤ s) :
    High τ (p ++ [j]) k := by
  intro r i s hr ho
  by_cases hl : (r ++ [i+1]).length ≤ p.length
  · exact h r i s (List.prefix_of_prefix_length_le hr (List.prefix_append _ _) hl) ho
  have he := hr.eq_of_length (by
    have := hr.length_le
    simp only [List.length_append,List.length_singleton] at *
    omega)
  have hx : r = p ∧ i+1 = j := by simpa using he
  rw [hx.1] at ho
  exact hj i s hx.2.symm ho

theorem High.zero (h : High τ p k) : High τ (p ++ [0]) k :=
  h.extend 0 (fun _ _ hh => by cases hh)

theorem High.restrict (h : High τ p k) (j : ℕ) (hh : owner τ p = none) :
    High τ (p ++ [j]) k :=
  h.extend j (fun _ _ _ hv => (by rw [hh] at hv; cases hv))

theorem High.principal (h : High τ p k) : High τ (p ++ [0,0]) k := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h.zero.zero

theorem High.own (h : High τ p k) (hh : owner τ p = some k) (i : ℕ) :
    High τ (p ++ [i+1]) k ∧ Before τ (p ++ [i+1]) k := by
  refine ⟨h.extend _ (fun _ _ _ he => (Option.some.inj (hh.symm.trans he)).le),?_⟩
  exact ⟨p,i,k,List.prefix_refl _,hh,le_rfl⟩

end QAEncoder.Age
