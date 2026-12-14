import imbrie.I1RLDefs

/-! # I1RLStepAux · tools for the strong step of Lemma RL (stage RL-4, one strong step)

Round `i1c`, worker Z5. Log `I1RL_log.md` §RL-4.

* `sumDom`, `nestDom`: equivalences of domains of a sum and of a subtype of a subtype, built from an
  equivalence of the domains of the summands (they compute by `rfl`).
* `idxEquiv`: for two lists with the same `q`-filter, the indices whose entry satisfies `q` correspond, entry
  by entry (`idxEquiv_get`); by fibres and counting (`Fin.card_filter_univ_eq_vector_get_eq_count`).
* Rebooking under agreement of cells: `physMeet_agree` (the sites of the new cells meeting a set inside `K`
  are the same for two partitions with the same cells inside `K`), `cell_agree`.
* `NearK`, `exists_tab_iff`: a commit is near `K` if its guard meets `K`; a property of commits that forces
  nearness holds for some commit of `bs` iff for some commit of `bs'`, when the near commits are the same.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RLStepAux

open PX PX.RS PX.FH I1RLDefs

variable {L : ℕ}

/-! ## Equivalences of domains -/

/-- An equivalence of the domains of a sum, from equivalences of the domains of the summands. -/
def sumDom {A B A' B' : Type} {p : A ⊕ B → Prop} {p' : A' ⊕ B' → Prop}
    (eA : {a // p (.inl a)} ≃ {a' // p' (.inl a')}) (eB : {b // p (.inr b)} ≃ {b' // p' (.inr b')}) :
    {c // p c} ≃ {c' // p' c'} :=
  Equiv.subtypeSum.trans ((Equiv.sumCongr eA eB).trans Equiv.subtypeSum.symm)

/-- An equivalence of the domains `{a : {j // A j} // V a}`, from an equivalence of larger domains. -/
def nestDom {α α' : Type} {D : α → Prop} {D' : α' → Prop} (e0 : {j // D j} ≃ {j' // D' j'})
    {A : α → Prop} {A' : α' → Prop} {V : {j // A j} → Prop} {V' : {j' // A' j'} → Prop}
    (hV : ∀ j (h : A j), V ⟨j, h⟩ → D j) (hV' : ∀ j' (h : A' j'), V' ⟨j', h⟩ → D' j')
    (hiff : ∀ j : {j // D j}, (∃ h : A j.1, V ⟨j.1, h⟩) ↔ (∃ h : A' (e0 j).1, V' ⟨(e0 j).1, h⟩)) :
    {a : {j // A j} // V a} ≃ {a' : {j' // A' j'} // V' a'} :=
  (Equiv.subtypeSubtypeEquivSubtypeExists A V).trans
    ((restrictEquiv e0 (U := fun j => ∃ h : A j, V ⟨j, h⟩) (U' := fun j' => ∃ h : A' j', V' ⟨j', h⟩)
      (fun j ⟨h1, h2⟩ => hV j h1 h2) (fun j' ⟨h1, h2⟩ => hV' j' h1 h2) hiff).trans
      (Equiv.subtypeSubtypeEquivSubtypeExists A' V').symm)

/-! ## Indices of two lists with the same filter -/

section Idx
variable {α : Type} [DecidableEq α]

theorem card_fiber (l : List α) (q : α → Prop) (c : α) :
    Fintype.card {a : {τ : Fin l.length // q (l.get τ)} // l.get a.1 = c} =
      (l.filter (fun c => decide (q c))).count c := by
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun τ => q (l.get τ))
    (fun τ => l.get τ = c))]
  by_cases hq : q c
  · rw [List.count_filter (by exact decide_eq_true hq)]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun τ => l.get τ = c)
      (fun τ => ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩))]
    rw [Fintype.card_subtype]
    exact Fin.card_filter_univ_eq_vector_get_eq_count c ⟨l, rfl⟩
  · rw [List.count_eq_zero_of_not_mem (l := l.filter (fun c => decide (q c)))
      (fun hm => hq (of_decide_eq_true (List.mem_filter.1 hm).2))]
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun τ => hq (τ.2.2 ▸ τ.2.1)⟩

/-- **The indices of `l` and `l'` whose entries satisfy `q` correspond**, entry by entry, when
`l.filter q = l'.filter q`. -/
def idxEquiv {l l' : List α} (q : α → Prop)
    (h : l.filter (fun c => decide (q c)) = l'.filter (fun c => decide (q c))) :
    {τ : Fin l.length // q (l.get τ)} ≃ {τ' : Fin l'.length // q (l'.get τ')} :=
  Equiv.ofFiberEquiv (f := fun τ => l.get τ.1) (g := fun τ' => l'.get τ'.1) fun c =>
    Fintype.equivOfCardEq (by rw [card_fiber, card_fiber, h])

theorem idxEquiv_get {l l' : List α} (q : α → Prop)
    (h : l.filter (fun c => decide (q c)) = l'.filter (fun c => decide (q c)))
    (τ : {τ : Fin l.length // q (l.get τ)}) : l'.get (idxEquiv q h τ).1 = l.get τ.1 :=
  Equiv.ofFiberEquiv_map (f := fun τ : {τ : Fin l.length // q (l.get τ)} => l.get τ.1)
    (g := fun τ' : {τ' : Fin l'.length // q (l'.get τ')} => l'.get τ'.1) _ τ

end Idx

/-! ## Rebooking under agreement of the cells inside `K` -/

theorem mem_phys_meeting (Pt : Partition L) (S : Finset (Fin L)) (i : Fin L) :
    i ∈ Pt.phys (Pt.meeting S) ↔ ∃ s ∈ S, Pt.cellOf s = Pt.cellOf i := by
  rw [Pt.mem_phys]
  unfold Partition.meeting
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs⟩
    rw [Finset.mem_inter] at hs
    exact ⟨s, hs.2, Pt.cellOf_eq hs.1⟩
  · rintro ⟨s, hs, he⟩
    refine ⟨s, Finset.mem_inter.2 ⟨?_, hs⟩⟩
    rw [← he]
    exact Pt.mem_cellOf s

theorem cellsAgree_symm {K : Finset (Fin L)} {P1 P2 : Partition L} {f1 : Fin P1.n → Bool}
    {f2 : Fin P2.n → Bool} (h : CellsAgree K P1 f1 P2 f2) : CellsAgree K P2 f2 P1 f1 :=
  fun S hS b => (h S hS b).symm

/-- A cell of `P1` inside `K` is the cell of the same site in `P2`. -/
theorem cell_agree {K : Finset (Fin L)} {P1 P2 : Partition L} {f1 : Fin P1.n → Bool}
    {f2 : Fin P2.n → Bool} (h : CellsAgree K P1 f1 P2 f2) (s : Fin L) (hs : P1.cell (P1.cellOf s) ⊆ K) :
    P2.cell (P2.cellOf s) = P1.cell (P1.cellOf s) := by
  obtain ⟨c, hc, -⟩ := (h _ hs (f1 (P1.cellOf s))).1 ⟨_, rfl, rfl⟩
  have hsc : s ∈ P2.cell c := by rw [hc]; exact P1.mem_cellOf s
  rw [P2.cellOf_eq hsc, hc]

/-- **Rebooking agrees inside `K`**: the sites of the cells meeting `S` are the same for `P1` and `P2` when
those of `P1` lie in `K`. -/
theorem physMeet_agree {K : Finset (Fin L)} {P1 P2 : Partition L} {f1 : Fin P1.n → Bool}
    {f2 : Fin P2.n → Bool} (h : CellsAgree K P1 f1 P2 f2) {S : Finset (Fin L)}
    (hS : P1.phys (P1.meeting S) ⊆ K) : P2.phys (P2.meeting S) = P1.phys (P1.meeting S) := by
  have hc : ∀ s ∈ S, P2.cell (P2.cellOf s) = P1.cell (P1.cellOf s) := fun s hs =>
    cell_agree h s (fun i hi => hS ((mem_phys_meeting P1 S i).2 ⟨s, hs, (P1.cellOf_eq hi).symm⟩))
  ext i
  rw [mem_phys_meeting, mem_phys_meeting]
  constructor
  · rintro ⟨s, hs, he⟩
    refine ⟨s, hs, ?_⟩
    have h1 : i ∈ P2.cell (P2.cellOf s) := by rw [he]; exact P2.mem_cellOf i
    rw [hc s hs] at h1
    exact (P1.cellOf_eq h1).symm
  · rintro ⟨s, hs, he⟩
    refine ⟨s, hs, ?_⟩
    have h1 : i ∈ P1.cell (P1.cellOf s) := by rw [he]; exact P1.mem_cellOf i
    rw [← hc s hs] at h1
    exact (P2.cellOf_eq h1).symm

theorem physMeet_sub_iff {K : Finset (Fin L)} {P1 P2 : Partition L} {f1 : Fin P1.n → Bool}
    {f2 : Fin P2.n → Bool} (h : CellsAgree K P1 f1 P2 f2) (S : Finset (Fin L)) :
    P1.phys (P1.meeting S) ⊆ K ↔ P2.phys (P2.meeting S) ⊆ K := by
  constructor
  · intro h1; rw [physMeet_agree h h1]; exact h1
  · intro h2; rw [physMeet_agree (cellsAgree_symm h) h2]; exact h2

/-! ## Commits near `K` -/

/-- A commit `(C, B, S)` is **near** `K` if its guard meets `K` (in `Λ`). -/
def NearK (K : Finset (Fin L)) (c : PP.Iv × PP.Iv × PP.Iv) : Prop := (clip L c.2.2 ∩ K).Nonempty

/-- **A property of commits that forces nearness holds for some commit of `bs` iff for some commit of
`bs'`**, when `bs` and `bs'` have the same commits near `K`, in the same order. -/
theorem exists_tab_iff {K : Finset (Fin L)} {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)}
    (hnear : bs.filter (fun c => decide (NearK K c)) = bs'.filter (fun c => decide (NearK K c)))
    (p : PP.Iv × PP.Iv × PP.Iv → Prop)
    (hp : ∀ c ∈ bs, p c → NearK K c ∧ (clip L c.2.1).Nonempty)
    (hp' : ∀ c ∈ bs', p c → NearK K c ∧ (clip L c.2.1).Nonempty) :
    (∃ τ : OTIdx (L := L) bs, p (bs.get τ.1)) ↔ (∃ τ : OTIdx (L := L) bs', p (bs'.get τ.1)) := by
  have one : ∀ l l' : List (PP.Iv × PP.Iv × PP.Iv),
      l.filter (fun c => decide (NearK K c)) = l'.filter (fun c => decide (NearK K c)) →
      (∀ c ∈ l, p c → NearK K c ∧ (clip L c.2.1).Nonempty) →
      (∃ τ : OTIdx (L := L) l, p (l.get τ.1)) → (∃ τ : OTIdx (L := L) l', p (l'.get τ.1)) := by
    intro l l' hl hpl ⟨τ, hτ⟩
    have hmem : l.get τ.1 ∈ l := List.get_mem l τ.1
    obtain ⟨hn, hB⟩ := hpl _ hmem hτ
    have h1 : l.get τ.1 ∈ l.filter (fun c => decide (NearK K c)) :=
      List.mem_filter.2 ⟨hmem, decide_eq_true hn⟩
    rw [hl] at h1
    obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_filter.1 h1).1
    exact ⟨⟨i, by rw [hi]; exact hB⟩, by rw [hi]; exact hτ⟩
  exact ⟨one bs bs' hnear hp, one bs' bs hnear.symm hp'⟩

/-- A filter by a stronger predicate commutes with the near filter. -/
theorem filter_of_near {K : Finset (Fin L)} {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)}
    (hnear : bs.filter (fun c => decide (NearK K c)) = bs'.filter (fun c => decide (NearK K c)))
    (q : PP.Iv × PP.Iv × PP.Iv → Prop) (hq : ∀ c ∈ bs, q c → NearK K c)
    (hq' : ∀ c ∈ bs', q c → NearK K c) :
    bs.filter (fun c => decide (q c)) = bs'.filter (fun c => decide (q c)) := by
  have aux : ∀ l : List (PP.Iv × PP.Iv × PP.Iv), (∀ c ∈ l, q c → NearK K c) →
      l.filter (fun c => decide (q c)) =
        (l.filter (fun c => decide (NearK K c))).filter (fun c => decide (q c)) := by
    intro l hl
    rw [List.filter_filter]
    apply List.filter_congr
    intro c hc
    by_cases h : q c
    · simp only [decide_eq_true h, decide_eq_true (hl c hc h), Bool.and_self]
    · simp only [decide_eq_false h, Bool.false_and]
  rw [aux bs hq, aux bs' hq', hnear]

end I1RLStepAux
