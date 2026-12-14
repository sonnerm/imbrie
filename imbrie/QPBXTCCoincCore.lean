import imbrie.QPBXTCLinkF3
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC

/-! # QPBXTCCoincCore · no note is its own crowd note (package C5 TREE-LINK, residuals)

Round QA (2026-12-08), the two residuals `SpineStmt`, `CoincStmt` of C5 TREE-LINK
(`QPBXTCLinkF3`); log `QP_TCCOINC_log.md`.

Both residuals say that a note `m` stamped at a position `q` of the root expression never has a
crowd occurrence `offd (note m _)` at a position `q'` below `q` (for `SpineStmt`, `q = []`: the root's
own stamps). This file isolates that as an intrinsic property of expressions:

* `NC e` (**no self crowd note**): at every stamp `note m e'` of the exposed region of `e`, `m` has no
  occurrence `offd (note m _)` inside `e'` (syntactic: every `offd (note ⋯)`, crowded or not).
* `nc_pair`: under `NC e`, a note occurrence at `q` and an `offd`-occurrence of the same note at `q'`
  with `q <+: q'` are impossible (positions of distinct children are incomparable, `occ_prefix`).
* `occ_spine`: a note of the root spine (`QPBXTCStop.rootSpine`) occurs at `[]`.
* `CK b e` (**crowd clock**): every `offd`-occurrence note of `e` has clock `< b`.
* Inversion lemmas for occurrences in words, shells and lists (`OccS`, `occS_word`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL QPBXM QPBXT QPBXTC QPBXTCLink

namespace QPBXTCCoinc

variable {L : ℕ}

/-! ## 1. The property -/

mutual
/-- **No self crowd note**: at every stamp `note m e'` of the exposed region, `m` has no
`offd`-occurrence in `e'`. -/
inductive NC : CEx L → Prop
  | tex (e : TEx L) : NC (.tex e)
  | leaf (k : LeafKind) (X : Op L) : NC (.leaf k X)
  | pinch {e : CEx L} : NC e → NC (.pinch e)
  | offd {e : CEx L} : NC e → NC (.offd e)
  | res (lg : Bool) (e : CEx L) (n : ℕ) (sh : Fin n → CEx L) (D : Op L) : NC (.res lg e n sh D)
  | conj {T : Op L} {e : CEx L} : NC e → NC (.conj T e)
  | word {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} :
      NC s → NCL (List.ofFn sh) → NC (.word c s n sh)
  | shell {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} :
      NC prin → NCL (List.ofFn cs) → NC (.shell σ c κ0 prin n nums cs)
  | note {m : Note L} {e : CEx L} :
      NC e → (∀ p q, ¬ Occ e p true q m) → NC (.note m e)
/-- `NC` for every element of a list. -/
inductive NCL : List (CEx L) → Prop
  | nil : NCL []
  | cons {e : CEx L} {l : List (CEx L)} : NC e → NCL l → NCL (e :: l)
end

theorem ncl_of_forall : ∀ {l : List (CEx L)}, (∀ e ∈ l, NC e) → NCL l
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (by simp)) (ncl_of_forall fun e he => h e (List.mem_cons_of_mem _ he))

theorem ncl_ofFn {n : ℕ} {f : Fin n → CEx L} (h : ∀ k, NC (f k)) : NCL (List.ofFn f) :=
  ncl_of_forall fun e he => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 he
    exact h k

/-! ## 2. Incomparable positions -/

theorem not_prefix_cross {a x : List ℕ} {i j : ℕ} (hij : i ≠ j) (h1 : a ++ [i] <+: x)
    (h2 : a ++ [j] <+: x) : False := by
  have h3 : a ++ [i] <+: a ++ [j] := List.prefix_of_prefix_length_le h1 h2 (by simp)
  have h4 := h3.eq_of_length (by simp)
  simp at h4
  exact hij h4

theorem not_snoc_prefix {p q : List ℕ} {i : ℕ} (h1 : p ++ [i] <+: q) (h2 : q <+: p) : False := by
  have := (h1.trans h2).length_le
  simp at this

/-! ## 3. The pair lemma -/

/-- **Under `NC`, no note has an `offd`-occurrence below one of its own occurrences.** -/
theorem nc_pair {e : CEx L} {p q q' : List ℕ} {m : Note L} (hN : NC e)
    (h1 : Occ e p false q m) (h2 : Occ e p true q' m) (hpq : q <+: q') : False := by
  have aux : ∀ {e : CEx L} {p : List ℕ} {b : Bool} {q : List ℕ} {m : Note L},
      Occ e p b q m → b = false → NC e → ∀ {q' : List ℕ}, Occ e p true q' m → q <+: q' → False := by
    intro e p b q m h1
    refine @Occ.rec L
      (motive_1 := fun e p b q m _ => b = false → NC e → ∀ {q'}, Occ e p true q' m → q <+: q' → False)
      (motive_2 := fun l p b q m _ => b = false → NCL l → ∀ {q'}, OccG l p true q' m → q <+: q' → False)
      (motive_3 := fun l p b q m _ => b = false → NCL l → ∀ {q'}, OccC l p true q' m → q <+: q' → False)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e p b q m h1
    · intro m e p _ hN q' h2 _
      cases hN with | note _ hn =>
      cases h2 with | note h2 => exact hn _ _ h2
    · intro m e p hb; exact Bool.noConfusion hb
    · intro m e p b q m' h1 ih hb hN q' h2 hpq
      cases hN with | note hN _ =>
      cases h2 with | note h2 => exact ih hb hN h2 hpq
    · intro T e p b q m' h1 ih hb hN q' h2 hpq
      cases hN with | conj hN =>
      cases h2 with | conj h2 => exact ih hb hN h2 hpq
    · intro e p b q m' h1 ih hb hN q' h2 hpq
      cases hN with | pinch hN =>
      cases h2 with | pinch h2 => exact ih hb hN h2 hpq
    · intro e p b q m' h1 ih hb hN q' h2 hpq
      cases hN with | offd hN =>
      cases h2 with
      | crowd => exact not_snoc_prefix (occ_prefix h1) hpq
      | offd h2 => exact ih hb hN h2 hpq
    · intro c s n sh p b q m' h1 ih hb hN q' h2 hpq
      cases hN with | word hS _ =>
      cases h2 with
      | seed h2 => exact ih hb hS h2 hpq
      | gens h2 => exact not_prefix_cross (by decide) ((occ_prefix h1).trans hpq) (occg_prefix h2)
    · intro c s n sh p b q m' h1 ih hb hN q' h2 hpq
      cases hN with | word _ hG =>
      cases h2 with
      | seed h2 => exact not_prefix_cross (by decide) ((occg_prefix h1).trans hpq) (occ_prefix h2)
      | gens h2 => exact ih hb hG h2 hpq
    · intro σ c κ0 prin n nums cs rest p b q m' h1 ih hb hN q' h2 hpq
      cases hN with | cons hE _ =>
      cases hE with | shell hP _ =>
      cases h2 with
      | prin h2 => exact ih hb hP h2 hpq
      | conns h2 => exact not_prefix_cross (by decide) ((occ_prefix h1).trans hpq) (occc_prefix h2)
      | rest h2 => exact not_prefix_cross (by decide) ((occ_prefix h1).trans hpq) (occg_prefix h2)
    · intro σ c κ0 prin n nums cs rest p b q m' h1 ih hb hN q' h2 hpq
      cases hN with | cons hE _ =>
      cases hE with | shell _ hC =>
      cases h2 with
      | prin h2 => exact not_prefix_cross (by decide) ((occc_prefix h1).trans hpq) (occ_prefix h2)
      | conns h2 => exact ih hb hC h2 hpq
      | rest h2 => exact not_prefix_cross (by decide) ((occc_prefix h1).trans hpq) (occg_prefix h2)
    · intro e rest p b q m' h1 ih hb hN q' h2 hpq
      cases hN with | cons _ hR =>
      cases h2 with
      | prin h2 => exact not_prefix_cross (by decide) ((occg_prefix h1).trans hpq) (occ_prefix h2)
      | conns h2 => exact not_prefix_cross (by decide) ((occg_prefix h1).trans hpq) (occc_prefix h2)
      | rest h2 => exact ih hb hR h2 hpq
    · intro e rest p b q m' h1 ih hb hN q' h2 hpq
      cases hN with | cons hE _ =>
      cases h2 with
      | head h2 => exact ih hb hE h2 hpq
      | rest h2 => exact not_prefix_cross (by decide) ((occ_prefix h1).trans hpq) (occc_prefix h2)
    · intro e rest p b q m' h1 ih hb hN q' h2 hpq
      cases hN with | cons _ hR =>
      cases h2 with
      | head h2 => exact not_prefix_cross (by decide) ((occc_prefix h1).trans hpq) (occ_prefix h2)
      | rest h2 => exact ih hb hR h2 hpq
  exact aux h1 rfl hN h2 hpq

/-- **`NC` is a real restriction**: a stamp over its own `offd`-occurrence violates it. -/
theorem not_nc_self (m : Note L) (e : CEx L) : ¬ NC (.note m (.offd (.note m e))) := fun h =>
  nc_pair (p := []) h .here (.note .crowd) (List.prefix_refl _)

/-- **A note of the root spine occurs at `[]`.** -/
theorem occ_spine : ∀ {e : CEx L} {m : Note L}, m ∈ QPBXTCStop.rootSpine e → Occ e [] false [] m
  | .note m' e, m, h => by
    simp only [QPBXTCStop.rootSpine, List.mem_cons] at h
    rcases h with rfl | h
    · exact .here
    · exact .note (occ_spine h)
  | .conj _ e, m, h => .conj (occ_spine h)
  | .tex _, _, h => by simp [QPBXTCStop.rootSpine] at h
  | .leaf _ _, _, h => by simp [QPBXTCStop.rootSpine] at h
  | .pinch _, _, h => by simp [QPBXTCStop.rootSpine] at h
  | .offd _, _, h => by simp [QPBXTCStop.rootSpine] at h
  | .res _ _ _ _ _, _, h => by simp [QPBXTCStop.rootSpine] at h
  | .word _ _ _ _, _, h => by simp [QPBXTCStop.rootSpine] at h
  | .shell _ _ _ _ _ _ _, _, h => by simp [QPBXTCStop.rootSpine] at h

/-- **Under `NC`, an `offd`-occurrence note is not a spine note.** -/
theorem not_spine_of_nc {e : CEx L} (h : NC e) {q : List ℕ} {m : Note L}
    (ho : Occ e [] true q m) : m ∉ QPBXTCStop.rootSpine e := fun hm =>
  nc_pair h (occ_spine hm) ho (List.nil_prefix)

/-! ## 4. Occurrences, positions forgotten -/

/-- An `offd`-occurrence of `m` in `e`, at any base and position. -/
def OccS (e : CEx L) (m : Note L) : Prop := ∃ p q, Occ e p true q m

/-- **Crowd clock**: every `offd`-occurrence note of `e` has clock `< b`. -/
def CK (b : ℕ) (e : CEx L) : Prop := ∀ m, OccS e m → m.k < b

mutual
theorem occG_inv : ∀ {l : List (CEx L)} {p q : List ℕ} {m : Note L}, OccG l p true q m →
    ∃ (σ : SInfo L) (c : ℝ) (κ0 : Config L → Config L → ℝ) (prin : CEx L) (n : ℕ)
      (nums : Fin n → NumD L) (cs : Fin n → CEx L), CEx.shell σ c κ0 prin n nums cs ∈ l ∧
        (OccS prin m ∨ ∃ e ∈ List.ofFn cs, OccS e m)
  | _, _, _, _, .prin (σ := σ) (c := c) (κ0 := κ0) (prin := prin) (nums := nums) (cs := cs) h =>
    ⟨σ, c, κ0, prin, _, nums, cs, List.mem_cons_self .., Or.inl ⟨_, _, h⟩⟩
  | _, _, _, _, .conns (σ := σ) (c := c) (κ0 := κ0) (prin := prin) (nums := nums) (cs := cs) h => by
    obtain ⟨e, he, ho⟩ := occC_inv h
    exact ⟨σ, c, κ0, prin, _, nums, cs, List.mem_cons_self .., Or.inr ⟨e, he, ho⟩⟩
  | _, _, _, _, .rest h => by
    obtain ⟨σ, c, κ0, prin, n, nums, cs, hm, ho⟩ := occG_inv h
    exact ⟨σ, c, κ0, prin, n, nums, cs, List.mem_cons_of_mem _ hm, ho⟩
theorem occC_inv : ∀ {l : List (CEx L)} {p q : List ℕ} {m : Note L}, OccC l p true q m →
    ∃ e ∈ l, OccS e m
  | _, _, _, _, .head h => ⟨_, by simp, _, _, h⟩
  | _, _, _, _, .rest h => by
    obtain ⟨e, he, ho⟩ := occC_inv h
    exact ⟨e, List.mem_cons_of_mem _ he, ho⟩
end

theorem occS_note {M : Note L} {e : CEx L} {m : Note L} (h : OccS (.note M e) m) : OccS e m := by
  obtain ⟨p, q, h⟩ := h
  cases h with
  | note h => exact ⟨_, _, h⟩

theorem occS_conj {T : Op L} {e : CEx L} {m : Note L} (h : OccS (.conj T e) m) : OccS e m := by
  obtain ⟨p, q, h⟩ := h
  cases h with
  | conj h => exact ⟨_, _, h⟩

theorem occS_pinch {e : CEx L} {m : Note L} (h : OccS (.pinch e) m) : OccS e m := by
  obtain ⟨p, q, h⟩ := h
  cases h with
  | pinch h => exact ⟨_, _, h⟩

/-- An `offd`-occurrence in `offd e`: the note of `e` itself (if `e` is stamped) or one in `e`. -/
theorem occS_offd {e : CEx L} {m : Note L} (h : OccS (.offd e) m) :
    (∃ e', e = .note m e') ∨ OccS e m := by
  obtain ⟨p, q, h⟩ := h
  cases h with
  | crowd => exact Or.inl ⟨_, rfl⟩
  | offd h => exact Or.inr ⟨_, _, h⟩

theorem not_occS_res {lg : Bool} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L} {D : Op L} {m : Note L} :
    ¬ OccS (.res lg e n sh D) m := by
  rintro ⟨p, q, h⟩
  cases h

theorem not_occS_leaf {k : LeafKind} {X : Op L} {m : Note L} : ¬ OccS (.leaf k X) m := by
  rintro ⟨p, q, h⟩
  cases h

/-- **Occurrences in a word**: in the seed, or in the principal or a connector of a shell. -/
theorem occS_word {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {m : Note L}
    (h : OccS (.word c s n sh) m) :
    OccS s m ∨ ∃ k : Fin n, ∃ (σ : SInfo L) (c' : ℝ) (κ0 : Config L → Config L → ℝ) (prin : CEx L)
      (n' : ℕ) (nums : Fin n' → NumD L) (cs : Fin n' → CEx L),
        sh k = .shell σ c' κ0 prin n' nums cs ∧ (OccS prin m ∨ ∃ k', OccS (cs k') m) := by
  obtain ⟨p, q, h⟩ := h
  cases h with
  | seed h => exact Or.inl ⟨_, _, h⟩
  | gens h =>
    obtain ⟨σ, c', κ0, prin, n', nums, cs, hm, ho⟩ := occG_inv h
    obtain ⟨k, hk⟩ := List.mem_ofFn.1 hm
    refine Or.inr ⟨k, σ, c', κ0, prin, n', nums, cs, hk, ?_⟩
    rcases ho with ho | ⟨e, he, ho⟩
    · exact Or.inl ho
    · obtain ⟨k', rfl⟩ := List.mem_ofFn.1 he
      exact Or.inr ⟨k', ho⟩

end QPBXTCCoinc
