import imbrie.PXShellA
import imbrie.PXHistPos

/-! # PX · norm of the relevant reference `D^rel_t` (spec 6.41, first half)

* `hist_posReg_inline`: the inline register hypothesis of `PXTableAcc.sum_acc_M_le'` follows from
  `Hist` (clause `posReg`; raw positive weights are `≥ 0` by `posData`) and (J0).
* `norm_Drel_le'`: the work order's `norm_Drel_le` plus `Hist P ω o X` and `0 ≤ C_invt`:
  `‖D^rel_t‖ ≤ (3 + c_+ + C_ref) |I(Σ_t)|`. Bare atoms inside `I(Σ_t)`: at most `3|I(Σ_t)|`
  (`bare_count`; distinct sources by `Hist.bareInjA`), norm `≤ 1` (unit sample); tables booked in
  `Σ_g`: `≤ C_ref |I(Σ_g)|` by (J8), (J6); positive atoms meeting `Σ_g`: `≤ c_+ |I(Σ_g)|`
  (`pos_meeting_le'`). -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX

open ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

namespace NormDrel

/-- A sum over a three-way disjunction is at most the sum of the three sums (nonnegative terms). -/
theorem sum_filter_or3_le {ι : Type*} [Fintype ι] (a b c : ι → Prop) [DecidablePred a]
    [DecidablePred b] [DecidablePred c] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ univ.filter (fun i => a i ∨ b i ∨ c i), f i ≤
      ∑ i ∈ univ.filter a, f i + ∑ i ∈ univ.filter b, f i + ∑ i ∈ univ.filter c, f i := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := hf i
  split_ifs <;> simp_all

theorem bareSites_nonempty {L : ℕ} (hL : 0 < L) (src : Fin L ⊕ Fin (L + 1)) :
    (bareSites src).Nonempty := by
  cases src with
  | inl i => exact ⟨i, by simp [bareSites]⟩
  | inr k =>
    by_cases hk : k.val < L
    · exact ⟨⟨k.val, hk⟩, (mem_bareSites_inr k _).2 (Or.inr rfl)⟩
    · have hk' : k.val - 1 < L := by omega
      exact ⟨⟨k.val - 1, hk'⟩, (mem_bareSites_inr k _).2 (Or.inl (by simp; omega))⟩

theorem cplus_nonneg {θ0 : ℝ} (hP : P.Valid) (hθ : 0 < θ0) : 0 ≤ P.cplus θ0 := by
  unfold Params.cplus
  refine tsum_nonneg fun j => ?_
  have := hP.Cph
  have : (0 : ℝ) ≤ 1 + 2 * P.Cph * ((j : ℝ) + 1) := by positivity
  positivity

end NormDrel

open NormDrel

/-- The inline register hypothesis of `sum_acc_M_le'` (`PXTableAcc`) from `Hist` and (J0). -/
theorem hist_posReg_inline {X : State L} (h0 : J0 ω o X) (hH : Hist P ω o X) (y : Fin L) (p : ℕ) :
    ∑ j ∈ univ.filter (fun j => ∃ α I0, (X.atom j).kind = .pos p y α I0), (X.atom j).weight ≤
      X.Npos y p := by
  obtain ⟨R, hR⟩ := hH.raw
  have e : ∀ j ∈ univ.filter (fun j => ∃ α I0, (X.atom j).kind = .pos p y α I0),
      (X.atom j).weight = (X.atom j).kind.posW y p := by
    intro j hj
    obtain ⟨α, I0, hk⟩ := (mem_filter.1 hj).2
    simp [Atom.weight, AtomKind.posW, AtomKind.toRaw, RawKind.posW, hk]
  rw [Finset.sum_congr rfl e]
  have h1 := sum_sub_le_aux (univ.filter (fun j => ∃ α I0, (X.atom j).kind = .pos p y α I0))
    (fun j => (X.atom j).kind.posW y p) (fun j => posW_atom_nonneg ω o h0 j y p)
  have h2 := hR.posReg y p
  have h3 : 0 ≤ ∑ r, (R.kind r).posW y p :=
    sum_nonneg fun r _ => raw_posW_nonneg P ω o R hR r y p
  linarith

section Table
variable {X : State L} (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0) (hω : AJGood.UnitBox ω)
  (hX : WellFormed P ω o X)
include hP hS hω hX

set_option linter.unusedVariables false in
/-- **6.41, `D^rel`.** The work order's `norm_Drel_le` with `Hist` and `0 ≤ C_invt` added
(`hi`, `ht` are not used: the bound holds for every record and every shell index). -/
theorem norm_Drel_le' (hH : Hist P ω o X) (hC : 0 ≤ P.Cinvt) {i : X.ord.idx}
    (hi : i ∈ Weak.short P X) {t : ShellIx X.aIdx} (ht : t ∈ Weak.acc P X i) :
    ‖Drel X i t‖ ≤ (3 + P.cplus θ0 + P.Cref) * (X.part.phys (Weak.tBook X i t)).card := by
  obtain ⟨R, hR⟩ := hH.raw
  set Z := X.part.phys (Weak.tBook X i t) with hZ
  set Zg := X.part.phys (X.ord.entry i).book with hZg
  have hZgZ : Zg.card ≤ Z.card :=
    card_le_card (X.part.phys_mono (by unfold Weak.tBook; exact subset_union_left))
  have hZne : Z.Nonempty :=
    X.part.phys_nonempty ((hX.j2.ord i).2.2.1.mono (by unfold Weak.tBook; exact subset_union_left))
  have hL : 0 < L := by
    obtain ⟨z, _⟩ := hZne
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  -- split the three kinds
  have hsplit := sum_filter_or3_le
    (fun j => ∃ src, (X.atom j).kind = .bare src ∧ bareSites src ⊆ Z)
    (fun j => (X.atom j).IsTable ∧ (X.atom j).book ⊆ (X.ord.entry i).book)
    (fun j => (X.atom j).IsPos ∧ ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty)
    (fun j => ‖(X.atom j).op‖) (fun j => norm_nonneg _)
  have h0 : ‖Drel X i t‖ ≤ ∑ j ∈ univ.filter (fun j =>
      (∃ src, (X.atom j).kind = .bare src ∧ bareSites src ⊆ Z) ∨
      ((X.atom j).IsTable ∧ (X.atom j).book ⊆ (X.ord.entry i).book) ∨
      ((X.atom j).IsPos ∧ ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty)),
      ‖(X.atom j).op‖ := norm_sum_le _ _
  -- bare part
  set Fb := univ.filter (fun j => ∃ src, (X.atom j).kind = .bare src ∧ bareSites src ⊆ Z)
  have hbare : ∑ j ∈ Fb, ‖(X.atom j).op‖ ≤ 3 * (Z.card : ℝ) := by
    have hmem : ∀ j ∈ Fb, ∃ src, (X.atom j).kind = .bare src ∧ bareSites src ⊆ Z :=
      fun j hj => (mem_filter.1 hj).2
    let sf : X.aIdx → Fin L ⊕ Fin (L + 1) := fun j =>
      if h : ∃ src, (X.atom j).kind = .bare src ∧ bareSites src ⊆ Z then h.choose else .inl ⟨0, hL⟩
    have hsf : ∀ j ∈ Fb, (X.atom j).kind = .bare (sf j) ∧ bareSites (sf j) ⊆ Z := by
      intro j hj
      have h := hmem j hj
      simp only [sf]
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact h.choose_spec
    have hinj : Set.InjOn sf Fb := by
      intro j hj j' hj' e
      exact hR.bareInjA j j' (sf j) (hsf j hj).1 (by rw [e]; exact (hsf j' hj').1)
    have hcard : Fb.card ≤ 3 * Z.card := by
      rw [← card_image_of_injOn hinj]
      refine bare_count Z (Fb.image sf) fun src hs => ?_
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hs
      obtain ⟨z, hz⟩ := bareSites_nonempty hL (sf j)
      exact ⟨z, mem_inter.2 ⟨hz, (hsf j hj).2 hz⟩⟩
    calc ∑ j ∈ Fb, ‖(X.atom j).op‖ ≤ ∑ j ∈ Fb, (1 : ℝ) := by
          refine sum_le_sum fun j hj => ?_
          rw [(hX.j0.bare j _ (hsf j hj).1).1]
          exact norm_bareTerm_le ω o hω _
      _ = Fb.card := by simp
      _ ≤ 3 * (Z.card : ℝ) := by exact_mod_cast hcard
  -- table part
  set Ft := univ.filter (fun j => (X.atom j).IsTable ∧ (X.atom j).book ⊆ (X.ord.entry i).book)
  have hraw : ∀ j, ‖(X.atom j).op‖ ≤ (X.atom j).raw := by
    intro j
    unfold Atom.raw
    cases hk : (X.atom j).kind with
    | table K ρ => exact hX.j6.table j K ρ hk
    | bare _ => simp
    | pos _ _ _ _ => simp
  have htab : ∑ j ∈ Ft, ‖(X.atom j).op‖ ≤ P.Cref * (Z.card : ℝ) := by
    set G := (X.ord.entry i).book.biUnion
      (fun c => univ.filter (fun j => (X.atom j).IsTable ∧ (X.atom j).book = {c}))
    have hsub : Ft ⊆ G := by
      intro j hj
      obtain ⟨htj, hb⟩ := (mem_filter.1 hj).2
      obtain ⟨K, ρ, hk⟩ := htj
      obtain ⟨c, hc, -⟩ := hX.j8.table j K ρ hk
      refine mem_biUnion.2 ⟨c, hb (by rw [hc]; exact mem_singleton_self c), ?_⟩
      exact mem_filter.2 ⟨mem_univ _, ⟨K, ρ, hk⟩, hc⟩
    have hdisj : (↑(X.ord.entry i).book : Set (Fin X.part.n)).PairwiseDisjoint
        (fun c => univ.filter (fun j => (X.atom j).IsTable ∧ (X.atom j).book = {c})) := by
      intro c _ c' _ hcc'
      refine disjoint_left.2 fun j hj hj' => hcc' ?_
      have e1 := (mem_filter.1 hj).2.2
      have e2 := (mem_filter.1 hj').2.2
      rw [e1] at e2
      exact singleton_injective e2
    calc ∑ j ∈ Ft, ‖(X.atom j).op‖ ≤ ∑ j ∈ G, ‖(X.atom j).op‖ :=
          sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => norm_nonneg _
      _ ≤ ∑ j ∈ G, (X.atom j).raw := sum_le_sum fun j _ => hraw j
      _ = ∑ c ∈ (X.ord.entry i).book, ∑ j ∈ univ.filter
            (fun j => (X.atom j).IsTable ∧ (X.atom j).book = {c}), (X.atom j).raw :=
          sum_biUnion hdisj
      _ ≤ ∑ c ∈ (X.ord.entry i).book, P.Cref * ((X.part.cell c).card : ℝ) :=
          sum_le_sum fun c _ => hX.j8.budget c
      _ = P.Cref * (Zg.card : ℝ) := by
          rw [← mul_sum, hZg, X.part.card_phys]; push_cast; rfl
      _ ≤ P.Cref * (Z.card : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hZgZ) hP.Cref
  -- positive part
  have hpos := pos_meeting_le' P ω o θ0 hP hS hC hX hH (X.ord.entry i).book
  have hpos' : P.cplus θ0 * (Zg.card : ℝ) ≤ P.cplus θ0 * (Z.card : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hZgZ) (cplus_nonneg P hP hS.θ_pos)
  calc ‖Drel X i t‖ ≤ _ := h0
    _ ≤ _ := hsplit
    _ ≤ 3 * (Z.card : ℝ) + P.Cref * (Z.card : ℝ) + P.cplus θ0 * (Z.card : ℝ) :=
        add_le_add (add_le_add hbare htab) (hpos.trans hpos')
    _ = (3 + P.cplus θ0 + P.Cref) * (Z.card : ℝ) := by ring

end Table

end PX
