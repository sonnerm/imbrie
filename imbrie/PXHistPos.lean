import imbrie.PXHistDefs
import imbrie.PXHistCount

/-! # PX · the two consumers of `Hist`: 6.33 and 6.44

* `pos_meeting_le'` (6.33, the work order's `pos_meeting_le` plus `Hist` and `C_invt ≥ 0`; the
  unit sample is not used): the positive atoms whose booking meets a set `K` of cells have total
  norm `≤ c_+ |I(K)|`.
* `hist_budget` (6.44): the budget clause of (J8) for a state with `Hist`, (J10) and a unit
  sample: per cell, `Σ ρ_τ ≤ (3 + c_+ + C_res σ_5)|c| ≤ C_ref |c|` (`Small.ref`).
* `Params.Compat.cinvt_nonneg`: `C_invt ≥ 0` from the bridge to `PXCount`. -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX

open ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

theorem Params.Compat.cinvt_nonneg {K : Count.Consts} (hK : P.Compat K) : 0 ≤ P.Cinvt := by
  have h : (15 : ℝ) ≤ Count.Cinvt (K.crowd P.cfac) := by unfold Count.Cinvt; exact le_max_left _ _
  linarith [hK.2.2.2.2.2]

theorem sum_sub_le_aux {ι : Type*} [Fintype ι] (A : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ A, f i ≤ ∑ i, f i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)

theorem posW_atom_nonneg {X : State L} (h0 : J0 ω o X) (j : X.aIdx) (y : Fin L) (p : ℕ) :
    0 ≤ (X.atom j).kind.posW y p := by
  cases hk : (X.atom j).kind with
  | bare src => simp [AtomKind.posW, AtomKind.toRaw, RawKind.posW]
  | pos p' x α I0 =>
    have := (h0.pos j p' x α I0 hk).2
    simp only [AtomKind.posW, AtomKind.toRaw, RawKind.posW]
    split_ifs <;> linarith
  | table K ρ => simp [AtomKind.posW, AtomKind.toRaw, RawKind.posW]

theorem raw_posW_nonneg {X : State L} (R : RawLedger X) (hR : R.Good P ω o) (r : R.ι)
    (y : Fin L) (p : ℕ) : 0 ≤ (R.kind r).posW y p := by
  cases hk : R.kind r with
  | pos p' x α I0 =>
    have := (hR.posData r p' x α I0 hk).2.1
    simp only [RawKind.posW]
    split_ifs <;> linarith
  | bare _ => simp [RawKind.posW]
  | res _ _ _ => simp [RawKind.posW]
  | void => simp [RawKind.posW]

theorem raw_resW_nonneg {X : State L} (R : RawLedger X) (hR : R.Good P ω o) (r : R.ι)
    (y : Fin L) (p : ℕ) : 0 ≤ (R.kind r).resW y p := by
  cases hk : R.kind r with
  | res p' x α =>
    have := (hR.resData r p' x α hk).2.1
    simp only [RawKind.resW]
    split_ifs <;> linarith
  | bare _ => simp [RawKind.resW]
  | pos _ _ _ _ => simp [RawKind.resW]
  | void => simp [RawKind.resW]

theorem pend_resW_nonneg {X : State L} (h0 : J0 ω o X) (q : X.pend.idx) (y : Fin L) (p : ℕ) :
    0 ≤ (X.pend.entry q).resW y p := by
  have := (h0.pend q).2.2.1
  unfold PRecord.resW
  split_ifs <;> linarith

theorem pos_meeting_le' {X : State L} (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0)
    (hC : 0 ≤ P.Cinvt) (hX : WellFormed P ω o X) (hH : Hist P ω o X)
    (K : Finset (Fin X.part.n)) :
    ∑ j ∈ univ.filter (fun j => (X.atom j).IsPos ∧ ((X.atom j).book ∩ K).Nonempty),
      ‖(X.atom j).op‖ ≤ P.cplus θ0 * (X.part.phys K).card := by
  obtain ⟨R, hR⟩ := hH.raw
  set A := univ.filter (fun j => (X.atom j).IsPos ∧ ((X.atom j).book ∩ K).Nonempty) with hA
  have hmem : ∀ j : A, ∃ p x α I0, (X.atom j).kind = .pos p x α I0 :=
    fun j => (mem_filter.1 j.2).2.1
  choose p x α I0 hk using hmem
  have hnorm : ∑ j ∈ A, ‖(X.atom j).op‖ ≤ ∑ j : A, P.M (α j) (p j) := by
    rw [← Finset.sum_coe_sort A]
    exact sum_le_sum fun j _ => hX.j6.pos j _ _ _ _ (hk j)
  refine hnorm.trans ?_
  refine pos_count P θ0 hP hS hC X.k (X.part.phys K) p x α I0
    (fun j => (hX.j0.pos j _ _ _ _ (hk j)).1)
    (fun j => (hX.j0.pos j _ _ _ _ (hk j)).2.le)
    (fun j => (hX.j2.pos j _ _ _ _ (hk j)).2.2.2.1)
    (fun j => hH.posIval j _ _ _ _ (hk j))
    (fun j => hX.j7 j _ _ _ _ (hk j)) ?_ ?_
  · intro j
    obtain ⟨c, hc⟩ := (mem_filter.1 j.2).2.2
    rw [mem_inter] at hc
    obtain ⟨z, hz⟩ := (hX.j2.pos j _ _ _ _ (hk j)).2.2.2.2 c hc.1
    rw [mem_inter] at hz
    exact ⟨z, mem_inter.2 ⟨hz.2, X.part.cell_subset_phys hc.2 hz.1⟩⟩
  · intro y q
    calc ∑ j : A, (if x j = y ∧ p j = q then α j else 0)
        = ∑ j : A, (X.atom j).kind.posW y q := by
          refine sum_congr rfl fun j _ => ?_
          rw [hk j]; rfl
      _ = ∑ j ∈ A, (X.atom j).kind.posW y q :=
          Finset.sum_coe_sort A (fun j => (X.atom j).kind.posW y q)
      _ ≤ ∑ j, (X.atom j).kind.posW y q :=
          sum_sub_le_aux A _ (fun j => posW_atom_nonneg ω o hX.j0 j y q)
      _ ≤ X.Npos y q := by
          have h1 := hR.posReg y q
          have h2 : 0 ≤ ∑ r, (R.kind r).posW y q :=
            sum_nonneg fun r _ => raw_posW_nonneg P ω o R hR r y q
          linarith
      _ ≤ _ := hX.j10.Npos y q

theorem hist_budget {X : State L} (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0) (hC : 0 ≤ P.Cinvt)
    (hω : AJGood.UnitBox ω) (h0 : J0 ω o X) (h10 : J10 P X) (hH : Hist P ω o X)
    (c : Fin X.part.n) :
    ∑ j ∈ univ.filter (fun j => (X.atom j).IsTable ∧ (X.atom j).book = {c}), (X.atom j).raw ≤
      P.Cref * (X.part.cell c).card := by
  obtain ⟨R, hR⟩ := hH.raw
  set T := univ.filter (fun j => (X.atom j).IsTable ∧ (X.atom j).book = {c}) with hT
  set U := univ.filter (fun r => R.owner r ∈ T) with hU
  have hUc : ∀ r ∈ U, (X.atom (R.owner r)).book = {c} := fun r hr =>
    (mem_filter.1 (mem_filter.1 hr).2).2.2
  have step1 : ∑ j ∈ T, (X.atom j).raw ≤ ∑ r ∈ U, (R.kind r).bound P ω o := by
    calc ∑ j ∈ T, (X.atom j).raw
        ≤ ∑ j ∈ T, ∑ r ∈ univ.filter (fun r => R.owner r = j), (R.kind r).bound P ω o := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨K, ρ, hk⟩ := (mem_filter.1 hj).2.1
          have : (X.atom j).raw = ρ := by simp [Atom.raw, hk]
          rw [this]; exact hR.budget j K ρ hk
      _ = ∑ r ∈ U, (R.kind r).bound P ω o := by
          refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (s := U) (g := R.owner) (t := T)
            (fun r hr => (mem_filter.1 hr).2) (fun r => (R.kind r).bound P ω o))
          refine sum_congr rfl fun j hj => ?_
          congr 1
          ext r
          simp only [hU, mem_filter, mem_univ, true_and]
          constructor
          · intro h; exact ⟨by rw [h]; exact hj, h⟩
          · intro h; exact h.2
  set Ub := U.filter (fun r => ∃ src, R.kind r = .bare src) with hUb
  set Up := U.filter (fun r => ∃ p x α I0, R.kind r = .pos p x α I0) with hUp
  set Ur := U.filter (fun r => ∃ p x α, R.kind r = .res p x α) with hUr
  have step2 : ∑ r ∈ U, (R.kind r).bound P ω o ≤ ∑ r ∈ Ub, (R.kind r).bound P ω o +
      ∑ r ∈ Up, (R.kind r).bound P ω o + ∑ r ∈ Ur, (R.kind r).bound P ω o := by
    rw [show ∑ r ∈ Ub, (R.kind r).bound P ω o = ∑ r ∈ U, if (∃ src, R.kind r = .bare src)
        then (R.kind r).bound P ω o else 0 from Finset.sum_filter _ _,
      show ∑ r ∈ Up, (R.kind r).bound P ω o = ∑ r ∈ U, if (∃ p x α I0, R.kind r = .pos p x α I0)
        then (R.kind r).bound P ω o else 0 from Finset.sum_filter _ _,
      show ∑ r ∈ Ur, (R.kind r).bound P ω o = ∑ r ∈ U, if (∃ p x α, R.kind r = .res p x α)
        then (R.kind r).bound P ω o else 0 from Finset.sum_filter _ _,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine le_of_eq (sum_congr rfl fun r _ => ?_)
    cases hk : R.kind r <;> simp [RawKind.bound]
  have hcard : (0:ℝ) ≤ (X.part.cell c).card := Nat.cast_nonneg _
  have hbare : ∑ r ∈ Ub, (R.kind r).bound P ω o ≤ 3 * (X.part.cell c).card := by
    let srcOf : R.ι → Fin L ⊕ Fin (L + 1) := fun r =>
      match R.kind r with | .bare s => s | _ => Sum.inr 0
    have hsrc : ∀ r ∈ Ub, R.kind r = .bare (srcOf r) := by
      intro r hr
      obtain ⟨s, hs⟩ := (mem_filter.1 hr).2
      simp only [srcOf, hs]
    have hinj : Set.InjOn srcOf (Ub : Set R.ι) := by
      intro r hr r' hr' h
      exact hR.bareInjR r r' (srcOf r) (hsrc r hr) (by rw [h]; exact hsrc r' hr')
    have h1 : Ub.card ≤ 3 * (X.part.cell c).card := by
      rw [← Finset.card_image_of_injOn hinj]
      apply bare_count
      intro s hs
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hs
      have := hR.bareLoc r _ (hsrc r hr)
      rwa [hUc r (mem_filter.1 hr).1, X.part.phys_singleton] at this
    calc ∑ r ∈ Ub, (R.kind r).bound P ω o ≤ ∑ r ∈ Ub, (1:ℝ) := by
          refine sum_le_sum fun r hr => ?_
          rw [hsrc r hr]
          exact norm_bareTerm_le ω o hω _
      _ = Ub.card := by simp
      _ ≤ _ := by exact_mod_cast h1
  have hpos : ∑ r ∈ Up, (R.kind r).bound P ω o ≤ P.cplus θ0 * (X.part.cell c).card := by
    have hmem : ∀ r : Up, ∃ p x α I0, R.kind r = .pos p x α I0 := fun r => (mem_filter.1 r.2).2
    choose p x α I0 hk using hmem
    have hb : ∀ r : Up, (R.kind r).bound P ω o = P.M (α r) (p r) := by
      intro r; rw [hk r]; rfl
    rw [← Finset.sum_coe_sort Up]
    simp_rw [hb]
    refine pos_count P θ0 hP hS hC X.k (X.part.cell c) p x α I0
      (fun r => (hR.posData r _ _ _ _ (hk r)).1)
      (fun r => (hR.posData r _ _ _ _ (hk r)).2.1)
      (fun r => (hR.posData r _ _ _ _ (hk r)).2.2.1)
      (fun r => (hR.posData r _ _ _ _ (hk r)).2.2.2.1)
      (fun r => (hR.posData r _ _ _ _ (hk r)).2.2.2.2.1) ?_ ?_
    · intro r
      have := (hR.posData r _ _ _ _ (hk r)).2.2.2.2.2
      rwa [hUc r (mem_filter.1 r.2).1, X.part.phys_singleton] at this
    · intro y q
      calc ∑ r : Up, (if x r = y ∧ p r = q then α r else 0)
          = ∑ r : Up, (R.kind r).posW y q := by
            refine sum_congr rfl fun r _ => ?_
            rw [hk r]; rfl
        _ = ∑ r ∈ Up, (R.kind r).posW y q :=
            Finset.sum_coe_sort Up (fun r => (R.kind r).posW y q)
        _ ≤ ∑ r, (R.kind r).posW y q :=
            sum_sub_le_aux Up _ (fun r => raw_posW_nonneg P ω o R hR r y q)
        _ ≤ X.Npos y q := by
            have h1 := hR.posReg y q
            have h2 : 0 ≤ ∑ j, (X.atom j).kind.posW y q :=
              sum_nonneg fun j _ => posW_atom_nonneg ω o h0 j y q
            linarith
        _ ≤ _ := h10.Npos y q
  have hres : ∑ r ∈ Ur, (R.kind r).bound P ω o ≤ P.Cres * Params.σ5 θ0 * (X.part.cell c).card := by
    have hmem : ∀ r : Ur, ∃ p x α, R.kind r = .res p x α := fun r => (mem_filter.1 r.2).2
    choose p x α hk using hmem
    have hb : ∀ r : Ur, (R.kind r).bound P ω o = P.M (α r) (p r) := by
      intro r; rw [hk r]; rfl
    rw [← Finset.sum_coe_sort Ur]
    simp_rw [hb]
    refine res_count P θ0 hP hS hC X.k (X.part.cell c) p x α
      (fun r => (hR.resData r _ _ _ (hk r)).1)
      (fun r => (hR.resData r _ _ _ (hk r)).2.1) ?_ ?_
    · intro r
      have := (hR.resData r _ _ _ (hk r)).2.2
      rwa [hUc r (mem_filter.1 r.2).1, X.part.phys_singleton] at this
    · intro y q
      calc ∑ r : Ur, (if x r = y ∧ p r = q then α r else 0)
          = ∑ r : Ur, (R.kind r).resW y q := by
            refine sum_congr rfl fun r _ => ?_
            rw [hk r]; rfl
        _ = ∑ r ∈ Ur, (R.kind r).resW y q :=
            Finset.sum_coe_sort Ur (fun r => (R.kind r).resW y q)
        _ ≤ ∑ r, (R.kind r).resW y q :=
            sum_sub_le_aux Ur _ (fun r => raw_resW_nonneg P ω o R hR r y q)
        _ ≤ X.Nres y q := by
            have h1 := hR.resReg y q
            have h2 : 0 ≤ ∑' q', (X.pend.entry q').resW y q :=
              tsum_nonneg fun q' => pend_resW_nonneg ω o h0 q' y q
            linarith
        _ ≤ _ := h10.Nres y q
  have href := hS.ref
  calc ∑ j ∈ T, (X.atom j).raw ≤ _ := step1.trans step2
    _ ≤ 3 * (X.part.cell c).card + P.cplus θ0 * (X.part.cell c).card +
        P.Cres * Params.σ5 θ0 * (X.part.cell c).card := by linarith
    _ = (3 + P.cplus θ0 + P.Cres * Params.σ5 θ0) * (X.part.cell c).card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right href hcard

end PX
