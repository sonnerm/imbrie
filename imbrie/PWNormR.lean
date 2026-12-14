import imbrie.PXNormJ6
import imbrie.PWWeak

/-! # PW · the residual norm chain of PX for `GHist` states, and (J6) after W10′

`PXNormDrel`, `PXNormR`, `PXNormJ6` consume `Hist` but read only `posIval` and the raw ledger
(`posReg`), which `GHist` has verbatim; here they are copied with `GHist` and without the unused
`NoPending`/`GradedFinite`. Then `gweak_j6'`, the statement of `PX.PW.gweak_j6`. -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX.PW

open ImbrieModel PX.NormR PX.NormJ6 PX.NormDrel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

theorem pos_meeting_le' {X : State L} (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0)
    (hC : 0 ≤ P.Cinvt) (hX : WellFormed P ω o X) (hH : GHist P ω o X)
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


/-- The inline register hypothesis of `sum_acc_M_le'` (`PXTableAcc`) from `Hist` and (J0). -/
theorem hist_posReg_inline {X : State L} (h0 : J0 ω o X) (hH : GHist P ω o X) (y : Fin L) (p : ℕ) :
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
theorem norm_Drel_le' (hH : GHist P ω o X) (hC : 0 ≤ P.Cinvt) {i : X.ord.idx}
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

/-- The commutator part of a short residual: `‖[Â_g, D]‖ ≤ Y (3 + c_+ + C_ref) (1+n)^5 M_g`. -/
theorem norm_comm_Aghat_le (hH : GHist P ω o X) (hC : 0 ≤ P.Cinvt) {i : X.ord.idx}
    (hi : i ∈ Weak.short P X) (hcr : ¬ Weak.Crowded P X i) :
    ‖comm (Weak.Aghat P X i) X.D‖ ≤ P.Y θ0 * (3 + P.cplus θ0 + P.Cref) *
      (1 + (X.ord.entry i).grade) ^ 5 * P.M (X.ord.entry i).weight (X.ord.entry i).grade := by
  set c := 3 + P.cplus θ0 + P.Cref with hc
  have hc0 : 0 ≤ c := by
    have := NormDrel.cplus_nonneg P hP hS.θ_pos
    have := hP.Cref
    rw [hc]; linarith
  have hacc := sum_acc_M_le' P ω o θ0 hP hS hω hX hC (hist_posReg_inline P ω o hX.j0 hH) hi hcr
  have hterm : ∀ t ∈ Weak.acc P X i, ‖comm (Weak.Ahat P X i t) X.D‖ ≤
      2 * c * P.Cph * (Weak.tM P X i t * Weak.tGrade P X i t) := by
    intro t ht
    have hts : t ∈ Weak.shells X i := (mem_filter.1 ht).1
    rw [T2f P ω o hP hX hi hts]
    have hA := Weak.norm_Ahat_le P X hP hi hts (tM_nonneg P ω o hP hX.j0 i t)
    have hD := norm_Drel_le' P ω o θ0 hP hS hω hX hH hC hi ht
    have hacc1 : ((X.part.phys (Weak.tBook X i t)).card : ℝ) ≤ P.Cph * Weak.tGrade P X i t :=
      (mem_filter.1 ht).2
    have hM := tM_nonneg P ω o hP hX.j0 i t
    calc ‖comm (Weak.Ahat P X i t) (Drel X i t)‖
        ≤ 2 * ‖Weak.Ahat P X i t‖ * ‖Drel X i t‖ := norm_comm_le' _ _
      _ ≤ 2 * Weak.tM P X i t * (c * (P.Cph * Weak.tGrade P X i t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num))
            (hD.trans (mul_le_mul_of_nonneg_left hacc1 hc0))
            (norm_nonneg _) (mul_nonneg (by norm_num) hM)
      _ = 2 * c * P.Cph * (Weak.tM P X i t * Weak.tGrade P X i t) := by ring
  have hCph : 0 ≤ P.Cph := by linarith [hP.Cph]
  calc ‖comm (Weak.Aghat P X i) X.D‖
      = ‖∑ t ∈ Weak.acc P X i, comm (Weak.Ahat P X i t) X.D‖ := by
        unfold Weak.Aghat; rw [comm_sum_left]
    _ ≤ ∑ t ∈ Weak.acc P X i, ‖comm (Weak.Ahat P X i t) X.D‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Weak.acc P X i, 2 * c * P.Cph * (Weak.tM P X i t * Weak.tGrade P X i t) :=
        sum_le_sum hterm
    _ = 2 * c * P.Cph * ∑ t ∈ Weak.acc P X i, Weak.tM P X i t * Weak.tGrade P X i t := by
        rw [mul_sum]
    _ ≤ 2 * c * P.Cph * (P.Ksh * P.Ke * P.Cph ^ 2 * Params.Ξ θ0 *
          (1 + (X.ord.entry i).grade) ^ 5 * P.M (X.ord.entry i).weight (X.ord.entry i).grade) :=
        mul_le_mul_of_nonneg_left hacc (mul_nonneg (mul_nonneg (by norm_num) hc0) hCph)
    _ = _ := by unfold Params.Y; ring

/-- **6.41–6.42.** The work order's `norm_R_le` with `Hist` and `0 ≤ C_invt` added. -/
theorem norm_R_le' (hH : GHist P ω o X) (hC : 0 ≤ P.Cinvt) {i : X.ord.idx}
    (hi : i ∈ Weak.sel P X) :
    ‖Weak.R P X i‖ ≤ P.M (Weak.Rweight P X i) (X.ord.entry i).grade := by
  by_cases hl : Weak.IsLong P X i
  · rw [WeakB.R_of_long P hl]
    unfold Weak.Rweight
    simp only [hl, ↓reduceIte]
    exact hX.j6.ord i
  · have hs : i ∈ Weak.short P X := mem_filter.2 ⟨hi, hl⟩
    by_cases hc : Weak.Crowded P X i
    · -- amendment 3.1 (J6): `R_g = g^lo` (2.8.1), Schur bound, (C-lo)
      rw [R_eq_lo P ω o θ0 hP hS hω hX hs hc]
      unfold Weak.Rweight
      simp only [hl, ↓reduceIte]
      set n := (X.ord.entry i).grade
      set Mg := P.M (X.ord.entry i).weight n with hMg
      have hMg0 : 0 ≤ Mg := M_nonneg P ω o hP hX.j0 i
      have h1 : ‖Weak.goff X i‖ ≤ 2 * Mg := (norm_goff_le i).trans (by linarith [hX.j6.ord i])
      have hlo := hS.lo (fun h => by have := hc.1; rw [h] at this; simp at this)
      have hcost : 0 ≤ AHMultiplier.cost (AHMultiplier.residualBump P.χ) :=
        MeasureTheory.integral_nonneg fun _ => norm_nonneg _
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hX.j0.ord i).2.1
      have hn : (32 : ℝ) ≤ (1 + n) ^ 5 := by
        have : (2 : ℝ) ^ 5 ≤ (1 + n) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
        norm_num at this; linarith
      have hM : P.M (P.Cres * (1 + n) ^ 5 * (X.ord.entry i).weight) n =
          P.Cres * (1 + n) ^ 5 * Mg := by
        rw [hMg]; unfold Params.M; ring
      rw [hM]
      have hCres : 0 ≤ P.Cres := by linarith [hP.Cres]
      calc ‖AHMultiplier.schur (AHMultiplier.residualBump P.χ)
            (fun s => Weak.eref X s / Weak.loScale P X i) (Weak.goff X i)‖
          ≤ AHMultiplier.cost (AHMultiplier.residualBump P.χ) * ‖Weak.goff X i‖ :=
            AHMultiplier.schur_bound _ _ _
        _ ≤ (16 * P.Cres) * (2 * Mg) :=
            mul_le_mul hlo h1 (norm_nonneg _) (by linarith [hP.Cres])
        _ = (32 * P.Cres) * Mg := by ring
        _ ≤ (P.Cres * (1 + n) ^ 5) * Mg := by
            apply mul_le_mul_of_nonneg_right _ hMg0
            have := mul_le_mul_of_nonneg_left hn hCres
            linarith
    have hR : Weak.R P X i = Weak.goff X i + comm (Weak.Aghat P X i) X.D := by
      unfold Weak.R; simp only [hl, ↓reduceIte]
    rw [hR]
    unfold Weak.Rweight
    simp only [hl, ↓reduceIte]
    set n := (X.ord.entry i).grade
    set Mg := P.M (X.ord.entry i).weight n with hMg
    have hMg0 : 0 ≤ Mg := M_nonneg P ω o hP hX.j0 i
    have h1 : ‖Weak.goff X i‖ ≤ 2 * Mg := (norm_goff_le i).trans (by linarith [hX.j6.ord i])
    have h2 := norm_comm_Aghat_le P ω o θ0 hP hS hω hX hH hC hs hc
    have hn : (1 : ℝ) ≤ (1 + n) ^ 5 := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have hres := hS.res
    have hY : 0 ≤ P.Y θ0 * (3 + P.cplus θ0 + P.Cref) := by
      have := NormDrel.cplus_nonneg P hP hS.θ_pos
      have := hP.Cref
      have hY0 : 0 ≤ P.Y θ0 := by
        unfold Params.Y Params.Ξ Params.Ke
        have := hP.Ksh; have := hP.Cph
        have : 0 ≤ ∑' j : ℕ × ℕ, (1 + j.1 + j.2 : ℝ) ^ 5 * θ0 ^ (j.1 + j.2) :=
          tsum_nonneg fun j => by have := hS.θ_pos; positivity
        positivity
      positivity
    have hM : P.M (P.Cres * (1 + n) ^ 5 * (X.ord.entry i).weight) n = P.Cres * (1 + n) ^ 5 * Mg := by
      rw [hMg]; unfold Params.M; ring
    rw [hM]
    calc ‖Weak.goff X i + comm (Weak.Aghat P X i) X.D‖
        ≤ ‖Weak.goff X i‖ + ‖comm (Weak.Aghat P X i) X.D‖ := norm_add_le _ _
      _ ≤ 2 * Mg + P.Y θ0 * (3 + P.cplus θ0 + P.Cref) * (1 + n) ^ 5 * Mg := add_le_add h1 h2
      _ ≤ (2 + P.Y θ0 * (3 + P.cplus θ0 + P.Cref)) * (1 + n) ^ 5 * Mg := by
          have h2m : 2 * Mg ≤ 2 * (1 + n) ^ 5 * Mg := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2)) hMg0
            linarith
          linarith
      _ ≤ P.Cres * (1 + n) ^ 5 * Mg :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hres (by linarith)) hMg0

end Table

section T1W
variable {X : State L} (hP : P.Valid) (hω : AJGood.UnitBox ω) (hX : WellFormed P ω o X)
include hP hω hX

theorem norm_sOp_le (θ0 : ℝ) (hS : P.Small θ0) (hH : GHist P ω o X) (hC : 0 ≤ P.Cinvt)
    (s : Weak.Seed P X) :
    ‖Weak.sOp P X s‖ ≤ P.M (Weak.sWeight P X s) (X.ord.entry s.1.1).grade := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hJ := hX.j6.ord i
  cases κ <;> simp only [Weak.sOp, Weak.sWeight]
  · exact hJ
  · exact (NormR.norm_pinch_le _).trans hJ
  · refine (NormR.norm_goff_le i).trans ?_
    unfold Params.M at hJ ⊢; linarith
  · have hsel : i ∈ Weak.sel P X := (mem_filter.1 hv.2).1
    exact norm_R_le' P ω o θ0 hP hS hω hX hH hC hsel
  · exact hJ

theorem norm_wOp_le (θ0 : ℝ) (hS : P.Small θ0) (hH : GHist P ω o X) (hC : 0 ≤ P.Cinvt)
    (w : Weak.Word P X) :
    ‖Weak.wOp P X w‖ ≤ P.M (Weak.wWeight P X w) (Weak.wGrade P X w) := by
  obtain ⟨m, ⟨⟨s, ws⟩, hw⟩⟩ := w
  unfold Weak.wOp Weak.wWeight Weak.wGrade
  simp only
  obtain ⟨hc0, hc1⟩ := coef_le P s m
  have hs := norm_sOp_le P ω o hP hω hX θ0 hS hH hC s
  have hn := norm_nest_le P m ws (Weak.sOp P X s)
  have hA : ∏ i, ‖Weak.Ahat P X (ws i).1.1 (ws i).1.2‖ ≤
      ∏ i, Weak.tM P X (ws i).1.1 (ws i).1.2 :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => Weak.norm_Ahat_le P X hP (WeakB.acc_facts P (ws i)).1
        (WeakB.acc_facts P (ws i)).2 (NormR.tM_nonneg P ω o hP hX.j0 _ _))
  have hΓ := Γ_nonneg P hP
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  set p0 := (X.ord.entry s.1.1).grade
  have hfac : P.M ((2 ^ m / m.factorial : ℝ) * Weak.sWeight P X s *
        ∏ i, Weak.tWeight P X (ws i).1.1 (ws i).1.2)
        (p0 + ∑ i, Weak.tGrade P X (ws i).1.1 (ws i).1.2) =
      (1 / m.factorial) * 2 ^ m * (∏ i, Weak.tM P X (ws i).1.1 (ws i).1.2) *
        P.M (Weak.sWeight P X s) p0 := by
    unfold Weak.tM Params.M
    rw [pow_add, ← prod_pow_eq_pow_sum, prod_mul_distrib]
    ring
  rw [hfac, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
  have hp : 0 ≤ ∏ i, ‖Weak.Ahat P X (ws i).1.1 (ws i).1.2‖ := prod_nonneg fun _ _ => norm_nonneg _
  calc Weak.coef P X s m * ‖Weak.nest P X (Weak.sOp P X s) ws‖
      ≤ (1 / m.factorial) * (2 ^ m * (∏ i, ‖Weak.Ahat P X (ws i).1.1 (ws i).1.2‖) *
          ‖Weak.sOp P X s‖) := mul_le_mul hc1 hn (norm_nonneg _) (by positivity)
    _ ≤ (1 / m.factorial) * (2 ^ m * (∏ i, Weak.tM P X (ws i).1.1 (ws i).1.2) *
          P.M (Weak.sWeight P X s) p0) := by
        have htm : 0 ≤ ∏ i, Weak.tM P X (ws i).1.1 (ws i).1.2 :=
          prod_nonneg fun _ _ => NormR.tM_nonneg P ω o hP hX.j0 _ _
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hs (norm_nonneg _)
            (mul_nonneg (by positivity) htm))
          (by positivity)
    _ = _ := by ring

/-- The `q`-words: `‖(1/m!) ad_{Â_{t_m}} ⋯ ad_{Â_{t_1}} F_q‖ ≤ M(weight, grade)`. -/
theorem norm_qOp_le (w : QWord P X) :
    ‖w.op‖ ≤ P.M w.weight w.grade := by
  obtain ⟨m, ⟨⟨q, ws⟩, hw⟩⟩ := w
  unfold QWord.op QWord.weight QWord.grade QWord.seed QWord.shells
  simp only
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hs := hX.j6.pend q
  have hn := norm_nest_le P m ws (X.pend.entry q).op
  have hA : ∏ i, ‖Weak.Ahat P X (ws i).1.1 (ws i).1.2‖ ≤
      ∏ i, Weak.tM P X (ws i).1.1 (ws i).1.2 :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => Weak.norm_Ahat_le P X hP (WeakB.acc_facts P (ws i)).1
        (WeakB.acc_facts P (ws i)).2 (NormR.tM_nonneg P ω o hP hX.j0 _ _))
  have hΓ := Γ_nonneg P hP
  set p0 := (X.pend.entry q).grade
  have hfac : P.M ((2 ^ m / m.factorial : ℝ) * (X.pend.entry q).weight *
        ∏ i, Weak.tWeight P X (ws i).1.1 (ws i).1.2)
        (p0 + ∑ i, Weak.tGrade P X (ws i).1.1 (ws i).1.2) =
      (1 / m.factorial) * 2 ^ m * (∏ i, Weak.tM P X (ws i).1.1 (ws i).1.2) *
        P.M (X.pend.entry q).weight p0 := by
    unfold Weak.tM Params.M
    rw [pow_add, ← prod_pow_eq_pow_sum, prod_mul_distrib]
    ring
  rw [hfac, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / m.factorial)]
  have hp : 0 ≤ ∏ i, ‖Weak.Ahat P X (ws i).1.1 (ws i).1.2‖ := prod_nonneg fun _ _ => norm_nonneg _
  calc 1 / (m.factorial : ℝ) * ‖Weak.nest P X (X.pend.entry q).op ws‖
      ≤ (1 / m.factorial) * (2 ^ m * (∏ i, ‖Weak.Ahat P X (ws i).1.1 (ws i).1.2‖) *
          ‖(X.pend.entry q).op‖) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ ≤ (1 / m.factorial) * (2 ^ m * (∏ i, Weak.tM P X (ws i).1.1 (ws i).1.2) *
          P.M (X.pend.entry q).weight p0) := by
        have htm : 0 ≤ ∏ i, Weak.tM P X (ws i).1.1 (ws i).1.2 :=
          prod_nonneg fun _ _ => NormR.tM_nonneg P ω o hP hX.j0 _ _
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hs (norm_nonneg _)
            (mul_nonneg (by positivity) htm))
          (by positivity)
    _ = _ := by ring

end T1W

section J6W
variable {X : State L} (hP : P.Valid) (hω : AJGood.UnitBox ω) (hX : WellFormed P ω o X)
  (hG : X.GradedFinite)
include hP hω hX hG

/-- W-8 (J6) after W10′, including (P6) for every pending record. -/
theorem gweak_j6' (θ0 : ℝ) (hS : P.Small θ0) (hH : GHist P ω o X) (hC : 0 ≤ P.Cinvt) :
    J6 P (wstate P X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | w)
    · exact hX.j6.ord i.1
    · exact norm_wOp_le P ω o hP hω hX θ0 hS hH hC w.1
  · rintro (q | i | w | w)
    · exact hX.j6.pend q
    · exact norm_R_le' P ω o θ0 hP hS hω hX hH hC i.2
    · exact norm_wOp_le P ω o hP hω hX θ0 hS hH hC w.1
    · exact norm_qOp_le P ω o hP hω hX w
  · rintro (j | i) p x α I0 h
    · exact hX.j6.pos j p x α I0 h
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at h
      injection h with h1 h2 h3 h4
      subst h1 h3
      exact (NormR.norm_pinch_le _).trans (hX.j6.ord i.1)
  · rintro (j | i) K ρ h
    · exact hX.j6.table j K ρ h
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at h
      cases h

end J6W

end PX.PW
