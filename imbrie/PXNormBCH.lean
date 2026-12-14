import imbrie.PXNormR

/-! # PX · the BCH series of one weak pass, in the word ledger (spec W10)

Generic part (any `A`, `Y : Op L`):
* `cj A Y = e^A Y e^{-A}` and `hasSum_cj`: `Σ_m ad_A^m Y / m! = cj A Y` (`hasSum_ad`);
* `E1 A Y = Σ_m ad_A^m Y / (m+1)!` (`hasSum_E1`, summable since `‖ad_A^m Y‖ ≤ (2‖A‖)^m ‖Y‖`) and
  `E1_ad : E1 A (ad_A Y) = cj A Y - Y` (the series of `e^A D e^{-A} - D`);
* the three coefficient families of W10 restricted to `m ≥ 1`: `1/m!` (`hasSum_K1`),
  `m/(m+1)!` (`hasSum_Koff`), `1/(m+1)!` (`hasSum_Kres`).

Pass part (a state `X`):
* `Ahat_tot_eq`: `Â = Σ_{x ∈ Acc} Â_x`; `adpow_eq`: `ad_Â^m Y = Σ_{w : Fin m → Acc} nest Y w`;
* `nest_eq_zero`: a nested commutator that breaks the bracket rule from a booking supporting `Y`
  vanishes (omitted brackets are zero);
* `frame_conj`: `S e^{S* Â S} = e^{Â} S`, so the new working Hamiltonian is `e^Â (S U H U* S*) e^{-Â}`. -/

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open NormedSpace

namespace PX

open MBL Matrix ImbrieModel BoundedMBL.Interaction

/-- The `ℚ`-algebra structure used for `exp` on `Op L` (the same term as in `PXWeak`). -/
local instance instQAlgBCH {L : ℕ} : NormedAlgebra ℚ (Op L) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op L)

namespace NormJ9

variable {L : ℕ}

/-! ### Generic series -/

/-- `e^A Y e^{-A}`. -/
def cj (A Y : Op L) : Op L := exp A * Y * exp (-A)

theorem hasSum_cj (A Y : Op L) :
    HasSum (fun m : ℕ => (((1 / m.factorial : ℝ)) : ℂ) • (ad A ^ m) Y) (cj A Y) := by
  have h := hasSum_ad A Y
  have e : (fun m : ℕ => (((1 / m.factorial : ℝ)) : ℂ) • (ad A ^ m) Y) =
      fun m : ℕ => (m.factorial : ℂ)⁻¹ • (ad A ^ m) Y := by
    funext m; congr 1; push_cast; ring
  rw [e]
  exact h

theorem adpow_succ (A Y : Op L) (m : ℕ) : (ad A ^ (m + 1)) Y = (ad A ^ m) (ad A Y) := by
  rw [pow_succ]; rfl

theorem norm_adpow_le (A Y : Op L) (m : ℕ) : ‖(ad A ^ m) Y‖ ≤ (2 * ‖A‖) ^ m * ‖Y‖ := by
  induction m generalizing Y with
  | zero => simp
  | succ m ih =>
    rw [adpow_succ]
    refine (ih _).trans ?_
    rw [ad_apply]
    have h := NormR.norm_comm_le' A Y
    have h2 : 0 ≤ (2 * ‖A‖) ^ m := by positivity
    calc (2 * ‖A‖) ^ m * ‖A * Y - Y * A‖ ≤ (2 * ‖A‖) ^ m * (2 * ‖A‖ * ‖Y‖) :=
          mul_le_mul_of_nonneg_left h h2
      _ = _ := by ring

theorem summable_coef (A Y : Op L) (c : ℕ → ℝ) (hc : ∀ m, |c m| ≤ 1 / m.factorial) :
    Summable fun m : ℕ => ((c m : ℝ) : ℂ) • (ad A ^ m) Y := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (2 * ‖A‖)).mul_right ‖Y‖) fun m => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := norm_adpow_le A Y m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  calc |c m| * ‖(ad A ^ m) Y‖ ≤ (1 / m.factorial) * ((2 * ‖A‖) ^ m * ‖Y‖) :=
        mul_le_mul (hc m) h1 (norm_nonneg _) (by positivity)
    _ = (2 * ‖A‖) ^ m / m.factorial * ‖Y‖ := by ring

theorem inv_fac_succ_le (m : ℕ) : (1 / (m + 1).factorial : ℝ) ≤ 1 / m.factorial := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  exact one_div_le_one_div_of_le hf (by exact_mod_cast Nat.factorial_le (Nat.le_succ m))

/-- `E1 A Y = Σ_m ad_A^m Y / (m+1)!`. -/
def E1 (A Y : Op L) : Op L := ∑' m : ℕ, (((1 / (m + 1).factorial : ℝ)) : ℂ) • (ad A ^ m) Y

theorem hasSum_E1 (A Y : Op L) :
    HasSum (fun m : ℕ => (((1 / (m + 1).factorial : ℝ)) : ℂ) • (ad A ^ m) Y) (E1 A Y) :=
  (summable_coef A Y _ fun m => by
    rw [abs_of_nonneg (by positivity)]; exact inv_fac_succ_le m).hasSum

theorem E1_ad (A Y : Op L) : E1 A (ad A Y) = cj A Y - Y := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_cj A Y)
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
    div_one, Complex.ofReal_one, pow_zero, one_smul] at h
  have h' : HasSum (fun m : ℕ => (((1 / (m + 1).factorial : ℝ)) : ℂ) • (ad A ^ m) (ad A Y))
      (cj A Y - Y) := by
    convert h using 2 with m
    rw [adpow_succ]
    push_cast; rfl
  exact (hasSum_E1 A (ad A Y)).unique h'

theorem hasSum_K0 (A Y : Op L) :
    HasSum (fun m : ℕ => (((if m = 0 then 1 else 0 : ℝ)) : ℂ) • (ad A ^ m) Y) Y := by
  have h := hasSum_ite_eq (0 : ℕ) Y
  convert h using 2 with m
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

theorem coef_sub (a b : ℝ) (Z : Op L) :
    ((a : ℝ) : ℂ) • Z - ((b : ℝ) : ℂ) • Z = (((a - b : ℝ)) : ℂ) • Z := by
  rw [← sub_smul]; push_cast; rfl

/-- `Σ_{m ≥ 1} ad^m Y / m! = cj A Y - Y`. -/
theorem hasSum_K1 (A Y : Op L) :
    HasSum (fun m : ℕ => (((if 1 ≤ m then 1 / m.factorial else 0 : ℝ)) : ℂ) • (ad A ^ m) Y)
      (cj A Y - Y) := by
  have h := (hasSum_cj A Y).sub (hasSum_K0 A Y)
  convert h using 2 with m
  rw [coef_sub]
  congr 2
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp [show m ≠ 0 by omega, show 1 ≤ m by omega]

/-- `Σ_{m ≥ 1} m/(m+1)! ad^m Y = cj A Y - E1 A Y`. -/
theorem hasSum_Koff (A Y : Op L) :
    HasSum (fun m : ℕ => (((if 1 ≤ m then (m : ℝ) / (m + 1).factorial else 0 : ℝ)) : ℂ) •
      (ad A ^ m) Y) (cj A Y - E1 A Y) := by
  have h := (hasSum_cj A Y).sub (hasSum_E1 A Y)
  convert h using 2 with m
  rw [coef_sub]
  congr 2
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hf2 : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : 1 ≤ m := by omega
    simp only [h1, ↓reduceIte, hf2]
    field_simp
    ring

/-- `Σ_{m ≥ 1} ad^m Y/(m+1)! = E1 A Y - Y`. -/
theorem hasSum_Kres (A Y : Op L) :
    HasSum (fun m : ℕ => (((if 1 ≤ m then 1 / (m + 1).factorial else 0 : ℝ)) : ℂ) •
      (ad A ^ m) Y) (E1 A Y - Y) := by
  have h := (hasSum_E1 A Y).sub (hasSum_K0 A Y)
  convert h using 2 with m
  rw [coef_sub]
  congr 2
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp [show m ≠ 0 by omega, show 1 ≤ m by omega]

theorem cj_add (A Y Z : Op L) : cj A (Y + Z) = cj A Y + cj A Z := by
  unfold cj; noncomm_ring

theorem cj_sum {ι : Type*} (s : Finset ι) (A : Op L) (Y : ι → Op L) :
    cj A (∑ i ∈ s, Y i) = ∑ i ∈ s, cj A (Y i) := by
  unfold cj; rw [Finset.mul_sum, Finset.sum_mul]

theorem E1_sub (A Y Z : Op L) : E1 A (Y - Z) = E1 A Y - E1 A Z := by
  have h := (hasSum_E1 A Y).sub (hasSum_E1 A Z)
  refine (hasSum_E1 A (Y - Z)).unique ?_
  convert h using 2 with m
  rw [map_sub, smul_sub]

theorem E1_sum {ι : Type*} (s : Finset ι) (A : Op L) (Y : ι → Op L) :
    E1 A (∑ i ∈ s, Y i) = ∑ i ∈ s, E1 A (Y i) := by
  have h := hasSum_sum (s := s) fun i _ => hasSum_E1 A (Y i)
  refine (hasSum_E1 A _).unique ?_
  convert h using 2 with m
  rw [map_sum, Finset.smul_sum]

theorem E1_zero (A : Op L) : E1 A 0 = 0 := by
  have := E1_sub A 0 0
  rw [sub_self] at this
  rw [this, sub_self]

/-! ### The pass: `Â` as a sum over accepted shells, `ad_Â^m` as a sum over words -/

variable {P : Params} {X : State L}

theorem Ahat_tot_eq :
    Weak.Ahat_tot P X = ∑ x : Weak.AccIx P X, Weak.Ahat P X x.1.1 x.1.2 := by
  rw [Finset.sum_coe_sort (Weak.accSet P X) (fun p => Weak.Ahat P X p.1 p.2)]
  unfold Weak.accSet Weak.Ahat_tot Weak.Aghat
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image]
    intro a _ b _ h
    exact (Prod.mk.inj h).2
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 fun p hp hq => hij ?_
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨t', _, h⟩ := Finset.mem_image.1 hq
    exact (Prod.mk.inj h).1.symm

theorem nest_zero : ∀ {m : ℕ} (w : Fin m → Weak.AccIx P X), Weak.nest P X 0 w = 0
  | 0, w => rfl
  | m + 1, w => by
    rw [WeakB.nest_cons]
    have : comm (Weak.Ahat P X (w 0).1.1 (w 0).1.2) 0 = 0 := by simp [comm]
    rw [this]
    exact nest_zero _

theorem adpow_eq (Y : Op L) (m : ℕ) :
    (ad (Weak.Ahat_tot P X) ^ m) Y = ∑ ws : Fin m → Weak.AccIx P X, Weak.nest P X Y ws := by
  induction m generalizing Y with
  | zero =>
    rw [pow_zero, Fintype.sum_unique]
    rfl
  | succ m ih =>
    rw [adpow_succ, ad_apply]
    have e : Weak.Ahat_tot P X * Y - Y * Weak.Ahat_tot P X =
        ∑ x : Weak.AccIx P X, comm (Weak.Ahat P X x.1.1 x.1.2) Y := by
      unfold comm
      rw [Ahat_tot_eq]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [e, map_sum]
    simp only [ih]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ => Weak.AccIx P X) _ _ fun p => ?_
    show _ = Weak.nest P X Y (Fin.cons p.1 p.2)
    rw [WeakB.nest_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-! ### Omitted brackets vanish -/

theorem phys_disjoint {K K' : Finset (Fin X.part.n)} (h : Disjoint K K') :
    Disjoint (X.part.phys K) (X.part.phys K') := by
  unfold Partition.phys
  rw [Finset.disjoint_biUnion_left]
  intro c hc
  rw [Finset.disjoint_biUnion_right]
  intro c' hc'
  exact X.part.cell_disjoint fun e => Finset.disjoint_left.1 h hc (e ▸ hc')

theorem retK_cons {K : Finset (Fin X.part.n)} {m : ℕ} (w : Fin (m + 1) → Weak.AccIx P X)
    (h0 : (Weak.tBook X (w 0).1.1 (w 0).1.2 ∩ K).Nonempty)
    (h : WeakB.RetK (P := P) (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2) (fun i : Fin m => w i.succ)) :
    WeakB.RetK (P := P) K w := by
  intro i
  cases i using Fin.cases with
  | zero =>
    obtain ⟨y, hy⟩ := h0
    rw [Finset.mem_inter] at hy
    exact ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_union_left _ hy.2⟩⟩
  | succ i =>
    obtain ⟨y, hy⟩ := h i
    rw [Finset.mem_inter] at hy
    refine ⟨y, Finset.mem_inter.2 ⟨hy.1, ?_⟩⟩
    rcases Finset.mem_union.1 hy.2 with h1 | h1
    · rcases Finset.mem_union.1 h1 with h2 | h2
      · exact Finset.mem_union_left _ h2
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨0, ?_, h2⟩)
        simp [Fin.succ_pos]
    · obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 h1
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j.succ, ?_, hyj⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Fin.succ_lt_succ_iff.2 hj

variable (P) in
theorem nest_eq_zero {ω : Disorder} {o : ℤ} (hP : P.Valid) (hX : WellFormed P ω o X) :
    ∀ (m : ℕ) (w : Fin m → Weak.AccIx P X) (K : Finset (Fin X.part.n)) (F : Op L),
      MFI.SupportedOn (X.part.phys K) F → ¬ WeakB.RetK (P := P) K w → Weak.nest P X F w = 0 := by
  intro m
  induction m with
  | zero =>
    intro w K F _ hR
    exact absurd (fun i => i.elim0) hR
  | succ m ih =>
    intro w K F hF hR
    rw [WeakB.nest_cons]
    by_cases h0 : (Weak.tBook X (w 0).1.1 (w 0).1.2 ∩ K).Nonempty
    · refine ih _ (K ∪ Weak.tBook X (w 0).1.1 (w 0).1.2) _ ?_ fun h => hR (retK_cons w h0 h)
      have := WeakB.supp_comm (WeakB.Ahat_supp hP hX (w 0)) hF
      rw [← X.part.phys_union, Finset.union_comm] at this
      exact this
    · have hc : comm (Weak.Ahat P X (w 0).1.1 (w 0).1.2) F = 0 := by
        have hd : Disjoint (Weak.tBook X (w 0).1.1 (w 0).1.2) K :=
          Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 h0)
        have := BoundedMBL.commute_supported_disjoint (WeakB.Ahat_supp hP hX (w 0)) hF
          (phys_disjoint hd)
        unfold comm; rw [this.eq, sub_self]
      rw [hc]
      exact nest_zero _

/-! ### The frame -/

theorem exp_unitary_conj (S : unitaryGroup (Config L) ℂ) (A : Op L) :
    exp (star (S : Op L) * A * (S : Op L)) = star (S : Op L) * exp A * (S : Op L) := by
  let y : (Op L)ˣ := ⟨star (S : Op L), (S : Op L), Matrix.UnitaryGroup.star_mul_self S,
    Unitary.coe_mul_star_self S⟩
  exact NormedSpace.exp_units_conj y A

end NormJ9

end PX
