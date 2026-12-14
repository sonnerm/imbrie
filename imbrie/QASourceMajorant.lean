import imbrie.QUJetOcc

/-!
# Uniform sum of majorants for the prefix atoms

The bound is placed outside the choice of label and of the point
on the field line. This allows different maximal diagonal entries
and different mean-value points for different atoms.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel ImbrieModel.Prefix ImbrieModel.CrowdedRun QUJetOcc

namespace QASourceMajorant
variable {L : ℕ} {d : Setup} {ω : ℝ → Disorder} {μ : ℤ → Bool}
    {lam K : ℝ} {y₀ : ℤ} {C C₁ : ℝ}

def rate (ω : ℝ → Disorder) (lam K : ℝ) (y₀ : ℤ) (x : Occ d L false) : ℝ :=
  lam⁻¹ * (if (x.term (ω 0)).visit.Mem (y₀ - d.o) then W d ω K x else 0)

theorem nonneg (h : Hyp d ω 0 lam K y₀ C C₁) (x : Occ d L false) :
    0 ≤ rate ω lam K y₀ x := by
  unfold rate
  exact mul_nonneg (inv_nonneg.mpr h.lam0) (ite_nonneg (W_nonneg h x) le_rfl)

theorem row (h : ∀ t, Hyp d ω t lam K y₀ C C₁) (hl : 0 < lam)
    {x : Occ d L false} (hx : ∀ t, RJ d ω μ t lam K x) (w : Config L) (s t : ℝ) :
    |(x.term (ω t)).row w - (x.term (ω s)).row w| ≤ rate ω lam K y₀ x * |t - s| := by
  have hd := ((hx 0).1.smooth w).differentiable one_ne_zero
  have hm := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => hd u)
    (fun u _ => by rw [Real.norm_eq_abs]; exact abs_deriv_le (h u) hl (hx u) w)
    (Set.mem_univ s) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs, rate] using hm

theorem identity (k : ℕ) (xs : List (Occ d L false))
    (hd : ∀ x ∈ xs, (x.term (ω 0)).degree ≤ k) :
    (xs.map (rate ω lam K y₀)).sum =
      lam⁻¹ * K⁻¹ * ∑ m ∈ Finset.range (k+1),
        (|d.γ| * K) ^ m * AFCount.symbolicMass xs (ω 0) m (y₀ - d.o) := by
  induction xs with
  | nil => simp [AFCount.symbolicMass, Inventory.tally]
  | cons x xs ih =>
    let p := (x.term (ω 0)).degree
    let seen := (x.term (ω 0)).visit.Mem (y₀ - d.o)
    have hp : p ∈ Finset.range (k+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hd x List.mem_cons_self))
    have he (m : ℕ) : AFCount.symbolicMass (x :: xs) (ω 0) m (y₀ - d.o) =
        (if p = m ∧ seen then |x.α| else 0) + AFCount.symbolicMass xs (ω 0) m (y₀ - d.o) := rfl
    have hc : ∑ m ∈ Finset.range (k+1), (|d.γ| * K) ^ m *
        (if p = m ∧ seen then |x.α| else 0) =
        if seen then (|d.γ| * K) ^ p * |x.α| else 0 := by
      by_cases hv : seen
      · simp only [hv, and_true, ite_true, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq _ p, ite_eq_left hp]
      · simp [hv]
    rw [List.map_cons, List.sum_cons, ih (fun y hy => hd y (List.mem_cons_of_mem _ hy))]
    simp_rw [he, mul_add, Finset.sum_add_distrib, hc]
    simp only [rate, W, p, seen]
    split_ifs <;> ring

theorem total (h : Hyp d ω 0 lam K y₀ C C₁) (hl : 0 < lam) (N k : ℕ)
    (hBP : |d.γ| * K * AFCountInduct.prefixBase d k ≤ 1) :
    ((Producer.run d μ (ω 0) L N k).diagonal.map (rate ω lam K y₀)).sum ≤
      lam⁻¹ * ((k + 1) * (|d.γ| * AFCountInduct.prefixBase d k)) := by
  let xs := (Producer.run d μ (ω 0) L N k).diagonal
  have hd : ∀ x ∈ xs, (x.term (ω 0)).degree ≤ k := by
    intro x hx
    obtain ⟨ed, -⟩ := Producer.run_eval d μ (ω 0) (ω 0) L N k
    have hm : x.term (ω 0) ∈ (Prefix.run d.χ d.n N μ d.γ (ω 0) d.o L k).diagonal := by
      rw [← ed]; exact List.mem_map.mpr ⟨x,hx,rfl⟩
    exact (Prefix.run_diagonal _ _ _ _ _ _ _ _ _ _ hm).2
  rw [identity k xs hd]
  let B := AFCountInduct.prefixBase d k
  have hB : 0 < B := AFCountInduct.prefixBase_pos d k
  have hK := h.K0
  have hm (m : ℕ) (_ : m ∈ Finset.range (k+1)) :
      (|d.γ| * K) ^ m * AFCount.symbolicMass xs (ω 0) m (y₀ - d.o) ≤ |d.γ| * K * B := by
    have hn : 0 ≤ |d.γ| * K * B := by positivity
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, AFCountLocal.symbolic_zero, mul_zero]
      exact hn
    · have hi := ((AFCountInduct.run_inventory d μ (ω 0) L N k) (y₀ - d.o) m).2
      exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (|d.γ| * K) ^ m)).trans
        ((mul_pow (|d.γ| * K) B m).symm.trans_le
          (pow_le_of_le_one hn hBP (Nat.pos_iff_ne_zero.mp hpos)))
  have hs := Finset.sum_le_sum hm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ lam⁻¹ * K⁻¹)).trans_eq ?_
  unfold B
  push_cast
  field_simp

end QASourceMajorant
