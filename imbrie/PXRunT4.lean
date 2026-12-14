import imbrie.PXRunT3
import imbrie.PMControls

/-! # PX · T4 along a run: the replay identity and the diagonalization error

* `Run.replay` (T4(a)): (J9) with no pending record (forced), the reference diagonal.
* `Run.error` (T4(b)): `PMControls.error_of_replay` with `E = Σ' F_g`; `‖E‖ ≤ Σ' ‖F_g‖`, and every
  finite subfamily is split by anchor (`L` values) and grade (`≥ a_k`, (J4)), each block bounded
  by `Run.normInv`; the grades give a geometric tail `q_*^{a_k}/(1-q_*)`.
* T4(c) is `δk_tendsto` (`PXDelta`).

Both carry the added hypothesis `hflag` of `Run.wellFormed'`. -/

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace PX

open MBL ImbrieModel

variable {P : Params} {ω : Disorder} {o : ℤ}

/-- A finite set of exponents `≥ a` sums to at most the geometric tail. -/
theorem sum_pow_le_tail {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (a : ℕ) (G : Finset ℕ)
    (hG : ∀ p ∈ G, a ≤ p) : ∑ p ∈ G, q ^ p ≤ q ^ a / (1 - q) := by
  have hinj : Set.InjOn (fun p => p - a) G := by
    intro x hx y hy h
    have := hG x hx; have := hG y hy
    simp only at h; omega
  calc ∑ p ∈ G, q ^ p = ∑ p ∈ G, q ^ a * q ^ (p - a) :=
        sum_congr rfl fun p hp => by rw [← pow_add, Nat.add_sub_cancel' (hG p hp)]
    _ = q ^ a * ∑ j ∈ G.image (fun p => p - a), q ^ j := by rw [sum_image hinj, mul_sum]
    _ ≤ q ^ a * ∑' j : ℕ, q ^ j :=
        mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun j _ => pow_nonneg hq0 j)
          (pow_nonneg hq0 a)
    _ = q ^ a / (1 - q) := by rw [tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

section RunLevel
variable {L : ℕ} (R : Run P ω o L) (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (ha0 : P.a 0 = 1)
  (hS : P.Small θ0) (hK : P.Compat K) (hω : AJGood.UnitBox ω) (hflag : ∀ k, FlagOk (R.step k))
include hP ha0 hS hK hω hflag

/-- **T4(a), replay**: `S U H U* S* = D + Σ' F_g` with `D` diagonal. -/
theorem Run.replay (k : ℕ) :
    (R.st k).work (boxHam P.γ ω o L) = (R.st k).D + ∑' i, ((R.st k).ord.entry i).op ∧
      ((R.st k).D).IsDiag := by
  have hX := R.wf θ0 K hP ha0 hS hK hω hflag k
  have hQ : (R.st k).NoPending := R.toNRun_forced.noPending k
  refine ⟨?_, ?_⟩
  · have : IsEmpty (R.st k).pend.idx := hQ
    have e : ∑' q : (R.st k).pend.idx, ((R.st k).pend.entry q).op = 0 := tsum_empty
    rw [hX.j9.replay, e, add_zero]
  · intro s t hst
    unfold State.D
    rw [Matrix.sum_apply]
    exact sum_eq_zero fun j _ => hX.j9.diag j hst

/-- The ledger of clock `k` has total norm at most `L q_*^{a_k}/(1 - q_*)`. -/
theorem Run.tsum_norm_le (k : ℕ) :
    ∑' i, ‖((R.st k).ord.entry i).op‖ ≤ L * (P.qstar ^ P.a k / (1 - P.qstar)) := by
  have hX := R.wf θ0 K hP ha0 hS hK hω hflag k
  have hclk : (R.st k).k = k := R.clock k
  have hq0 : 0 ≤ P.qstar := mul_nonneg (Real.exp_pos _).le (Params.Γ_nonneg hP)
  have hq1 : P.qstar < 1 := lt_of_le_of_lt hS.q (by linarith [hS.θ_le])
  refine hX.j9.sum_ord.tsum_le_of_sum_le fun s => ?_
  rw [← sum_fiberwise s (fun i => ((R.st k).ord.entry i).anchor)]
  calc ∑ y : Fin L, ∑ i ∈ s with ((R.st k).ord.entry i).anchor = y, ‖((R.st k).ord.entry i).op‖
      ≤ ∑ _y : Fin L, P.qstar ^ P.a k / (1 - P.qstar) := by
        refine sum_le_sum fun y _ => ?_
        set s' := s.filter fun i => ((R.st k).ord.entry i).anchor = y
        rw [← sum_fiberwise_of_maps_to (g := fun i => ((R.st k).ord.entry i).grade)
          (t := s'.image fun i => ((R.st k).ord.entry i).grade)
          (fun i hi => mem_image_of_mem _ hi)]
        refine (sum_le_sum fun p _ => ?_).trans
          (sum_pow_le_tail hq0 hq1 (P.a k) _ fun p hp => ?_)
        · refine R.normInv θ0 K hP ha0 hS hK hω hflag k y p _ fun i hi => ?_
          rw [mem_filter] at hi
          exact ⟨(mem_filter.1 hi.1).2, hi.2⟩
        · obtain ⟨i, -, rfl⟩ := mem_image.1 hp
          have := hX.j4.ord i
          rwa [hclk] at this
    _ = L * (P.qstar ^ P.a k / (1 - P.qstar)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **T4(b), error**: the off-diagonal part of the working Hamiltonian at clock `k` has norm at
most `δ_k(L) = 2 L q_*^{a_k}/(1 - q_*)`. -/
theorem Run.error (k : ℕ) :
    opNorm (PMLimit.offDiag ((R.st k).work (boxHam P.γ ω o L))) ≤ P.δk L k := by
  have hX := R.wf θ0 K hP ha0 hS hK hω hflag k
  obtain ⟨hrep, hD⟩ := R.replay θ0 K hP ha0 hS hK hω hflag k
  have h1 := PMControls.error_of_replay hD hrep
  refine h1.trans ?_
  rw [MFI.opNorm_eq]
  have h2 := norm_tsum_le_tsum_norm hX.j9.sum_ord
  have h3 := R.tsum_norm_le θ0 K hP ha0 hS hK hω hflag k
  unfold Params.δk
  have : 2 * (L * (P.qstar ^ P.a k / (1 - P.qstar))) = 2 * L * P.qstar ^ P.a k / (1 - P.qstar) := by
    ring
  linarith

end RunLevel

end PX
