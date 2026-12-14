import imbrie.QAGaugeGateStock
import imbrie.QAGaugeWeightRows
import imbrie.I1RLDefs
import imbrie.QFEcFrz
import imbrie.QPConstExCI
import imbrie.QFEcHr

/-! # Total variation on a full residual layer -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.PW I1RLDefs QFEcFrz QPConstExCI

namespace QAGauge.Budget
open Triangle

variable {L j k m N n : ℕ} {T : QUNv.TwoRun L} {b : CD.Key} {g₀ R : QUO2aRun.Bix → ℝ} {U : Finset (Fin L)}
  {κ : Type} {ε Wc u : ℝ} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
  {A r : ℕ → ℝ}

theorem layer_cost_bound {L : ℕ} {V : Finset (Fin L)} {C D ε : ℝ} {k p : ℕ}
    (hC : 0 ≤ C) (hD : 1 ≤ D) (hε : 0 < ε) (hsmall : 8 * D ^ 2 * ε ≤ 1)
    (hk : k ≤ p) (hV : V.card ≤ 3456 * p) :
    (k : ℝ) * (3 * (V.card : ℝ) + 2 * cohort V (2*p) C D) ≤
      (16 * rawFactor C) * ε ^ (-(1 * (p : ℝ))) := by
  have hbase : 8 * D ^ 2 ≤ ε⁻¹ := by rw [← one_div,le_div_iff₀ hε]; exact hsmall
  have h2 : (p : ℝ) ≤ 2 ^ p := by
    have hp : (p : ℝ) + 1 ≤ 2 ^ p := by exact_mod_cast I1G1Aux.succ_le_two_pow p
    linarith
  have hk' : (k : ℝ) ≤ 2 ^ p := (Nat.cast_le.2 hk).trans h2
  have hv : (V.card : ℝ) ≤ 3456 * (2 ^ p) :=
    (show (V.card : ℝ) ≤ 3456 * p by exact_mod_cast hV).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have h1 : 1 ≤ (2 : ℝ) ^ p * D ^ (2*p) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ hD)
  have hc : 3 * (V.card : ℝ) ≤ 3 * (3456 * (2 : ℝ) ^ p) * (2 ^ p * D ^ (2*p)) :=
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 3)).trans
      (le_mul_of_one_le_right (by positivity) h1)
  unfold cohort
  push_cast
  calc
    _ ≤ (2 : ℝ) ^ p * (3 * (3456 * (2 : ℝ) ^ p) * (2 ^ p * D ^ (2*p)) +
          2 * ((3456 * 2 ^ p) * (2 * 2 ^ p) * (C * D ^ (2*p)))) := by
      refine mul_le_mul hk' (add_le_add hc ?_) (by positivity) (by positivity)
      gcongr
    _ = (16 * rawFactor C) * (8 * D ^ 2) ^ p := by
      rw [mul_pow,show (8 : ℝ) = 2 ^ 3 by norm_num,← pow_mul,← pow_mul]
      unfold rawFactor
      ring
    _ ≤ (16 * rawFactor C) * (ε⁻¹) ^ p := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbase _) (by unfold rawFactor; positivity)
    _ = _ := by rw [one_mul,Real.rpow_neg hε.le,Real.rpow_natCast,inv_pow]


structure Layer (T : QUNv.TwoRun L) (j n : ℕ) (U : Finset (Fin L)) (ε : ℝ) : Prop where
  grade : QPConstEx.aT (j+1) ≤ n
  card : U.card ≤ 3456*n
  floors : LocalFloor T U j
  now : Before (T.rA j).Y U ε j
  prev : ∀ k < j, T.W.P.b (T.zA k).st.k ≤ 2*n ∧
      ∃ Z : GState L, Inventory Z.st U (2*n) QPConstEx.CresT (32*DsT) ∧ Nonempty (LocIso U (T.zA k) Z)

theorem Layer.cost (h : Layer T j n U ε)
    (he : 0 < ε) (hsm : 8 * (32*DsT)^2 * ε ≤ 1) :
    ∑ i, localCost U (T.rA j).Y (rawA T j) i ≤ 16 * stockBound ε n := by
  have hj : j+1 ≤ n := (QPConstEx.aT_strictMono.id_le _).trans h.grade
  obtain ⟨Z,hZ,⟨E⟩⟩ := h.now.raw n h.grade
  unfold localCost
  rw [Finset.sum_add_distrib]
  refine (add_le_add (raw_cost h.floors h.prev) (ncost_sum hZ E)).trans ?_
  have hc : 0 ≤ QPConstEx.CresT := zero_le_two.trans QPConstEx.CresT_ge_two
  have hd : 1 ≤ 32 * DsT := by linarith only [one_le_DsT]
  have hw : 0 ≤ cohort U (2*n) QPConstEx.CresT (32 * DsT) := by unfold cohort; positivity
  have hh := layer_cost_bound hc hd he hsm hj h.card
  rw [Nat.cast_succ,mul_assoc (16:ℝ) (rawFactor QPConstEx.CresT)] at hh
  unfold stockBound
  linarith only [hh,hw]

theorem local_envelope {Y : GState L} {m : Y.st.aIdx → ℝ} {tb : κ → Y.st.aIdx → ℝ}
    (hW : 0 ≤ Wc) (he : 0 < ε) (hu : ε ≤ 1) (hr : 0 ≤ u)
    (ht : LocalBound U Wc ε u φ Y tb m) (c : κ) (i : Y.st.aIdx)
    (hne : (aSupp Y i).Nonempty) (hi : aSupp Y i ⊆ U) :
    aBd Wc ε u φ Y tb c i ≤ localCost U Y m i * QPS2.env Wc ε u 1 0 0 (QRS4C.sFloor (φ c) U) := by
  have h := QRS4C.sFloor_anti (φ c) hi (fun h => (hne.ne_empty h).elim)
  rw [localCost_eq hi m]
  by_cases hh : (Y.st.atom i).IsTable
  · rw [aBd_tab hh,ite_eq_left hh,←env_lin]
    exact (ht c i hi).trans (QRS4C.env_anti hW he.le hu hr _ _ h)
  rw [aBd_ntab hh,ite_eq_right hh,←env_lin]
  refine (QRS4C.env_anti hW he.le hu hr _ _ h).trans ?_
  unfold QPS2.env
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he hu
    (mul_le_mul_of_nonneg_left (max_le_max (max_le_max (by simp) le_rfl) le_rfl) hr)) (by positivity)

theorem Layer.variation (h : Layer T j n U ε)
    (he : 0 < ε) (hu : ε ≤ 1) (hsm : 8 * (32*DsT)^2 * ε ≤ 1)
    (hW : 0 ≤ Wc) (hr : 0 ≤ u) (hd : ∀ c, 0 ≤ dv c)
    (hR : ∀ i < j, 0 ≤ A (i+1) ∧ A (i+1) ≤ Wc ∧ u ≤ r (i+1))
    (s : Finset (T.rA j).Y.st.aIdx)
    (hs : ∀ i ∈ s, (aSupp (T.rA j).Y i).Nonempty ∧ aSupp (T.rA j).Y i ⊆ U) :
    ∑ i ∈ s, ∑ c ∈ S, aBd Wc ε u φ (T.rA j).Y ((rateLedger T A r ε φ).a j) c i * dv c ≤
      16 * flat Wc ε u S φ dv n U := by
  have ht : LocalBound U Wc ε u φ (T.rA j).Y ((rateLedger T A r ε φ).a j) (rawA T j) := by
    intro c i hi
    have hl := QFEcHr.ledAR_le T (fun m => A (m+1)) (fun m => r (m+1)) Wc u ε φ
      he hu j hR c i
    exact hl.trans (raw_bounds h.floors hW he hu hr φ c (.inl i) hi)
  have hp := (h.cost he hsm).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hv := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => localCost_nonneg U (T.rA j).Y (rawA T j) i)).trans hp
  unfold flat
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← Finset.sum_mul,← mul_assoc,env_lin,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hd c)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (QPS2.env_nonneg hW he.le 1 0 0 (QRS4C.sFloor (φ c) U)))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => local_envelope hW he hu hr ht c i (hs i hi).1 (hs i hi).2

end QAGauge.Budget
