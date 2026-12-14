import imbrie.PXNormDrel
import imbrie.PXTableAcc
import imbrie.PXInvWeakB
import imbrie.PMControls

/-! # PX · the residual norm (spec 6.41–6.42)

`norm_R_le'`: the work order's `norm_R_le` with `Hist P ω o X` and `0 ≤ C_invt` added. For a
short `g` of grade `n`: `R_g = g^off + Σ_{t ∈ Acc} [Â_t, D]`, `[Â_t, D] = [Â_t, D^rel_t]` (`T2f`),
`‖Â_t‖ ≤ M_t` (W7), `‖D^rel_t‖ ≤ (3 + c_+ + C_ref) |I(Σ_t)| ≤ (3 + c_+ + C_ref) C_ph p_t`
(`norm_Drel_le'`, W6), `Σ_t M_t p_t ≤ K_sh K_e C_ph² Ξ (1+n)^5 M_g` (`sum_acc_M_le'`, constants as
frozen), `‖g^off‖ ≤ 2 M_g`; closing: `Small.res`. For a long `g`, `R_g = F_g` and (J6). -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace PX

open MBL ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

namespace NormR

theorem norm_pinch_le (A : Op L) : ‖pinch A‖ ≤ ‖A‖ := by
  simpa [MFI.opNorm_eq, pinch] using PMControls.opNorm_diag_le A

theorem norm_goff_le {X : State L} (i : X.ord.idx) :
    ‖Weak.goff X i‖ ≤ 2 * ‖(X.ord.entry i).op‖ := by
  unfold Weak.goff Weak.gd
  have := norm_pinch_le (X.ord.entry i).op
  have := norm_sub_le (X.ord.entry i).op (pinch (X.ord.entry i).op)
  linarith

theorem norm_comm_le' (A B : Op L) : ‖comm A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  unfold comm
  have h1 := norm_mul_le A B
  have h2 := norm_mul_le B A
  have := norm_sub_le (A * B) (B * A)
  rw [mul_comm ‖B‖ ‖A‖] at h2; linarith

theorem comm_sum_left {ι : Type*} (s : Finset ι) (A : ι → Op L) (B : Op L) :
    comm (∑ t ∈ s, A t) B = ∑ t ∈ s, comm (A t) B := by
  unfold comm
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem tM_nonneg {X : State L} (hP : P.Valid) (h0 : J0 ω o X) (i : X.ord.idx)
    (t : ShellIx X.aIdx) : 0 ≤ Weak.tM P X i t := by
  unfold Weak.tM Params.M
  exact mul_nonneg (WeakA.tWeight_pos P ω o hP h0 i t).le (pow_nonneg (Γ_nonneg P hP) _)

theorem M_nonneg {X : State L} (hP : P.Valid) (h0 : J0 ω o X) (i : X.ord.idx) :
    0 ≤ P.M (X.ord.entry i).weight (X.ord.entry i).grade := by
  unfold Params.M
  exact mul_nonneg (h0.ord i).2.2.le (pow_nonneg (Γ_nonneg P hP) _)

end NormR

open NormR

section Table
variable {X : State L} (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0) (hω : AJGood.UnitBox ω)
  (hX : WellFormed P ω o X)
include hP hS hω hX

/-- The commutator part of a short residual: `‖[Â_g, D]‖ ≤ Y (3 + c_+ + C_ref) (1+n)^5 M_g`. -/
theorem norm_comm_Aghat_le (hH : Hist P ω o X) (hC : 0 ≤ P.Cinvt) {i : X.ord.idx}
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
      _ ≤ 2 * Weak.tM P X i t * (c * (P.Cph * Weak.tGrade P X i t)) := by
          gcongr
          exact hD.trans (mul_le_mul_of_nonneg_left hacc1 hc0)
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
          (1 + (X.ord.entry i).grade) ^ 5 * P.M (X.ord.entry i).weight (X.ord.entry i).grade) := by
        gcongr
    _ = _ := by unfold Params.Y; ring

/-- **Amendment 2.8.1.** The residual of an admitted crowded principal is the low-frequency part
`schur((1 - χ)(·/δ_g)) e g^off` of `g^off` (no shell is capped: `Â_g = A_g`, T2(a)). Decision T:
`δ_g` is the window `Weak.win` (`= δ_n` with the default `rq`), replaced by `Weak.gapScale` at a
zero window (`Weak.loScale`). -/
theorem R_eq_lo {i : X.ord.idx} (hi : i ∈ Weak.short P X) (hc : Weak.Crowded P X i) :
    Weak.R P X i = AHMultiplier.schur (AHMultiplier.residualBump P.χ)
      (fun s => Weak.eref X s / Weak.loScale P X i) (Weak.goff X i) := by
  have hadm : Weak.Admitted P X i := by
    by_contra h
    exact (Finset.mem_filter.1 hi).2 (Or.inr ⟨hc, h⟩)
  have hacc : Weak.acc P X i = Weak.shells X i :=
    Finset.filter_true_of_mem fun t ht => (hadm t ht).1
  have hcap : ∀ t, Weak.cap P X i t = 1 := fun t => by simp [Weak.cap, hc]
  have hAg : Weak.Aghat P X i = Weak.Ag P X i := by
    unfold Weak.Aghat
    rw [hacc, ← T2a P ω o hP hX hi]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Weak.Ahat, hcap]
  have hnl : ¬ Weak.IsLong P X i := (Finset.mem_filter.1 hi).2
  have hDdiag : X.D.IsDiag := by
    intro a b hab
    unfold State.D
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun j _ => hX.j9.diag j hab
  have hDherm : X.D.IsHermitian := by
    unfold Matrix.IsHermitian State.D
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => hX.j0.atom_herm j
  have hDre : ∀ s, X.D s s = ((Weak.eref X s : ℝ) : ℂ) := by
    intro s
    have h := hDherm.apply s s
    unfold Weak.eref
    exact (Complex.conj_eq_iff_re.1 h).symm
  unfold Weak.R
  simp only [hnl, ↓reduceIte]
  rw [hAg]
  ext s t
  have hl : (comm (Weak.Ag P X i) X.D) s t =
      Weak.Ag P X i s t * (X.D t t) - X.D s s * Weak.Ag P X i s t := by
    unfold comm
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have h1 : ∑ b, Weak.Ag P X i s b * X.D b t = Weak.Ag P X i s t * X.D t t :=
      Finset.sum_eq_single t (fun b _ hb => by rw [hDdiag hb, mul_zero]) (by simp)
    have h2 : ∑ b, X.D s b * Weak.Ag P X i b t = X.D s s * Weak.Ag P X i s t :=
      Finset.sum_eq_single s (fun b _ hb => by rw [hDdiag (Ne.symm hb), zero_mul]) (by simp)
    rw [h1, h2]
  rw [Matrix.add_apply, hl, hDre, hDre]
  have hx := Weak.mul_fd P X i s t
  unfold Weak.Ag AHMultiplier.schur
  simp only [AHMultiplier.residualBump, AHMultiplier.residualSymbol,
    HasCompactSupport.toSchwartzMap_toFun]
  have hxs : Weak.eref X s / Weak.loScale P X i - Weak.eref X t / Weak.loScale P X i
      = (Weak.eref X s - Weak.eref X t) / Weak.loScale P X i := by ring
  rw [hxs]
  have hx' : ((Weak.eref X s - Weak.eref X t : ℝ) : ℂ) *
      ((Weak.fd P X i (Weak.eref X s - Weak.eref X t) : ℝ) : ℂ) =
      ((P.χ.χ ((Weak.eref X s - Weak.eref X t) / Weak.loScale P X i) : ℝ) : ℂ) := by
    exact_mod_cast hx
  push_cast at hx' ⊢
  linear_combination (-(Weak.goff X i s t)) * hx'

/-- **6.41–6.42.** The work order's `norm_R_le` with `Hist` and `0 ≤ C_invt` added. -/
theorem norm_R_le' (hH : Hist P ω o X) (hC : 0 ≤ P.Cinvt) {i : X.ord.idx}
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
        _ ≤ (16 * P.Cres) * (2 * Mg) := by gcongr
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
          have h2m : Mg ≤ (1 + n) ^ 5 * Mg := by simpa using mul_le_mul_of_nonneg_right hn hMg0
          linarith
      _ ≤ P.Cres * (1 + n) ^ 5 * Mg := by
          gcongr

end Table

end PX
