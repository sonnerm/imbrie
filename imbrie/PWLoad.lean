import imbrie.PWWeakPres
import imbrie.PXRunT3

/-! # PW · the pending cohort at a state and the pending load (T3′(d), T4′(b) ingredients)

* `pendInv` (T3′(d), state level): in a well-formed state with history, the pending records with
  anchor `y` and grade `p` have total norm at most `C_res (1+p)^5 q_*^p`. From (J6).pend,
  `Hist.resReg` and (J10).Nres. (2026-12-06: with `GHist`; summability from per-grade
  finiteness, not `Summable.of_finite` on a finite index, which W10′ does not have.) No run, no forcing: it holds for every pending record, old or new,
  origin record or word, because `N^R` of the gated pass counts all of them (`PW.wstate`).
* `pendLoad P L π = 2 L C_res Σ_{p ≥ π} (1+p)^5 q_*^p`: the pending load of T4′ when every
  nonzero pending record has grade `≥ π` (BSO 5.4, "pending floor"). Summable for `q_* < 1`
  (`pendLoad_summable`; so the bound is not the `tsum = 0` of a divergent series), and `→ 0` as
  `π → ∞` (`pendLoad_tendsto`; that lemma alone would also hold for a divergent series, which is why
summability is a separate theorem). -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset Filter

namespace PX.PW

open ImbrieModel

variable {P : Params} {ω : Disorder} {o : ℤ} {L : ℕ}

theorem resW_nonneg {n : ℕ} (g : PRecord L n) (hg : 0 ≤ g.weight)
    (y : Fin L) (p : ℕ) : 0 ≤ g.resW y p := by
  unfold PRecord.resW; split_ifs <;> simp [hg]

/-- **T3′(d), pending cohort at a state**: pending records with anchor `y`, grade `p` have total
norm at most `C_res (1+p)^5 q_*^p`. -/
theorem pendInv (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hS : P.Small θ0) (hK : P.Compat K)
    {X : State L} (hX : WellFormed P ω o X) (hH : GHist P ω o X) (y : Fin L) (p : ℕ)
    (s : Finset X.pend.idx)
    (hs : ∀ q ∈ s, (X.pend.entry q).anchor = y ∧ (X.pend.entry q).grade = p) :
    ∑ q ∈ s, ‖(X.pend.entry q).op‖ ≤ P.Cres * (1 + p) ^ 5 * P.qstar ^ p := by
  obtain ⟨hq, -, R, hR⟩ := hH
  have hΓ := Params.Γ_nonneg hP
  have hw : ∀ q, 0 ≤ (X.pend.entry q).resW y p := fun q =>
    resW_nonneg _ (hX.j0.pend q).2.2.1.le y p
  have hsum : Summable fun q => (X.pend.entry q).resW y p := resW_summable_of_pendGF hq y p
  have hraw : 0 ≤ ∑ r, (R.kind r).resW y p := by
    refine sum_nonneg fun r _ => ?_
    cases h : R.kind r with
    | res p' x α =>
      have := (hR.resData r p' x α h).2.1
      simp only [RawKind.resW]; split_ifs <;> linarith
    | _ => simp [RawKind.resW]
  have h1 : ∑ q ∈ s, (X.pend.entry q).weight ≤ P.Cres * (1 + p) ^ 5 * P.Dprev X.k ^ p := by
    calc ∑ q ∈ s, (X.pend.entry q).weight = ∑ q ∈ s, (X.pend.entry q).resW y p :=
          sum_congr rfl fun q hq => by
            unfold PRecord.resW; simp [hs q hq]
      _ ≤ ∑' q, (X.pend.entry q).resW y p := hsum.sum_le_tsum _ fun q _ => hw q
      _ ≤ X.Nres y p := by have := hR.resReg y p; linarith
      _ ≤ _ := hX.j10.Nres y p
  calc ∑ q ∈ s, ‖(X.pend.entry q).op‖ ≤ ∑ q ∈ s, (X.pend.entry q).weight * P.Γ ^ p :=
        sum_le_sum fun q hq => by
          have := hX.j6.pend q; rw [(hs q hq).2] at this; exact this
    _ = P.Γ ^ p * ∑ q ∈ s, (X.pend.entry q).weight := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ P.Γ ^ p * (P.Cres * (1 + p) ^ 5 * P.Dprev X.k ^ p) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hΓ p)
    _ = P.Cres * (1 + p) ^ 5 * (P.Γ ^ p * P.Dprev X.k ^ p) := by ring
    _ ≤ P.Cres * (1 + p) ^ 5 * P.qstar ^ p := by
        have hc : 0 ≤ P.Cres * (1 + (p : ℝ)) ^ 5 := by have := hP.Cres; positivity
        exact mul_le_mul_of_nonneg_left (Params.Γ_Dprev_le θ0 K hP hS hK X.k p) hc

/-! ## The pending load -/

/-- The summand `(1+p)^5 q_*^p`. -/
def loadTerm (P : Params) (p : ℕ) : ℝ := (1 + (p : ℝ)) ^ 5 * P.qstar ^ p

/-- **The pending load** `2 L C_res Σ_{p ≥ π} (1+p)^5 q_*^p` (written as the tail `Σ_j f(j+π)`). -/
def pendLoad (P : Params) (L π : ℕ) : ℝ := 2 * L * P.Cres * ∑' j : ℕ, loadTerm P (j + π)

theorem qstar_lt_one (θ0 : ℝ) (hS : P.Small θ0) : P.qstar < 1 :=
  lt_of_le_of_lt hS.q (by linarith [hS.θ_le])

theorem qstar_nonneg (hP : P.Valid) : 0 ≤ P.qstar :=
  mul_nonneg (Real.exp_pos _).le (Params.Γ_nonneg hP)

theorem loadTerm_summable (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0) :
    Summable (loadTerm P) := by
  have hq0 := qstar_nonneg hP
  have hq1 := qstar_lt_one θ0 hS
  have h5 := summable_pow_mul_geometric_of_norm_lt_one 5
    (show ‖P.qstar‖ < 1 by rw [Real.norm_of_nonneg hq0]; exact hq1)
  have hg := summable_geometric_of_lt_one hq0 hq1
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) ((h5.add hg).mul_left 32)
  · exact mul_nonneg (by positivity) (pow_nonneg hq0 p)
  · have hx : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have key : (1 + (p : ℝ)) ^ 5 ≤ 32 * ((p : ℝ) ^ 5 + 1) := by
      rcases le_total (p : ℝ) 1 with h | h
      · have : (1 + (p : ℝ)) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        have : (0 : ℝ) ≤ (p : ℝ) ^ 5 := by positivity
        nlinarith
      · have : (1 + (p : ℝ)) ^ 5 ≤ (2 * p) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        have : (2 * (p : ℝ)) ^ 5 = 32 * (p : ℝ) ^ 5 := by ring
        nlinarith
    unfold loadTerm
    have hq := pow_nonneg hq0 p
    calc (1 + (p : ℝ)) ^ 5 * P.qstar ^ p ≤ 32 * ((p : ℝ) ^ 5 + 1) * P.qstar ^ p :=
          mul_le_mul_of_nonneg_right key hq
      _ = 32 * ((p : ℝ) ^ 5 * P.qstar ^ p + P.qstar ^ p) := by ring

/-- **The pending load tends to zero** as the pending floor tends to infinity. -/
theorem pendLoad_tendsto (L : ℕ) {π : ℕ → ℕ}
    (hπ : Tendsto π atTop atTop) : Tendsto (fun k => pendLoad P L (π k)) atTop (nhds 0) := by
  have h := (tendsto_sum_nat_add (loadTerm P)).comp hπ
  have := h.const_mul (2 * (L : ℝ) * P.Cres)
  simpa [pendLoad] using this

end PX.PW
