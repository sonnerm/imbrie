import imbrie.QPCyl

/-! # QPMembers · the explicit members of `Ev`: mask and original-box gap; Lemma B1

Round QA (2026-12-07), designer DP. Design: `QP_design.md` §2.3.

Sources. Mask member `𝓜_J = {|Γ_x| < τ_0, x ∈ J}`: `rule_spec.md` (RS) 3.c.1, MR §3 (M), member of
the key `(a, J)` only when `a ≤ a_0|J|` (the restriction is in `QPEvents.maskMem`). Gap member
`𝓛_{a,J} = {¬HasGap (boxHam γ ω (min J) |J|) δ_a}`, `δ_a = (√(C_dim a) + 1) ε^{κ_B a}`: MR §3 (L),
CC D7, RS 3.c.1 [rev2], `CP2_Interaction_Comparison.md` (23). It is a member of the key
`(a, Ĵ)`, `Ĵ = [min J − 1, max J]`, because `boxHam` reads both boundary bonds.

**Lemma B1** (MR §4, `CP2_Cylinders.md` "B1 and its limits"): `boxHam γ ω o n` depends on `ω` only
through the blocks `o − 1, …, o + n − 1` (`boxHam_congr`); hence the gap set of `J = [lo + 1, hi]` is
a cylinder over the blocks `[lo, hi] = box (a, lo, hi)` (`gapSet_depOn`). Proved here.

Non-degenerate instances: `maskSet_ne` (a sample in, a sample out), `boxHam_congr_example` (two
samples that differ off the box have the same box Hamiltonian). -/

set_option autoImplicit false

noncomputable section
open MBL ImbrieModel QPCyl

namespace QPMembers

/-! ## The mask member -/

/-- `𝓜_T`: every transverse coordinate of `T` is below `τ_0` in absolute value (RS 3.c.1). -/
def maskSet (τ0 : ℝ) (T : Finset ℤ) : Set Disorder :=
  {ω | ∀ x ∈ T, |transverse ω x| < τ0}

theorem maskSet_depOn (τ0 : ℝ) (T : Finset ℤ) : DepOn (maskSet τ0 T) T := by
  intro ω ω' h hm x hx
  rw [← (h x hx).2.1]
  exact hm x hx

theorem maskSet_ne : constSample 0 ∈ maskSet 1 {0} ∧ constSample 2 ∉ maskSet 1 {0} := by
  refine ⟨fun x _ => by simp only [transverse, constSample, abs_zero, zero_lt_one], fun h => ?_⟩
  have := h 0 (Finset.mem_singleton_self 0)
  norm_num [transverse, constSample] at this

/-! ## Lemma B1 and the gap member -/

/-- **Lemma B1.** `boxHam γ ω o n` reads only the blocks `o − 1, …, o + n − 1`. -/
theorem boxHam_congr {γ : ℝ} {ω ω' : Disorder} {o : ℤ} {n : ℕ}
    (h : BlockEq (Finset.Icc (o - 1) (o + n - 1)) ω ω') : boxHam γ ω o n = boxHam γ ω' o n := by
  have hf : ∀ i : Fin n, field ω (o + (i.val : ℤ)) = field ω' (o + (i.val : ℤ)) := by
    intro i
    have := i.isLt
    exact (h _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
  have ht : ∀ i : Fin n, transverse ω (o + (i.val : ℤ)) = transverse ω' (o + (i.val : ℤ)) := by
    intro i
    have := i.isLt
    exact (h _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.1
  have hb : ∀ k : Fin (n + 1), bond ω (o + (k.val : ℤ) - 1) = bond ω' (o + (k.val : ℤ) - 1) := by
    intro k
    have := k.isLt
    exact (h _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.2
  have hE : ∀ s : Config n, bareEnergy ω o s = bareEnergy ω' o s := by
    intro s
    unfold bareEnergy
    simp only [hf, hb]
  unfold boxHam bareDiagonal flipTerm
  simp only [hE, ht]

/-- `𝓛`'s set for the interval `J = [lo + 1, hi]`: the box Hamiltonian of `J` (both boundary
bonds read) has no gap `δ`. -/
def gapSet (γ δ : ℝ) (lo hi : ℤ) : Set Disorder :=
  {ω | ¬ HeavyTail.HasGap (boxHam γ ω (lo + 1) (hi - lo).toNat) δ}

/-- **B1 for the gap member**: a cylinder over the blocks `[lo, hi]` (the canonical box `Ĵ`). -/
theorem gapSet_depOn (γ δ : ℝ) {lo hi : ℤ} (h : lo ≤ hi) :
    DepOn (gapSet γ δ lo hi) (Finset.Icc lo hi) := by
  intro ω ω' e hm
  have e' : BlockEq (Finset.Icc (lo + 1 - 1) (lo + 1 + ((hi - lo).toNat : ℕ) - 1)) ω ω' := by
    have h1 : lo + 1 - 1 = lo := by ring
    have h2 : lo + 1 + (((hi - lo).toNat : ℕ) : ℤ) - 1 = hi := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    rw [h1, h2]
    exact e
  change ¬ HeavyTail.HasGap (boxHam γ ω' (lo + 1) (hi - lo).toNat) δ
  rw [← boxHam_congr e']
  exact hm

/-- The threshold of the gap member `δ_a = (√(C_dim a) + 1) ε^{κ_B a}` (MR §3 (L)). -/
def gapThr (Cdim ε κB : ℝ) (a : ℕ) : ℝ := (Real.sqrt (Cdim * a) + 1) * ε ^ (κB * a)

theorem gapThr_pos {Cdim ε κB : ℝ} (hε : 0 < ε) (a : ℕ) : 0 < gapThr Cdim ε κB a := by
  unfold gapThr
  have := Real.sqrt_nonneg (Cdim * a)
  have := Real.rpow_pos_of_pos hε (κB * a)
  positivity

/-- Instance of B1: two samples that differ only at block `5` have the same Hamiltonian on the
box `[0, 3]` (blocks `-1, …, 3`). -/
theorem boxHam_congr_example (γ : ℝ) :
    boxHam γ (constSample 0) 0 4 =
      boxHam γ ((fun x => if x = 5 then 7 else 0, (fun _ => 0, fun _ => 0)) : Disorder) 0 4 := by
  apply boxHam_congr
  intro x hx
  rw [Finset.mem_Icc] at hx
  have : x ≠ 5 := by omega
  simp only [field, transverse, bond, constSample, this, ↓reduceIte, and_self]

end QPMembers
