import imbrie.PXCountWord

/-! # PXCount · 6.27, 6.28 and the induction over clocks (T3(a),(b))

* `promoted_le`, `resNew_le` (6.27): the registers grow only at the clock of their grade, by at
  most `D^p`, resp. `C_res (1+p)^5 D^p`.
* `Run.inventory` : along a run with schedule `a_0 = 1`, `a_k < a_{k+1} ≤ 2 a_k`, at every
  clock `k`: (J10) at `D_{k-1}`, the shell inventory 6.14, the word inventory 6.26 at `D_k`, the
  floor 6.20, and the registers. -/

open scoped ENNReal
open Real

noncomputable section
namespace PX.Count

namespace Pass

open Classical

variable {Site : Type} {K : Consts} (X : Pass Site K)

/-- **6.27 (positive atoms)**: the weight promoted at `(y,p)` is at most the ledger's. -/
lemma promoted_le (y : Site) (p : ℕ) : X.promoted y p ≤ X.recInv y p := by
  refine ENNReal.tsum_le_tsum fun g => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | exact bot_le | exact absurd h1.2.2 h2

lemma promoted_eq_zero (y : Site) {p : ℕ} (hp : ¬ (X.a ≤ p ∧ p < X.b)) : X.promoted y p = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun g => ?_
  rw [ite_eq_right_iff]
  intro h
  exact absurd (h.2.2.2 ▸ h.1) hp

/-- **6.27 (residuals)**: the residual weight created at `(y,p)` is at most
`C_res (1+p)^5` times the ledger's (`C_res ≥ 1` covers the long records of W4′). -/
lemma resNew_le (hK : K.Ok) (y : Site) (p : ℕ) :
    X.resNew y p ≤ ENNReal.ofReal (K.Cres * (1 + (p : ℝ)) ^ 5) * X.recInv y p := by
  unfold resNew recInv
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun g => ?_
  by_cases h : X.sel g ∧ X.ranchor g = y ∧ X.rgrade g = p
  · rw [ite_eq_left h, ite_eq_left (show X.ranchor g = y ∧ X.rgrade g = p from ⟨h.2.1, h.2.2⟩),
      ← h.2.2]
    split_ifs
    · have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (K.Cres * (1 + (X.rgrade g : ℝ)) ^ 5) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have := hK.Cres_ge
        have : (1 : ℝ) ≤ (1 + (X.rgrade g : ℝ)) ^ 5 :=
          one_le_pow₀ (by linarith [(X.rgrade g).cast_nonneg (α := ℝ)])
        nlinarith
      calc X.rweight g = 1 * X.rweight g := (one_mul _).symm
        _ ≤ _ := by gcongr
    · exact le_rfl
  · rw [ite_eq_right h]; exact bot_le

lemma resNew_eq_zero (y : Site) {p : ℕ} (hp : ¬ (X.a ≤ p ∧ p < X.b)) : X.resNew y p = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun g => ?_
  rw [ite_eq_right_iff]
  intro h
  exact absurd (h.2.2 ▸ h.1) hp

end Pass

/-! ### The schedule -/

lemma Dpre_zero (K : Consts) (a : ℕ → ℕ) : Dpre K a 0 = 1 := by simp [Dpre]

lemma Dpre_succ (K : Consts) (a : ℕ → ℕ) (k : ℕ) :
    Dpre K a (k + 1) = Dnext K (Dpre K a k) (a k) := by
  simp only [Dpre, Dnext, Finset.sum_range_succ, mul_add, Real.exp_add, mul_div_assoc]

lemma Dnext_ge (K : Consts) {D : ℝ} (hD : 0 ≤ D) {a : ℕ} (ha : 1 ≤ a) : D ≤ Dnext K D a := by
  unfold Dnext
  have hC : 0 ≤ Cinvt K := le_trans (by norm_num) (le_max_left _ _)
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hl : 0 ≤ log (exp 1 * a) := Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
  have : 1 ≤ exp (Cinvt K * log (exp 1 * a) / a) := Real.one_le_exp (by positivity)
  nlinarith

lemma Dpre_ge_one (K : Consts) (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (k : ℕ) : 1 ≤ Dpre K a k := by
  induction k with
  | zero => rw [Dpre_zero]
  | succ k ih => rw [Dpre_succ]; exact ih.trans (Dnext_ge K (by linarith) (ha k))

lemma Dpre_mono (K : Consts) (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (k : ℕ) :
    Dpre K a k ≤ Dpre K a (k + 1) := by
  rw [Dpre_succ]; exact Dnext_ge K (by linarith [Dpre_ge_one K a ha k]) (ha k)

-- `Schedule` (now (Sch), with the shell floors) moved to `PXCountDefs` (crowding amendment).

/-! ### The induction over clocks -/

namespace Run

variable {Site : Type} {K : Consts} (R : Run Site K)

/-- The joint invariant of the induction: (J10) at `D_{k-1}` and the registers, which vanish at
grades `≥ a_k` (they only record promotions and residuals of earlier clocks). -/
def Inv (θ : ℝ) (k : ℕ) : Prop :=
  (∀ y p, (R.X k).recInv y p ≤ ENNReal.ofReal (Dpre (K.crowd (c2 θ)) R.ash k) ^ p) ∧
  (∀ y p, R.Nplus k y p ≤ ENNReal.ofReal (Dpre (K.crowd (c2 θ)) R.ash k) ^ p) ∧
  (∀ y p, R.a k ≤ p → R.Nplus k y p = 0) ∧
  (∀ y p, R.NR k y p ≤ ENNReal.ofReal (K.Cres * (1 + (p : ℝ)) ^ 5) *
    ENNReal.ofReal (Dpre (K.crowd (c2 θ)) R.ash k) ^ p) ∧
  (∀ y p, R.a k ≤ p → R.NR k y p = 0)

lemma pow_le_succ (K' : Consts) (ha : ∀ k, 1 ≤ R.ash k) (k p : ℕ) :
    ENNReal.ofReal (Dpre K' R.ash k) ^ p ≤ ENNReal.ofReal (Dpre K' R.ash (k + 1)) ^ p := by
  gcongr
  exact Dpre_mono K' R.ash ha k

theorem inv_all (hK : K.Ok) (hs : Schedule R.a R.ash) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hδ : ∀ k, ENNReal.ofReal (Dpre (K.crowd (c2 θ)) R.ash k) * (R.X k).δ ≤ ENNReal.ofReal θ) :
    ∀ k, R.Inv θ k := by
  have ha := hs.one_le
  have hsh := hs.one_le_ash
  set K' := K.crowd (c2 θ) with hK'
  intro k
  induction k with
  | zero =>
    refine ⟨fun y p => ?_, fun y p => ?_, fun y p _ => ?_, fun y p => ?_, fun y p _ => ?_⟩
    · rw [Dpre_zero, ENNReal.ofReal_one, one_pow]; exact R.init y p
    · simp [Nplus]
    · simp [Nplus]
    · simp [NR]
    · simp [NR]
  | succ k ih =>
    obtain ⟨hrec, hN, hN0, hR, hR0⟩ := ih
    have hXa : (R.X k).a = R.a k := R.floor_a k
    have hXb : (R.X k).b = R.a (k + 1) := R.floor_b k
    have hXs : (R.X k).ashell = R.ash k := R.floor_sh k
    have hD := Dpre_ge_one K' R.ash hsh k
    have hpos : ∀ z j, (R.X k).posInv z j ≤ ENNReal.ofReal (Dpre K' R.ash k) ^ j :=
      fun z j => (R.posReg k z j).trans (hN z j)
    refine ⟨fun y p => ?_, fun y p => ?_, fun y p hp => ?_, fun y p => ?_, fun y p hp => ?_⟩
    · refine (R.carry k y p).trans ?_
      have := (R.X k).outInv_le hK (hXs ▸ hsh k) (by rw [hXa, hXb]; exact (hs.lt k).le) hD
        hθ0 hθ1 (hδ k) hrec hpos y p
      rw [hXs, ← Dpre_succ, ENNReal.ofReal_pow (by linarith [Dpre_ge_one K' R.ash hsh (k + 1)])]
        at this
      exact this
    · simp only [Nplus, Finset.sum_range_succ]
      by_cases hp : R.a k ≤ p
      · have h0 : R.Nplus k y p = 0 := hN0 y p hp
        simp only [Nplus] at h0
        rw [h0, zero_add]
        exact ((R.X k).promoted_le y p).trans ((hrec y p).trans (R.pow_le_succ K' hsh k p))
      · rw [(R.X k).promoted_eq_zero y (by rw [hXa]; omega), add_zero]
        exact (hN y p).trans (R.pow_le_succ K' hsh k p)
    · simp only [Nplus, Finset.sum_range_succ]
      have h0 : R.Nplus k y p = 0 := hN0 y p ((hs.lt k).le.trans hp)
      simp only [Nplus] at h0
      rw [h0, zero_add, (R.X k).promoted_eq_zero y (by rw [hXa, hXb]; omega)]
    · simp only [NR, Finset.sum_range_succ]
      by_cases hp : R.a k ≤ p
      · have h0 : R.NR k y p = 0 := hR0 y p hp
        simp only [NR] at h0
        rw [h0, zero_add]
        refine ((R.X k).resNew_le hK y p).trans ?_
        gcongr
        exact (hrec y p).trans (R.pow_le_succ K' hsh k p)
      · rw [(R.X k).resNew_eq_zero y (by rw [hXa]; omega), add_zero]
        refine (hR y p).trans ?_
        gcongr
        exact Dpre_mono K' R.ash hsh k
    · simp only [NR, Finset.sum_range_succ]
      have h0 : R.NR k y p = 0 := hR0 y p ((hs.lt k).le.trans hp)
      simp only [NR] at h0
      rw [h0, zero_add, (R.X k).resNew_eq_zero y (by rw [hXa, hXb]; omega)]

/-- **T3(a),(b) along a run** (spec §5 T3, §6.1–6.2). At every clock `k`, with
`D_{k-1} = Dpre K a k` and `D_k = Dpre K a (k+1)`:
(J10) for the ledger and the positive atoms at `D_{k-1}`; the accepted shells (6.14); the ledger
after the pass (6.26) at `D_k`, with floor `b_k` (6.20); the registers `N⁺`, `N^R` (6.27). -/
theorem inventory (hK : K.Ok) (hs : Schedule R.a R.ash) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hδ : ∀ k, ENNReal.ofReal (Dpre (K.crowd (c2 θ)) R.ash k) * (R.X k).δ ≤ ENNReal.ofReal θ)
    (k : ℕ) :
    (∀ y p, (R.X k).recInv y p ≤ ENNReal.ofReal (Dpre (K.crowd (c2 θ)) R.ash k) ^ p) ∧
    (∀ z j, (R.X k).posInv z j ≤ ENNReal.ofReal (Dpre (K.crowd (c2 θ)) R.ash k) ^ j) ∧
    (∀ y q, (R.X k).shellInv y q ≤ ENNReal.ofReal (Psh (K.crowd (c2 θ)) q) *
      ENNReal.ofReal (Dpre (K.crowd (c2 θ)) R.ash k) ^ q) ∧
    (∀ y p, (R.X k).outInv y p ≤ ENNReal.ofReal (Dpre (K.crowd (c2 θ)) R.ash (k + 1)) ^ p) ∧
    (∀ y p, p < R.a (k + 1) → (R.X k).outInv y p = 0) ∧
    (∀ y p, R.Nplus k y p ≤ ENNReal.ofReal (Dpre (K.crowd (c2 θ)) R.ash k) ^ p) ∧
    (∀ y p, R.NR k y p ≤ ENNReal.ofReal (K.Cres * (1 + (p : ℝ)) ^ 5) *
      ENNReal.ofReal (Dpre (K.crowd (c2 θ)) R.ash k) ^ p) := by
  have hsh := hs.one_le_ash
  obtain ⟨hrec, hN, -, hR, -⟩ := R.inv_all hK hs hθ0 hθ1 hδ k
  have hpos : ∀ z j, (R.X k).posInv z j ≤ ENNReal.ofReal (Dpre (K.crowd (c2 θ)) R.ash k) ^ j :=
    fun z j => (R.posReg k z j).trans (hN z j)
  have hXa : (R.X k).a = R.a k := R.floor_a k
  have hXb : (R.X k).b = R.a (k + 1) := R.floor_b k
  have hXs : (R.X k).ashell = R.ash k := R.floor_sh k
  have hD := Dpre_ge_one (K.crowd (c2 θ)) R.ash hsh k
  refine ⟨hrec, hpos, (R.X k).shellInv_le hK hθ0 hθ1 (hδ k) hrec hpos, fun y p => ?_,
    fun y p hp => ?_, hN, hR⟩
  · have := (R.X k).outInv_le hK (hXs ▸ hsh k) (by rw [hXa, hXb]; exact (hs.lt k).le) hD
      hθ0 hθ1 (hδ k) hrec hpos y p
    rw [hXs, ← Dpre_succ,
      ENNReal.ofReal_pow (by linarith [Dpre_ge_one (K.crowd (c2 θ)) R.ash hsh (k + 1)])]
      at this
    exact this
  · exact (R.X k).outInv_eq_zero_of_lt (by rw [hXa, hXb]; exact (hs.lt k).le)
      (by rw [hXa, hXb, hXs]; exact hs.step k) y (by rw [hXb]; exact hp)

end Run
end PX.Count
