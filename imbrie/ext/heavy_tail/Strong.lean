import imbrie.ext.heavy_tail.Main
import imbrie.ext.heavy_tail.OffResonant

/-!
# Strong fields in an arbitrary direction

A frozen site whose field is large is a weak link whatever the direction of the field. The
transverse part of its bond operators has norm of order one, but it flips the spin, which
costs twice the field. A unitary close to one removes it to first order
(`HeavyTail.exists_rotation`), and what is left is of second order, far below the gap.

Two neighbouring frozen sites with equal heavy fields would exchange their spins at no cost.
The hypothesis `Strong` asks that this happens only for pairs in `Site.res n`, which the
recursion counts as a failure of the interval and which must be rare (`Site.law_res'`). In
the law of this file the heavy field of a site of level `k` takes about `Q k` different
values, read off the same site variable, so two neighbours agree with probability about
`1 / Q n`. The law is the same at every site.

* `HeavyTail.restorable_of_strong`: the Ising bond and the bounded background can be
  restored when their transverse words flip off-resonant heavy spins.
* `HeavyTail.strong`: the site law. With `k = ⌊(2|l|)⁻⁴⌋` the level, the heavy part of the
  field is `(Q k / 2) (1 + ⌊Q k |l|⌋)` (zero for `k = 0`), and the tilt of the field axis is
  an arbitrary measurable function of `l`.
* `HeavyTail.strong_isPLIOMLocalized`: ensemble PLIOM localization for this law.
-/

open MBL Matrix MeasureTheory

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace HeavyTail

open WeakLink (Disorder law field bondVar ensembleCutLevel Bounded)

/-! ### Signs of a configuration and matrix entries -/

theorem anti_mul_left {R : Type*} [Ring R] {z a b : R} (ha : z * a = -(a * z))
    (hb : Commute b z) : z * (a * b) = -(a * b * z) := by
  rw [← mul_assoc, ha, neg_mul, mul_assoc, ← hb.eq, ← mul_assoc]

theorem anti_mul_right {R : Type*} [Ring R] {z a b : R} (ha : Commute a z)
    (hb : z * b = -(b * z)) : z * (a * b) = -(a * b * z) := by
  rw [← mul_assoc, ← ha.eq, mul_assoc, hb, mul_neg, ← mul_assoc]

theorem pauli_two_mul_zero : pauli 2 * pauli 0 = -(pauli 0 * pauli 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli]

/-- `σ^z` and `σ^x` at the same site anticommute. -/
theorem siteZ_mul_siteX {n : ℕ} (j : Fin n) :
    siteOp j (pauli 2) * siteOp j (pauli 0) = -(siteOp j (pauli 0) * siteOp j (pauli 2)) := by
  rw [MFI.siteOp_mul_siteOp, MFI.siteOp_mul_siteOp, pauli_two_mul_zero,
    show -(pauli 0 * pauli 2) = (-1 : ℂ) • (pauli 0 * pauli 2) by simp, Anderson.siteOp_smul]
  simp

/-- A bond operator commutes with `σ^z` at another site, and at its own site if it has no
transverse part. -/
theorem zeta_commute_z {n : ℕ} (j c : Fin n) (a b : ℝ) (hb : j = c → b = 0) :
    Commute (siteOp j (zeta a b)) (siteOp c (pauli 2)) := by
  by_cases hj : j = c
  · subst hj
    rw [siteOp_zeta, hb rfl]
    simp only [Complex.ofReal_zero, zero_smul, add_zero]
    exact (Commute.refl _).smul_left _
  · exact Anderson.siteOp_commute hj _ _

private theorem conj_z {n : ℕ} (U₀ : Matrix.unitaryGroup (Config n) ℂ) (j : Fin n)
    (hU : Commute (U₀ : Op n) (siteOp j (pauli 2))) :
    star (U₀ : Op n) * siteOp j (pauli 2) = siteOp j (pauli 2) * star (U₀ : Op n) := by
  have h1 : star (U₀ : Op n) * (U₀ : Op n) = 1 := Unitary.coe_star_mul_self U₀
  have h2 : (U₀ : Op n) * star (U₀ : Op n) = 1 := Unitary.coe_mul_star_self U₀
  calc star (U₀ : Op n) * siteOp j (pauli 2)
      = star (U₀ : Op n) * siteOp j (pauli 2) * ((U₀ : Op n) * star (U₀ : Op n)) := by
        rw [h2, mul_one]
    _ = star (U₀ : Op n) * (siteOp j (pauli 2) * (U₀ : Op n)) * star (U₀ : Op n) := by
        simp only [mul_assoc]
    _ = star (U₀ : Op n) * ((U₀ : Op n) * siteOp j (pauli 2)) * star (U₀ : Op n) := by
        rw [hU.eq]
    _ = star (U₀ : Op n) * (U₀ : Op n) * siteOp j (pauli 2) * star (U₀ : Op n) := by
        simp only [mul_assoc]
    _ = _ := by rw [h1, one_mul]

/-- An operator commuting with `σ^z_j`, conjugated by a unitary commuting with `σ^z_j`, has
entries only between configurations that agree at `j`. -/
theorem entry_of_commute {n : ℕ} (U₀ : Matrix.unitaryGroup (Config n) ℂ) (T : Op n) (j : Fin n)
    (hU : Commute (U₀ : Op n) (siteOp j (pauli 2))) (hT : Commute T (siteOp j (pauli 2)))
    (s t : Config n) (h : ((U₀ : Op n) * T * star (U₀ : Op n)) s t ≠ 0) : s j = t j := by
  have hc : siteOp j (pauli 2) * ((U₀ : Op n) * T * star (U₀ : Op n)) =
      (U₀ : Op n) * T * star (U₀ : Op n) * siteOp j (pauli 2) := by
    calc siteOp j (pauli 2) * ((U₀ : Op n) * T * star (U₀ : Op n))
        = (siteOp j (pauli 2) * (U₀ : Op n)) * T * star (U₀ : Op n) := by simp only [mul_assoc]
      _ = (U₀ : Op n) * (siteOp j (pauli 2) * T) * star (U₀ : Op n) := by
          rw [← hU.eq]; simp only [mul_assoc]
      _ = (U₀ : Op n) * T * (siteOp j (pauli 2) * star (U₀ : Op n)) := by
          rw [← hT.eq]; simp only [mul_assoc]
      _ = _ := by rw [← conj_z U₀ j hU]; simp only [mul_assoc]
  rw [Anderson.siteOp_pauli_two] at hc
  have he := congrFun (congrFun hc s) t
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  by_contra hne
  have hz : Anderson.zsign (s j) ≠ Anderson.zsign (t j) := by
    unfold Anderson.zsign
    intro h'
    apply hne
    have h1 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    rcases h1 (s j) with a | a <;> rcases h1 (t j) with b | b <;> rw [a, b] at h' ⊢ <;>
      norm_num at h'
  apply h
  have : (Anderson.zsign (s j) - Anderson.zsign (t j)) *
      ((U₀ : Op n) * T * star (U₀ : Op n)) s t = 0 := by linear_combination he
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd (sub_eq_zero.1 h0) hz
  · exact h0

/-- An operator anticommuting with `σ^z_j`, conjugated by a unitary commuting with `σ^z_j`,
has entries only between configurations that differ at `j`. -/
theorem entry_of_anti {n : ℕ} (U₀ : Matrix.unitaryGroup (Config n) ℂ) (T : Op n) (j : Fin n)
    (hU : Commute (U₀ : Op n) (siteOp j (pauli 2)))
    (hT : siteOp j (pauli 2) * T = -(T * siteOp j (pauli 2)))
    (s t : Config n) (h : ((U₀ : Op n) * T * star (U₀ : Op n)) s t ≠ 0) : s j ≠ t j := by
  have hc : siteOp j (pauli 2) * ((U₀ : Op n) * T * star (U₀ : Op n)) =
      -((U₀ : Op n) * T * star (U₀ : Op n) * siteOp j (pauli 2)) := by
    calc siteOp j (pauli 2) * ((U₀ : Op n) * T * star (U₀ : Op n))
        = (siteOp j (pauli 2) * (U₀ : Op n)) * T * star (U₀ : Op n) := by simp only [mul_assoc]
      _ = (U₀ : Op n) * (siteOp j (pauli 2) * T) * star (U₀ : Op n) := by
          rw [← hU.eq]; simp only [mul_assoc]
      _ = -((U₀ : Op n) * T * (siteOp j (pauli 2) * star (U₀ : Op n))) := by
          rw [hT]; simp only [mul_assoc, mul_neg, neg_mul]
      _ = _ := by rw [← conj_z U₀ j hU]; simp only [mul_assoc]
  rw [Anderson.siteOp_pauli_two] at hc
  have he := congrFun (congrFun hc s) t
  rw [Matrix.neg_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  intro heq
  apply h
  rw [heq] at he
  have hz : Anderson.zsign (t j) ≠ 0 := by
    unfold Anderson.zsign
    split_ifs <;> norm_num
  have : (2 * Anderson.zsign (t j)) * ((U₀ : Op n) * T * star (U₀ : Op n)) s t = 0 := by
    linear_combination he
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 (mul_ne_zero two_ne_zero hz)
  · exact h0

theorem zi_sub_of_ne {a b : Fin 2} (h : a ≠ b) :
    ((zi a : ℤ) : ℝ) - ((zi b : ℤ) : ℝ) = 2 ∨ ((zi a : ℤ) : ℝ) - ((zi b : ℤ) : ℝ) = -2 := by
  have h1 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  rcases h1 a with ha | ha <;> rcases h1 b with hb | hb <;> subst ha <;> subst hb <;>
    simp [zi] at h ⊢ <;> norm_num

variable [Site]

/-! ### Off-resonant operators -/

/-- The heavy part of the field of site `k` of an interval. -/
def hw (ω : Disorder) (o n : ℕ) (fr : Bool) (k : ℕ) : ℝ := Fd ω o n fr k - Fs ω o n fr k

/-- In the eigenbasis of the frozen interval the operator only connects configurations whose
heavy energies differ by at least the scale. -/
def OffRes (ω : Disorder) (o n : ℕ) (fr : Bool) (U₀ : Matrix.unitaryGroup (Config n) ℂ)
    (T : Op n) : Prop :=
  ∀ s t, ((U₀ : Op n) * T * star (U₀ : Op n)) s t ≠ 0 →
    (Q n : ℝ) ≤ |heavyE ω o n fr s - heavyE ω o n fr t|

section

variable {ω : Disorder} {o n : ℕ} {fr : Bool} {U₀ : Matrix.unitaryGroup (Config n) ℂ}

theorem OffRes.zero : OffRes ω o n fr U₀ 0 := by
  intro s t h
  simp at h

theorem OffRes.add {T T' : Op n} (h : OffRes ω o n fr U₀ T) (h' : OffRes ω o n fr U₀ T') :
    OffRes ω o n fr U₀ (T + T') := by
  intro s t hst
  rw [mul_add, add_mul, Matrix.add_apply] at hst
  by_cases h0 : ((U₀ : Op n) * T * star (U₀ : Op n)) s t = 0
  · rw [h0, zero_add] at hst
    exact h' s t hst
  · exact h s t h0

theorem OffRes.smul {T : Op n} (c : ℂ) (h : OffRes ω o n fr U₀ T) :
    OffRes ω o n fr U₀ (c • T) := by
  intro s t hst
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hst
  exact h s t (right_ne_zero_of_mul hst)

theorem OffRes.sum {ι : Type*} (S : Finset ι) (T : ι → Op n)
    (h : ∀ i ∈ S, OffRes ω o n fr U₀ (T i)) : OffRes ω o n fr U₀ (∑ i ∈ S, T i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using OffRes.zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem heavyE_sub (s t : Config n) :
    heavyE ω o n fr s - heavyE ω o n fr t =
      ∑ k : Fin n, hw ω o n fr k.val * (((zi (s k) : ℤ) : ℝ) - ((zi (t k) : ℤ) : ℝ)) := by
  unfold heavyE hw
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- An operator that flips one heavy site is off resonance. -/
theorem offRes_single (T : Op n) (k : Fin n)
    (hU : ∀ j : Fin n, hw ω o n fr j.val ≠ 0 → Commute (U₀ : Op n) (siteOp j (pauli 2)))
    (hanti : siteOp k (pauli 2) * T = -(T * siteOp k (pauli 2)))
    (hcomm : ∀ j : Fin n, j ≠ k → hw ω o n fr j.val ≠ 0 → Commute T (siteOp j (pauli 2)))
    (hk : (Q n : ℝ) ≤ 2 * |hw ω o n fr k.val|) : OffRes ω o n fr U₀ T := by
  intro s t hst
  have hQ : (0 : ℝ) < Q n := by exact_mod_cast Q_pos n
  have hk0 : hw ω o n fr k.val ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hk
    linarith
  rw [heavyE_sub, Finset.sum_eq_single k]
  · have hne := entry_of_anti U₀ T k (hU k hk0) hanti s t hst
    rw [abs_mul]
    rcases zi_sub_of_ne hne with h | h <;> rw [h] <;> norm_num <;> linarith
  · intro j _ hj
    by_cases hj0 : hw ω o n fr j.val = 0
    · rw [hj0, zero_mul]
    · rw [entry_of_commute U₀ T j (hU j hj0) (hcomm j hj hj0) s t hst, sub_self, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- An operator that flips two heavy sites with different fields is off resonance. -/
theorem offRes_pair (T : Op n) (k k' : Fin n) (hkk : k ≠ k')
    (hU : ∀ j : Fin n, hw ω o n fr j.val ≠ 0 → Commute (U₀ : Op n) (siteOp j (pauli 2)))
    (hanti : siteOp k (pauli 2) * T = -(T * siteOp k (pauli 2)))
    (hanti' : siteOp k' (pauli 2) * T = -(T * siteOp k' (pauli 2)))
    (hcomm : ∀ j : Fin n, j ≠ k → j ≠ k' → hw ω o n fr j.val ≠ 0 →
      Commute T (siteOp j (pauli 2)))
    (hk0 : hw ω o n fr k.val ≠ 0) (hk0' : hw ω o n fr k'.val ≠ 0)
    (hd : (Q n : ℝ) ≤ 2 * |hw ω o n fr k.val - hw ω o n fr k'.val|)
    (hs : (Q n : ℝ) ≤ 2 * |hw ω o n fr k.val + hw ω o n fr k'.val|) :
    OffRes ω o n fr U₀ T := by
  intro s t hst
  rw [heavyE_sub, Finset.sum_eq_add k k' hkk]
  · have hne := entry_of_anti U₀ T k (hU k hk0) hanti s t hst
    have hne' := entry_of_anti U₀ T k' (hU k' hk0') hanti' s t hst
    have e1 : |hw ω o n fr k.val * 2 + hw ω o n fr k'.val * 2| =
        2 * |hw ω o n fr k.val + hw ω o n fr k'.val| := by
      rw [← add_mul, abs_mul]; norm_num; ring
    have e2 : |hw ω o n fr k.val * 2 + hw ω o n fr k'.val * -2| =
        2 * |hw ω o n fr k.val - hw ω o n fr k'.val| := by
      rw [show hw ω o n fr k.val * 2 + hw ω o n fr k'.val * -2 =
        (hw ω o n fr k.val - hw ω o n fr k'.val) * 2 by ring, abs_mul]; norm_num; ring
    have e3 : |hw ω o n fr k.val * -2 + hw ω o n fr k'.val * 2| =
        2 * |hw ω o n fr k.val - hw ω o n fr k'.val| := by
      rw [show hw ω o n fr k.val * -2 + hw ω o n fr k'.val * 2 =
        -((hw ω o n fr k.val - hw ω o n fr k'.val) * 2) by ring, abs_neg, abs_mul]; norm_num; ring
    have e4 : |hw ω o n fr k.val * -2 + hw ω o n fr k'.val * -2| =
        2 * |hw ω o n fr k.val + hw ω o n fr k'.val| := by
      rw [show hw ω o n fr k.val * -2 + hw ω o n fr k'.val * -2 =
        -((hw ω o n fr k.val + hw ω o n fr k'.val) * 2) by ring, abs_neg, abs_mul]; norm_num; ring
    rcases zi_sub_of_ne hne with h | h <;> rcases zi_sub_of_ne hne' with h' | h' <;>
      rw [h, h']
    · rw [e1]; exact hs
    · rw [e2]; exact hd
    · rw [e3]; exact hd
    · rw [e4]; exact hs
  · intro j _ hj
    by_cases hj0 : hw ω o n fr j.val = 0
    · rw [hj0, zero_mul]
    · rw [entry_of_commute U₀ T j (hU j hj0) (hcomm j hj.1 hj.2 hj0) s t hst, sub_self,
        mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h
  · intro h
    exact absurd (Finset.mem_univ k') h

end

/-! ### The restored transverse parts -/

/-- The transverse part restored at site `k`. -/
def dB (ω : Disorder) (o n : ℕ) (fl fr : Bool) (N k : ℕ) : ℝ :=
  Bd ω o n fl fr N k - Bd ω o n fl fr n k

theorem Bd_mem (ω : Disorder) (o n : ℕ) (fl fr : Bool) (N k : ℕ) :
    0 ≤ Bd ω o n fl fr N k ∧ Bd ω o n fl fr N k ≤ 1 := by
  unfold Bd
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨cb_nonneg _, cb_le_one _⟩

theorem hw_eq_zero {ω : Disorder} {o n : ℕ} {fl fr : Bool} {k : ℕ}
    (hz : ¬ Fz ω o n fl fr n k) : hw ω o n fr k = 0 := by
  have h1 : ¬ (k + 1 = n ∧ fr = true) := fun h => hz (Or.inr (Or.inl h))
  have h2 : ¬ frz n (bondVar ω (o + k)) := fun h => hz (Or.inr (Or.inr h))
  simp only [hw, Fd, Fs, h1, h2, ↓reduceIte, sub_self]

/-- A site whose transverse part is restored is frozen at the scale of the interval, and its
field has a heavy part. -/
theorem restored_site (hS : Strong) {ω : Disorder} {o n : ℕ} {fl fr : Bool} {N : ℕ}
    (hn : 1 ≤ n) (hN : N = 0 ∨ n ≤ N) {k : ℕ} (hd : dB ω o n fl fr N k ≠ 0) :
    frz n (bondVar ω (o + k)) ∧ Bd ω o n fl fr n k = 0 ∧
      hw ω o n fr k = pin (o + k) (bondVar ω (o + k)) ∧
      pin (o + k) (bondVar ω (o + k)) ≠ 0 ∧
      ∃ m : ℕ, 1 ≤ m ∧ 2 * hw ω o n fr k = m * Q n := by
  have hFz (h : Fz ω o n fl fr N k) : Fz ω o n fl fr n k := by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (frz_of_le h hn ?_))
      rcases hN with h0 | h0
      · exact absurd h.1 (by omega)
      · exact h0
  unfold dB at hd
  by_cases h1 : Fz ω o n fl fr N k
  · rw [Bd_of_Fz h1, Bd_of_Fz (hFz h1), sub_self] at hd
    exact absurd rfl hd
  · by_cases h2 : Fz ω o n fl fr n k
    · rw [Bd_of_not_Fz h1, Bd_of_Fz h2, sub_zero] at hd
      have hf : frz n (bondVar ω (o + k)) := by
        rcases h2 with h | h | h
        · exact absurd (Or.inl h) h1
        · exact absurd (Or.inr (Or.inl h)) h1
        · exact h
      have hr : ¬ (k + 1 = n ∧ fr = true) := fun h => h1 (Or.inr (Or.inl h))
      have hwk : hw ω o n fr k = pin (o + k) (bondVar ω (o + k)) := by
        simp only [hw, Fd, Fs, hr, hf, ↓reduceIte, mag]
        ring
      have ht : tilt (bondVar ω (o + k)) ≠ 0 := fun h => hd (cb_eq_zero_of_tilt h)
      have hp := hS.pin_ne_zero n (o + k) _ hf ht
      obtain ⟨m, hm⟩ := pin_of_frz (o + k) hf
      refine ⟨hf, Bd_of_Fz h2, hwk, hp, m, ?_, by rw [hwk, hm]⟩
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0] at hm
        simp only [Nat.cast_zero, zero_mul, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hm
        exact absurd hm hp
      · exact h0
    · rw [Bd_of_not_Fz h1, Bd_of_not_Fz h2, sub_self] at hd
      exact absurd rfl hd

omit [Site] in
/-- The scale is at least its prefactor. -/
theorem Q_ge {n : ℕ} (hn : 1 ≤ n) : (2560 * (n : ℝ) ^ 2 * 8 ^ n) ≤ Q n := by
  have hQ : (0 : ℝ) < Q n := by exact_mod_cast Q_pos n
  have h1 := (Q_inv_mul hn).trans (gap_le_one hn)
  rw [inv_mul_le_iff₀ hQ, mul_one] at h1
  exact h1


omit [Site] in
private theorem factor_anti {n : ℕ} (i : Fin n) {a} (h : flips a) :
    siteOp i (pauli 2) * factor i a = -(factor i a * siteOp i (pauli 2)) := by
  obtain ⟨b,rfl,hb⟩ := h
  change siteOp i (pauli 2) * siteOp i (pauli b) = _
  simp only [factor, MFI.siteOp_mul_siteOp]
  have e : pauli 2 * pauli b = (-1 : ℂ) • (pauli b * pauli 2) := by
    ext x y
    fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all [pauli]
  rw [e, Anderson.siteOp_smul]; simp

omit [Site] in
theorem word_anti (n k : ℕ) (w : Word) (j : Fin n)
    (hj : (k = j.val ∧ flips w.1) ∨ (k+1 = j.val ∧ flips w.2)) :
    siteOp j (pauli 2) * wordOp k w = -(wordOp k w * siteOp j (pauli 2)) := by
  unfold wordOp
  split
  · rename_i hk
    cases e : w.2 with
    | none =>
      rcases hj with ⟨hj,hf⟩ | ⟨_,b,hb,_⟩
      · simpa only [show (⟨k,hk⟩ : Fin n) = j from Fin.ext hj] using factor_anti (a := w.1) j hf
      · simp [e] at hb
    | some b =>
      dsimp only
      split_ifs with hk'
      · rcases hj with ⟨hj,hf⟩ | ⟨hj,hf⟩
        · rw [show (⟨k,hk⟩ : Fin n) = j from Fin.ext hj]
          exact anti_mul_left (factor_anti j hf) (Anderson.siteOp_commute (fun h => by
            have hv : k+1 = j.val := congrArg Fin.val h; omega) _ _)
        · rw [show (⟨k+1,hk'⟩ : Fin n) = j from Fin.ext hj]
          exact anti_mul_right (Background.factor_commute _ _ _ (fun h => by
            have hv : k = j.val := congrArg Fin.val h; omega))
            (factor_anti (a := some b) j (e ▸ hf))
      · simp
  · simp

omit [Site] in
private theorem term_anti (D : Background) (l : ℕ → ℝ) (o n k : ℕ) (w : Word) (j : Fin n)
    (hj : (k = j.val ∧ flips w.1) ∨ (k+1 = j.val ∧ flips w.2)) :
    siteOp j (pauli 2) * D.term l o n k w = -(D.term l o n k w * siteOp j (pauli 2)) := by
  unfold Background.term
  rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]
  rw [word_anti n k w j hj]

/-- The background has no transverse terms on the null set where the heavy coordinate
is zero. Every other newly frozen spin must have a nonzero pin. -/
def BackgroundPins : Prop := Site.background = Background.empty ∨
  ∀ n i l, frz n l → l ≠ 0 → pin i l ≠ 0

set_option maxHeartbeats 800000 in
private theorem background_offRes (hS : Strong) (hpins : BackgroundPins)
    {ω : Disorder} {o n : ℕ} {fl fr : Bool} {N : ℕ} {U₀ : Matrix.unitaryGroup (Config n) ℂ}
    (hn : 1 ≤ n) (hN : N = 0 ∨ n ≤ N)
    (hres : ∀ k, k+1 < n → (bondVar ω (o+k), bondVar ω (o+k+1)) ∉ Site.res n)
    (hU : ∀ j : Fin n, hw ω o n fr j.val ≠ 0 → Commute (U₀ : Op n) (siteOp j (pauli 2))) :
    OffRes ω o n fr U₀ (extra ω o n fl fr N - extra ω o n fl fr n) := by
  classical
  rcases hpins with h | hp
  · simp only [extra_empty h, sub_self]; exact OffRes.zero
  let l := bondVar ω
  let D := Site.background
  let f := Background.frozen l o n fl fr
  have mon (k) : f N k → f n k := by
    rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (frz_of_le h hn (hN.resolve_left fun e => by have := h.1; omega)))
  have weight (k : ℕ) (hf : f n k) (ho : ¬ f N k) (hl : l (o+k) ≠ 0) :
      frz n (l (o+k)) ∧ hw ω o n fr k = pin (o+k) (l (o+k)) ∧
      ∃ m : ℕ, 1 ≤ m ∧ 2 * hw ω o n fr k = m * Q n := by
    have hfr : frz n (l (o+k)) := by
      rcases hf with h | h | h
      · exact (ho (Or.inl h)).elim
      · exact (ho (Or.inr (Or.inl h))).elim
      · exact h
    have he : ¬ (k+1 = n ∧ fr = true) := fun h => ho (Or.inr (Or.inl h))
    have eqw : hw ω o n fr k = pin (o+k) (l (o+k)) := by
      change frz n (bondVar ω (o+k)) at hfr
      simp only [hw, Fd, Fs, he, hfr, ↓reduceIte, mag, l]; ring
    obtain ⟨m,hm⟩ := pin_of_frz (o+k) hfr
    refine ⟨hfr,eqw,m,?_,eqw ▸ hm⟩
    by_contra! h
    have := hp n (o+k) _ hfr hl
    simp [show m = 0 by omega, this] at hm
  have hQ : (0 : ℝ) < Q n := by exact_mod_cast Q_pos n
  unfold extra Background.interval
  rw [← Finset.sum_sub_distrib]
  refine OffRes.sum _ _ fun k hk => ?_
  rw [← Finset.sum_sub_distrib]
  refine OffRes.sum _ _ fun w _ => ?_
  change OffRes ω o n fr U₀
    ((if Background.keep l o n fl fr N k w then D.term l o n k w else 0) -
     (if Background.keep l o n fl fr n k w then D.term l o n k w else 0))
  by_cases hnew : Background.keep l o n fl fr n k w
  · have hold : Background.keep l o n fl fr N k w :=
      ⟨hnew.1, fun h => ⟨fun h' => (hnew.2.1 h).1 (mon k h'), (hnew.2.1 h).2⟩,
       fun h => ⟨fun h' => (hnew.2.2 h).1 (mon _ h'), (hnew.2.2 h).2⟩⟩
    simp only [hold, hnew, ↓reduceIte, sub_self]; exact OffRes.zero
  by_cases hold : Background.keep l o n fl fr N k w
  · simp only [hold, hnew, ↓reduceIte, sub_zero]
    have hk₀ := Finset.mem_range.mp hk
    let T := D.term l o n k w
    have became : (flips w.1 ∧ f n k) ∨ (flips w.2 ∧ f n (k+1)) := by
      by_contra! h
      exact hnew ⟨hold.1, fun a => ⟨h.1 a, (hold.2.1 a).2⟩,
        fun b => ⟨h.2 b, (hold.2.2 b).2⟩⟩
    have scale {j : ℕ} {m : ℕ} (hm : 1 ≤ m) (e : 2 * hw ω o n fr j = m * Q n) :
        (Q n : ℝ) ≤ 2 * |hw ω o n fr j| := by
      rw [← abs_two, ← abs_mul, e, abs_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left hQ.le (by exact_mod_cast hm)
    have single (j : Fin n) (hj : (k = j.val ∧ flips w.1) ∨ (k+1 = j.val ∧ flips w.2))
        (hs : (Q n : ℝ) ≤ 2 * |hw ω o n fr j.val|)
        (h₁ : ∀ i : Fin n, i ≠ j → hw ω o n fr i.val ≠ 0 → k = i.val → ¬ flips w.1)
        (h₂ : ∀ i : Fin n, i ≠ j → hw ω o n fr i.val ≠ 0 → k+1 = i.val → ¬ flips w.2) :
        OffRes ω o n fr U₀ T :=
      offRes_single T j hU (term_anti D l o n k w j hj)
        (fun i hi hi' => D.term_commute _ _ _ _ _ i (h₁ i hi hi') (h₂ i hi hi')) hs
    by_cases ha : flips w.1 ∧ f n k
    · obtain ⟨hf,ew,m,hm,em⟩ := weight k ha.2 (hold.2.1 ha.1).1 (hold.2.1 ha.1).2
      by_cases hb : flips w.2 ∧ f n (k+1)
      · by_cases hk' : k+1 < n
        · obtain ⟨hf',ew',m',hm',em'⟩ := weight _ hb.2 (hold.2.2 hb.1).1 (hold.2.2 hb.1).2
          have hne : (⟨k,hk₀⟩ : Fin n) ≠ ⟨k+1,hk'⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          have hwpos : 0 < hw ω o n fr k := by
            have : (1 : ℝ) ≤ m := by exact_mod_cast hm
            nlinarith [mul_le_mul_of_nonneg_right this hQ.le]
          have hwpos' : 0 < hw ω o n fr (k+1) := by
            have : (1 : ℝ) ≤ m' := by exact_mod_cast hm'
            nlinarith [mul_le_mul_of_nonneg_right this hQ.le]
          have hd : m ≠ m' := by
            rintro rfl
            have ht := hS.pin_ne n (o+k) _ _ hf hf' (hres k hk') (ew ▸ hwpos.ne')
            rw [Nat.add_assoc] at ht
            exact ht (by linarith)
          have hd' : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (show (m : ℤ) ≠ m' by exact_mod_cast hd))
          refine offRes_pair T ⟨k,hk₀⟩ ⟨k+1,hk'⟩ hne hU (term_anti D l o n k w _ (Or.inl ⟨rfl,ha.1⟩))
            (term_anti D l o n k w _ (Or.inr ⟨rfl,hb.1⟩)) (fun i hi hi' _ => D.term_commute _ _ _ _ _ i
              (fun e => (hi (Fin.ext e.symm)).elim) (fun e => (hi' (Fin.ext e.symm)).elim))
            hwpos.ne' hwpos'.ne' ?_ ?_
          · change (Q n : ℝ) ≤ 2 * |hw ω o n fr k - hw ω o n fr (k+1)|
            rw [← abs_two, ← abs_mul, mul_sub, em, em', ← sub_mul, abs_mul, abs_of_pos hQ]
            exact le_mul_of_one_le_left hQ.le hd'
          · change (Q n : ℝ) ≤ 2 * |hw ω o n fr k + hw ω o n fr (k+1)|
            rw [abs_of_pos (add_pos hwpos hwpos')]
            linarith [scale hm em, abs_of_pos hwpos]
        · obtain ⟨b,eb,-⟩ := hb.1
          simpa [Background.term, wordOp, hk₀, eb, hk'] using
            (OffRes.zero (ω := ω) (o := o) (n := n) (fr := fr) (U₀ := U₀))
      · exact single ⟨k,hk₀⟩ (Or.inl ⟨rfl,ha.1⟩) (scale hm em)
          (fun i hi _ e => (hi (Fin.ext e.symm)).elim) (fun i _ hi e hf' =>
            hb ⟨hf', by by_contra hn'; exact hi (hw_eq_zero (fl := fl) (e ▸ hn'))⟩)
    · obtain ⟨hf',hfz⟩ := became.resolve_left ha
      by_cases hk' : k+1 < n
      · obtain ⟨-, -, m, hm, em⟩ := weight _ hfz (hold.2.2 hf').1 (hold.2.2 hf').2
        exact single ⟨k+1,hk'⟩ (Or.inr ⟨rfl,(became.resolve_left ha).1⟩) (scale hm em)
          (fun i _ hi e hf => ha ⟨hf, by by_contra hn'; exact hi (hw_eq_zero (fl := fl) (e ▸ hn'))⟩)
          (fun i hi _ e => (hi (Fin.ext e.symm)).elim)
      · obtain ⟨b,eb,-⟩ := hf'
        simpa [Background.term, wordOp, hk₀, eb, hk'] using
          (OffRes.zero (ω := ω) (o := o) (n := n) (fr := fr) (U₀ := U₀))
  · simp only [hold, hnew, ↓reduceIte, sub_self]; exact OffRes.zero

/-- **A strong field off resonance with its neighbours makes a frozen site restorable.** -/
theorem restorable_of_strong (hS : Strong) (hpins : BackgroundPins := by left; rfl) : Restorable := by
  intro ω _ o n fl fr N hn hwide hN hres U₀ ê hc0 hdiag hê
  classical
  have hQ : (0 : ℝ) < Q n := by exact_mod_cast Q_pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : ∀ j : Fin n, hw ω o n fr j.val ≠ 0 → Commute (U₀ : Op n) (siteOp j (pauli 2)) := by
    intro j hj
    by_contra hc
    exact hj (hw_eq_zero (fl := fl) fun hz => hc (hc0 j hz))
  have hBn : ∀ j : Fin n, hw ω o n fr j.val ≠ 0 → Bd ω o n fl fr n j.val = 0 := by
    intro j hj
    by_contra hc
    exact hj (hw_eq_zero (fl := fl) fun hz => hc (Bd_of_Fz hz))
  have hscale : ∀ k : ℕ, dB ω o n fl fr N k ≠ 0 → (Q n : ℝ) ≤ 2 * |hw ω o n fr k| := by
    intro k hk
    obtain ⟨-, -, -, -, m, hm1, hm⟩ := restored_site hS hn hN hk
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rw [← abs_two, ← abs_mul, hm, abs_mul, abs_of_pos hQ, Nat.abs_cast]
    nlinarith
  -- the three parts of a restored bond
  have hbond : ∀ k, k ∈ Finset.range n →
      OffRes ω o n fr U₀ (bondT n (Ad ω o) (Bd ω o n fl fr N) k -
        bondT n (Ad ω o) (Bd ω o n fl fr n) k) := by
    intro k _
    unfold bondT
    split_ifs with h
    · have hk : k < n := by omega
      obtain ⟨x, hx⟩ : ∃ x : Op n, x = siteOp (⟨k, hk⟩ : Fin n) (pauli 0) := ⟨_, rfl⟩
      obtain ⟨x', hx'⟩ : ∃ x' : Op n, x' = siteOp (⟨k + 1, h⟩ : Fin n) (pauli 0) := ⟨_, rfl⟩
      obtain ⟨p, hp⟩ : ∃ p : Op n, p = siteOp (⟨k, hk⟩ : Fin n)
        (zeta (Ad ω o k) (Bd ω o n fl fr n k)) := ⟨_, rfl⟩
      obtain ⟨p', hp'⟩ : ∃ p' : Op n, p' = siteOp (⟨k + 1, h⟩ : Fin n)
        (zeta (Ad ω o (k + 1)) (Bd ω o n fl fr n (k + 1))) := ⟨_, rfl⟩
      have e1 : siteOp (⟨k, hk⟩ : Fin n) (zeta (Ad ω o k) (Bd ω o n fl fr N k)) =
          p + (dB ω o n fl fr N k : ℂ) • x := by
        rw [hp, hx, siteOp_zeta, siteOp_zeta, dB]
        push_cast
        rw [sub_smul]
        abel
      have e2 : siteOp (⟨k + 1, h⟩ : Fin n)
          (zeta (Ad ω o (k + 1)) (Bd ω o n fl fr N (k + 1))) =
          p' + (dB ω o n fl fr N (k + 1) : ℂ) • x' := by
        rw [hp', hx', siteOp_zeta, siteOp_zeta, dB]
        push_cast
        rw [sub_smul]
        abel
      have e3 : (p + (dB ω o n fl fr N k : ℂ) • x) * (p' + (dB ω o n fl fr N (k + 1) : ℂ) • x') -
          p * p' = (dB ω o n fl fr N k : ℂ) • (x * p') +
            ((dB ω o n fl fr N (k + 1) : ℂ) • (p * x') +
              ((dB ω o n fl fr N k : ℂ) * (dB ω o n fl fr N (k + 1) : ℂ)) • (x * x')) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
        rw [mul_comm ((dB ω o n fl fr N (k + 1) : ℝ) : ℂ)]
        abel
      rw [e1, e2, ← hp, ← hp', e3]
      have hne : (⟨k, hk⟩ : Fin n) ≠ ⟨k + 1, h⟩ := by
        intro e
        have := congrArg Fin.val e
        simp at this
      refine OffRes.add ?_ (OffRes.add ?_ ?_)
      · -- site `k` flips
        by_cases hd : dB ω o n fl fr N k = 0
        · rw [hd]; simpa using OffRes.zero
        · refine OffRes.smul _ (offRes_single _ ⟨k, hk⟩ hU ?_ ?_ (hscale k hd))
          · rw [hx, hp']
            exact anti_mul_left (siteZ_mul_siteX _)
              (zeta_commute_z _ _ _ _ (fun e => absurd e.symm hne))
          · intro j hj hj0
            rw [hx, hp']
            refine Commute.mul_left (Anderson.siteOp_commute (Ne.symm hj) _ _) ?_
            exact zeta_commute_z _ _ _ _ (fun e => by rw [← e] at hj0; exact hBn _ hj0)
      · -- site `k + 1` flips
        by_cases hd : dB ω o n fl fr N (k + 1) = 0
        · rw [hd]; simpa using OffRes.zero
        · refine OffRes.smul _ (offRes_single _ ⟨k + 1, h⟩ hU ?_ ?_ (hscale (k + 1) hd))
          · rw [hx', hp]
            exact anti_mul_right (zeta_commute_z _ _ _ _ (fun e => absurd e hne))
              (siteZ_mul_siteX _)
          · intro j hj hj0
            rw [hx', hp]
            refine Commute.mul_left ?_ (Anderson.siteOp_commute (Ne.symm hj) _ _)
            exact zeta_commute_z _ _ _ _ (fun e => by rw [← e] at hj0; exact hBn _ hj0)
      · -- both flip
        by_cases hd : dB ω o n fl fr N k = 0
        · rw [hd]; simpa using OffRes.zero
        · by_cases hd' : dB ω o n fl fr N (k + 1) = 0
          · rw [hd']; simpa using OffRes.zero
          · obtain ⟨hf1, -, hw1, hp1, m, hm1, hm⟩ := restored_site hS hn hN hd
            obtain ⟨hf2, -, hw2, hp2, m', hm1', hm'⟩ := restored_site hS hn hN hd'
            have hne2 : hw ω o n fr k ≠ hw ω o n fr (k + 1) := by
              rw [hw1, hw2, ← add_assoc]
              exact hS.pin_ne n (o + k) _ _ hf1 hf2 (hres k h) hp1
            have hmm : m ≠ m' := by
              rintro rfl
              apply hne2
              linarith
            have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
            have hmr' : (1 : ℝ) ≤ m' := by exact_mod_cast hm1'
            refine OffRes.smul _ (offRes_pair _ ⟨k, hk⟩ ⟨k + 1, h⟩ hne hU ?_ ?_ ?_
              (by rw [hw1]; exact hp1) (by rw [hw2]; exact hp2) ?_ ?_)
            · rw [hx, hx']
              exact anti_mul_left (siteZ_mul_siteX _) (Anderson.siteOp_commute hne.symm _ _)
            · rw [hx, hx']
              exact anti_mul_right (Anderson.siteOp_commute hne _ _) (siteZ_mul_siteX _)
            · intro j hj hj' _
              rw [hx, hx']
              exact Commute.mul_left (Anderson.siteOp_commute (Ne.symm hj) _ _)
                (Anderson.siteOp_commute (Ne.symm hj') _ _)
            · have hdiff : (m : ℝ) - m' ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmm)
              have h1 : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
                have : ((m : ℤ) : ℝ) - ((m' : ℤ) : ℝ) = (((m : ℤ) - (m' : ℤ) : ℤ) : ℝ) := by
                  push_cast; ring
                have hz : (m : ℤ) - (m' : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmm)
                have := Int.one_le_abs hz
                have h2 : (1 : ℝ) ≤ |(((m : ℤ) - (m' : ℤ) : ℤ) : ℝ)| := by exact_mod_cast this
                simpa using h2
              have : 2 * |hw ω o n fr k - hw ω o n fr (k + 1)| = |(m : ℝ) - m'| * Q n := by
                rw [← abs_two, ← abs_mul, mul_sub, hm, hm', ← sub_mul, abs_mul, abs_of_pos hQ]
              show (Q n : ℝ) ≤ 2 * |hw ω o n fr k - hw ω o n fr (k + 1)|
              rw [this]
              nlinarith
            · have : 2 * |hw ω o n fr k + hw ω o n fr (k + 1)| = ((m : ℝ) + m') * Q n := by
                rw [← abs_two, ← abs_mul, mul_add, hm, hm', ← add_mul,
                  abs_of_nonneg (by positivity)]
              show (Q n : ℝ) ≤ 2 * |hw ω o n fr k + hw ω o n fr (k + 1)|
              rw [this]
              nlinarith
    · simpa using OffRes.zero
  -- the perturbation
  obtain ⟨V, hVdef⟩ : ∃ V : Op n, V = hamI ω o n fl fr N - hamI ω o n fl fr n := ⟨_, rfl⟩
  have hVsum : isingI ω o n fl fr N - isingI ω o n fl fr n = ∑ k ∈ Finset.range n, (bondT n (Ad ω o) (Bd ω o n fl fr N) k -
      bondT n (Ad ω o) (Bd ω o n fl fr n) k) := by
    unfold isingI chain
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by abel
  have hVoff : OffRes ω o n fr U₀ V := by
    rw [hVdef, hamI, hamI, add_sub_add_comm, hVsum]
    exact (OffRes.sum _ _ hbond).add (background_offRes hS hpins hn hN hres hU)
  have hVh : V.IsHermitian := by
    rw [hVdef]
    exact (hamI_isHermitian ω o n fl fr N).sub (hamI_isHermitian ω o n fl fr n)
  have hising : ‖isingI ω o n fl fr N - isingI ω o n fl fr n‖ ≤ 4 * n := by
    unfold isingI
    refine (norm_chain_sub_le n _ _ _ _ 1 (abs_Ad_le ω o) (abs_Bd_le ω o n fl fr N)
      (abs_Bd_le ω o n fl fr n) fun k => ?_).trans_eq (by ring)
    have h1 := Bd_mem ω o n fl fr N k
    have h2 := Bd_mem ω o n fl fr n k
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hVn : ‖V‖ ≤ 8 * (n : ℝ)^2 := by
    rw [hVdef, hamI, hamI, add_sub_add_comm]
    have hbn : Site.background.bound ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hwide)
    have hx (s : ℕ) : ‖extra ω o n fl fr s‖ ≤ (n : ℝ)^2 :=
      (Site.background.norm_interval_le _ _ _ _ _ _).trans (by
        rw [sq]; exact mul_le_mul_of_nonneg_left hbn (Nat.cast_nonneg n))
    exact (norm_add_le _ _).trans (by
      linarith [norm_sub_le (extra ω o n fl fr N) (extra ω o n fl fr n), hx N, hx n,
        show (n : ℝ) ≤ (n : ℝ)^2 by nlinarith])
  have hQge : 10240 * (n : ℝ)^4 * 8^n ≤ Q n := by
    have h := (Q_inv_mul_large hn).trans (gap_le_one hn)
    rwa [inv_mul_le_iff₀ hQ, mul_one] at h
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h8n : (8 : ℝ) ^ n = 2 ^ n * 2 ^ n * 2 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
  have h4n : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hcard : (Fintype.card (Config n) : ℝ) = 2 ^ n := by simp [Fintype.card_pi]
  have hkey : ∀ P m : ℝ, 1 ≤ P → 1 ≤ m →
      P * (8 * m) ≤ 5120 * m ^ 2 * (P * P * P) ∧
        128 * m * P * P ≤ 10240 * m ^ 2 * (P * P * P) := by
    intro P m hP hm
    have a1 : m ≤ m ^ 2 := by nlinarith
    have a2 : 1 ≤ P * P := by nlinarith
    have a3 : P ≤ P * P * P := by nlinarith
    have a5 : P * P ≤ P * P * P := by nlinarith
    have a4 : m * P ≤ m ^ 2 * (P * P * P) := mul_le_mul a1 a3 (by linarith) (by positivity)
    have a6 : m * (P * P) ≤ m ^ 2 * (P * P * P) :=
      mul_le_mul a1 a5 (by positivity) (by positivity)
    have a7 : 0 ≤ m ^ 2 * (P * P * P) := by positivity
    constructor <;> nlinarith
  have hoff : ∀ s t, ((U₀ : Op n) * V * star (U₀ : Op n)) s t ≠ 0 →
      (Q n : ℝ) / 2 ≤ |(ê s + heavyE ω o n fr s) - (ê t + heavyE ω o n fr t)| := by
    intro s t hst
    have h1 := hVoff s t hst
    have h2 := four_bound_le hn
    have h3 : |ê s - ê t| ≤ 2 * (n * (2 * (Qb (n - 1) : ℝ) + 5)) := by
      have := abs_sub (ê s) (ê t)
      linarith [hê s, hê t]
    have h4 : |heavyE ω o n fr s - heavyE ω o n fr t| ≤
        |(ê s + heavyE ω o n fr s) - (ê t + heavyE ω o n fr t)| + |ê s - ê t| := by
      have h := abs_sub ((ê s + heavyE ω o n fr s) - (ê t + heavyE ω o n fr t)) (ê s - ê t)
      rw [show (ê s + heavyE ω o n fr s) - (ê t + heavyE ω o n fr t) - (ê s - ê t) =
        heavyE ω o n fr s - heavyE ω o n fr t by ring] at h
      exact h
    linarith
  have hsmall : (Fintype.card (Config n) : ℝ) * (8 * (n : ℝ)^2) ≤ (Q n : ℝ) / 2 := by
    rw [hcard]
    have : (2 : ℝ) ^ n * (8 * (n : ℝ)^2) ≤ 5120 * (n : ℝ) ^ 4 * 8 ^ n := by
      rw [h8n]
      simpa only [← pow_mul] using (hkey _ ((n : ℝ)^2) h2n (one_le_pow₀ hn1)).1
    linarith
  obtain ⟨S, W, hW, hSW, hWn, hSn⟩ := exists_rotation (hamI ω o n fl fr n) V
    (hamI_isHermitian ω o n fl fr n) hVh U₀ (fun s => ê s + heavyE ω o n fr s) hdiag
    ((Q n : ℝ) / 2) (8 * (n : ℝ)^2) (by positivity) hoff hVn hsmall
  refine ⟨S, W, hW, ?_, ?_, ?_⟩
  · rw [← hSW, hVdef, add_sub_cancel]
  · refine le_trans ?_ (Q_inv_mul_large hn)
    rw [hcard] at hWn
    calc 16 * 4 ^ n * ‖W‖ ≤ 16 * 4 ^ n * (5 * 2 ^ n * (8 * (n : ℝ)^2) ^ 2 / ((Q n : ℝ) / 2)) := by
          gcongr
      _ = ((Q n : ℝ))⁻¹ * (10240 * n ^ 4 * 8 ^ n) := by
          rw [h8n, h4n]
          field_simp
          ring
  · rw [hcard] at hSn
    have h5 : 2 * (2 : ℝ) ^ n * (8 * (n : ℝ)^2) / ((Q n : ℝ) / 2) = 32 * (n : ℝ)^2 * 2 ^ n / Q n := by
      field_simp
      ring
    rw [h5] at hSn
    have hh : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have h6 : 32 * (n : ℝ)^2 * 2 ^ n / Q n ≤ (1 / 2 : ℝ) ^ n / 4 := by
      rw [div_le_iff₀ hQ]
      have h7 : 128 * (n : ℝ)^2 * 2 ^ n * 2 ^ n ≤ Q n := by
        refine le_trans ?_ hQge
        rw [h8n]
        simpa only [← pow_mul] using (hkey _ ((n : ℝ)^2) h2n (one_le_pow₀ hn1)).2
      have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n / 4)
      have h9 : (1 / 2 : ℝ) ^ n / 4 * (128 * (n : ℝ)^2 * 2 ^ n * 2 ^ n) = 32 * (n : ℝ)^2 * 2 ^ n := by
        linear_combination 32 * (n : ℝ)^2 * 2 ^ n * hh
      linarith
    linarith

/-! ### The site law -/

/-- The number of the cell of `l` at resolution `Q k`. -/
def cell (k : ℕ) (l : ℝ) : ℕ := ⌊(Q k : ℝ) * |l|⌋₊

/-- The heavy part of the field of a site of level `k ≥ 1`: half the scale `Q k` times one
plus the number of the cell of `l` at resolution `Q k`. -/
def strongPin (l : ℝ) : ℝ :=
  if lev l = 0 then 0 else (Q (lev l) : ℝ) / 2 * (1 + (cell (lev l) l : ℝ))

/-- Neighbours in the same cell at resolution `Q n` count as a failure at scale `n`. -/
def strongRes (n : ℕ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ cell n p.1 = cell n p.2}

omit [Site] in
theorem abs_le_half_of_lev {l : ℝ} (h : lev l ≠ 0) : |l| ≤ 1 / 2 := by
  by_contra hc
  rw [not_le] at hc
  apply h
  unfold lev
  rw [Nat.floor_eq_zero]
  have h1 : (2 * |l|)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact pow_lt_one₀ (by positivity) h1 (by norm_num)

omit [Site] in
theorem cell_le {k : ℕ} {l : ℝ} (h : |l| ≤ 1) : (cell k l : ℝ) ≤ Q k := by
  have hq : (0 : ℝ) ≤ Q k := Nat.cast_nonneg _
  calc (cell k l : ℝ) ≤ (Q k : ℝ) * |l| := Nat.floor_le (by positivity)
    _ ≤ Q k := by nlinarith [abs_nonneg l]

omit [Site] in
theorem four_Qb_lt (b : ℕ) : 4 * (Q b : ℝ) ^ 2 < Q (b + 1) := by
  have h := four_bound_le (n := b + 1) (by omega)
  have hq : (0 : ℝ) < Q b := by exact_mod_cast Q_pos b
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  simp only [Nat.add_sub_cancel, Qb] at h
  push_cast at h
  nlinarith [sq_nonneg (Q b : ℝ)]

omit [Site] in
/-- The heavy field of a site of level `k` lies between `Q k / 2` and `Q k ^ 2`. -/
theorem strongPin_mem {l : ℝ} (h : lev l ≠ 0) :
    (Q (lev l) : ℝ) / 2 ≤ strongPin l ∧ strongPin l ≤ (Q (lev l) : ℝ) ^ 2 := by
  have hq : (1 : ℝ) ≤ Q (lev l) := by exact_mod_cast Q_pos _
  have hc := cell_le (k := lev l) ((abs_le_half_of_lev h).trans (by norm_num))
  have hc0 : (0 : ℝ) ≤ cell (lev l) l := Nat.cast_nonneg _
  simp only [strongPin, h, ↓reduceIte]
  constructor <;> nlinarith

omit [Site] in
/-- Sites of different levels have different heavy fields. -/
theorem strongPin_lt {l l' : ℝ} (h : lev l ≠ 0) (hlt : lev l < lev l') :
    strongPin l < strongPin l' := by
  have h1 := (strongPin_mem h).2
  have h2 := (strongPin_mem (l := l') (by omega)).1
  have h3 := four_Qb_lt (lev l)
  have h4 : (Q (lev l + 1) : ℝ) ≤ Q (lev l') := by exact_mod_cast Q_mono (Nat.succ_le_of_lt hlt)
  have hq : (0 : ℝ) ≤ (Q (lev l) : ℝ) ^ 2 := by positivity
  linarith

omit [Site] in
theorem measurable_lev : Measurable lev := by
  unfold lev
  exact Nat.measurable_floor.comp (by fun_prop)

omit [Site] in
theorem measurable_strongPin : Measurable strongPin := by
  have hQ : Measurable fun l : ℝ => (Q (lev l) : ℝ) :=
    (measurable_from_nat (f := fun k : ℕ => (Q k : ℝ))).comp measurable_lev
  have hc : Measurable fun l : ℝ => (cell (lev l) l : ℝ) := by
    unfold cell
    exact (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp
      (Nat.measurable_floor.comp (hQ.mul measurable_id.abs))
  unfold strongPin
  exact Measurable.ite (measurable_lev (measurableSet_singleton 0)) measurable_const
    ((hQ.div_const 2).mul (measurable_const.add hc))

omit [Site] in
theorem measurableSet_cell (n a : ℕ) : MeasurableSet {v : ℝ | |v| ≤ 1 ∧ cell n v = a} := by
  have hc : Measurable (cell n) := by
    unfold cell
    exact Nat.measurable_floor.comp (measurable_const.mul measurable_id.abs)
  exact (measurableSet_le measurable_id.abs measurable_const).inter
    (hc (measurableSet_singleton a))

omit [Site] in
/-- A cell at resolution `Q n` has probability at most `1 / Q n`. -/
theorem unif_cell_le (n a : ℕ) :
    WeakLink.unif {v : ℝ | |v| ≤ 1 ∧ cell n v = a} ≤ ENNReal.ofReal ((Q n : ℝ)⁻¹) := by
  have hq : (0 : ℝ) < Q n := by exact_mod_cast Q_pos n
  rw [WeakLink.unif, Measure.smul_apply, Measure.restrict_apply (measurableSet_cell n a),
    smul_eq_mul]
  have hsub : {v : ℝ | |v| ≤ 1 ∧ cell n v = a} ∩ Set.Icc (-1 : ℝ) 1 ⊆
      Set.Ico ((a : ℝ) / Q n) (((a : ℝ) + 1) / Q n) ∪
        Set.Ioc (-(((a : ℝ) + 1) / Q n)) (-((a : ℝ) / Q n)) := by
    rintro v ⟨⟨-, hv⟩, -⟩
    have hv' : ⌊(Q n : ℝ) * |v|⌋₊ = a := hv
    have h0 : (0 : ℝ) ≤ (Q n : ℝ) * |v| := by positivity
    have h1 : (a : ℝ) ≤ (Q n : ℝ) * |v| := by rw [← hv']; exact Nat.floor_le h0
    have h2 : (Q n : ℝ) * |v| < (a : ℝ) + 1 := by rw [← hv']; exact Nat.lt_floor_add_one _
    have h3 : (a : ℝ) / Q n ≤ |v| := by rw [div_le_iff₀ hq]; linarith
    have h4 : |v| < ((a : ℝ) + 1) / Q n := by rw [lt_div_iff₀ hq]; linarith
    rcases abs_cases v with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hvol : volume ({v : ℝ | |v| ≤ 1 ∧ cell n v = a} ∩ Set.Icc (-1 : ℝ) 1) ≤
      2 * ENNReal.ofReal ((Q n : ℝ)⁻¹) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Ico, Real.volume_Ioc, two_mul]
    have e1 : ((a : ℝ) + 1) / Q n - (a : ℝ) / Q n = (Q n : ℝ)⁻¹ := by field_simp; ring
    have e2 : -((a : ℝ) / Q n) - -(((a : ℝ) + 1) / Q n) = (Q n : ℝ)⁻¹ := by field_simp; ring
    rw [e1, e2]
  calc (2 : ENNReal)⁻¹ * volume ({v : ℝ | |v| ≤ 1 ∧ cell n v = a} ∩ Set.Icc (-1 : ℝ) 1)
      ≤ (2 : ENNReal)⁻¹ * (2 * ENNReal.ofReal ((Q n : ℝ)⁻¹)) := by gcongr
    _ = ENNReal.ofReal ((Q n : ℝ)⁻¹) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

omit [Site] in
/-- Two neighbouring sites are rarely in the same cell. -/
theorem law_strongRes_le (n o : ℕ) (hn : 1 ≤ n) :
    law {ω | (bondVar ω o, bondVar ω (o + 1)) ∈ strongRes n} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n / (2 * n)) := by
  classical
  have hq : (0 : ℝ) < Q n := by exact_mod_cast Q_pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let I : Finset (ℕ × Fin 7) := {(o, 3), (o + 1, 3)}
  have hI : I.card = 2 := by
    apply Finset.card_pair
    intro e
    have := (Prod.ext_iff.mp e).1
    omega
  have hsub : {ω : Disorder | (bondVar ω o, bondVar ω (o + 1)) ∈ strongRes n} ⊆
      ⋃ a ∈ Finset.range (Q n + 1),
        Set.pi (I : Set (ℕ × Fin 7)) (fun _ => {v : ℝ | |v| ≤ 1 ∧ cell n v = a}) := by
    rintro ω ⟨h1, h2, h3⟩
    have hc := cell_le (k := n) h1
    refine Set.mem_iUnion₂.mpr ⟨cell n (bondVar ω o), Finset.mem_range.mpr ?_, ?_⟩
    · have : cell n (bondVar ω o) ≤ Q n := by exact_mod_cast hc
      omega
    · intro i hi
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | hi'
      · exact ⟨h1, rfl⟩
      · rw [Finset.mem_singleton.mp hi']
        exact ⟨h2, h3.symm⟩
  have hbox (a : ℕ) : law (Set.pi (I : Set (ℕ × Fin 7))
      (fun _ => {v : ℝ | |v| ≤ 1 ∧ cell n v = a})) ≤
      ENNReal.ofReal ((Q n : ℝ)⁻¹ ^ 2) := by
    have h : law (Set.pi (I : Set (ℕ × Fin 7))
        (fun _ => {v : ℝ | |v| ≤ 1 ∧ cell n v = a})) =
        ∏ _i ∈ I, WeakLink.unif {v : ℝ | |v| ≤ 1 ∧ cell n v = a} := by
      rw [law]
      exact Measure.infinitePi_pi (μ := fun _ : ℕ × Fin 7 => WeakLink.unif)
        (fun _ _ => measurableSet_cell n a)
    rw [h, Finset.prod_const, hI, ENNReal.ofReal_pow (by positivity)]
    gcongr
    exact unif_cell_le n a
  have hfin : ((Q n : ℝ) + 1) * (Q n : ℝ)⁻¹ ^ 2 ≤ (1 / 2 : ℝ) ^ n / (2 * n) := by
    have hQge := Q_ge hn
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h8 : (8 : ℝ) ^ n = 2 ^ n * 2 ^ n * 2 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
    have hh : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have hbig : 4 * (n : ℝ) * 2 ^ n ≤ Q n := by
      refine le_trans ?_ hQge
      rw [h8]
      have a1 : (n : ℝ) ≤ n ^ 2 := by nlinarith
      have a2 : (2 : ℝ) ^ n ≤ 2 ^ n * 2 ^ n * 2 ^ n := by
        have : (1 : ℝ) ≤ 2 ^ n * 2 ^ n := by nlinarith
        nlinarith
      have a3 := mul_le_mul a1 a2 (by positivity) (by positivity)
      nlinarith
    have hq1 : (1 : ℝ) ≤ Q n := by exact_mod_cast Q_pos n
    have hi : (Q n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    have hi0 : (0 : ℝ) < (Q n : ℝ)⁻¹ := by positivity
    have e : ((Q n : ℝ) + 1) * (Q n : ℝ)⁻¹ ^ 2 ≤ 2 * (Q n : ℝ)⁻¹ := by
      have : ((Q n : ℝ) + 1) * (Q n : ℝ)⁻¹ ^ 2 = (Q n : ℝ)⁻¹ + (Q n : ℝ)⁻¹ ^ 2 := by
        field_simp
      rw [this]
      nlinarith
    refine e.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h5 : (Q n : ℝ)⁻¹ * Q n = 1 := inv_mul_cancel₀ hq.ne'
    have h6 : (Q n : ℝ)⁻¹ * (4 * n * 2 ^ n) ≤ 1 := by
      calc (Q n : ℝ)⁻¹ * (4 * n * 2 ^ n) ≤ (Q n : ℝ)⁻¹ * Q n :=
            mul_le_mul_of_nonneg_left hbig hi0.le
        _ = 1 := h5
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
    have h8' : (1 / 2 : ℝ) ^ n * ((Q n : ℝ)⁻¹ * (4 * n * 2 ^ n)) =
        2 * (Q n : ℝ)⁻¹ * (2 * n) := by
      linear_combination (4 * (Q n : ℝ)⁻¹ * n) * hh
    linarith
  calc law {ω | (bondVar ω o, bondVar ω (o + 1)) ∈ strongRes n}
      ≤ ∑ a ∈ Finset.range (Q n + 1), law (Set.pi (I : Set (ℕ × Fin 7))
          (fun _ => {v : ℝ | |v| ≤ 1 ∧ cell n v = a})) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le ..)
    _ ≤ ∑ _a ∈ Finset.range (Q n + 1), ENNReal.ofReal ((Q n : ℝ)⁻¹ ^ 2) :=
        Finset.sum_le_sum fun a _ => hbox a
    _ = ENNReal.ofReal (((Q n : ℝ) + 1) * (Q n : ℝ)⁻¹ ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast (Q n + 1), ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

/-- The site law with strong fields along an axis of arbitrary tilt `t l`. -/
@[instance_reducible]
def strong (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l) (hm : Measurable t)
    (D : Background := Background.empty) : Site where
  background := D
  pin := fun _ => strongPin
  tilt := fun l => if l = 0 then 0 else t l
  pin_nonneg' := by
    intro i l
    unfold strongPin
    split_ifs <;> positivity
  pin_of_frz' := by
    intro n i l h
    by_cases hl : l = 0
    · exact ⟨0, by simp [strongPin, hl, lev_zero]⟩
    · have hle := (le_cutLevel_iff h.1 hl).mp h.2
      obtain ⟨m, hm'⟩ := Q_dvd hle
      have h0 : lev l ≠ 0 := by have := h.1; omega
      refine ⟨m * (1 + cell (lev l) l), ?_⟩
      simp only [strongPin, h0, ↓reduceIte]
      rw [hm']
      push_cast
      ring
  res := strongRes
  law_res' := law_strongRes_le
  pin_le' := by
    intro n hn i l h
    have hl : l ≠ 0 := by
      rintro rfl
      exact h ⟨hn, by rw [abs_zero]; exact (cutLevel_pos hn).le⟩
    have hlt : lev l < n := by
      by_contra hc
      exact h ⟨hn, (le_cutLevel_iff hn hl).mpr (not_lt.mp hc)⟩
    by_cases h0 : lev l = 0
    · simp only [strongPin, h0, ↓reduceIte]
      exact Nat.cast_nonneg _
    · refine (strongPin_mem h0).2.trans ?_
      have := Qb_mono (by omega : lev l ≤ n - 1)
      unfold Qb at this ⊢
      exact_mod_cast this
  tilt_nonneg' := by
    intro l
    split_ifs
    · exact le_rfl
    · exact ht l
  measurable_pin' := fun _ => measurable_strongPin
  measurable_tilt' := Measurable.ite (measurableSet_singleton 0) measurable_const hm

omit [Site] in
/-- The fields of the frozen sites of this law are strong and off resonance. -/
theorem strong_strong (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l) (hm : Measurable t)
    (D : Background := Background.empty) :
    @Strong (strong t ht hm D) := by
  refine @Strong.mk (strong t ht hm D) ?_ ?_
  · intro n i l h htl
    have hl : l ≠ 0 := by
      rintro rfl
      have h00 : (if (0 : ℝ) = 0 then (0 : ℝ) else t 0) = 0 := by simp
      exact htl h00
    have hle := (le_cutLevel_iff h.1 hl).mp h.2
    have h0 : lev l ≠ 0 := by have := h.1; omega
    have hq : (0 : ℝ) < Q (lev l) := by exact_mod_cast Q_pos _
    show strongPin l ≠ 0
    have := (strongPin_mem h0).1
    linarith
  · intro n i l l' hf hf' hres hp
    have hp' : strongPin l ≠ 0 := hp
    show strongPin l ≠ strongPin l'
    have h0 : lev l ≠ 0 := by
      intro e
      exact hp' (by simp [strongPin, e])
    by_cases h0' : lev l' = 0
    · rw [show strongPin l' = 0 by simp [strongPin, h0']]
      exact hp'
    · intro e
      have hk : lev l = lev l' := by
        rcases lt_trichotomy (lev l) (lev l') with h | h | h
        · exact absurd e (strongPin_lt h0 h).ne
        · exact h
        · exact absurd e.symm (strongPin_lt h0' h).ne
      have hq : (0 : ℝ) < Q (lev l) := by exact_mod_cast Q_pos _
      have hcell : cell (lev l) l = cell (lev l) l' := by
        simp only [strongPin, h0, ↓reduceIte, ← hk] at e
        have e' : (cell (lev l) l : ℝ) = cell (lev l) l' := by
          have h2 : (Q (lev l) : ℝ) / 2 ≠ 0 := by positivity
          have := mul_left_cancel₀ h2 e
          linarith
        exact_mod_cast e'
      have hl : l ≠ 0 := by
        rintro rfl
        exact h0 lev_zero
      have hle := (le_cutLevel_iff hf.1 hl).mp hf.2
      obtain ⟨c, hc⟩ := Q_dvd hle
      have hc0 : c ≠ 0 := by
        rintro rfl
        have := Q_pos (lev l)
        omega
      have hdiv (x : ℝ) : cell n x = cell (lev l) x / c := by
        unfold cell
        rw [← Nat.floor_div_natCast, hc]
        congr 1
        push_cast
        have : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
        field_simp
      apply hres
      refine ⟨(abs_le_half_of_lev h0).trans (by norm_num),
        (abs_le_half_of_lev h0').trans (by norm_num), ?_⟩
      show cell n l = cell n l'
      rw [hdiv l, hdiv l', hcell]

/-! ### The chain in the form `a X + b Z + Z Z` -/

/-- The tilt of the law: `t l`, and zero at `l = 0`. -/
def strongTilt (t : ℝ → ℝ) (l : ℝ) : ℝ := if l = 0 then 0 else t l

/-- The coefficient of `σ^x_i`, as a function of the two uniform variables of the site. -/
def strongX (t : ℝ → ℝ) (u l : ℝ) : ℝ :=
  (strongPin l + u) * (2 * strongTilt t l / (1 + strongTilt t l ^ 2))

/-- The coefficient of `σ^z_i`, as a function of the two uniform variables of the site. -/
def strongZ (t : ℝ → ℝ) (u l : ℝ) : ℝ :=
  (strongPin l + u) * ((1 - strongTilt t l ^ 2) / (1 + strongTilt t l ^ 2))

omit [Site] in
/-- The Hamiltonian of the strong law is `∑ a_i σ^x_i + b_i σ^z_i + σ^z_i σ^z_{i+1}` with
`a_i = strongX t u_i l_i` and `b_i = strongZ t u_i l_i`. -/
theorem strong_hamiltonian (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l) (hm : Measurable t) (L : ℕ)
    (ω : Disorder) :
    @hamiltonian (strong t ht hm) L ω = ∑ i : Fin L,
      ((strongX t (field ω i.val 2) (bondVar ω i.val) : ℂ) • siteOp i (pauli 0) +
        (strongZ t (field ω i.val 2) (bondVar ω i.val) : ℂ) • siteOp i (pauli 2) +
        if h : i.val + 1 < L then siteOp i (pauli 2) * siteOp ⟨i.val + 1, h⟩ (pauli 2) else 0) := by
  rw [@hamiltonian_empty (strong t ht hm) rfl]
  unfold isingHamiltonian
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [siteOp_zeta, smul_add, smul_smul, smul_smul, add_comm]
  congr 1
  · congr 1
    rw [← Complex.ofReal_mul]
    rfl
  · congr 1
    rw [← Complex.ofReal_mul]
    rfl

omit [Site] in
/-- Restoring the frozen words of the strong law is perturbative for every bounded background. -/
theorem strong_restorable (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l) (hm : Measurable t)
    (D : Background := Background.empty) :
    @Restorable (strong t ht hm D) := by
  let _ := strong t ht hm D
  refine restorable_of_strong (strong_strong t ht hm D) ?_
  right
  intro n i l hf hl
  have hle := (le_cutLevel_iff hf.1 hl).mp hf.2
  have hk : lev l ≠ 0 := by have := hf.1; omega
  have hq : (0 : ℝ) < Q (lev l) := by exact_mod_cast Q_pos _
  change strongPin l ≠ 0
  linarith [(strongPin_mem hk).1]

omit [Site] in
/-- Ensemble localization with a bounded site and bond background in the field frame. -/
theorem strong_isPLIOMLocalized (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l) (hm : Measurable t)
    (D : Background := Background.empty) :
    MBL.IsPLIOMLocalized WeakLink.law (@hamiltonian (strong t ht hm D)) (3/4) :=
  @isPLIOMLocalized (strong t ht hm D) (strong_restorable t ht hm D)

/-- The chain `∑ a_i σ^x_i + b_i σ^z_i + σ^z_i σ^z_{i+1}`, with `a_i = strongX t u_i l_i` and
`b_i = strongZ t u_i l_i` functions of two independent uniform variables per site. -/
def strongHam (t : ℝ → ℝ) (L : ℕ) (ω : Disorder) : Op L :=
  ∑ i : Fin L,
    ((strongX t (field ω i.val 2) (bondVar ω i.val) : ℂ) • siteOp i (pauli 0) +
      (strongZ t (field ω i.val 2) (bondVar ω i.val) : ℂ) • siteOp i (pauli 2) +
      if h : i.val + 1 < L then siteOp i (pauli 2) * siteOp ⟨i.val + 1, h⟩ (pauli 2) else 0)

omit [Site] in
/-- **The chain `∑ a_i X_i + b_i Z_i + Z_i Z_{i+1}` with these fields is ensemble PLIOM
localized**, for every nonnegative measurable tilt `t`. -/
theorem strongHam_isPLIOMLocalized (t : ℝ → ℝ) (ht : ∀ l, 0 ≤ t l) (hm : Measurable t) :
    MBL.IsPLIOMLocalized WeakLink.law (strongHam t) (3/4) := by
  have h : @hamiltonian (strong t ht hm) = strongHam t := by
    funext L ω
    exact strong_hamiltonian t ht hm L ω
  rw [← h]
  exact strong_isPLIOMLocalized t ht hm

end HeavyTail
