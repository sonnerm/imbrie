import imbrie.ext.heavy_tail.TreeSplit

/-!
# The perturbative step and the recursion

At an interval of width `n` whose interior contains a site frozen at scale `n`, switch off the
transverse parts of all sites frozen at scale `n`. The resulting Hamiltonian is diagonalized
exactly by splitting. Its levels are separated: inside a sector by the gap of the bounded
surrogate, between sectors by the pinning scale. Switching the transverse parts back on moves
the diagonalizer by less than `2^{-n}`.
-/

open MBL Matrix MeasureTheory

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace HeavyTail

variable [Site]

open WeakLink (Disorder law field bondVar ensembleCutLevel blockOp Bounded)

omit [Site] in
/-- Diagonal entries of a diagonalized Hermitian matrix with separated eigenvalues are real,
separated, and bounded by the norm. -/
theorem diag_levels {q : Type*} [Fintype q] [DecidableEq q] {H : Matrix q q ℂ}
    (hH : H.IsHermitian) (U : Matrix.unitaryGroup q ℂ) (D : q → ℂ)
    (hd : (U : Matrix q q ℂ) * H * star (U : Matrix q q ℂ) = diagonal D)
    {δ : ℝ} (hδ : 0 < δ) (hs : ∀ j k, j ≠ k → δ ≤ |hH.eigenvalues j - hH.eigenvalues k|) :
    ∃ e : q → ℝ, (∀ k, (e k : ℂ) = D k) ∧ (∀ j k, j ≠ k → δ ≤ |e j - e k|) ∧
      ∀ k, |e k| ≤ ‖H‖ := by
  classical
  let f : q → ℂ := fun j => (hH.eigenvalues j : ℂ)
  have hm : Finset.univ.val.map D = Finset.univ.val.map f := by
    have hc : (diagonal D).charpoly = H.charpoly := by
      rw [← hd, Matrix.charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    change _ = Finset.univ.val.map (RCLike.ofReal ∘ hH.eigenvalues)
    rw [← hH.roots_charpoly_eq_eigenvalues, ← hc, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hf : Function.Injective f := by
    intro j k he
    by_contra h
    have h' : hH.eigenvalues j = hH.eigenvalues k := Complex.ofReal_injective he
    have := hs j k h
    rw [h', sub_self, abs_zero] at this
    linarith
  have hD : Function.Injective D := by
    have hd' := (Multiset.nodup_map_iff_inj_on (Finset.univ : Finset q).nodup).mp
      (hm.symm ▸ ((Finset.univ : Finset q).nodup.map hf))
    exact fun _ _ he => hd' _ (Finset.mem_univ _) _ (Finset.mem_univ _) he
  have hmem (j : q) : ∃ k, f k = D j := by
    have h : D j ∈ Finset.univ.val.map D := Multiset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    rw [hm] at h
    obtain ⟨k, -, hk⟩ := Multiset.mem_map.mp h
    exact ⟨k, hk⟩
  choose k hk using hmem
  refine ⟨fun j => hH.eigenvalues (k j), hk, fun i j hij => hs _ _ ?_,
    fun j => WeakLink.abs_eigenvalues_le_norm hH _⟩
  exact fun he => hij (hD ((hk i).symm.trans ((congrArg f he).trans (hk j))))

/-- The sign of `σ^z` as an integer. -/
def zi (b : Fin 2) : ℤ := if b = 1 then -1 else 1

omit [Site] in
theorem zsign_zi (b : Fin 2) : Anderson.zsign b = ((zi b : ℤ) : ℂ) := by
  unfold Anderson.zsign zi
  split_ifs <;> simp

omit [Site] in
theorem zsign_cases (b : Fin 2) : Anderson.zsign b = 1 ∨ Anderson.zsign b = -1 := by
  unfold Anderson.zsign
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Half the difference of two signs. -/
def zh (a b : Fin 2) : ℤ := (zi a - zi b) / 2

omit [Site] in
theorem zi_sub (a b : Fin 2) : zi a - zi b = 2 * zh a b := by
  fin_cases a <;> fin_cases b <;> simp [zi, zh]

/-- The energy of the heavy parts of the fields at the sites frozen at the scale of the
interval, in a configuration of `σ^z`. -/
def heavyE (ω : Disorder) (o n : ℕ) (fr : Bool) (s : Config n) : ℝ :=
  ∑ k : Fin n, (Fd ω o n fr k.val - Fs ω o n fr k.val) * ((zi (s k) : ℤ) : ℝ)

/-- **What the perturbative step needs of a frozen site.** Let `U₀` diagonalize the interval
with the sites of its own scale frozen, commuting with `σ^z` there, with levels that are a
bounded part plus the energy of the heavy fields. Then the interval with these sites
restored is unitarily equivalent to the frozen one up to a term far below the gap, through
a unitary close to one. -/
def Restorable : Prop :=
  ∀ (ω : Disorder), Bounded ω → ∀ (o n : ℕ) (fl fr : Bool) (N : ℕ), 1 ≤ n → initialWidth ≤ n → (N = 0 ∨ n ≤ N) →
    (∀ k, k + 1 < n → (bondVar ω (o + k), bondVar ω (o + k + 1)) ∉ Site.res n) →
    ∀ (U₀ : Matrix.unitaryGroup (Config n) ℂ) (ê : Config n → ℝ),
      (∀ k : Fin n, Fz ω o n fl fr n k.val → Commute (U₀ : Op n) (siteOp k (pauli 2))) →
      (U₀ : Op n) * hamI ω o n fl fr n * star (U₀ : Op n) =
        Matrix.diagonal (fun s => ((ê s + heavyE ω o n fr s : ℝ) : ℂ)) →
      (∀ s, |ê s| ≤ n * (2 * (Qb (n - 1) : ℝ) + 5)) →
      ∃ (S : Matrix.unitaryGroup (Config n) ℂ) (W : Op n), W.IsHermitian ∧
        hamI ω o n fl fr N * (S : Op n) = (S : Op n) * (hamI ω o n fl fr n + W) ∧
        16 * 4 ^ n * ‖W‖ ≤ gap n ∧ 4 * ‖(S : Op n) - 1‖ ≤ (1 / 2 : ℝ) ^ n

/-- A frozen site whose field is almost parallel to the coupling axis is restored by a
perturbation of small norm. -/
theorem restorable_of_aligned (hA : Aligned) (hD : Site.background = Background.empty := by rfl) : Restorable := by
  intro ω _ o n fl fr N hn _ hN _ U₀ ê _ _ _
  have hFz (k : ℕ) (h : Fz ω o n fl fr N k) : Fz ω o n fl fr n k := by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (frz_of_le h hn ?_))
      rcases hN with h0 | h0
      · exact absurd h.1 (by omega)
      · exact h0
  have hQ : (0 : ℝ) < Q n := by exact_mod_cast Q_pos n
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((Q n : ℝ))⁻¹ := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hgapε : ε * (2560 * n ^ 2 * 8 ^ n) ≤ gap n := by rw [hε]; exact Q_inv_mul hn
  have hV : ‖hamI ω o n fl fr N - hamI ω o n fl fr n‖ ≤ n * (4 * ε) := by
    simp only [hamI, extra_empty hD, add_zero, isingI]
    refine norm_chain_sub_le n _ _ _ _ ε (abs_Ad_le ω o) (abs_Bd_le ω o n fl fr N)
      (abs_Bd_le ω o n fl fr n) fun k => ?_
    by_cases h1 : Fz ω o n fl fr N k
    · rw [Bd_of_Fz h1, Bd_of_Fz (hFz k h1), sub_self, abs_zero]
      exact hε0.le
    · by_cases h2 : Fz ω o n fl fr n k
      · rw [Bd_of_not_Fz h1, Bd_of_Fz h2, sub_zero, abs_of_nonneg (cb_nonneg _), hε]
        have hf : frz n (bondVar ω (o + k)) := by
          rcases h2 with h | h | h
          · exact absurd (Or.inl h) h1
          · exact absurd (Or.inr (Or.inl h)) h1
          · exact h
        exact cb_le_of_frz hA hf
      · rw [Bd_of_not_Fz h1, Bd_of_not_Fz h2, sub_self, abs_zero]
        exact hε0.le
  refine ⟨1, hamI ω o n fl fr N - hamI ω o n fl fr n,
    (hamI_isHermitian ω o n fl fr N).sub (hamI_isHermitian ω o n fl fr n), ?_, ?_, ?_⟩
  · simp
  · refine le_trans ?_ hgapε
    have h48 : (4 : ℝ) ^ n ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h4 : (0 : ℝ) < 4 ^ n := by positivity
    have hnn : (n : ℝ) ≤ n ^ 2 := by nlinarith
    calc 16 * 4 ^ n * ‖hamI ω o n fl fr N - hamI ω o n fl fr n‖
        ≤ 16 * 4 ^ n * (n * (4 * ε)) := by gcongr
      _ = ε * (64 * n * 4 ^ n) := by ring
      _ ≤ ε * (2560 * n ^ 2 * 8 ^ n) := by
          apply mul_le_mul_of_nonneg_left _ hε0.le
          nlinarith [mul_le_mul hnn h48 h4.le (by positivity : (0 : ℝ) ≤ n ^ 2)]
  · simp

/-- The clean frozen reference has separated labeled energies. Its restoration
is an almost-identity conjugation with residual below that gap. -/
theorem frozen_restore_data (hR : Restorable) (ω : Disorder) (hb : Bounded ω) (o n : ℕ) (fl fr : Bool)
    (N : ℕ) (hn : 1 ≤ n) (hwide : initialWidth ≤ n)
    (hres : ∀ k, k + 1 < n → (bondVar ω (o + k), bondVar ω (o + k + 1)) ∉ Site.res n)
    (hN : N = 0 ∨ n ≤ N) (hsep : SepS ω o n fl fr)
    (U₀ : Matrix.unitaryGroup (Config n) ℂ)
    (hU₀ : GoodE ω o n fl fr n (fun r => err r (n - 1)) U₀) :
    ∃ (e : Config n → ℝ) (S : Matrix.unitaryGroup (Config n) ℂ) (W : Op n),
      (U₀ : Op n) * hamI ω o n fl fr n * star (U₀ : Op n) = Matrix.diagonal (fun s => (e s : ℂ)) ∧
      (∀ s t, s ≠ t → gap n ≤ |e s - e t|) ∧ W.IsHermitian ∧
      hamI ω o n fl fr N * (S : Op n) = (S : Op n) * (hamI ω o n fl fr n + W) ∧
      16 * 4^n * ‖W‖ ≤ gap n ∧ 4 * ‖(S : Op n)-1‖ ≤ (1/2:ℝ)^n := by
  classical
  obtain ⟨⟨d0, hd0⟩, hc0, _⟩ := hU₀
  have hQ : (0 : ℝ) < Q n := by exact_mod_cast Q_pos n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hgap0 := gap_pos hn
  -- the heavy part of the fields at the frozen sites
  let w : ℕ → ℝ := fun k => Fd ω o n fr k - Fs ω o n fr k
  have hw0 (k : ℕ) (hz : ¬ Fz ω o n fl fr n k) : w k = 0 := by
    have h1 : ¬ (k + 1 = n ∧ fr = true) := fun h => hz (Or.inr (Or.inl h))
    have h2 : ¬ frz n (bondVar ω (o + k)) := fun h => hz (Or.inr (Or.inr h))
    simp only [w, Fd, Fs, h1, h2, ↓reduceIte, sub_self]
  have hw (k : ℕ) : ∃ m : ℕ, 2 * w k = m * Q n := by
    by_cases h1 : (k + 1 = n ∧ fr = true)
    · exact ⟨0, by simp [w, Fd, Fs, h1]⟩
    · by_cases h2 : frz n (bondVar ω (o + k))
      · obtain ⟨m, hm⟩ := pin_of_frz (o + k) h2
        refine ⟨m, ?_⟩
        simp only [w, Fd, Fs, h1, h2, ↓reduceIte, mag]
        rw [← hm]
        ring
      · exact ⟨0, by simp only [w, Fd, Fs, h1, h2, ↓reduceIte, sub_self, Nat.cast_zero, zero_mul,
          mul_zero]⟩
  choose m hm using hw
  have hKS : hamI ω o n fl fr n = hamS ω o n fl fr + ∑ k ∈ Finset.range n, siteT n w k := by
    unfold hamI hamS isingI isingS
    rw [chain_field n (Fd ω o n fr) (Fs ω o n fr)]
    dsimp [w]; abel
  have hUU : (U₀ : Op n) * star (U₀ : Op n) = 1 := Unitary.coe_mul_star_self U₀
  have hUW : (U₀ : Op n) * (∑ k ∈ Finset.range n, siteT n w k) * star (U₀ : Op n) =
      ∑ k ∈ Finset.range n, siteT n w k := by
    refine conj_of_commute hUU (Commute.sum_right _ _ _ fun k _ => ?_)
    unfold siteT
    split_ifs with hk
    · by_cases hz : Fz ω o n fl fr n k
      · exact (hc0 ⟨k, hk⟩ hz).smul_right _
      · rw [hw0 k hz]
        simp
    · exact Commute.zero_right _
  have hdS : (U₀ : Op n) * hamS ω o n fl fr * star (U₀ : Op n) =
      Matrix.diagonal (d0 - fun s : Config n => ∑ k : Fin n, (w k.val : ℂ) * Anderson.zsign (s k)) := by
    have h := hd0
    rw [hKS, mul_add, add_mul, hUW, sum_siteT_eq_diagonal] at h
    rw [eq_sub_of_add_eq h]
    ext s t
    by_cases hst : s = t
    · subst hst
      simp
    · simp [Matrix.diagonal_apply_ne _ hst]
  obtain ⟨ê, hê, hêsep, hêb⟩ := diag_levels (hamS_isHermitian ω o n fl fr) U₀ _ hdS hgap0 hsep
  -- the norm of the surrogate
  have hFs (k : ℕ) : |Fs ω o n fr k| ≤ (Qb (n - 1) : ℝ) + 1 := by
    have hq : (0 : ℝ) ≤ Qb (n - 1) := Nat.cast_nonneg _
    unfold Fs
    split_ifs with h1 h2
    · have : |field ω (o + k) 0| ≤ 1 := hb _
      linarith
    · have : |field ω (o + k) 2| ≤ 1 := hb _
      linarith
    · have hf : |field ω (o + k) 2| ≤ 1 := hb _
      have hp := pin_le_of_not_frz hn (o + k) h2
      have hp0 := pin_nonneg (o + k) (bondVar ω (o + k))
      unfold mag
      rw [abs_le] at hf ⊢
      constructor <;> linarith [hf.1, hf.2]
  have hSn : ‖hamS ω o n fl fr‖ ≤ n * (2 * (Qb (n - 1) : ℝ) + 5) := by
    have := norm_chain_le n (Fs ω o n fr) (Ad ω o) (Bd ω o n fl fr n) _ (fun k _ => hFs k)
      (abs_Ad_le ω o) (abs_Bd_le ω o n fl fr n)
    have hx := Site.background.norm_interval_le (bondVar ω) o n fl fr n
    have hbnd : Site.background.bound ≤ (Qb (n-1) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hwide.trans (width_le_Qb n))
    exact (norm_add_le _ _).trans (by
      change ‖chain n _ _ _‖ + ‖Site.background.interval _ _ _ _ _ _‖ ≤ _
      nlinarith [mul_le_mul_of_nonneg_left hbnd hn0.le])
  -- the levels of the frozen Hamiltonian
  let wr : Config n → ℝ := heavyE ω o n fr
  have hwr (s : Config n) : wr s = ∑ k : Fin n, w k.val * ((zi (s k) : ℤ) : ℝ) := rfl
  let e : Config n → ℝ := fun s => ê s + wr s
  have he (s : Config n) : (e s : ℂ) = d0 s := by
    have h1 := hê s
    simp only [Pi.sub_apply] at h1
    simp only [e, hwr]
    push_cast
    rw [h1]
    simp only [zsign_zi]
    ring
  have hdiag : (U₀ : Op n) * hamI ω o n fl fr n * star (U₀ : Op n) =
      Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)) := by
    rw [hd0]
    congr 1
    funext s
    exact (he s).symm
  have hwz (s t : Config n) : ∃ z : ℤ, wr s - wr t = z * Q n := by
    refine ⟨∑ k : Fin n, (m k.val : ℤ) * zh (s k) (t k), ?_⟩
    rw [hwr, hwr, ← Finset.sum_sub_distrib]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hz : ((zi (s k) : ℤ) : ℝ) - ((zi (t k) : ℤ) : ℝ) = 2 * ((zh (s k) (t k) : ℤ) : ℝ) := by
      exact_mod_cast zi_sub (s k) (t k)
    linear_combination w k.val * hz + ((zh (s k) (t k) : ℤ) : ℝ) * hm k.val
  have hgap : ∀ s t, s ≠ t → gap n ≤ |e s - e t| := by
    intro s t hst
    obtain ⟨z, hz⟩ := hwz s t
    have hee : e s - e t = (ê s - ê t) + (wr s - wr t) := by simp only [e]; ring
    by_cases hz0 : z = 0
    · rw [hee, hz, hz0]
      simpa using hêsep s t hst
    · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
      have h2 : (Q n : ℝ) ≤ |wr s - wr t| := by
        rw [hz, abs_mul, abs_of_pos hQ]
        nlinarith
      have h3 : |ê s - ê t| ≤ 2 * ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5)) := by
        have := abs_sub (ê s) (ê t)
        linarith [hêb s, hêb t]
      have h4 := two_bound_le hn
      have h5 : |wr s - wr t| ≤ |e s - e t| + |ê s - ê t| := by
        have h := abs_sub (e s - e t) (ê s - ê t)
        rw [show e s - e t - (ê s - ê t) = wr s - wr t by rw [hee]; ring] at h
        exact h
      linarith [gap_le_one hn]
  -- restore the frozen sites up to a term far below the gap
  obtain ⟨S, W, hW, hSW, hWn, hSn⟩ := hR ω hb o n fl fr N hn hwide hN hres U₀ ê hc0 hdiag
    (fun s => (hêb s).trans hSn)
  exact ⟨e,S,W,hdiag,hgap,hW,hSW,hWn,hSn⟩

/-- The perturbative step. -/
theorem node_step (hR : Restorable) (ω : Disorder) (hb : Bounded ω) (o n : ℕ) (fl fr : Bool)
    (N : ℕ) (hn : 1 ≤ n) (hwide : initialWidth ≤ n)
    (hres : ∀ k, k + 1 < n → (bondVar ω (o + k), bondVar ω (o + k + 1)) ∉ Site.res n)
    (hN : N = 0 ∨ n ≤ N) (hsep : SepS ω o n fl fr)
    (U₀ : Matrix.unitaryGroup (Config n) ℂ)
    (hU₀ : GoodE ω o n fl fr n (fun r => err r (n - 1)) U₀) :
    ∃ U : Matrix.unitaryGroup (Config n) ℂ, Good ω o n fl fr N U := by
  classical
  obtain ⟨e,S,W,hdiag,hgap,hW,hSW,hWn,hSn⟩ :=
    frozen_restore_data hR ω hb o n fl fr N hn hwide hres hN hsep U₀ hU₀
  obtain ⟨_, hc0, ha0⟩ := hU₀
  have hgap0 := gap_pos hn
  have hFz (k : ℕ) (h : Fz ω o n fl fr N k) : Fz ω o n fl fr n k := by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (frz_of_le h hn ?_))
      rcases hN with h0 | h0
      · exact absurd h.1 (by omega)
      · exact h0
  have hW0 := norm_nonneg W
  have h41 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have h8 : 8 * ‖W‖ ≤ gap n := by nlinarith
  obtain ⟨U', ⟨D, hD⟩, hnear'⟩ := WeakLink.exists_unitary_near (hamI ω o n fl fr n) W
    (hamI_isHermitian ω o n fl fr n) hW U₀ e hdiag (gap n) ‖W‖ hgap0 hgap le_rfl h8
  have hSS : star (S : Op n) * (S : Op n) = 1 := Unitary.coe_star_mul_self S
  let U : Matrix.unitaryGroup (Config n) ℂ := U' * S⁻¹
  have hUc : (U : Op n) = (U' : Op n) * star (S : Op n) := rfl
  have hD' : (U : Op n) * hamI ω o n fl fr N * star (U : Op n) = Matrix.diagonal D := by
    rw [← hD, hUc, star_mul, star_star]
    calc (U' : Op n) * star (S : Op n) * hamI ω o n fl fr N * ((S : Op n) * star (U' : Op n))
        = (U' : Op n) * star (S : Op n) * (hamI ω o n fl fr N * (S : Op n)) * star (U' : Op n) := by
          simp only [mul_assoc]
      _ = (U' : Op n) * (star (S : Op n) * (S : Op n)) * (hamI ω o n fl fr n + W) *
            star (U' : Op n) := by
          rw [hSW]
          simp only [mul_assoc]
      _ = _ := by rw [hSS, mul_one]
  have hcard : (Fintype.card (Config n) : ℝ) = 2 ^ n := by simp [Fintype.card_pi]
  have hnear1 : 4 * ‖(U' : Op n) - (U₀ : Op n)‖ ≤ (1 / 2 : ℝ) ^ n := by
    rw [hcard] at hnear'
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hh : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    have h5 : 4 * (2 : ℝ) ^ n * ‖W‖ / gap n ≤ (1 / 2 : ℝ) ^ n / 4 := by
      rw [div_le_iff₀ hgap0]
      have : 16 * (2 : ℝ) ^ n * 2 ^ n * ‖W‖ ≤ gap n := by rw [mul_assoc 16, ← h4]; exact hWn
      have h6 : 16 * (2 : ℝ) ^ n * 2 ^ n * ‖W‖ * (1 / 2 : ℝ) ^ n ≤ gap n * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right this (by positivity)
      have h7 : 16 * (2 : ℝ) ^ n * 2 ^ n * ‖W‖ * (1 / 2 : ℝ) ^ n = 16 * 2 ^ n * ‖W‖ := by
        linear_combination 16 * (2 : ℝ) ^ n * ‖W‖ * hh
      linarith
    linarith
  have hUU' : ‖(U : Op n) - (U' : Op n)‖ ≤ ‖(S : Op n) - 1‖ := by
    have he : (U : Op n) - (U' : Op n) = (U' : Op n) * star ((S : Op n) - 1) := by
      rw [hUc, star_sub, star_one, mul_sub, mul_one]
    rw [he]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (WeakLink.norm_unitary_le_one U')
  have hnear2 : 2 * ‖(U : Op n) - (U₀ : Op n)‖ ≤ (1 / 2 : ℝ) ^ n := by
    have := norm_sub_le_norm_sub_add_norm_sub (U : Op n) (U' : Op n) (U₀ : Op n)
    linarith
  have hhalf : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = 1 / 2 := pow_one _
  have hnorm0 := norm_nonneg ((U : Op n) - (U₀ : Op n))
  refine ⟨U, ⟨D, hD'⟩, ?_, ?_⟩
  · -- frozen sites
    intro k hk
    have hnorm1 := norm_nonneg ((U' : Op n) - (U₀ : Op n))
    have hclose := diag_entries_close (hamI ω o n fl fr n) W U' U₀ D e hD hdiag (by linarith)
    have hinj : Function.Injective D := by
      intro s t hst
      by_contra hne
      have h1 := hgap s t hne
      have h2 : |e s - e t| ≤ ‖D s - (e s : ℂ)‖ + ‖D t - (e t : ℂ)‖ := by
        have : ((e s - e t : ℝ) : ℂ) = (D t - (e t : ℂ)) - (D s - (e s : ℂ)) := by
          rw [hst]; push_cast; ring
        rw [← Real.norm_eq_abs, ← Complex.norm_real, this]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      have := hclose s
      have := hclose t
      linarith
    have hKz := hamI_commute_z k hk
    have hUz := hc0 k (hFz _ hk)
    rw [Anderson.siteOp_pauli_two] at hKz hUz ⊢
    exact commute_diag_of_near (hamI ω o n fl fr N) U U₀ D hinj hD' _
      (fun s => zsign_cases (s k)) hKz hUz (by linarith)
  · -- dressed operators
    intro x a r hclear
    by_cases hr : n ≤ r
    · exact wide_approx U x a r _
        (mul_nonneg (zero_le_one.trans (one_le_wt x)) (err_nonneg r n)) hr
    · obtain ⟨A, hA, hAe⟩ := ha0 x a r hclear
      refine ⟨A, hA, ?_⟩
      have h1 := WeakLink.norm_lbit_sub_le U U₀ x a
      have h2 : ‖lbit U x a - A‖ ≤ ‖lbit U x a - lbit U₀ x a‖ + ‖lbit U₀ x a - A‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h3 : err r n = err r (n - 1) + (1 / 2 : ℝ) ^ n := by
        unfold err
        rw [max_eq_right (by omega : r ≤ n - 1), max_eq_right (by omega : r ≤ n)]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Nat.add_sub_cancel, pow_succ]
        ring
      have hw1 := one_le_wt x
      have hp : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      have hAe' : ‖lbit U₀ x a - A‖ ≤ wt x * err r (n - 1) := hAe
      show ‖lbit U x a - A‖ ≤ wt x * err r n
      rw [h3]
      nlinarith

/-- **Recursive diagonalization.** Every interval, in every context, has an exact
diagonalizer commuting with `σ^z` at the frozen sites, whose dressed operators are local up
to the largest failed interval through the site. -/
theorem exists_good (hR : Restorable) (ω : Disorder) (hb : Bounded ω) :
    ∀ (n o : ℕ) (fl fr : Bool) (N : ℕ), (N = 0 ∨ n ≤ N) →
      ∃ U : Matrix.unitaryGroup (Config n) ℂ, Good ω o n fl fr N U := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o fl fr N hN
    have hsplit : ∀ N', (∃ k, 0 < k ∧ k + 1 < n ∧ frz N' (bondVar ω (o + k))) → n ≤ N' →
        ∃ U : Matrix.unitaryGroup (Config n) ℂ,
          GoodE ω o n fl fr N' (fun r => err r (n - 1)) U := by
      rintro N' ⟨c, hc0, hcn, hfz⟩ hnN
      obtain ⟨cL, iL, hL0, hLw⟩ := exists_left_block n (c + 1) (by omega) hcn
      obtain ⟨cR, iR, hR0, hRw⟩ := exists_right_block n c hc0 (by omega)
      obtain ⟨UL, hUL⟩ := ih (cL.blocksFun iL) (by omega) o fl true N' (Or.inr (by omega))
      obtain ⟨UR, hUR⟩ := ih (cR.blocksFun iR) (by omega) (o + c) true fr N' (Or.inr (by omega))
      exact split_step ω o n c fl fr N' hc0 hcn hfz cL iL hL0 hLw cR iR hR0 hRw UL hUL UR hUR
    by_cases hint : ∃ k, 0 < k ∧ k + 1 < n ∧ frz N (bondVar ω (o + k))
    · have hnN : n ≤ N := by
        rcases hN with h | h
        · obtain ⟨k, _, _, hf⟩ := hint
          exact absurd hf.1 (by omega)
        · exact h
      obtain ⟨U, hd, hc, ha⟩ := hsplit N hint hnN
      refine ⟨U, hd, hc, fun x a r hcl => ?_⟩
      obtain ⟨A, hA, hAe⟩ := ha x a r hcl
      exact ⟨A, hA, hAe.trans (mul_le_mul_of_nonneg_left (err_mono r (Nat.sub_le n 1))
        (zero_le_one.trans (one_le_wt x)))⟩
    · by_cases hfail : ω ∈ fail o n
      · obtain ⟨U, hd, hc⟩ := exists_frozen_diag ω o n fl fr N
        refine ⟨U, hd, hc, fun x a r hcl => wide_approx U x a r _
          (mul_nonneg (zero_le_one.trans (one_le_wt x)) (err_nonneg r n)) ?_⟩
        by_contra hr
        exact hcl n le_rfl o (by omega) (by have := x.isLt; omega) (by omega) hfail
      · have h1 : ¬ ∀ j, o + 1 ≤ j → j < o + 1 + (n - 2) →
            ensembleCutLevel n < |bondVar ω j| := fun h => hfail (Or.inl (Or.inl (Or.inl h)))
        have h2 : SepS ω o n fl fr := by
          by_contra h
          exact hfail (Or.inl (Or.inl (Or.inr ⟨fl, fr, h⟩)))
        obtain ⟨j, hj⟩ := not_forall.mp h1
        obtain ⟨hj1, hj'⟩ := Classical.not_imp.mp hj
        obtain ⟨hj2, hj3⟩ := Classical.not_imp.mp hj'
        have hj4 : |bondVar ω j| ≤ ensembleCutLevel n := not_lt.mp hj3
        obtain ⟨U0, hU0⟩ := hsplit n ⟨j - o, by omega, by omega, ⟨by omega, by
          rwa [show o + (j - o) = j by omega]⟩⟩ le_rfl
        exact node_step hR ω hb o n fl fr N (by omega)
          (le_of_not_gt fun h => hfail (Or.inr h))
          (fun k hk h => hfail (Or.inl (Or.inr ⟨k, hk, h⟩))) hN h2 U0 hU0

end HeavyTail
