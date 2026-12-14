import imbrie.PXCountShell
import imbrie.PXCountComp
import imbrie.PXCountReal

/-! # PXCount · 6.20–6.26: the per-anchor word inventory after one pass

* `wordFactor_le` (6.23–6.24, real): `Σ_{m ≥ 1} c_m Σ_{comp} ∏ h_p(q_i) ≤ (p/a) E^{p/a}`.
* `adm_sum_le` (6.21–6.22, the counting core): admissible ordered tuples of accepted shells with
  total grade `P`, started from a set of `≤ 10 s p - s P` cells, weigh at most
  `comp (h_p · D^·) m P`.
* `outInv_le` (6.26, T3(a) for one pass): `N_k(y,p) ≤ D_k^p` with `D_k = Dnext K D a`.
* `outInv_eq_zero_of_lt` (6.20): the ordinary ledger after the pass has floor `b`.
-/

open scoped ENNReal
open Finset Real

noncomputable section
namespace PX.Count

/-! ### `comp` across `ℝ → ℝ≥0∞` and with a geometric factor -/

theorem comp_mul_pow {R : Type} [CommSemiring R] (g : ℕ → R) (c : R) (m P : ℕ) :
    comp (fun q => g q * c ^ q) m P = comp g m P * c ^ P := by
  induction m generalizing P with
  | zero => simp only [comp]; split_ifs with h <;> simp [h]
  | succ m ih =>
    simp only [comp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' : q ≤ P := Nat.lt_succ_iff.1 (mem_range.1 hq)
    rw [ih]
    calc g q * c ^ q * (comp g m (P - q) * c ^ (P - q))
        = g q * comp g m (P - q) * (c ^ q * c ^ (P - q)) := by ring
      _ = g q * comp g m (P - q) * c ^ P := by rw [← pow_add, Nat.add_sub_cancel' hq']

theorem comp_ofReal {h : ℕ → ℝ} (hh : ∀ q, 0 ≤ h q) (m P : ℕ) :
    comp (fun q => ENNReal.ofReal (h q)) m P = ENNReal.ofReal (comp h m P) := by
  induction m generalizing P with
  | zero => simp only [comp]; split_ifs <;> simp
  | succ m ih =>
    simp only [comp]
    rw [ENNReal.ofReal_sum_of_nonneg fun q _ => mul_nonneg (hh q) (comp_nonneg hh m _)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ih, ENNReal.ofReal_mul (hh q)]

theorem Psh_nonneg (K : Consts) (hK : K.Ok) (q : ℕ) : 0 ≤ Psh K q := by
  have := hK.Ksh_ge
  unfold Psh; positivity

theorem hword_nonneg (K : Consts) (hK : K.Ok) (a p q : ℕ) : 0 ≤ hword K a p q := by
  unfold hword
  split_ifs
  · have := Psh_nonneg K hK q; positivity
  · exact le_rfl

/-! ### 6.23–6.24 (real) -/

/-- **6.24**: for `P ≤ p`, `Σ_{1 ≤ m ≤ p} c_m comp h_p m P ≤ (p/a) E^{p/a}`. -/
theorem wordFactor_le (K : Consts) (hK : K.Ok) {a p P : ℕ} (ha : 1 ≤ a) (hP : P ≤ p) :
    ∑ m ∈ range (p + 1), (if 1 ≤ m then (2 : ℝ) ^ m / m.factorial * comp (hword K a p) m P
      else 0) ≤ ((p : ℝ) / a) * Ebase K a ^ ((p : ℝ) / a) := by
  have hE : 0 ≤ Ebase K a ^ ((p : ℝ) / a) := by
    have : 0 ≤ Ebase K a := by
      have := hK.Ksh_ge; have := hK.s_pos; have := hK.Ke_pos; have := hK.Cph_pos
      unfold Ebase Kcnt; positivity
    exact Real.rpow_nonneg this _
  have hterm : ∀ m ∈ range (p + 1),
      (if 1 ≤ m then (2 : ℝ) ^ m / m.factorial * comp (hword K a p) m P else 0) ≤
        (if 1 ≤ m ∧ m * a ≤ p then Ebase K a ^ ((p : ℝ) / a) else 0) := by
    intro m _
    by_cases hm : 1 ≤ m
    · by_cases hma : m * a ≤ P
      · rw [ite_eq_left hm, ite_eq_left ⟨hm, hma.trans hP⟩]
        exact (word_term_le K hK ha hP hm).trans (term_le_E K hK ha hm (hma.trans hP))
      · rw [ite_eq_left hm, comp_eq_zero_of_lt (a := a) (fun q hq => by simp [hword, hq.not_ge])
          (by omega), mul_zero]
        split_ifs <;> simp [hE]
    · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.1)]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  gcongr
  have hsub : (range (p + 1)).filter (fun m => 1 ≤ m ∧ m * a ≤ p) ⊆ Icc 1 (p / a) := by
    intro m hm
    simp only [mem_filter, mem_range] at hm
    simp only [mem_Icc]
    exact ⟨hm.2.1, (Nat.le_div_iff_mul_le ha).2 hm.2.2⟩
  calc (((range (p + 1)).filter (fun m => 1 ≤ m ∧ m * a ≤ p)).card : ℝ)
      ≤ ((Icc 1 (p / a)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = ((p / a : ℕ) : ℝ) := by simp
    _ ≤ (p : ℝ) / a := Nat.cast_div_le

namespace Pass

open Classical

variable {Site : Type} {K : Consts} (X : Pass Site K)

/-- Amendment 2.2.1: a shell has grade `p_t ≥ P_g ≥ a'_k` (was `a_k`). -/
lemma sgrade_ge (t : X.Sh) : X.ashell ≤ X.sgrade t := by
  have := X.ashell_le t
  unfold sgrade; omega

lemma sbook_card' (t : X.Sh) : (X.sbook t).card ≤ K.s * X.sgrade t := X.sbook_card t

/-! ### 6.22: one more shell -/

/-- **6.22**: the accepted shells of grade `q` sharing a cell with `X₀` weigh at most
`|X₀| · 2 C_ph q · P_sh(q) D^q`. -/
lemma meets_le {κ D : ℝ} (hsh : ∀ z q, X.shellInv z q ≤ ENNReal.ofReal (Psh (K.crowd κ) q) * ENNReal.ofReal D ^ q)
    (X₀ : Finset X.Cell) (q : ℕ) :
    ∑ t, (if (∃ c ∈ X.sbook t, c ∈ X₀) ∧ X.sgrade t = q then X.sweight t else 0) ≤
      (X₀.card : ℝ≥0∞) * ((2 * K.Cph * q : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (Psh (K.crowd κ) q) * ENNReal.ofReal D ^ q) := by
  calc ∑ t, (if (∃ c ∈ X.sbook t, c ∈ X₀) ∧ X.sgrade t = q then X.sweight t else 0)
      ≤ ∑ t, ∑ c ∈ X₀, ∑ z ∈ X.near c q,
          (if X.sanchor t = z ∧ X.sgrade t = q then X.sweight t else 0) := by
        refine Finset.sum_le_sum fun t _ => ?_
        split_ifs with h
        · obtain ⟨⟨c, hc1, hc2⟩, hq⟩ := h
          have hz : X.sanchor t ∈ X.near c q := by
            have := X.near_mem t c hc1
            rw [← hq]; exact this
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun c => ∑ z ∈ X.near c q,
              (if X.sanchor t = z ∧ X.sgrade t = q then X.sweight t else 0))
            (fun _ _ => bot_le) hc2)
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun z => (if X.sanchor t = z ∧ X.sgrade t = q then X.sweight t else 0))
            (fun _ _ => bot_le) hz)
          simp [hq]
        · exact bot_le
    _ = ∑ c ∈ X₀, ∑ z ∈ X.near c q, X.shellInv z q := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        rfl
    _ ≤ ∑ c ∈ X₀, ∑ _z ∈ X.near c q, ENNReal.ofReal (Psh (K.crowd κ) q) * ENNReal.ofReal D ^ q :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun z _ => hsh z q
    _ ≤ ∑ _c ∈ X₀, ((2 * K.Cph * q : ℕ) : ℝ≥0∞) *
          (ENNReal.ofReal (Psh (K.crowd κ) q) * ENNReal.ofReal D ^ q) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast X.near_card c q
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### 6.21–6.22: the counting core -/

/-- The shell factor in `ℝ≥0∞`: `G_p(q) = h_p(q) D^q`. -/
def Gw (κ : ℝ) (p : ℕ) (D : ℝ) (q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (hword (K.crowd κ) X.ashell p q) * ENNReal.ofReal D ^ q

lemma meets_le_G {κ D : ℝ}
    (hsh : ∀ z q, X.shellInv z q ≤ ENNReal.ofReal (Psh (K.crowd κ) q) * ENNReal.ofReal D ^ q)
    (p : ℕ) (X₀ : Finset X.Cell) (hX : X₀.card ≤ 10 * K.s * p) (q : ℕ) :
    ∑ t, (if (∃ c ∈ X.sbook t, c ∈ X₀) ∧ X.sgrade t = q then X.sweight t else 0) ≤
      X.Gw κ p D q := by
  by_cases hq : X.ashell ≤ q
  · refine (X.meets_le hsh X₀ q).trans ?_
    unfold Gw hword
    rw [ite_eq_left hq, ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    gcongr
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    · rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hX)
    · rw [← ENNReal.ofReal_natCast]; push_cast; exact le_rfl
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun t _ => ?_)) bot_le
    rw [ite_eq_right_iff]
    intro h
    exact absurd (h.2 ▸ X.sgrade_ge t) hq

lemma adm_cons_head {X₀ : Finset X.Cell} {m : ℕ} {t : X.Sh} {g : Fin m → X.Sh}
    (h : X.AdmFrom X₀ (Fin.cons t g : Fin (m + 1) → X.Sh)) : ∃ c ∈ X.sbook t, c ∈ X₀ := by
  obtain ⟨c, hc, hc'⟩ := h 0
  simp only [Fin.cons_zero] at hc
  rcases hc' with hc' | ⟨j, hj, _⟩
  · exact ⟨c, hc, hc'⟩
  · exact absurd hj (Fin.not_lt_zero j)

lemma adm_cons_tail {X₀ : Finset X.Cell} {m : ℕ} {t : X.Sh} {g : Fin m → X.Sh}
    (h : X.AdmFrom X₀ (Fin.cons t g : Fin (m + 1) → X.Sh)) : X.AdmFrom (X₀ ∪ X.sbook t) g := by
  intro i
  obtain ⟨c, hc, hc'⟩ := h i.succ
  simp only [Fin.cons_succ] at hc
  refine ⟨c, hc, ?_⟩
  rcases hc' with hc' | ⟨j, hj, hcj⟩
  · exact Or.inl (mem_union_left _ hc')
  · induction j using Fin.cases with
    | zero => simp only [Fin.cons_zero] at hcj; exact Or.inl (mem_union_right _ hcj)
    | succ j =>
      simp only [Fin.cons_succ] at hcj
      exact Or.inr ⟨j, Fin.succ_lt_succ_iff.1 hj, hcj⟩

/-- **The counting core (6.21–6.22)**: ordered tuples of `m` accepted shells, admissible from
the cells `X₀`, of total grade `P`, with `|X₀| + s P ≤ 10 s p`, weigh at most
`comp G_p m P = Σ_{q_1+…+q_m = P} ∏ h_p(q_i) D^{q_i}`. -/
theorem adm_sum_le {κ D : ℝ}
    (hsh : ∀ z q, X.shellInv z q ≤ ENNReal.ofReal (Psh (K.crowd κ) q) * ENNReal.ofReal D ^ q) (p : ℕ) :
    ∀ (m : ℕ) (X₀ : Finset X.Cell) (P : ℕ), X₀.card + K.s * P ≤ 10 * K.s * p →
      ∑ f : Fin m → X.Sh, (if X.AdmFrom X₀ f ∧ ∑ i, X.sgrade (f i) = P
        then ∏ i, X.sweight (f i) else 0) ≤ comp (X.Gw κ p D) m P := by
  intro m
  induction m with
  | zero =>
    intro X₀ P _
    simp only [comp, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.sum_empty, Finset.prod_empty]
    by_cases hP : P = 0
    · subst hP; simp [AdmFrom]
    · rw [ite_eq_right (fun h => hP h.2.symm), ite_eq_right hP]
  | succ m ih =>
    intro X₀ P hX
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => X.Sh)).sum_comp, Fintype.sum_prod_type]
    -- bound each `(t, g)`
    have hpt : ∀ (t : X.Sh) (g : Fin m → X.Sh),
        (if X.AdmFrom X₀ (Fin.consEquiv (fun _ : Fin (m + 1) => X.Sh) (t, g)) ∧
            ∑ i, X.sgrade (Fin.consEquiv (fun _ : Fin (m + 1) => X.Sh) (t, g) i) = P
          then ∏ i, X.sweight (Fin.consEquiv (fun _ : Fin (m + 1) => X.Sh) (t, g) i) else 0) ≤
        (if (∃ c ∈ X.sbook t, c ∈ X₀) ∧ X.sgrade t ≤ P then X.sweight t else 0) *
          (if X.AdmFrom (X₀ ∪ X.sbook t) g ∧ ∑ i, X.sgrade (g i) = P - X.sgrade t
            then ∏ i, X.sweight (g i) else 0) := by
      intro t g
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      split_ifs with h1 h2 h3 <;> first
        | exact bot_le
        | exact le_rfl
        | exact absurd ⟨X.adm_cons_head h1.1, by omega⟩ h2
        | exact absurd ⟨X.adm_cons_tail h1.1, by omega⟩ h3
    calc ∑ t, ∑ g : Fin m → X.Sh, _
        ≤ ∑ t, ∑ g : Fin m → X.Sh,
            (if (∃ c ∈ X.sbook t, c ∈ X₀) ∧ X.sgrade t ≤ P then X.sweight t else 0) *
            (if X.AdmFrom (X₀ ∪ X.sbook t) g ∧ ∑ i, X.sgrade (g i) = P - X.sgrade t
              then ∏ i, X.sweight (g i) else 0) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun g _ => hpt t g
      _ ≤ ∑ t, (if (∃ c ∈ X.sbook t, c ∈ X₀) ∧ X.sgrade t ≤ P then X.sweight t else 0) *
            comp (X.Gw κ p D) m (P - X.sgrade t) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [← Finset.mul_sum]
          by_cases ht : (∃ c ∈ X.sbook t, c ∈ X₀) ∧ X.sgrade t ≤ P
          · gcongr
            refine ih _ _ ?_
            have h1 := card_union_le X₀ (X.sbook t)
            have h2 := X.sbook_card' t
            have h3 : K.s * (P - X.sgrade t) + K.s * X.sgrade t = K.s * P := by
              rw [← mul_add, Nat.sub_add_cancel ht.2]
            omega
          · rw [ite_eq_right ht, zero_mul, zero_mul]
      _ = ∑ q ∈ range (P + 1), ∑ t,
            (if (∃ c ∈ X.sbook t, c ∈ X₀) ∧ X.sgrade t = q then X.sweight t else 0) *
              comp (X.Gw κ p D) m (P - q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : X.sgrade t ≤ P
          · rw [Finset.sum_eq_single_of_mem (X.sgrade t) (mem_range.2 (by omega))]
            · simp [ht]
            · intro q _ hq
              simp [Ne.symm hq]
          · rw [Finset.sum_eq_zero]
            · simp [ht]
            · intro q hq
              have : X.sgrade t ≠ q := by
                have := mem_range.1 hq; omega
              simp [this]
      _ ≤ ∑ q ∈ range (P + 1), X.Gw κ p D q * comp (X.Gw κ p D) m (P - q) := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [← Finset.sum_mul]
          gcongr
          refine X.meets_le_G hsh p X₀ ?_ q
          have : K.s * P ≤ 10 * K.s * p ∨ True := Or.inr trivial
          omega
      _ = comp (X.Gw κ p D) (m + 1) P := rfl

/-! ### 6.25: seeds -/

lemma sum_kind (f : Kind → ℝ≥0∞) :
    ∑ k, f k = f .old + f .diag + f .off + f .res + f .long := by
  simp [Finset.univ, Fintype.elems, add_assoc]

/-- A seed of nonzero weight has grade `≥ a` and at most `10 s p_0` cells (6.21). -/
lemma seed_valid (hab : X.a ≤ X.b) (sd : X.Rec × Kind) (h : X.seedWeight sd ≠ 0) :
    X.a ≤ X.rgrade sd.1 ∧ (X.seedBook sd).card ≤ 10 * K.s * X.rgrade sd.1 := by
  obtain ⟨g, k⟩ := sd
  have hb := X.rbook_card g
  have h10 : K.s * X.rgrade g ≤ 10 * K.s * X.rgrade g := by nlinarith [Nat.zero_le (K.s * X.rgrade g)]
  cases k with
  | old =>
    simp only [seedWeight] at h
    by_cases hc : X.b ≤ X.rgrade g
    · exact ⟨hab.trans hc, hb.trans h10⟩
    · exact absurd (ite_eq_right hc) h
  | diag =>
    simp only [seedWeight, sel] at h
    by_cases hc : (X.a ≤ X.rgrade g ∧ X.rgrade g < X.b) ∧ X.long g = false
    · exact ⟨hc.1.1, hb.trans h10⟩
    · exact absurd (ite_eq_right hc) h
  | off =>
    simp only [seedWeight, sel] at h
    by_cases hc : (X.a ≤ X.rgrade g ∧ X.rgrade g < X.b) ∧ X.long g = false
    · exact ⟨hc.1.1, hb.trans h10⟩
    · exact absurd (ite_eq_right hc) h
  | res =>
    simp only [seedWeight, sel] at h
    by_cases hc : (X.a ≤ X.rgrade g ∧ X.rgrade g < X.b) ∧ X.long g = false
    · exact ⟨hc.1.1, X.rbase_card g hc.1.1 hc.1.2⟩
    · exact absurd (ite_eq_right hc) h
  | long =>
    simp only [seedWeight, sel] at h
    by_cases hc : (X.a ≤ X.rgrade g ∧ X.rgrade g < X.b) ∧ X.long g = true
    · exact ⟨hc.1.1, X.rbase_card g hc.1.1 hc.1.2⟩
    · exact absurd (ite_eq_right hc) h

/-- **6.25, per record**: the seeds of one record weigh at most `P_0(p_g) α_g`. -/
lemma seed_record_le (hK : K.Ok) (g : X.Rec) :
    ∑ k, X.seedWeight (g, k) ≤ ENNReal.ofReal (P0 K (X.rgrade g)) * X.rweight g := by
  rw [sum_kind]
  simp only [seedWeight, sel]
  have hx : (1 : ℝ) ≤ (1 + (X.rgrade g : ℝ)) ^ 5 := one_le_pow₀ (by linarith [(X.rgrade g).cast_nonneg (α := ℝ)])
  have hC := hK.Cres_ge
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (P0 K (X.rgrade g)) := by
    rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    unfold P0; nlinarith
  by_cases hb : X.b ≤ X.rgrade g
  · have hns : ¬ (X.a ≤ X.rgrade g ∧ X.rgrade g < X.b) := fun h => by omega
    simp only [ite_eq_left hb, hns, false_and, ite_false, add_zero]
    calc X.rweight g = 1 * X.rweight g := (one_mul _).symm
      _ ≤ _ := by gcongr
  · simp only [ite_eq_right hb, zero_add]
    by_cases hs : X.a ≤ X.rgrade g ∧ X.rgrade g < X.b
    · cases hl : X.long g
      · simp only [hs, true_and, ite_true, Bool.false_eq_true, and_false, ite_false, add_zero]
        have : (1 : ℝ≥0∞) + 2 + ENNReal.ofReal (K.Cres * (1 + (X.rgrade g : ℝ)) ^ 5) ≤
            ENNReal.ofReal (P0 K (X.rgrade g)) := by
          rw [show (1 : ℝ≥0∞) + 2 = ENNReal.ofReal 3 by norm_num,
            ← ENNReal.ofReal_add (by norm_num) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          unfold P0; nlinarith
        calc X.rweight g + 2 * X.rweight g +
              ENNReal.ofReal (K.Cres * (1 + (X.rgrade g : ℝ)) ^ 5) * X.rweight g
            = (1 + 2 + ENNReal.ofReal (K.Cres * (1 + (X.rgrade g : ℝ)) ^ 5)) * X.rweight g := by
              ring
          _ ≤ _ := by gcongr
      · simp only [hs, true_and, ite_true, Bool.true_eq_false, ite_false, zero_add, add_zero]
        calc X.rweight g = 1 * X.rweight g := (one_mul _).symm
          _ ≤ _ := by gcongr
    · simp [hs]

/-- **6.25**: per anchor and grade, the seeds weigh at most `P_0(n) D^n`, and nothing below
the floor `a`. -/
lemma seedInv_le (hK : K.Ok) (hab : X.a ≤ X.b) {D : ℝ}
    (hrec : ∀ y n, X.recInv y n ≤ ENNReal.ofReal D ^ n) (y : Site) (n : ℕ) :
    ∑' sd : X.Rec × Kind, (if X.ranchor sd.1 = y ∧ X.rgrade sd.1 = n then X.seedWeight sd else 0)
      ≤ if X.a ≤ n then ENNReal.ofReal (P0 K n) * ENNReal.ofReal D ^ n else 0 := by
  by_cases hn : X.a ≤ n
  · rw [ite_eq_left hn, ENNReal.tsum_prod']
    calc ∑' g, ∑' k, (if X.ranchor (g, k).1 = y ∧ X.rgrade (g, k).1 = n
          then X.seedWeight (g, k) else 0)
        ≤ ∑' g, ENNReal.ofReal (P0 K n) *
            (if X.ranchor g = y ∧ X.rgrade g = n then X.rweight g else 0) := by
          refine ENNReal.tsum_le_tsum fun g => ?_
          rw [tsum_fintype]
          by_cases hg : X.ranchor g = y ∧ X.rgrade g = n
          · simp only [hg, and_self, ite_true]
            rw [← hg.2]
            exact X.seed_record_le hK g
          · simp [hg]
      _ = ENNReal.ofReal (P0 K n) * X.recInv y n := by rw [ENNReal.tsum_mul_left]; rfl
      _ ≤ _ := by gcongr; exact hrec y n
  · rw [ite_eq_right hn]
    refine le_of_eq (ENNReal.tsum_eq_zero.2 fun sd => ?_)
    rw [ite_eq_right_iff]
    intro h
    by_contra h'
    exact hn (h.2 ▸ (X.seed_valid hab sd h').1)

/-! ### 6.26 -/

/-- The word factor `Φ(P) = Σ_{1 ≤ m ≤ p} c_m comp G_p m P` in `ℝ≥0∞`. -/
def Phi (κ : ℝ) (p : ℕ) (D : ℝ) (P : ℕ) : ℝ≥0∞ :=
  ∑ m ∈ range (p + 1), if 1 ≤ m then cm m * comp (X.Gw κ p D) m P else 0

lemma Phi_le {κ : ℝ} (hK : (K.crowd κ).Ok) (ha : 1 ≤ X.ashell) {D : ℝ} (hD : 0 ≤ D) {p P : ℕ} (hP : P ≤ p) :
    X.Phi κ p D P ≤ ENNReal.ofReal (((p : ℝ) / X.ashell) * Ebase (K.crowd κ) X.ashell ^ ((p : ℝ) / X.ashell)) *
      ENNReal.ofReal (D ^ P) := by
  have hG : ∀ m, comp (X.Gw κ p D) m P =
      ENNReal.ofReal (comp (hword (K.crowd κ) X.ashell p) m P) * ENNReal.ofReal (D ^ P) := by
    intro m
    unfold Gw
    rw [comp_mul_pow, comp_ofReal (hword_nonneg (K.crowd κ) hK X.ashell p), ENNReal.ofReal_pow hD]
  have hnn : ∀ m, 0 ≤ (if 1 ≤ m then (2 : ℝ) ^ m / m.factorial * comp (hword (K.crowd κ) X.ashell p) m P
      else 0) := by
    intro m; split_ifs
    · have := comp_nonneg (hword_nonneg (K.crowd κ) hK X.ashell p) m P; positivity
    · exact le_rfl
  calc X.Phi κ p D P = ∑ m ∈ range (p + 1), ENNReal.ofReal
        (if 1 ≤ m then (2 : ℝ) ^ m / m.factorial * comp (hword (K.crowd κ) X.ashell p) m P else 0) *
          ENNReal.ofReal (D ^ P) := by
        unfold Phi
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs
        · rw [hG, cm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        · simp
    _ = ENNReal.ofReal (∑ m ∈ range (p + 1),
          (if 1 ≤ m then (2 : ℝ) ^ m / m.factorial * comp (hword (K.crowd κ) X.ashell p) m P else 0)) *
          ENNReal.ofReal (D ^ P) := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun m _ => hnn m]
    _ ≤ _ := by
        gcongr
        exact wordFactor_le (K.crowd κ) hK ha hP

/-- **6.21–6.22 per seed**: the words of one seed. -/
lemma seed_words_le (hab : X.a ≤ X.b) (ha : 1 ≤ X.ashell) {κ D : ℝ}
    (hsh : ∀ z q, X.shellInv z q ≤ ENNReal.ofReal (Psh (K.crowd κ) q) * ENNReal.ofReal D ^ q)
    (y : Site) (p : ℕ) (sd : X.Rec × Kind) :
    ∑' m : ℕ, ∑ f : Fin m → X.Sh,
      (if 1 ≤ m ∧ X.AdmFrom (X.seedBook sd) f ∧ X.ranchor sd.1 = y ∧
          X.rgrade sd.1 + ∑ i, X.sgrade (f i) = p
        then cm m * X.seedWeight sd * ∏ i, X.sweight (f i) else 0) ≤
      (if X.ranchor sd.1 = y ∧ X.rgrade sd.1 ≤ p then X.seedWeight sd else 0) *
        X.Phi κ p D (p - X.rgrade sd.1) := by
  set n := X.rgrade sd.1
  rw [tsum_eq_sum (s := range (p + 1))]
  · unfold Phi
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hc : X.ranchor sd.1 = y ∧ n ≤ p
    · by_cases hm : 1 ≤ m
      · rw [ite_eq_left hc, ite_eq_left hm]
        by_cases hw : X.seedWeight sd = 0
        · simp [hw]
        have hv := X.seed_valid hab sd hw
        have hv2 : (X.seedBook sd).card ≤ 10 * K.s * n := hv.2
        calc ∑ f : Fin m → X.Sh, (if 1 ≤ m ∧ X.AdmFrom (X.seedBook sd) f ∧ X.ranchor sd.1 = y ∧
              n + ∑ i, X.sgrade (f i) = p then cm m * X.seedWeight sd * ∏ i, X.sweight (f i)
              else 0)
            = ∑ f : Fin m → X.Sh, cm m * X.seedWeight sd *
                (if X.AdmFrom (X.seedBook sd) f ∧ ∑ i, X.sgrade (f i) = p - n
                  then ∏ i, X.sweight (f i) else 0) := by
              refine Finset.sum_congr rfl fun f _ => ?_
              by_cases h' : X.AdmFrom (X.seedBook sd) f ∧ ∑ i, X.sgrade (f i) = p - n
              · rw [ite_eq_left ⟨hm, h'.1, hc.1, by omega⟩, ite_eq_left h']
              · rw [ite_eq_right (fun h => h' ⟨h.2.1, by omega⟩), ite_eq_right h', mul_zero]
          _ = cm m * X.seedWeight sd * ∑ f : Fin m → X.Sh,
                (if X.AdmFrom (X.seedBook sd) f ∧ ∑ i, X.sgrade (f i) = p - n
                  then ∏ i, X.sweight (f i) else 0) := by rw [Finset.mul_sum]
          _ ≤ cm m * X.seedWeight sd * comp (X.Gw κ p D) m (p - n) := by
              gcongr
              refine X.adm_sum_le hsh p m _ _ ?_
              have h3 : K.s * (p - n) + K.s * n = K.s * p := by
                rw [← mul_add, Nat.sub_add_cancel hc.2]
              have h4 : 10 * K.s * n + K.s * (p - n) ≤ 10 * K.s * p := by
                nlinarith [Nat.zero_le (K.s * (p - n))]
              omega
          _ = X.seedWeight sd * (cm m * comp (X.Gw κ p D) m (p - n)) := by ring
      · rw [ite_eq_right hm, mul_zero]
        refine le_of_eq (Finset.sum_eq_zero fun f _ => ?_)
        rw [ite_eq_right fun h => hm h.1]
    · rw [ite_eq_right hc, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun f _ => ?_)
      rw [ite_eq_right fun h => hc ⟨h.2.2.1, by omega⟩]
  · intro m hm
    rw [mem_range, not_lt] at hm
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [ite_eq_right_iff]
    intro h
    exfalso
    have : m ≤ ∑ i, X.sgrade (f i) := by
      calc m = ∑ _i : Fin m, 1 := by simp
        _ ≤ ∑ i, X.sgrade (f i) := Finset.sum_le_sum fun i _ => ha.trans (X.sgrade_ge (f i))
    omega

/-- Counting the seed grades of 6.26: `Σ_{n=a}^{p} P_0(n) ≤ (p+1-a) P_0(p)`. -/
lemma sum_P0_le (hK : K.Ok) (a p : ℕ) :
    ∑ n ∈ range (p + 1), (if a ≤ n then P0 K n else 0) ≤ ((p + 1 - a : ℕ) : ℝ) * P0 K p := by
  have hC := hK.Cres_ge
  calc ∑ n ∈ range (p + 1), (if a ≤ n then P0 K n else 0)
      ≤ ∑ n ∈ range (p + 1), (if a ≤ n then P0 K p else 0) := by
        refine Finset.sum_le_sum fun n hn => ?_
        split_ifs
        · unfold P0
          have : (n : ℝ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hn)
          gcongr
        · exact le_rfl
    _ = (((range (p + 1)).filter (fun n => a ≤ n)).card : ℝ) * P0 K p := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ((p + 1 - a : ℕ) : ℝ) * P0 K p := by
        congr 2
        have : (range (p + 1)).filter (fun n => a ≤ n) = Ico a (p + 1) := by
          ext n; simp only [mem_filter, mem_range, mem_Ico]; omega
        rw [this, Nat.card_Ico]

/-- **6.26 (T3(a) for one pass)**: if (J10) holds at `D = D_{k-1} ≥ 1` for the ledger and the
positive atoms, then after the pass `N_k(y,p) ≤ D_k^p` with `D_k = D exp(C_invt log(e a)/a)`. -/
theorem outInv_le (hK : K.Ok) (ha : 1 ≤ X.ashell) (hab : X.a ≤ X.b) {D θ : ℝ} (hD : 1 ≤ D)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hDδ : ENNReal.ofReal D * X.δ ≤ ENNReal.ofReal θ)
    (hrec : ∀ y n, X.recInv y n ≤ ENNReal.ofReal D ^ n)
    (hpos : ∀ z j, X.posInv z j ≤ ENNReal.ofReal D ^ j) (y : Site) (p : ℕ) :
    X.outInv y p ≤ ENNReal.ofReal (Dnext (K.crowd (c2 θ)) D X.ashell ^ p) := by
  set κ := c2 θ with hκ
  have hK' : (K.crowd κ).Ok := Consts.crowd_ok hK (one_le_c2 hθ0 hθ1)
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hsh := X.shellInv_le hK hθ0 hθ1 hDδ hrec hpos
  set W : ℝ := ((p : ℝ) / X.ashell) * Ebase (K.crowd κ) X.ashell ^ ((p : ℝ) / X.ashell) with hWdef
  have hW : 0 ≤ W := by
    have : 0 ≤ Ebase (K.crowd κ) X.ashell := by
      have := hK'.Ksh_ge; have := hK'.s_pos; have := hK'.Ke_pos; have := hK'.Cph_pos
      unfold Ebase Kcnt; positivity
    have := Real.rpow_nonneg this ((p : ℝ) / X.ashell)
    positivity
  have hP0 : ∀ n, 0 ≤ P0 K n := fun n => by have := hK.Cres_ge; unfold P0; positivity
  -- old records
  have hold : X.oldInv y p ≤ ENNReal.ofReal (D ^ p) := by
    rw [ENNReal.ofReal_pow hD0]
    refine le_trans (ENNReal.tsum_le_tsum fun g => ?_) (hrec y p)
    split_ifs with h1 h2 <;> first | exact le_rfl | exact bot_le | exact absurd ⟨h1.2.1, h1.2.2⟩ h2
  -- words
  have hword : X.wordInv y p ≤ ENNReal.ofReal
      (∑ n ∈ range (p + 1), (if X.a ≤ n then P0 K n else 0) * W * D ^ p) := by
    calc X.wordInv y p
        ≤ ∑' sd : X.Rec × Kind,
            (if X.ranchor sd.1 = y ∧ X.rgrade sd.1 ≤ p then X.seedWeight sd else 0) *
              X.Phi κ p D (p - X.rgrade sd.1) :=
          ENNReal.tsum_le_tsum fun sd => X.seed_words_le hab ha hsh y p sd
      _ = ∑' sd : X.Rec × Kind, ∑ n ∈ range (p + 1),
            (if X.ranchor sd.1 = y ∧ X.rgrade sd.1 = n then X.seedWeight sd else 0) *
              X.Phi κ p D (p - n) := by
          refine tsum_congr fun sd => ?_
          by_cases hn : X.rgrade sd.1 ≤ p
          · rw [Finset.sum_eq_single_of_mem (X.rgrade sd.1) (mem_range.2 (by omega))]
            · by_cases hy : X.ranchor sd.1 = y <;> simp [hy, hn]
            · intro n _ hne; simp [Ne.symm hne]
          · rw [ite_eq_right (fun h => hn h.2), zero_mul]
            refine (Finset.sum_eq_zero fun n hn' => ?_).symm
            have : X.rgrade sd.1 ≠ n := by have := mem_range.1 hn'; omega
            simp [this]
      _ = ∑ n ∈ range (p + 1), (∑' sd : X.Rec × Kind,
            (if X.ranchor sd.1 = y ∧ X.rgrade sd.1 = n then X.seedWeight sd else 0)) *
              X.Phi κ p D (p - n) := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [ENNReal.tsum_mul_right]
      _ ≤ ∑ n ∈ range (p + 1),
            (if X.a ≤ n then ENNReal.ofReal (P0 K n) * ENNReal.ofReal D ^ n else 0) *
              (ENNReal.ofReal W * ENNReal.ofReal (D ^ (p - n))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          gcongr
          · exact X.seedInv_le hK hab hrec y n
          · exact X.Phi_le hK' ha hD0 (Nat.sub_le p n)
      _ = ∑ n ∈ range (p + 1),
            ENNReal.ofReal ((if X.a ≤ n then P0 K n else 0) * W * D ^ p) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hnp : n ≤ p := Nat.lt_succ_iff.1 (mem_range.1 hn)
          split_ifs
          · have e : P0 K n * W * D ^ p = (P0 K n * D ^ n) * (W * D ^ (p - n)) := by
              rw [show D ^ p = D ^ n * D ^ (p - n) by rw [← pow_add, Nat.add_sub_cancel' hnp]]
              ring
            rw [e, ENNReal.ofReal_mul (mul_nonneg (hP0 n) (pow_nonneg hD0 n)),
              ENNReal.ofReal_mul (hP0 n), ENNReal.ofReal_mul hW, ENNReal.ofReal_pow hD0,
              ENNReal.ofReal_pow hD0]
          · simp
      _ = _ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun n _ => by
            split_ifs
            · have := hP0 n; positivity
            · simp]
  -- assemble with the real recurrence
  have hreal : D ^ p + ∑ n ∈ range (p + 1), (if X.a ≤ n then P0 K n else 0) * W * D ^ p ≤
      Dnext (K.crowd κ) D X.ashell ^ p := by
    have h1 : ∑ n ∈ range (p + 1), (if X.a ≤ n then P0 K n else 0) * W * D ^ p =
        (∑ n ∈ range (p + 1), (if X.a ≤ n then P0 K n else 0)) * W * D ^ p := by
      rw [Finset.sum_mul, Finset.sum_mul]
    have h2 := sum_P0_le hK X.a p
    have h3 := recurrence_le (K.crowd κ) hK' (p := p) ha
    have hcnt : ((p + 1 - X.a : ℕ) : ℝ) ≤ ((p + 1 - X.ashell : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left X.ashell_le_a _
    have hP0p : 0 ≤ P0 K p := hP0 p
    have hDp : 0 ≤ D ^ p := by positivity
    have h4 : (∑ n ∈ range (p + 1), (if X.a ≤ n then P0 K n else 0)) ≤
        ((p + 1 - X.ashell : ℕ) : ℝ) * P0 K p :=
      h2.trans (by gcongr)
    rw [h1, Dnext, mul_pow]
    calc D ^ p + (∑ n ∈ range (p + 1), (if X.a ≤ n then P0 K n else 0)) * W * D ^ p
        ≤ D ^ p + ((p + 1 - X.ashell : ℕ) : ℝ) * P0 K p * W * D ^ p := by gcongr
      _ = D ^ p * (1 + ((p + 1 - X.ashell : ℕ) : ℝ) * P0 (K.crowd κ) p * W) := by
          show _ = _ * (1 + _ * P0 K p * _)
          ring
      _ ≤ D ^ p * exp (Cinvt (K.crowd κ) * log (exp 1 * X.ashell) / X.ashell) ^ p := by
          gcongr
  calc X.outInv y p = X.oldInv y p + X.wordInv y p := rfl
    _ ≤ ENNReal.ofReal (D ^ p) + ENNReal.ofReal
          (∑ n ∈ range (p + 1), (if X.a ≤ n then P0 K n else 0) * W * D ^ p) := by
        gcongr
    _ = ENNReal.ofReal (D ^ p +
          ∑ n ∈ range (p + 1), (if X.a ≤ n then P0 K n else 0) * W * D ^ p) := by
        rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun n _ => by
          split_ifs
          · have := hP0 n; positivity
          · simp)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- **6.20 (floor)**: after the pass the ordinary ledger has no weight below `b` (uses
`b ≤ 2a`). -/
theorem outInv_eq_zero_of_lt (hab : X.a ≤ X.b) (hb2 : X.b ≤ X.a + X.ashell) (y : Site) {p : ℕ}
    (hp : p < X.b) : X.outInv y p = 0 := by
  unfold outInv oldInv wordInv
  rw [add_eq_zero]
  constructor
  · refine ENNReal.tsum_eq_zero.2 fun g => ?_
    rw [ite_eq_right_iff]; intro h; omega
  · refine ENNReal.tsum_eq_zero.2 fun sd => ENNReal.tsum_eq_zero.2 fun m =>
      Finset.sum_eq_zero fun f _ => ?_
    rw [ite_eq_right_iff]
    intro h
    by_cases hw : X.seedWeight sd = 0
    · simp [hw]
    have h1 := (X.seed_valid hab sd hw).1
    have h2 : X.sgrade (f ⟨0, h.1⟩) ≤ ∑ i, X.sgrade (f i) :=
      Finset.single_le_sum (f := fun i => X.sgrade (f i)) (fun _ _ => Nat.zero_le _)
        (mem_univ _)
    have h3 := X.sgrade_ge (f ⟨0, h.1⟩)
    omega

end Pass
end PX.Count
