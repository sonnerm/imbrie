import imbrie.PYCountCrowd

/-! # PXCount · 6.14: the per-anchor shell inventory

`shellInv_le` : from (J10) for the records and the positive atoms (per anchor, grade),
`Σ_{t ∈ Acc, x_t = y, p_t = q} α_t ≤ P_sh(q) D^q`, using only the fields 6.11 and 6.12. -/

open scoped ENNReal
open Finset

noncomputable section
namespace PX.Count
namespace Pass

open Classical

variable {Site : Type} {K : Consts} (X : Pass Site K)

/-- A connector slot (6.11, 6.13): the optional connectors of grade `j` located in `S` weigh at
most `M D^j` when `|S| ≤ M` and `1 ≤ M` (the absent connector counts `1` at `j = 0`). -/
lemma conn_sum_le {D : ℝ} (hpos : ∀ z j, X.posInv z j ≤ ENNReal.ofReal D ^ j)
    (S : Finset Site) (M : ℕ) (hS : S.card ≤ M) (hM : 1 ≤ M) (j : ℕ) :
    ∑ c : Option X.Pos, (if oGrade X.pgrade c = j ∧ (∀ d, c = some d → X.panchor d ∈ S)
        then oWeight X.pweight c else 0) ≤ (M : ℝ≥0∞) * ENNReal.ofReal D ^ j := by
  rw [Fintype.sum_option]
  have hsome : ∑ d : X.Pos, (if oGrade X.pgrade (some d) = j ∧
      (∀ d', some d = some d' → X.panchor d' ∈ S) then oWeight X.pweight (some d) else 0)
      ≤ ∑ z ∈ S, X.posInv z j := by
    unfold posInv
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d _ => ?_
    simp only [oGrade, oWeight, Option.some.injEq, forall_eq']
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem (X.panchor d) h.2]
      · simp [h.1]
      · intro z _ hz
        simp [Ne.symm hz]
    · exact bot_le
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h0 : ∑ d : X.Pos, (if oGrade X.pgrade (some d) = 0 ∧
        (∀ d', some d = some d' → X.panchor d' ∈ S) then oWeight X.pweight (some d) else 0)
        = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      have := X.pgrade_pos d
      simp [oGrade, show X.pgrade d ≠ 0 by omega]
    rw [h0]
    simp [oGrade, oWeight]
    exact_mod_cast hM
  · have hn : (if oGrade X.pgrade (none : Option X.Pos) = j ∧
        (∀ d, (none : Option X.Pos) = some d → X.panchor d ∈ S)
        then oWeight X.pweight none else 0) = 0 := by
      simp [oGrade, show (0:ℕ) ≠ j by omega]
    rw [hn, zero_add]
    refine hsome.trans ?_
    calc ∑ z ∈ S, X.posInv z j ≤ ∑ _z ∈ S, ENNReal.ofReal D ^ j :=
          Finset.sum_le_sum fun z _ => hpos z j
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal D ^ j := by simp
      _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal D ^ j := by gcongr

/-- **6.14 (T3(b))**: the per-anchor inventory of accepted shells.
Hypotheses: (J10) for the ledger and for the positive atoms at the clock's `D = D_{k-1}`. -/
theorem shellInv_le (hK : K.Ok) {D θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hDδ : ENNReal.ofReal D * X.δ ≤ ENNReal.ofReal θ)
    (hrec : ∀ y n, X.recInv y n ≤ ENNReal.ofReal D ^ n)
    (hpos : ∀ z j, X.posInv z j ≤ ENNReal.ofReal D ^ j) (y : Site) (q : ℕ) :
    X.shellInv y q ≤ ENNReal.ofReal (Psh (K.crowd (c2 θ)) q) * ENNReal.ofReal D ^ q := by
  classical
  set S := X.connSites y q with hSdef
  set M : ℕ := 2 * K.Cph * q + 1 with hMdef
  have hSM : S.card ≤ M := X.connSites_card y q
  let key : X.Sh → X.Rec × Option X.Pos × Option X.Pos :=
    fun t => (X.prin t, X.conn1 t, X.conn2 t)
  let okc : Option X.Pos → Prop := fun c => ∀ d, c = some d → X.panchor d ∈ S
  let gr : X.Rec × Option X.Pos × Option X.Pos → ℕ :=
    fun k => X.rpaid k.1 + oGrade X.pgrade k.2.1 + oGrade X.pgrade k.2.2
  let rr : X.Rec → ℕ := fun g => X.rgrade g - X.rpaid g
  let w : X.Rec × Option X.Pos × Option X.Pos → ℝ≥0∞ := fun k =>
    ENNReal.ofReal K.Ksh * X.δ ^ rr k.1 * X.rweight k.1 * oWeight X.pweight k.2.1 *
      oWeight X.pweight k.2.2
  let cf : ℕ → ℝ≥0∞ := fun r =>
    ((K.Ke * (q + 1) ^ 2 : ℕ) : ℝ≥0∞) * (((r + 1) ^ 2 : ℕ) : ℝ≥0∞)
  let cond : X.Rec × Option X.Pos × Option X.Pos → Prop := fun k =>
    X.ranchor k.1 = y ∧ gr k = q ∧ okc k.2.1 ∧ okc k.2.2 ∧ X.rpaid k.1 ≤ X.rgrade k.1
  let Φ : X.Rec × Option X.Pos × Option X.Pos → ℝ≥0∞ := fun k =>
    cf (rr k.1) * (if cond k then w k else 0)
  -- step 1: group the shells by `(g, C_1, C_2)` (6.12)
  have step1 : X.shellInv y q ≤ ∑' k, Φ k := by
    unfold shellInv
    rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := univ.image key)
      (fun t _ => mem_image_of_mem key (mem_univ t))]
    refine le_trans ?_ (ENNReal.sum_le_tsum (univ.image key))
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hc : cond k
    · have hle : ∀ t ∈ univ.filter (fun t => key t = k),
          (if X.sanchor t = y ∧ X.sgrade t = q then X.sweight t else 0) ≤ w k := by
        intro t ht
        rw [mem_filter] at ht
        obtain ⟨_, rfl⟩ := ht
        split_ifs
        · exact le_rfl
        · exact bot_le
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      simp only [Φ, ite_eq_left hc]
      gcongr
      have hm := X.mult k.1 k.2.1 k.2.2
      have hfe : (univ.filter fun t => key t = k) =
          (univ.filter fun t => X.prin t = k.1 ∧ X.conn1 t = k.2.1 ∧ X.conn2 t = k.2.2) := by
        ext t
        simp only [mem_filter, mem_univ, true_and, key]
        constructor
        · rintro rfl; exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨h1, h2, h3⟩; ext <;> simp [h1, h2, h3]
      rw [hfe]
      have hq : gr k = q := hc.2.1
      have hle2 : X.rpaid k.1 ≤ X.rgrade k.1 := hc.2.2.2.2
      simp only [gr] at hq
      have hk : K.Ke * (X.rgrade k.1 + oGrade X.pgrade k.2.1 + oGrade X.pgrade k.2.2 + 1) ^ 2
          ≤ K.Ke * (q + 1) ^ 2 * (rr k.1 + 1) ^ 2 := by
        have e : X.rgrade k.1 + oGrade X.pgrade k.2.1 + oGrade X.pgrade k.2.2 + 1
            = q + rr k.1 + 1 := by simp only [rr]; omega
        rw [e, mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        rw [← mul_pow]
        exact Nat.pow_le_pow_left
          (by have := Nat.zero_le (q * rr k.1); rw [add_mul, mul_add, one_mul, mul_one]; omega) 2
      have := hm.trans hk
      simp only [cf]
      exact_mod_cast this
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun t ht => ?_)) bot_le
      rw [mem_filter] at ht
      obtain ⟨_, rfl⟩ := ht
      rw [ite_eq_right_iff]
      intro h
      exfalso
      apply hc
      refine ⟨h.1, h.2, ?_, ?_, X.rpaid_le t⟩
      · intro d hd
        have := X.conn_mem t d (Or.inl hd)
        have h1 := h.1
        have h2 := h.2
        simp only [sanchor] at h1
        simp only [sgrade] at h2
        rw [h1, h2] at this
        exact this
      · intro d hd
        have := X.conn_mem t d (Or.inr hd)
        have h1 := h.1
        have h2 := h.2
        simp only [sanchor] at h1
        simp only [sgrade] at h2
        rw [h1, h2] at this
        exact this
  -- step 2: split the grade `q = P + j_1 + j_2` and the excess `r`
  let A : ℕ → ℕ → X.Rec → ℝ≥0∞ := fun r P g =>
    if X.ranchor g = y ∧ X.rpaid g = P ∧ X.rgrade g = P + r then X.rweight g else 0
  let B : ℕ → Option X.Pos → ℝ≥0∞ := fun j c =>
    if oGrade X.pgrade c = j ∧ okc c then oWeight X.pweight c else 0
  let T : ℕ → ℕ → ℕ → X.Rec × Option X.Pos × Option X.Pos → ℝ≥0∞ := fun r j1 j2 k =>
    if j1 + j2 ≤ q then
      cf r * ENNReal.ofReal K.Ksh * X.δ ^ r * A r (q - j1 - j2) k.1 * B j1 k.2.1 * B j2 k.2.2
    else 0
  have step2 : ∀ k, Φ k ≤ ∑ j1 ∈ range (q + 1), ∑ j2 ∈ range (q + 1), ∑' r, T r j1 j2 k := by
    intro k
    by_cases hc : cond k
    · have hq : X.rpaid k.1 + oGrade X.pgrade k.2.1 + oGrade X.pgrade k.2.2 = q := hc.2.1
      have hle2 : X.rpaid k.1 ≤ X.rgrade k.1 := hc.2.2.2.2
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j1 => ∑ j2 ∈ range (q + 1), ∑' r, T r j1 j2 k)
        (fun _ _ => bot_le) (mem_range.2 (show oGrade X.pgrade k.2.1 < q + 1 by omega)))
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j2 => ∑' r, T r (oGrade X.pgrade k.2.1) j2 k)
        (fun _ _ => bot_le) (mem_range.2 (show oGrade X.pgrade k.2.2 < q + 1 by omega)))
      refine le_trans ?_ (ENNReal.le_tsum (rr k.1))
      have hn : q - oGrade X.pgrade k.2.1 - oGrade X.pgrade k.2.2 = X.rpaid k.1 := by omega
      have hrg : X.rgrade k.1 = X.rpaid k.1 + rr k.1 := by simp only [rr]; omega
      show cf (rr k.1) * (if cond k then w k else 0) ≤ _
      rw [ite_eq_left hc]
      simp only [T, A, B, w, hn, ite_eq_left (show oGrade X.pgrade k.2.1 +
        oGrade X.pgrade k.2.2 ≤ q by omega), hc.1, hc.2.2.1, hc.2.2.2.1, hrg, and_self,
        ite_true]
      refine le_of_eq ?_
      ring
    · simp only [Φ, ite_eq_right hc, mul_zero]
      exact bot_le
  -- step 3: factor each `(r, j_1, j_2)` term
  have hA : ∀ r P, ∑' g, A r P g ≤ ENNReal.ofReal D ^ (P + r) := fun r P =>
    le_trans (ENNReal.tsum_le_tsum fun g => by
      unfold A
      by_cases h1 : X.ranchor g = y ∧ X.rpaid g = P ∧ X.rgrade g = P + r
      · rw [ite_eq_left h1, ite_eq_left (show X.ranchor g = y ∧ X.rgrade g = P + r from ⟨h1.1, h1.2.2⟩)]
      · rw [ite_eq_right h1]; exact bot_le) (hrec y (P + r))
  have hB : ∀ j, ∑' c, B j c ≤ (M : ℝ≥0∞) * ENNReal.ofReal D ^ j := by
    intro j
    rw [tsum_fintype]
    exact X.conn_sum_le hpos S M hSM (by omega) j
  have hθ : ∀ r, X.δ ^ r * ENNReal.ofReal D ^ r ≤ ENNReal.ofReal θ ^ r := fun r => by
    rw [← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (by positivity) hDδ r
  have step3 : ∀ r j1 j2, ∑' k, T r j1 j2 k ≤
      cf r * ENNReal.ofReal K.Ksh * ENNReal.ofReal θ ^ r * (M : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal D ^ q := by
    intro r j1 j2
    by_cases hj : j1 + j2 ≤ q
    · have hfac : ∑' k, T r j1 j2 k = cf r * ENNReal.ofReal K.Ksh * X.δ ^ r *
          (∑' g, A r (q - j1 - j2) g) * (∑' c, B j1 c) * (∑' c, B j2 c) := by
        simp only [T, ite_eq_left hj]
        rw [ENNReal.tsum_prod']
        simp_rw [ENNReal.tsum_prod']
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      rw [hfac]
      calc cf r * ENNReal.ofReal K.Ksh * X.δ ^ r * (∑' g, A r (q - j1 - j2) g) *
            (∑' c, B j1 c) * (∑' c, B j2 c)
          ≤ cf r * ENNReal.ofReal K.Ksh * X.δ ^ r * ENNReal.ofReal D ^ (q - j1 - j2 + r) *
            ((M : ℝ≥0∞) * ENNReal.ofReal D ^ j1) * ((M : ℝ≥0∞) * ENNReal.ofReal D ^ j2) := by
            gcongr
            · exact hA _ _
            · exact hB _
            · exact hB _
        _ = cf r * ENNReal.ofReal K.Ksh * (X.δ ^ r * ENNReal.ofReal D ^ r) * (M : ℝ≥0∞) ^ 2 *
            ENNReal.ofReal D ^ (q - j1 - j2 + j1 + j2) := by
            rw [pow_add, pow_add, pow_add]; ring
        _ ≤ cf r * ENNReal.ofReal K.Ksh * ENNReal.ofReal θ ^ r * (M : ℝ≥0∞) ^ 2 *
            ENNReal.ofReal D ^ q := by
            rw [show q - j1 - j2 + j1 + j2 = q by omega]
            gcongr
            exact hθ r
    · simp only [T, ite_eq_right hj, tsum_zero]
      exact bot_le
  -- the sum over `r`
  have hsumr : ∀ j1 j2, ∑' r, ∑' k, T r j1 j2 k ≤
      ENNReal.ofReal (c2 θ) * ((K.Ke * (q + 1) ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal K.Ksh *
        (M : ℝ≥0∞) ^ 2 * ENNReal.ofReal D ^ q := by
    intro j1 j2
    calc ∑' r, ∑' k, T r j1 j2 k
        ≤ ∑' r, (((K.Ke * (q + 1) ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal K.Ksh *
          (M : ℝ≥0∞) ^ 2 * ENNReal.ofReal D ^ q) *
            ((((r + 1) ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal θ ^ r) :=
          ENNReal.tsum_le_tsum fun r => (step3 r j1 j2).trans (le_of_eq (by simp only [cf]; ring))
      _ = _ := by
          rw [ENNReal.tsum_mul_left, c2_ennreal hθ0 hθ1]
          ring
  -- assemble
  calc X.shellInv y q ≤ ∑' k, Φ k := step1
    _ ≤ ∑' k, ∑ j1 ∈ range (q + 1), ∑ j2 ∈ range (q + 1), ∑' r, T r j1 j2 k :=
        ENNReal.tsum_le_tsum step2
    _ = ∑ j1 ∈ range (q + 1), ∑ j2 ∈ range (q + 1), ∑' r, ∑' k, T r j1 j2 k := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        exact ENNReal.tsum_comm
    _ ≤ ∑ _j1 ∈ range (q + 1), ∑ _j2 ∈ range (q + 1),
          ENNReal.ofReal (c2 θ) * ((K.Ke * (q + 1) ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal K.Ksh *
            (M : ℝ≥0∞) ^ 2 * ENNReal.ofReal D ^ q :=
        Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun j2 _ => hsumr j1 j2
    _ = ENNReal.ofReal (Psh (K.crowd (c2 θ)) q) * ENNReal.ofReal D ^ q := by
        simp only [Finset.sum_const, card_range, nsmul_eq_mul]
        have hK0 : 0 ≤ K.Ksh := le_trans zero_le_one hK.Ksh_ge
        have hc0 : 0 ≤ c2 θ := le_trans zero_le_one (one_le_c2 hθ0 hθ1)
        have hP : Psh (K.crowd (c2 θ)) q =
            c2 θ * (K.Ksh * ((K.Ke * (q + 1) ^ 4 * M ^ 2 : ℕ) : ℝ)) := by
          rw [Psh_crowd]; simp only [Psh, hMdef]; push_cast; ring
        rw [hP, ENNReal.ofReal_mul hc0, ENNReal.ofReal_mul hK0, ENNReal.ofReal_natCast]
        push_cast
        ring

end Pass
end PX.Count
