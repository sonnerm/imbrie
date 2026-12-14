import imbrie.I1BRun
import imbrie.I1G1Aux
import imbrie.I1GateDer

/-!
# I1BBase: the steps of IB §5 on a run, one at a time

Round of 2026-12-07, worker B1. For a run `R` (`I1BRun.Run`) and the derivative bounds of the names
that are already known (the induction hypothesis of `I1BW4`), this file proves:

* `K_mono`, `one_le_K`, `Klev_le` — the constants: with `C_ser = c_R·max(1, 22C_χ/K_sh)` the chain
  `K_{k−1} ≤ K′_k`, `K^{gen}_k ≤ K_k` holds (IB 5.3; the repair of `i1z_shells_nr.md` Prop. dR).
* `Pi_le` — **the pointed sum** `Π_x(q) ≤ b̃^q` over any set of names whose derivatives obey W4′
  (IB 5.4 (a), `iso2.md` 3.3 (i)–(v), consumer form): locality (W10), boxes, anchors, the inventory
  (W2′), the floor, the budget.
* `sum_der_le` — **the W5 sum**: a set of raw items (bare or pointed, distinct) has
  `Σ‖∂_xβ‖ ≤ 1 + b̃/(1 − b̃) ≤ 3/2` (IB 5.4 W5, `iso2.md` 3.4).
* `gate_le` — **W6 (gate)**: `|∂χ_B| ≤ C_ϑ p_B (2‖∂K_B‖ + |∂g_B|)/g_B` (IB 5.2, `I1GateDer`, the table
  lemma from the clause `lam_table`).
* `map_slope` — **W6 (map)** in the W6′ form: the composite `𝒯_k` moves by
  `Σ_{B ∈ curr k}[2|∂χ_B| + c_ψ(‖∂K_B‖/g_B + |∂g_B|‖K_B‖/g_B²)]‖V‖` (IB 5.2, `TC`).
* `cell_le` — **W6ρ′**: `‖∂ϱ_c‖₁ ≤ Σ_u [2|∂χ_u| + 2·1_{χ_u>0}‖∂K_u‖/g_u]` (`I1Lip.lemmaLip_e_ph`).
-/

set_option autoImplicit false

noncomputable section

namespace I1BBase

open scoped Matrix.Norms.L2Operator
open I1BRun

/-! ## 1. The constants -/

section Consts

variable (C : Consts)

theorem one_le_Cser : 1 ≤ C.S.Cser := by
  rw [C.hCser]
  exact one_le_mul_of_one_le_of_one_le C.hcR (le_max_left _ _)

theorem K_mono (k : ℕ) : C.S.K k ≤ C.S.K (k + 1) := C.S.K_mono (one_le_Cser C) k

theorem K_monotone : Monotone C.S.K := monotone_nat_of_le_succ (K_mono C)

theorem one_le_K (k : ℕ) : 1 ≤ C.S.K k :=
  C.hKpre1.trans ((K_monotone C) (Nat.zero_le k))

theorem K_nonneg (k : ℕ) : 0 ≤ C.S.K k := zero_le_one.trans (one_le_K C k)

theorem Θ_nonneg (k : ℕ) : 0 ≤ C.S.Θ k := C.S.Θ_nonneg k

/-- `K′_k ≤ K_k`. -/
theorem Kprime_le (k : ℕ) : (1 + C.S.Θ k) * C.S.K k ≤ C.S.K (k + 1) :=
  C.S.Kprime_le_K k (C.S.one_le_core (one_le_Cser C) k)

theorem one_le_Kprime (k : ℕ) : 1 ≤ (1 + C.S.Θ k) * C.S.K k :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Θ_nonneg C k)) (one_le_K C k)

/-- The factor `τ_0^{−4}ε^{−4κa_{k+1}} ≥ 1`. -/
theorem one_le_fac (k : ℕ) : 1 ≤ C.S.τ0⁻¹ ^ 4 * C.S.ε ^ (-(4 * C.S.κ * C.S.a (k + 1))) :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ C.S.one_le_inv_τ0)
    (C.S.one_le_rpow_neg (mul_nonneg (mul_nonneg (by norm_num) C.S.κ_nonneg) (C.S.a_nonneg _)))

theorem Kgen_nonneg (k : ℕ) : 0 ≤ C.Kgen k :=
  mul_nonneg
    (mul_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) C.hCχ) C.hKsh.le)
        (pow_nonneg (inv_nonneg.mpr C.S.τ0_pos.le) 4))
      (Real.rpow_nonneg C.S.ε_pos.le _))
    (zero_le_one.trans (one_le_Kprime C k))

/-- `K̂_k := max(K′_k, K^{gen}_k)`, and `c_R K̂_k ≤ K_k` (this is where `C_ser := c_R·max(1, ·)` is
needed: `K^{gen}_k ≥ 1` fails when `22C_χ/K_sh < 1`). -/
theorem cR_Khat_le (k : ℕ) :
    C.cR * max ((1 + C.S.Θ k) * C.S.K k) (C.Kgen k) ≤ C.S.K (k + 1) := by
  have hf := one_le_fac C k
  have hK' := one_le_Kprime C k
  set f := C.S.τ0⁻¹ ^ 4 * C.S.ε ^ (-(4 * C.S.κ * C.S.a (k + 1)))
  set K' := (1 + C.S.Θ k) * C.S.K k
  have hKs : C.S.K (k + 1) = C.cR * (max 1 (22 * C.Cχ / C.Ksh) * f * K') := by
    rw [I1Ser.SerPar.K_succ, I1Ser.SerPar.fac, C.hCser]
    simp only [f, K']
    ring
  have hKg : C.Kgen k = 22 * C.Cχ / C.Ksh * f * K' := by
    simp only [Consts.Kgen, f, K']
    ring
  rw [hKs, hKg]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans C.hcR)
  have hm1 : (1 : ℝ) ≤ max 1 (22 * C.Cχ / C.Ksh) := le_max_left _ _
  have hm2 : 22 * C.Cχ / C.Ksh ≤ max 1 (22 * C.Cχ / C.Ksh) := le_max_right _ _
  have hK0 : 0 ≤ K' := zero_le_one.trans hK'
  refine max_le ?_ ?_
  · exact le_mul_of_one_le_left hK0 (one_le_mul_of_one_le_of_one_le hm1 hf)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 (zero_le_one.trans hf)) hK0

theorem Kgen_le (k : ℕ) : C.Kgen k ≤ C.S.K (k + 1) := by
  have h := cR_Khat_le C k
  have h0 : 0 ≤ C.Kgen k := Kgen_nonneg C k
  calc C.Kgen k ≤ max ((1 + C.S.Θ k) * C.S.K k) (C.Kgen k) := le_max_right _ _
    _ ≤ C.cR * max ((1 + C.S.Θ k) * C.S.K k) (C.Kgen k) :=
        le_mul_of_one_le_left (h0.trans (le_max_right _ _)) C.hcR
    _ ≤ _ := h

theorem Γ_nonneg : 0 ≤ C.Γ := by
  rw [C.hΓ]
  exact div_nonneg C.P.γ_nonneg C.P.ε_pos.le

theorem cψ_nonneg : 0 ≤ C.cψ :=
  mul_nonneg zero_le_two (MeasureTheory.integral_nonneg fun t => abs_nonneg t)

theorem Cϑ_nonneg : 0 ≤ C.Cϑ := (abs_nonneg _).trans (C.hϑb 0)

theorem θm_nonneg (j : ℕ) : 0 ≤ C.θm j :=
  (add_nonneg
    (div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Cϑ_nonneg C)) (Nat.cast_nonneg _))
        (add_nonneg (by norm_num) (C.hgsl j)))
      (C.hglo j).le)
    (mul_nonneg (cψ_nonneg C)
      (add_nonneg (div_nonneg (by norm_num) (C.hglo j).le)
        (div_nonneg (mul_nonneg (C.hgsl j) (C.hKref j)) (sq_nonneg _))))).trans (C.hθm j)

theorem θs_nonneg (j : ℕ) : 0 ≤ C.θs j :=
  (add_nonneg
    (div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Cϑ_nonneg C)) (Nat.cast_nonneg _))
        (add_nonneg (by norm_num) (C.hgsl j)))
      (C.hglo j).le)
    (div_nonneg (by norm_num) (C.hglo j).le)).trans (C.hθs j)

end Consts

/-! ## 2. Elementary facts about a run -/

section Run

variable {n : Type} [Fintype n] [DecidableEq n] {C : Consts} {N Bi Cl : Type}
variable (R : Run n C N Bi Cl)

theorem M_nonneg (m : N) : 0 ≤ R.M m :=
  mul_nonneg (R.α_nonneg m) (pow_nonneg (Γ_nonneg C) _)

/-- The level of every name is at most `K_{clk}` (IB 5.3: `K_{−1}`, `K′_k`, `K^{gen}_k`, `K_k`). -/
theorem Klev_le (m : N) (hm : R.con m ≠ .bare) : R.Klev m ≤ C.S.K (R.clk m) := by
  unfold Data.Klev
  cases hc : R.con m with
  | pre => simp only [(R.pre_rec m hc).1, le_rfl]
  | bare => exact absurd hc hm
  | split a k =>
    rw [(R.split_meta m a k hc).2.2.1]
    exact Kprime_le C k
  | off a k =>
    rw [(R.off_meta m a k hc).2.2.1]
    exact Kprime_le C k
  | gen w c₁ c₂ k =>
    rw [(R.gen_meta m w c₁ c₂ k hc).2.2.1]
    exact Kgen_le C k
  | resid w ts k =>
    rw [(R.resid_meta m w ts k hc).2.2.1]
  | word a v k =>
    rw [(R.word_meta m a v k hc).2.2.1]
  | promote a => exact le_rfl

/-- A `Bd` bound read on the derivative `der` of the run. -/
theorem der_le_of_bd {m : N} {M p K : ℝ} (h : I1Ser.Bd R.x₀ (R.val m) M p K) :
    ‖R.der m‖ ≤ M * p * K := by
  obtain ⟨-, F', hF, hb⟩ := h
  rwa [(R.hder m).unique hF]

theorem bd_of {m : N} {M p K : ℝ} (hn : ‖R.val m R.x₀‖ ≤ M) (hd : ‖R.der m‖ ≤ M * p * K) :
    I1Ser.Bd R.x₀ (R.val m) M p K :=
  ⟨hn, R.der m, R.hder m, hd⟩

/-- The induction hypothesis of W4′ for one name. -/
def Good (m : N) : Prop := R.con m = .bare ∨ I1Ser.Bd R.x₀ (R.val m) (R.M m) (R.p m) (R.Klev m)

/-- From `Good`, the bound with `K_{clk}`. -/
theorem der_le_K {m : N} (hm : R.con m ≠ .bare) (h : Good R m) :
    ‖R.der m‖ ≤ R.M m * R.p m * C.S.K (R.clk m) := by
  rcases h with h | h
  · exact absurd h hm
  · refine (der_le_of_bd R h).trans ?_
    exact mul_le_mul_of_nonneg_left (Klev_le R m hm)
      (mul_nonneg (M_nonneg R m) (Nat.cast_nonneg _))

theorem norm_le_M {m : N} (hm : R.con m ≠ .bare) (h : Good R m) : ‖R.val m R.x₀‖ ≤ R.M m := by
  rcases h with h | h
  · exact absurd h hm
  · exact h.1

end Run

/-! ## 3. The pointed sum (IB 5.4, `iso2.md` 3.3) -/

section Pointed

variable {n : Type} [Fintype n] [DecidableEq n] {C : Consts} {N Bi Cl : Type}
variable (R : Run n C N Bi Cl)

/-- An anchor of a name that depends on `x` lies within `⌊C_♯ q⌋` blocks of `x`. -/
theorem anc_near {β : N} (hpt : R.pt β = true) (hd : R.der β ≠ 0) :
    |R.anc β - R.xb| ≤ ⌊C.Cbox * R.p β⌋ := by
  have hb := R.box_dep β hd
  have ha := R.anc_box β hpt
  have hl := R.box_len β hpt
  have h1 : R.hi β - R.lo β ≤ ⌊C.Cbox * R.p β⌋ := by
    rw [Int.le_floor]
    have : ((R.hi β - R.lo β : ℤ) : ℝ) = ((R.hi β - R.lo β + 1 : ℤ) : ℝ) - 1 := by push_cast; ring
    rw [this]
    linarith
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨ha1, ha2⟩ := ha
  rw [abs_le]
  constructor <;> omega

/-- **The pointed sum, consumer form** (IB W7 l.145–152, 5.4 (a); `iso2.md` Proposition W): for every
set `s` of names whose derivatives obey W4′ with `K_{clk}`, and every grade `q ≥ 1`,
`Π_x(q) = Σ_{β ∈ s pointed, p_β = q} ‖∂_xβ‖ ≤ b̃^q`. -/
theorem Pi_le (s : Finset N)
    (hs : ∀ β ∈ s, R.pt β = true → ‖R.der β‖ ≤ R.M β * R.p β * C.S.K (R.clk β))
    {q : ℕ} (hq : 1 ≤ q) : R.Pi s q ≤ C.bt ^ q := by
  classical
  set sq := s.filter (fun β => R.pt β = true ∧ R.p β = q) with hsq
  set s' := sq.filter (fun β => R.der β ≠ 0) with hs'
  have hPi : R.Pi s q = ∑ β ∈ s', ‖R.der β‖ := by
    unfold Data.Pi
    rw [← hsq, hs']
    exact (Finset.sum_filter_of_ne (p := fun β => R.der β ≠ 0)
      (fun β _ h => fun h0 => h (by rw [h0, norm_zero]))).symm
  rw [hPi]
  rcases s'.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]
    exact pow_nonneg C.hbt.1 q
  obtain ⟨β₀, hβ₀, hmax⟩ := s'.exists_max_image (fun β => C.S.K (R.clk β)) hne
  have hmem : ∀ β ∈ s', β ∈ s ∧ R.pt β = true ∧ R.p β = q ∧ R.der β ≠ 0 := fun β hβ => by
    simp only [hs', hsq, Finset.mem_filter] at hβ
    exact ⟨hβ.1.1, hβ.1.2.1, hβ.1.2.2, hβ.2⟩
  obtain ⟨-, hpt₀, hp₀, -⟩ := hmem β₀ hβ₀
  set X := (q : ℝ) * C.Γ ^ q * C.S.K (R.clk β₀) with hX
  have hX0 : 0 ≤ X :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Γ_nonneg C) _)) (K_nonneg C (R.clk β₀))
  -- each term
  have hterm : ∀ β ∈ s', ‖R.der β‖ ≤ R.α β * X := by
    intro β hβ
    obtain ⟨hβs, hpt, hp, -⟩ := hmem β hβ
    refine (hs β hβs hpt).trans ?_
    unfold Data.M
    rw [hp, hX]
    calc R.α β * C.Γ ^ q * (q : ℝ) * C.S.K (R.clk β)
        = R.α β * ((q : ℝ) * C.Γ ^ q * C.S.K (R.clk β)) := by ring
      _ ≤ R.α β * ((q : ℝ) * C.Γ ^ q * C.S.K (R.clk β₀)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hmax β hβ) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Γ_nonneg C) _)))
            (R.α_nonneg β)
  -- the window of anchors
  set W : ℤ := ⌊C.Cbox * q⌋ with hW
  set win := Finset.Icc (R.xb - W) (R.xb + W)
  have hanc : ∀ β ∈ s', R.anc β ∈ win := by
    intro β hβ
    obtain ⟨-, hpt, hp, hd⟩ := hmem β hβ
    have := anc_near R hpt hd
    rw [hp] at this
    rw [Finset.mem_Icc]
    constructor <;> linarith [(abs_le.mp this).1, (abs_le.mp this).2]
  have hsum : ∑ β ∈ s', R.α β ≤ ∑ y ∈ win, C.inv q := by
    rw [← Finset.sum_fiberwise_of_maps_to hanc]
    refine Finset.sum_le_sum fun y _ => R.inv y q _ fun β hβ => ?_
    simp only [Finset.mem_filter] at hβ
    obtain ⟨-, hpt, hp, -⟩ := hmem β hβ.1
    exact ⟨hpt, hβ.2, hp⟩
  have hcard : ((win.card : ℕ) : ℝ) ≤ 2 * C.Cbox * q + 1 := by
    have hW0 : 0 ≤ W := by
      rw [hW]
      exact Int.floor_nonneg.mpr (mul_nonneg C.hCbox.le (Nat.cast_nonneg _))
    have h1 : win.card = (2 * W + 1).toNat := by
      simp only [win, Int.card_Icc]
      congr 1
      ring
    rw [h1]
    have h2 : (((2 * W + 1).toNat : ℕ) : ℝ) = ((2 * W + 1 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [h2]
    push_cast
    have := Int.floor_le (C.Cbox * (q : ℝ))
    rw [← hW] at this
    linarith
  have hinv := C.hinv q
  calc ∑ β ∈ s', ‖R.der β‖ ≤ ∑ β ∈ s', R.α β * X := Finset.sum_le_sum hterm
    _ = (∑ β ∈ s', R.α β) * X := by rw [Finset.sum_mul]
    _ ≤ (∑ y ∈ win, C.inv q) * X := mul_le_mul_of_nonneg_right hsum hX0
    _ = (win.card : ℝ) * C.inv q * X := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * C.Cbox * q + 1) * C.inv q * X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hinv) hX0
    _ ≤ C.bt ^ q := by
        refine C.hbud (R.clk β₀) q hq ?_
        rcases Nat.eq_zero_or_pos (R.clk β₀) with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (hp₀ ▸ R.floor β₀ hpt₀ h0)

/-- `Σ_{q=1}^{Q} b̃^q ≤ b̃/(1 − b̃) ≤ 1/2` for `b̃ ≤ 1/3`. -/
theorem sum_bt_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 ≤ q) : ∑ q ∈ Q, C.bt ^ q ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := C.hbt
  have hlt : C.bt < 1 := by linarith
  have hsum : Summable (fun k : ℕ => C.bt ^ (1 + k)) := I1G1Aux.summable_geom_shift h0 hlt 1
  have htsum : ∑' k : ℕ, C.bt ^ (1 + k) = C.bt ^ 1 / (1 - C.bt) := I1G1Aux.tsum_geom_shift h0 hlt 1
  have hQ' : ∑ q ∈ Q, C.bt ^ q = ∑ k ∈ Q.image (fun q => q - 1), C.bt ^ (1 + k) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun q hq => ?_
      congr 1
      have := hQ q hq
      omega
    · intro a ha b hb hab
      have := hQ a ha
      have := hQ b hb
      simp only at hab
      omega
  rw [hQ']
  calc ∑ k ∈ Q.image (fun q => q - 1), C.bt ^ (1 + k) ≤ ∑' k : ℕ, C.bt ^ (1 + k) :=
        hsum.sum_le_tsum _ fun k _ => pow_nonneg h0 _
    _ = C.bt / (1 - C.bt) := by rw [htsum, pow_one]
    _ ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith

/-- The pointed part of a set of names: `Σ_{β ∈ s pointed} ‖∂β‖ ≤ 1/2`. -/
theorem sum_pointed_le (s : Finset N)
    (hs : ∀ β ∈ s, R.pt β = true → ‖R.der β‖ ≤ R.M β * R.p β * C.S.K (R.clk β)) :
    ∑ β ∈ s.filter (fun β => R.pt β = true), ‖R.der β‖ ≤ 1 / 2 := by
  classical
  set sp := s.filter (fun β => R.pt β = true)
  have hmaps : ∀ β ∈ sp, R.p β ∈ sp.image R.p := fun β hβ => Finset.mem_image_of_mem _ hβ
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hQ : ∀ q ∈ sp.image R.p, 1 ≤ q := by
    intro q hq
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hq
    simp only [sp, Finset.mem_filter] at hβ
    exact R.p_pos β (R.pt_nb β hβ.2)
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) (sum_bt_le (C := C) _ hQ)
  have hfib : ∑ β ∈ sp with R.p β = q, ‖R.der β‖ = R.Pi s q := by
    unfold Data.Pi
    rw [Finset.filter_filter]
  rw [hfib]
  exact Pi_le R s hs (hQ q hq)

/-- **The W5 sum** (IB 5.4 W5, `iso2.md` 3.4): a set of raw items, each bare or pointed, whose pointed
members obey W4′: `Σ_β ‖∂_xβ‖ ≤ 1 + 1/2`. At most one bare atom depends on `x` ((D-b)). -/
theorem sum_der_le (s : Finset N) (hk : ∀ β ∈ s, R.con β = .bare ∨ R.pt β = true)
    (hs : ∀ β ∈ s, R.pt β = true → ‖R.der β‖ ≤ R.M β * R.p β * C.S.K (R.clk β)) :
    ∑ β ∈ s, ‖R.der β‖ ≤ 3 / 2 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (fun β => R.pt β = true)]
  have h1 := sum_pointed_le R s hs
  have h2 : ∑ β ∈ s.filter (fun β => ¬ R.pt β = true), ‖R.der β‖ ≤ 1 := by
    set sb := s.filter (fun β => ¬ R.pt β = true)
    have hbare : ∀ β ∈ sb, R.con β = .bare := by
      intro β hβ
      simp only [sb, Finset.mem_filter] at hβ
      exact (hk β hβ.1).resolve_right hβ.2
    rcases (sb.filter fun β => R.der β ≠ 0).eq_empty_or_nonempty with he | ⟨β₀, hβ₀⟩
    · have : ∑ β ∈ sb, ‖R.der β‖ = 0 := by
        refine Finset.sum_eq_zero fun β hβ => ?_
        by_contra hne
        have hd : R.der β ≠ 0 := fun h => hne (by rw [h, norm_zero])
        have : β ∈ sb.filter fun β => R.der β ≠ 0 := Finset.mem_filter.mpr ⟨hβ, hd⟩
        rw [he] at this
        exact Finset.notMem_empty β this
      rw [this]
      norm_num
    · rw [Finset.mem_filter] at hβ₀
      have : ∑ β ∈ sb, ‖R.der β‖ = ‖R.der β₀‖ := by
        refine Finset.sum_eq_single β₀ (fun β hβ hne => ?_) (fun h => absurd hβ₀.1 h)
        by_contra hb
        have hd : R.der β ≠ 0 := fun h => hb (by rw [h, norm_zero])
        exact hne (R.bare_one β β₀ (hbare β hβ) (hbare β₀ hβ₀.1) hd hβ₀.2)
      rw [this]
      exact R.bare_der β₀ (hbare β₀ hβ₀.1)
  linarith

/-- The derivative of a sum of raw items. -/
theorem hasDerivAt_sum (s : Finset N) :
    HasDerivAt (fun x => ∑ β ∈ s, R.val β x) (∑ β ∈ s, R.der β) R.x₀ :=
  HasDerivAt.fun_sum fun β _ => R.hder β

end Pointed

/-! ## 4. W6 (gate) -/

section Gate

variable {n : Type} [Fintype n] [DecidableEq n] {C : Consts} {N Bi Cl : Type}
variable (R : Run n C N Bi Cl)

theorem hasDerivAt_Kt (B : Bi) : HasDerivAt (R.Kt B) (R.Kder B) R.x₀ := by
  have h := hasDerivAt_sum R (R.items B)
  exact h

theorem g_pos (B : Bi) : 0 < R.g B R.x₀ := (C.hglo _).trans_le (R.g_lo B)

/-- The table lemma on the run: `|∂λ^y_a| ≤ ‖∂K_B^{ph}‖`. -/
theorem abs_lam'_le (B : Bi) (y : Fin (R.nM B)) (a : Fin (R.nd B)) :
    |R.lam' B y a| ≤ ‖R.Kder B‖ :=
  I1BCalc.abs_deriv_le_of_table (R.hlam B y a) (hasDerivAt_Kt R B) (R.lam_table B y a)

/-- **W6 (gate)** (IB 5.2, `iso2.md` 3.4): `|∂_xχ_B| ≤ C_ϑ p_B (2‖∂_xK_B^{ph}‖ + |∂_xg_B|)/g_B`. -/
theorem gate_le (B : Bi) :
    |R.χ' B| ≤ C.Cϑ * R.pB B * (2 * ‖R.Kder B‖ + |R.g' B|) / R.g B R.x₀ := by
  have hfun : R.χ B = fun x => C.ϑ (I1Gate.gateSum (R.pB B) (R.g B x)
      (fun y a => R.lam B y a x)) := funext (R.χ_eq B)
  have hd : deriv (fun x => C.ϑ (I1Gate.gateSum (R.pB B) (R.g B x)
      (fun y a => R.lam B y a x))) R.x₀ = R.χ' B := by
    rw [← hfun]
    exact (R.hχ B).deriv
  have h := I1GateDer.abs_deriv_gate_le (R.pB_le B).1 (R.lam B) (R.lam' B) (R.g B) (R.g' B) R.x₀
    (g_pos R B) (R.hlam B) (R.hg B) (2 * ‖R.Kder B‖) (mul_nonneg zero_le_two (norm_nonneg _))
    (fun y a a' _ => by
      have h1 := abs_lam'_le R B y a
      have h2 := abs_lam'_le R B y a'
      calc |R.lam' B y a - R.lam' B y a'| ≤ |R.lam' B y a| + |R.lam' B y a'| :=
            abs_sub (R.lam' B y a) (R.lam' B y a')
        _ ≤ ‖R.Kder B‖ + ‖R.Kder B‖ := add_le_add h1 h2
        _ = 2 * ‖R.Kder B‖ := (two_mul _).symm)
    C.ϑ C.Cϑ C.hϑd C.hϑb C.hϑz
  rwa [hd] at h

/-- W6 (gate) with W5 and (D-a): `|∂χ_B| ≤ C_ϑ p_B (3 + gsl)/glo` when `‖∂K_B‖ ≤ 3/2`. -/
theorem gate_le' (B : Bi) (hK : ‖R.Kder B‖ ≤ 3 / 2) :
    |R.χ' B| ≤ C.Cϑ * C.pmax (R.bclk B) * (3 + C.gsl (R.bclk B)) / C.glo (R.bclk B) := by
  refine (gate_le R B).trans ?_
  have hglo := C.hglo (R.bclk B)
  have hCϑ := Cϑ_nonneg C
  have hp : (R.pB B : ℝ) ≤ C.pmax (R.bclk B) := by exact_mod_cast (R.pB_le B).2
  have hgs := R.g_sl B
  have h2K : 2 * ‖R.Kder B‖ ≤ 3 :=
    (mul_le_mul_of_nonneg_left hK zero_le_two).trans_eq (by norm_num)
  have h1 : C.Cϑ * R.pB B * (2 * ‖R.Kder B‖ + |R.g' B|) ≤
      C.Cϑ * C.pmax (R.bclk B) * (3 + C.gsl (R.bclk B)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp hCϑ) (add_le_add h2K hgs)
      (add_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (abs_nonneg _))
      (mul_nonneg hCϑ (Nat.cast_nonneg _))
  have hnum : 0 ≤ C.Cϑ * C.pmax (R.bclk B) * (3 + C.gsl (R.bclk B)) :=
    mul_nonneg (mul_nonneg hCϑ (Nat.cast_nonneg _)) (add_nonneg (by norm_num) (C.hgsl (R.bclk B)))
  exact div_le_div₀ hnum h1 hglo (R.g_lo B)

/-- Off the box `Q_B` the gate does not move (W10 for the table and the threshold). -/
theorem χ'_eq_zero (B : Bi) (hB : ¬ R.inBBox B) : R.χ' B = 0 := by
  obtain ⟨hg, hK⟩ := R.bbox_dep B hB
  have h := gate_le R B
  rw [hg, hK, norm_zero, abs_zero] at h
  simp only [mul_zero, add_zero, zero_div] at h
  exact abs_nonpos_iff.mp h

end Gate

end I1BBase
