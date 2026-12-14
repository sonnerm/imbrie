import imbrie.I1BRun
import imbrie.I1BBase
import imbrie.I1BMap

/-!
# I1BW4: W4′–W7 induction and W7 for every differentiable run

Round of 2026-12-07, worker B1. For every run `R : I1BRun.Run n C N Bi Cl` (the interface of
`I1BRun`, field sources in `I1B_log.md` §1), one induction over the names in their order of creation
(IB 5.3, 5.4 "one induction"; `iso2.md` 3.2, 3.4: the cores of `𝒯_k` and of the cell states of the
shells are born at clocks `< k`, their raw items are older than the names of clock `k`) proves at the
point `x₀`:

| theorem | paper | what it says |
|---|---|---|
| `good` | IB 5.3–5.4 | the induction claim `Good R m` for every name |
| `w7` | IB §1 W7 l.140–152 (consumer form), 5.4 | `Π_x(q) ≤ b̃^q` for `q ≥ 1` |
| `w7_sum` | IB §1 W7 l.140–152, 5.4 | `Σ_{β pointed} ‖∂_xβ‖ ≤ 1/2` |
-/

set_option autoImplicit false

noncomputable section

namespace I1BW4

open scoped Matrix.Norms.L2Operator
open I1BRun I1BBase I1BMap

variable {n : Type} [Fintype n] [DecidableEq n] {C : Consts} {N Bi Cl : Type}
variable (R : Run n C N Bi Cl)

/-! ## 1. Auxiliary bounds -/

/-- The majorant of (P3-der′) is at most `M = αΓ^w` for a prefix record that is not an inverse
(W1 (i) for the prefix, BT (P2), in the unit box: `|Γ_λ| ≤ 1`). -/
theorem maj_le_M {kd : I1P3.Kind} (hkd : kd ≠ .gen) {α : ℝ} (hα : 0 ≤ α) (w : ℕ) {gg : ℝ}
    (hg : kd = .coef → 0 ≤ gg ∧ gg ≤ 1) : I1P3.maj C.P kd α w gg ≤ C.P.M α w := by
  have he := C.P.e_pos
  have hε := C.P.ε_pos
  have htail : I1P3.tail C.P kd gg ≤ C.P.e := by
    cases kd with
    | coef =>
      obtain ⟨h0, h1⟩ := hg rfl
      exact mul_le_of_le_one_right he.le h1
    | gen => exact absurd rfl hkd
    | pend => exact le_rfl
  have hb : 0 ≤ α * C.P.b ^ w := mul_nonneg hα (pow_nonneg C.P.b_nonneg w)
  have h1 : C.P.ε ^ ((1 - C.P.κ) * w) * C.P.e ≤ 1 := by
    have a1 : C.P.ε ^ ((1 - C.P.κ) * w) ≤ 1 :=
      Real.rpow_le_one hε.le C.P.ε_le (mul_nonneg (sub_nonneg.mpr C.P.κ_le) (Nat.cast_nonneg w))
    exact (mul_le_of_le_one_left he.le a1).trans C.P.e_le_one
  calc I1P3.maj C.P kd α w gg = α * C.P.b ^ w * I1P3.tail C.P kd gg := rfl
    _ ≤ α * C.P.b ^ w * C.P.e := mul_le_mul_of_nonneg_left htail hb
    _ = C.P.M α w * (C.P.ε ^ ((1 - C.P.κ) * w) * C.P.e) := by rw [← C.P.M_mul_rpow]; ring
    _ ≤ C.P.M α w * 1 := mul_le_mul_of_nonneg_left h1 (C.P.M_nonneg hα w)
    _ = C.P.M α w := mul_one _

theorem PM_eq (α : ℝ) (w : ℕ) : C.P.M α w = α * C.Γ ^ w := by
  rw [I1P3Aux.Par.M, C.hΓ]

/-- W5 for one birth from the induction hypothesis on its raw items. -/
theorem Kder_le_of (B : Bi) (h : ∀ β ∈ R.items B, Good R β) : ‖R.Kder B‖ ≤ 3 / 2 :=
  (norm_sum_le _ _).trans (sum_der_le R (R.items B) (R.items_kind B)
    fun β hβ hpt => der_le_K R (R.pt_nb β hpt) (h β hβ))

/-- `‖∂(Σ_{β∈s} β)‖ ≤ 3/2` for raw items with the induction hypothesis. -/
theorem sum_le_of (s : Finset N) (hk : ∀ β ∈ s, R.con β = .bare ∨ R.pt β = true)
    (h : ∀ β ∈ s, Good R β) : ‖∑ β ∈ s, R.der β‖ ≤ 3 / 2 :=
  (norm_sum_le _ _).trans (sum_der_le R s hk fun β hβ hpt => der_le_K R (R.pt_nb β hpt) (h β hβ))

theorem Kprime_ge_Θ (k : ℕ) : C.S.Θ k ≤ (1 + C.S.Θ k) * C.S.K k :=
  (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (add_nonneg zero_le_one (Θ_nonneg C k)) (one_le_K C k))

/-! ## 2. The induction step, constructor by constructor -/

theorem step_pre (m : N) (hc : R.con m = .pre) : Good R m := by
  refine Or.inr ?_
  obtain ⟨hclk, kd, d, gg, hkd, hrec⟩ := R.pre_rec m hc
  have hdiag : ∀ v : n → ℝ, ‖(diagC v : Matrix n n ℂ)‖ ≤ ‖v‖ := norm_diagC_le
  obtain ⟨hα, hw, -, hcoef⟩ := hrec.basic
  have hgg : kd = .coef → 0 ≤ gg ∧ gg ≤ 1 := fun h => by
    obtain ⟨-, h1, h2⟩ := hcoef h
    exact ⟨C.P.τ0_pos.le.trans h1, h2⟩
  have hM : C.P.M (R.α m) (R.p m) = R.M m := by rw [PM_eq]; rfl
  have hKlev : R.Klev m = C.S.K 0 := by unfold Data.Klev; rw [hc]
  obtain ⟨hn, -⟩ := hrec.bound hdiag
  obtain ⟨hd1, hd2⟩ := I1P3.p3der_i hdiag hrec hkd
  refine bd_of R ?_ ?_
  · exact hn.trans ((maj_le_M hkd hα _ hgg).trans hM.le)
  · rw [hKlev, ← (R.hder m).deriv, ← hM]
    refine (hd1.trans hd2).trans ?_
    exact mul_le_mul_of_nonneg_left C.hKpre (mul_nonneg (C.P.M_nonneg hα (R.p m)) (Nat.cast_nonneg _))

theorem step_split (m a : N) (k : ℕ) (hc : R.con m = .split a k)
    (ih : ∀ m', R.ord m' < R.ord m → Good R m') : Good R m := by
  refine Or.inr ?_
  obtain ⟨hα, hp, -, hca, hord, hna⟩ := R.split_meta m a k hc
  have hga := ih a hord
  have hK : ∀ B ∈ R.curr k, ‖R.Kder B‖ ≤ 3 / 2 := fun B hB =>
    Kder_le_of R B fun β hβ => ih β (R.split_curr m a k (Or.inl hc) B hB β hβ)
  have hΘ := thetaLoc_le R k hK
  have hfun : R.val m = fun x => R.Tm k x (R.val a x) := funext (R.split_val m a k hc)
  have hD : HasDerivAt (fun x => R.Tm k x (R.val a x)) (R.der m) R.x₀ := hfun ▸ R.hder m
  have hsplit := I1BCalc.split_deriv_le (thetaLoc_nonneg R k) (R.hder a) hD (Tm_lip₀ R k)
    (map_slope R k)
  have hna' := norm_le_M R hna hga
  have hda := der_le_K R hna hga
  have hKa : C.S.K (R.clk a) ≤ C.S.K k := K_monotone C hca
  have hMa := M_nonneg R a
  have hpa : (1 : ℝ) ≤ R.p a := by exact_mod_cast R.p_pos a hna
  have hKk := one_le_K C k
  have hΘ0 := Θ_nonneg C k
  have hMm : R.M m = R.M a := by unfold Data.M; rw [hα, hp]
  have hKlev : R.Klev m = (1 + C.S.Θ k) * C.S.K k := by unfold Data.Klev; rw [hc]
  refine bd_of R ?_ ?_
  · rw [hfun, hMm]
    exact (Tm_contr R k _ _).trans hna'
  · rw [hKlev, hMm, hp]
    have e13 : thetaLoc R k * ‖R.val a R.x₀‖ ≤ C.S.Θ k * R.M a * (R.p a * C.S.K k) :=
      (mul_le_mul hΘ hna' (norm_nonneg _) hΘ0).trans
        (le_mul_of_one_le_right (mul_nonneg hΘ0 hMa) (one_le_mul_of_one_le_of_one_le hpa hKk))
    have e2 : ‖R.der a‖ ≤ R.M a * R.p a * C.S.K k :=
      hda.trans (mul_le_mul_of_nonneg_left hKa (mul_nonneg hMa (Nat.cast_nonneg _)))
    calc ‖R.der m‖ ≤ thetaLoc R k * ‖R.val a R.x₀‖ + ‖R.der a‖ := hsplit
      _ ≤ C.S.Θ k * R.M a * (R.p a * C.S.K k) + R.M a * R.p a * C.S.K k := add_le_add e13 e2
      _ = R.M a * R.p a * ((1 + C.S.Θ k) * C.S.K k) := by ring

theorem step_off (m a : N) (k : ℕ) (hc : R.con m = .off a k)
    (ih : ∀ m', R.ord m' < R.ord m → Good R m') : Good R m := by
  refine Or.inr ?_
  obtain ⟨hα, hp, -, hca, hord, hna⟩ := R.off_meta m a k hc
  have hga := ih a hord
  have hK : ∀ B ∈ R.curr k, ‖R.Kder B‖ ≤ 3 / 2 := fun B hB =>
    Kder_le_of R B fun β hβ => ih β (R.split_curr m a k (Or.inr hc) B hB β hβ)
  have hΘ := thetaLoc_le R k hK
  have hfun : R.val m = fun x => R.val a x - R.Tm k x (R.val a x) := funext (R.off_val m a k hc)
  have hT : (fun x => R.Tm k x (R.val a x)) = fun x => R.val a x - R.val m x := by
    funext x
    rw [hfun]
    exact (sub_sub_cancel _ _).symm
  have hD : HasDerivAt (fun x => R.Tm k x (R.val a x)) (R.der a - R.der m) R.x₀ :=
    hT ▸ (R.hder a).sub (R.hder m)
  have hsplit := I1BCalc.split_deriv_le (thetaLoc_nonneg R k) (R.hder a) hD (Tm_lip₀ R k)
    (map_slope R k)
  have hna' := norm_le_M R hna hga
  have hda := der_le_K R hna hga
  have hKa : C.S.K (R.clk a) ≤ C.S.K k := K_monotone C hca
  have hMa := M_nonneg R a
  have hpa : (1 : ℝ) ≤ R.p a := by exact_mod_cast R.p_pos a hna
  have hKk := one_le_K C k
  have hΘ0 := Θ_nonneg C k
  have hMm : R.M m = 2 * R.M a := by unfold Data.M; rw [hα, hp]; ring
  have hKlev : R.Klev m = (1 + C.S.Θ k) * C.S.K k := by unfold Data.Klev; rw [hc]
  refine bd_of R ?_ ?_
  · rw [hfun, hMm]
    calc ‖R.val a R.x₀ - R.Tm k R.x₀ (R.val a R.x₀)‖
        ≤ ‖R.val a R.x₀‖ + ‖R.Tm k R.x₀ (R.val a R.x₀)‖ := norm_sub_le _ _
      _ ≤ R.M a + R.M a := add_le_add hna' ((Tm_contr R k _ _).trans hna')
      _ = 2 * R.M a := by ring
  · rw [hKlev, hMm, hp]
    have e13 : thetaLoc R k * ‖R.val a R.x₀‖ ≤ C.S.Θ k * R.M a * (R.p a * C.S.K k) :=
      (mul_le_mul hΘ hna' (norm_nonneg _) hΘ0).trans
        (le_mul_of_one_le_right (mul_nonneg hΘ0 hMa) (one_le_mul_of_one_le_of_one_le hpa hKk))
    have e2 : ‖R.der a‖ ≤ R.M a * R.p a * C.S.K k :=
      hda.trans (mul_le_mul_of_nonneg_left hKa (mul_nonneg hMa (Nat.cast_nonneg _)))
    have e4 : ‖R.der m‖ ≤ ‖R.der a‖ + ‖R.der a - R.der m‖ := by
      have := norm_sub_le (R.der a) (R.der a - R.der m)
      rwa [sub_sub_cancel] at this
    have hnonneg : 0 ≤ C.S.Θ k * R.M a * (R.p a * C.S.K k) :=
      mul_nonneg (mul_nonneg hΘ0 hMa) (mul_nonneg (Nat.cast_nonneg _) (K_nonneg C k))
    calc ‖R.der m‖ ≤ ‖R.der a‖ + (thetaLoc R k * ‖R.val a R.x₀‖ + ‖R.der a‖) :=
          e4.trans (add_le_add le_rfl hsplit)
      _ ≤ R.M a * R.p a * C.S.K k +
            (C.S.Θ k * R.M a * (R.p a * C.S.K k) + R.M a * R.p a * C.S.K k) :=
          add_le_add e2 (add_le_add e13 e2)
      _ ≤ 2 * R.M a * R.p a * ((1 + C.S.Θ k) * C.S.K k) :=
          (le_add_of_nonneg_right hnonneg).trans_eq (by ring)

/-- The connector bounds (`hn1`, `hd1` of `I1Ser.shell_step`). -/
theorem conn_bounds {m w : N} {c₁ c₂ : Option N} {k : ℕ} (hc : R.con m = .gen w c₁ c₂ k)
    (ih : ∀ m', R.ord m' < R.ord m → Good R m') (c : Option N) (hcc : c = c₁ ∨ c = c₂) :
    0 ≤ R.cn c ∧ R.cn c ≤ R.cα c * C.Γ ^ R.cp c ∧
      R.cd c ≤ R.cα c * C.Γ ^ R.cp c * R.cp c * ((1 + C.S.Θ k) * C.S.K k) ∧ 0 ≤ R.cα c := by
  cases c with
  | none =>
    simp only [Data.cn, Data.cd, Data.cα, Data.cp, Option.elim, pow_zero, mul_one, Nat.cast_zero,
      mul_zero, zero_mul, le_rfl, zero_le_one, and_self]
  | some c =>
    obtain ⟨hpt, hclk, hord⟩ := R.gen_conn m w c₁ c₂ k hc c (by
      rcases hcc with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm)
    have hnb := R.pt_nb c hpt
    have hg := ih c hord
    have hn := norm_le_M R hnb hg
    have hd := der_le_K R hnb hg
    have hKc : C.S.K (R.clk c) ≤ (1 + C.S.Θ k) * C.S.K k :=
      (K_monotone C hclk).trans (le_mul_of_one_le_left (K_nonneg C k)
        (le_add_of_nonneg_right (Θ_nonneg C k)))
    simp only [Data.cn, Data.cd, Data.cα, Data.cp, Option.elim]
    refine ⟨norm_nonneg _, hn, ?_, R.α_nonneg c⟩
    refine hd.trans ?_
    unfold Data.M
    exact mul_le_mul_of_nonneg_left hKc
      (mul_nonneg (mul_nonneg (R.α_nonneg c) (pow_nonneg (Γ_nonneg C) _)) (Nat.cast_nonneg _))

theorem step_gen (m w : N) (c₁ c₂ : Option N) (k : ℕ) (hc : R.con m = .gen w c₁ c₂ k)
    (ih : ∀ m', R.ord m' < R.ord m → Good R m') : Good R m := by
  refine Or.inr ?_
  obtain ⟨hα, hp, -, ⟨a, hwa⟩, hord, hr, hδ, hδ', hpk, hdE0, hdρ0⟩ := R.gen_meta m w c₁ c₂ k hc
  have hnw : R.con w ≠ .bare := by rw [hwa]; rintro ⟨⟩
  have hgw := ih w hord
  have hKlw : R.Klev w = (1 + C.S.Θ k) * C.S.K k := by unfold Data.Klev; rw [hwa]
  set K' := (1 + C.S.Θ k) * C.S.K k with hK'
  have hK'1 : 1 ≤ K' := one_le_Kprime C k
  have hnW : ‖R.val w R.x₀‖ ≤ R.M w := norm_le_M R hnw hgw
  have hdW : ‖R.der w‖ ≤ R.M w * R.p w * K' := by
    rcases hgw with h | h
    · exact absurd h hnw
    · rw [← hKlw]; exact der_le_of_bd R h
  -- `‖∂E_*‖ ≤ 3/2` (W5 for the lifted references)
  obtain ⟨hdE, hEk⟩ := R.gen_dE m w c₁ c₂ k hc
  have hdE2 : R.shdE m ≤ 2 :=
    hdE.trans ((sum_der_le R (R.shE m) (fun β hβ => (hEk β hβ).1)
      (fun β hβ hpt => der_le_K R (R.pt_nb β hpt) (ih β (hEk β hβ).2))).trans (by norm_num))
  -- `‖∂ϱ̂‖₁ ≤ Θ_k ≤ K′` (W6ρ′ for the cells of the window)
  have hKc : ∀ B ∈ R.curr k, ‖R.Kder B‖ ≤ 3 / 2 := fun B hB =>
    Kder_le_of R B fun β hβ => ih β (R.gen_curr m w c₁ c₂ k hc B hB β hβ)
  have hdρ : R.shdρ m ≤ K' :=
    ((R.gen_dρ m w c₁ c₂ k hc).trans (cells_le R hc hKc)).trans (Kprime_ge_Θ (C := C) k)
  -- the threshold
  set δl := C.S.τ0 * C.S.ε ^ (C.S.κ * (R.p w : ℝ)) with hδl
  have hδl0 : 0 < δl := mul_pos C.S.τ0_pos (Real.rpow_pos_of_pos C.S.ε_pos _)
  have hδl1 : δl ≤ 1 := by
    have h1 : C.S.ε ^ (C.S.κ * (R.p w : ℝ)) ≤ 1 :=
      Real.rpow_le_one C.S.ε_pos.le C.S.ε_le (mul_nonneg C.S.κ_nonneg (Nat.cast_nonneg _))
    have h2 := C.S.τ0_le
    have h3 : 0 ≤ C.S.ε ^ (C.S.κ * (R.p w : ℝ)) := Real.rpow_nonneg C.S.ε_pos.le _
    calc δl = C.S.τ0 * C.S.ε ^ (C.S.κ * (R.p w : ℝ)) := rfl
      _ ≤ 1 * 1 := mul_le_mul h2 h1 h3 zero_le_one
      _ = 1 := one_mul 1
  have hshδ : 0 < R.shδ m := hδl0.trans_le hδ
  have hinv : (R.shδ m)⁻¹ ≤ δl⁻¹ := inv_anti₀ hδl0 hδ
  -- connectors
  obtain ⟨hn10, hn1, hd1, hα1⟩ := conn_bounds R hc ih c₁ (Or.inl rfl)
  obtain ⟨hn20, hn2, hd2, hα2⟩ := conn_bounds R hc ih c₂ (Or.inr rfl)
  -- (S3) with the lower bound of the threshold
  have hS3 := R.gen_S3 m w c₁ c₂ k hc
  have hS3' : ‖R.shA' m‖ ≤ C.Cχ * δl⁻¹ ^ R.shr m *
      (‖R.der w‖ * (R.cn c₁ * R.cn c₂) + ‖R.val w R.x₀‖ * (R.cd c₁ * R.cn c₂ +
        R.cn c₁ * R.cd c₂) + ‖R.val w R.x₀‖ * (R.cn c₁ * R.cn c₂) *
          (δl⁻¹ * R.shdE m + δl⁻¹ * |R.shδ' m| + R.shdρ m)) := by
    refine hS3.trans ?_
    have hcd1 : 0 ≤ R.cd c₁ := by cases c₁ with | none => exact le_rfl | some _ => exact norm_nonneg _
    have hcd2 : 0 ≤ R.cd c₂ := by cases c₂ with | none => exact le_rfl | some _ => exact norm_nonneg _
    have hi0 : 0 ≤ (R.shδ m)⁻¹ := inv_nonneg.mpr hshδ.le
    have hc12 : 0 ≤ R.cn c₁ * R.cn c₂ := mul_nonneg hn10 hn20
    have hX0 : 0 ≤ ‖R.der w‖ * (R.cn c₁ * R.cn c₂) + ‖R.val w R.x₀‖ * (R.cd c₁ * R.cn c₂ +
        R.cn c₁ * R.cd c₂) + ‖R.val w R.x₀‖ * (R.cn c₁ * R.cn c₂) *
          ((R.shδ m)⁻¹ * R.shdE m + (R.shδ m)⁻¹ * |R.shδ' m| + R.shdρ m) :=
      add_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) hc12)
        (mul_nonneg (norm_nonneg _) (add_nonneg (mul_nonneg hcd1 hn20) (mul_nonneg hn10 hcd2))))
        (mul_nonneg (mul_nonneg (norm_nonneg _) hc12)
          (add_nonneg (add_nonneg (mul_nonneg hi0 hdE0) (mul_nonneg hi0 (abs_nonneg _))) hdρ0))
    have hpow : (R.shδ m)⁻¹ ^ R.shr m ≤ δl⁻¹ ^ R.shr m := pow_le_pow_left₀ hi0 hinv _
    have hX : ‖R.der w‖ * (R.cn c₁ * R.cn c₂) + ‖R.val w R.x₀‖ * (R.cd c₁ * R.cn c₂ +
        R.cn c₁ * R.cd c₂) + ‖R.val w R.x₀‖ * (R.cn c₁ * R.cn c₂) *
          ((R.shδ m)⁻¹ * R.shdE m + (R.shδ m)⁻¹ * |R.shδ' m| + R.shdρ m) ≤
        ‖R.der w‖ * (R.cn c₁ * R.cn c₂) + ‖R.val w R.x₀‖ * (R.cd c₁ * R.cn c₂ +
        R.cn c₁ * R.cd c₂) + ‖R.val w R.x₀‖ * (R.cn c₁ * R.cn c₂) *
          (δl⁻¹ * R.shdE m + δl⁻¹ * |R.shδ' m| + R.shdρ m) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hinv hdE0)
          (mul_le_mul_of_nonneg_right hinv (abs_nonneg _))) le_rfl)
        (mul_nonneg (norm_nonneg _) hc12))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow C.hCχ) hX0).trans
      (mul_le_mul_of_nonneg_left hX (mul_nonneg C.hCχ (pow_nonneg (inv_nonneg.mpr hδl0.le) _)))
  -- the shell step and the cap
  have hαw := R.α_nonneg w
  have hΓ := Γ_nonneg C
  have hpw : 1 ≤ R.p w := R.p_pos w hnw
  have hshell := I1Ser.shell_step (αg := R.α w / 2) (α1 := R.cα c₁) (α2 := R.cα c₂)
    (Γ := C.Γ) (n := R.p w) (p1 := R.cp c₁) (p2 := R.cp c₂) C.hCχ hδl0 hδl1 hr hpw hK'1
    (div_nonneg hαw zero_le_two) hα1 hα2 hΓ (norm_nonneg _)
    (by rw [show 2 * (R.α w / 2 * C.Γ ^ R.p w) = R.M w by unfold Data.M; ring]; exact hnW)
    (by
      have e : R.M w * R.p w * K' = 2 * (R.α w / 2 * C.Γ ^ R.p w) * R.p w * K' := by
        unfold Data.M; ring
      have h0 : 0 ≤ (R.α w / 2 * C.Γ ^ R.p w) * R.p w * K' :=
        mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hαw zero_le_two) (pow_nonneg hΓ _))
          (Nat.cast_nonneg _)) (zero_le_one.trans hK'1)
      exact (hdW.trans_eq e).trans ((le_add_of_nonneg_right h0).trans_eq (by ring)))
    hn10 hn1 hd1 hn20 hn2 hd2 hdE2 hδ' hdρ hS3'
  have hval : R.val m = fun x => I1Retract.retr (R.M m) (R.shA m x) :=
    funext (R.gen_val m w c₁ c₂ k hc)
  have hMm0 := M_nonneg R m
  have hcap : ‖R.der m‖ ≤ 2 * ‖R.shA' m‖ :=
    I1BCalc.norm_deriv_retr_le hMm0 (R.gen_hA m w c₁ c₂ k hc) (hval ▸ R.hder m)
  have hgen := I1Ser.gen_step (Ksh := C.Ksh) (τ0 := C.S.τ0) (ε := C.S.ε) (κ := C.S.κ)
    (n := R.p w) (pt := R.p w + R.cp c₁ + R.cp c₂) (anext := C.S.a (k + 1)) C.hKsh C.hCχ
    C.S.τ0_pos C.S.ε_pos C.S.ε_le C.S.κ_nonneg le_rfl hpk
    (mul_nonneg (mul_nonneg (div_nonneg hαw zero_le_two) hα1) hα2) hΓ
    (zero_le_one.trans hK'1) hshell hcap
  have hKlev : R.Klev m = C.Kgen k := by unfold Data.Klev; rw [hc]
  refine bd_of R ?_ ?_
  · rw [hval]
    exact I1Retract.norm_retr_le hMm0 _
  · rw [hKlev]
    refine hgen.trans (le_of_eq ?_)
    unfold Data.M Consts.Kgen
    rw [hα, hp]

theorem step_resid (m w : N) (ts : Finset N) (k : ℕ) (hc : R.con m = .resid w ts k)
    (ih : ∀ m', R.ord m' < R.ord m → Good R m') : Good R m := by
  refine Or.inr ?_
  obtain ⟨hα, hp, -, ⟨a, hwa⟩, hord, hts, hD⟩ := R.resid_meta m w ts k hc
  have hnw : R.con w ≠ .bare := by rw [hwa]; rintro ⟨⟩
  have hgw := ih w hord
  have hKlw : R.Klev w = (1 + C.S.Θ k) * C.S.K k := by unfold Data.Klev; rw [hwa]
  set K' := (1 + C.S.Θ k) * C.S.K k with hK'
  set Kg := C.Kgen k with hKg
  set Kh := max K' Kg with hKh
  have hK'1 : 1 ≤ K' := one_le_Kprime C k
  have hKg0 : 0 ≤ Kg := Kgen_nonneg C k
  have hKh1 : 1 ≤ Kh := hK'1.trans (le_max_left _ _)
  have hnW : ‖R.val w R.x₀‖ ≤ R.M w := norm_le_M R hnw hgw
  have hdW : ‖R.der w‖ ≤ R.M w * R.p w * K' := by
    rcases hgw with h | h
    · exact absurd h hnw
    · rw [← hKlw]; exact der_le_of_bd R h
  -- the shells
  have hgt : ∀ t ∈ ts, ‖R.val t R.x₀‖ ≤ R.M t ∧ ‖R.der t‖ ≤ R.M t * R.p t * Kg ∧
      1 ≤ (R.p t : ℝ) := by
    intro t ht
    obtain ⟨⟨c₁, c₂, hct⟩, hordt⟩ := hts t ht
    have hnt : R.con t ≠ .bare := by rw [hct]; rintro ⟨⟩
    have hgt := ih t hordt
    have hKlt : R.Klev t = Kg := by unfold Data.Klev; rw [hct]
    refine ⟨norm_le_M R hnt hgt, ?_, by exact_mod_cast R.p_pos t hnt⟩
    rcases hgt with h | h
    · exact absurd h hnt
    · rw [← hKlt]; exact der_le_of_bd R h
  -- `‖∂D_t^{rel}‖ ≤ 3/2`
  have hDt : ∀ t ∈ ts, ‖∑ β ∈ R.resD m t, R.der β‖ ≤ 2 := fun t ht =>
    (sum_le_of R (R.resD m t) (fun β hβ => (hD t ht β hβ).1)
      (fun β hβ => ih β (hD t ht β hβ).2)).trans (by norm_num)
  have hfun : R.val m = fun x => R.val w x +
      ∑ t ∈ ts, (R.val t x * R.Dt m t x - R.Dt m t x * R.val t x) :=
    funext (R.resid_val m w ts k hc)
  obtain ⟨R', hR', hR'b⟩ := I1Ser.resid_pre ts (goff := R.val w) (goff' := R.der w)
    (A := fun t => R.val t) (D := fun t => R.Dt m t) (A' := R.der)
    (D' := fun t => ∑ β ∈ R.resD m t, R.der β) (G := R.M w * R.p w * K') (Kgen := Kg)
    (Mt := R.M) (pt := fun t => (R.p t : ℝ)) (R.hder w) (fun t _ => R.hder t)
    (fun t _ => hasDerivAt_sum R (R.resD m t)) hdW (fun t ht => (hgt t ht).1)
    (fun t ht => (hgt t ht).2.1) hDt
  have hR'eq : R' = R.der m := (hfun ▸ hR').unique (R.hder m)
  rw [hR'eq] at hR'b
  -- the counts
  have hRa := R.resid_Ra m w ts k hc
  have hRb := R.resid_Rb m w ts k hc
  have hW3 := R.resid_W3 m w ts k hc
  have hMw := M_nonneg R w
  have hpw : (1 : ℝ) ≤ R.p w := by exact_mod_cast R.p_pos w hnw
  set n5 := (1 + (R.p w : ℝ)) ^ 5 with hn5
  have hn51 : 1 ≤ n5 := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hn50 : 0 ≤ n5 := zero_le_one.trans hn51
  have hMt : ∀ t ∈ ts, 0 ≤ R.M t := fun t _ => M_nonneg R t
  have hsum1 : ∑ t ∈ ts, (2 * (R.M t * R.p t * Kg) * ‖R.Dt m t R.x₀‖ + 4 * R.M t) ≤
      2 * C.Cd * Kg * (∑ t ∈ ts, R.M t * (R.p t : ℝ) ^ 2) + 4 * ∑ t ∈ ts, R.M t * R.p t := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    have h1 := hW3 t ht
    have h2 := hMt t ht
    have h3 := (hgt t ht).2.2
    have h4 : 2 * (R.M t * R.p t * Kg) * ‖R.Dt m t R.x₀‖ ≤
        2 * C.Cd * Kg * (R.M t * (R.p t : ℝ) ^ 2) := by
      calc 2 * (R.M t * R.p t * Kg) * ‖R.Dt m t R.x₀‖
          ≤ 2 * (R.M t * R.p t * Kg) * (C.Cd * R.p t) :=
            mul_le_mul_of_nonneg_left h1
              (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg h2 (Nat.cast_nonneg _)) hKg0))
        _ = 2 * C.Cd * Kg * (R.M t * (R.p t : ℝ) ^ 2) := by ring
    have h5 : 4 * R.M t ≤ 4 * (R.M t * R.p t) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h2 h3) (by norm_num)
    exact add_le_add h4 h5
  have hcount : ‖R.der m‖ ≤ (1 + 2 * C.Cd * C.Rb + 4 * C.Ra) * n5 * R.M w * R.p w * Kh := by
    have hCd := C.hCd
    have hRa0 := C.hRa
    have hRb0 := C.hRb
    have hKh0 : 0 ≤ Kh := zero_le_one.trans hKh1
    have hMwp : 0 ≤ R.M w * R.p w := mul_nonneg hMw (Nat.cast_nonneg _)
    have e1 : R.M w * R.p w * K' ≤ n5 * R.M w * R.p w * Kh := by
      calc R.M w * R.p w * K' ≤ R.M w * R.p w * Kh :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hMwp
        _ ≤ n5 * (R.M w * R.p w * Kh) :=
            le_mul_of_one_le_left (mul_nonneg hMwp hKh0) hn51
        _ = n5 * R.M w * R.p w * Kh := by ring
    have e2 : 2 * C.Cd * Kg * (∑ t ∈ ts, R.M t * (R.p t : ℝ) ^ 2) ≤
        2 * C.Cd * C.Rb * n5 * R.M w * R.p w * Kh := by
      have hRb_nn : 0 ≤ C.Rb * R.p w * n5 * R.M w :=
        mul_nonneg (mul_nonneg (mul_nonneg hRb0 (Nat.cast_nonneg _)) hn50) hMw
      calc 2 * C.Cd * Kg * (∑ t ∈ ts, R.M t * (R.p t : ℝ) ^ 2)
          ≤ 2 * C.Cd * Kg * (C.Rb * R.p w * n5 * R.M w) :=
            mul_le_mul_of_nonneg_left hRb (mul_nonneg (mul_nonneg zero_le_two hCd) hKg0)
        _ ≤ 2 * C.Cd * Kh * (C.Rb * R.p w * n5 * R.M w) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg zero_le_two hCd)) hRb_nn
        _ = 2 * C.Cd * C.Rb * n5 * R.M w * R.p w * Kh := by ring
    have e3 : 4 * ∑ t ∈ ts, R.M t * R.p t ≤ 4 * C.Ra * n5 * R.M w * R.p w * Kh := by
      have h2 : C.Ra * n5 * R.M w ≤ C.Ra * n5 * R.M w * (R.p w * Kh) :=
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg hRa0 hn50) hMw)
          (one_le_mul_of_one_le_of_one_le hpw hKh1)
      calc 4 * ∑ t ∈ ts, R.M t * R.p t
          ≤ 4 * (C.Ra * n5 * R.M w * (R.p w * Kh)) :=
            mul_le_mul_of_nonneg_left (hRa.trans h2) (by norm_num)
        _ = 4 * C.Ra * n5 * R.M w * R.p w * Kh := by ring
    calc ‖R.der m‖ ≤ R.M w * R.p w * K' +
          ∑ t ∈ ts, (2 * (R.M t * R.p t * Kg) * ‖R.Dt m t R.x₀‖ + 4 * R.M t) := hR'b
      _ ≤ n5 * R.M w * R.p w * Kh + (2 * C.Cd * C.Rb * n5 * R.M w * R.p w * Kh +
          4 * C.Ra * n5 * R.M w * R.p w * Kh) :=
            add_le_add e1 (hsum1.trans (add_le_add e2 e3))
      _ = (1 + 2 * C.Cd * C.Rb + 4 * C.Ra) * n5 * R.M w * R.p w * Kh := by ring
  have hKlev : R.Klev m = C.S.K (k + 1) := by unfold Data.Klev; rw [hc]
  have hMm : R.M m = C.Cres * n5 * R.M w := by unfold Data.M; rw [hα, hp]; ring
  refine bd_of R ?_ ?_
  · -- the norm (W1 (i) for residuals, (res) of S 6.45)
    rw [hfun, hMm]
    have hb : ∀ t ∈ ts, ‖R.val t R.x₀ * R.Dt m t R.x₀ - R.Dt m t R.x₀ * R.val t R.x₀‖ ≤
        2 * C.Cd * (R.M t * R.p t) := fun t ht => by
      refine (I1P3Aux.norm_bracket_le _ _).trans ?_
      calc 2 * ‖R.val t R.x₀‖ * ‖R.Dt m t R.x₀‖
          ≤ 2 * R.M t * (C.Cd * R.p t) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hgt t ht).1 zero_le_two) (hW3 t ht)
              (norm_nonneg _) (mul_nonneg zero_le_two (hMt t ht))
        _ = 2 * C.Cd * (R.M t * R.p t) := by ring
    calc ‖R.val w R.x₀ + ∑ t ∈ ts, (R.val t R.x₀ * R.Dt m t R.x₀ - R.Dt m t R.x₀ * R.val t R.x₀)‖
        ≤ ‖R.val w R.x₀‖ + ∑ t ∈ ts, 2 * C.Cd * (R.M t * R.p t) :=
          (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
            (Finset.sum_le_sum hb)))
      _ = ‖R.val w R.x₀‖ + 2 * C.Cd * ∑ t ∈ ts, R.M t * R.p t := by rw [Finset.mul_sum]
      _ ≤ R.M w + 2 * C.Cd * (C.Ra * n5 * R.M w) :=
          add_le_add hnW (mul_le_mul_of_nonneg_left hRa (mul_nonneg zero_le_two C.hCd))
      _ ≤ n5 * R.M w + 2 * C.Cd * (C.Ra * n5 * R.M w) :=
          add_le_add (le_mul_of_one_le_left hMw hn51) le_rfl
      _ = (1 + 2 * C.Cd * C.Ra) * (n5 * R.M w) := by ring
      _ ≤ C.Cres * (n5 * R.M w) := mul_le_mul_of_nonneg_right C.hres (mul_nonneg hn50 hMw)
      _ = C.Cres * n5 * R.M w := by ring
  · rw [hKlev, hMm, hp]
    have h0 : 0 ≤ n5 * R.M w * R.p w := mul_nonneg (mul_nonneg hn50 hMw) (Nat.cast_nonneg _)
    have hCres : 0 ≤ C.Cres :=
      (add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two C.hCd) C.hRa)).trans C.hres
    calc ‖R.der m‖ ≤ (1 + 2 * C.Cd * C.Rb + 4 * C.Ra) * (n5 * R.M w * R.p w * Kh) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc]; exact hcount
      _ ≤ (C.cR * C.Cres) * (n5 * R.M w * R.p w * Kh) :=
          mul_le_mul_of_nonneg_right C.hcRdef (mul_nonneg h0 (zero_le_one.trans hKh1))
      _ = C.Cres * (n5 * R.M w * R.p w) * (C.cR * Kh) := by ring
      _ ≤ C.Cres * (n5 * R.M w * R.p w) * C.S.K (k + 1) :=
          mul_le_mul_of_nonneg_left (cR_Khat_le C k) (mul_nonneg hCres h0)
      _ = C.Cres * n5 * R.M w * R.p w * C.S.K (k + 1) := by ring

theorem step_word (m a v : N) (k : ℕ) (hc : R.con m = .word a v k)
    (ih : ∀ m', R.ord m' < R.ord m → Good R m') : Good R m := by
  refine Or.inr ?_
  obtain ⟨hα, hp, -, hca, hcv, hoa, hov, hna, hnv⟩ := R.word_meta m a v k hc
  have hga := ih a hoa
  have hgv := ih v hov
  have hKlev : R.Klev m = C.S.K (k + 1) := by unfold Data.Klev; rw [hc]
  have hbd : ∀ b, R.con b ≠ .bare → Good R b → R.clk b ≤ k + 1 →
      I1Ser.Bd R.x₀ (R.val b) (R.M b) (R.p b) (C.S.K (k + 1)) := fun b hb hg hcb => by
    rcases hg with h | h
    · exact absurd h hb
    · exact h.mono (Nat.cast_nonneg _) ((Klev_le R b hb).trans (K_monotone C hcb))
  have hw := (hbd a hna hga hca).word (hbd v hnv hgv hcv) (Nat.cast_nonneg _) (K_nonneg C _)
  have hfun : R.val m = fun x => R.val a x * R.val v x - R.val v x * R.val a x :=
    funext (R.word_val m a v k hc)
  have hMm : R.M m = 2 * R.M a * R.M v := by
    unfold Data.M
    rw [hα, hp, pow_add]
    ring
  rw [hKlev, hfun, hMm, hp]
  push_cast
  exact hw

theorem step_promote (m a : N) (hc : R.con m = .promote a)
    (ih : ∀ m', R.ord m' < R.ord m → Good R m') : Good R m := by
  refine Or.inr ?_
  obtain ⟨hα, hp, hclk, hoa, hna⟩ := R.promote_meta m a hc
  have hga := ih a hoa
  have hKlev : R.Klev m = C.S.K (R.clk m) := by unfold Data.Klev; rw [hc]
  have hMm : R.M m = R.M a := by unfold Data.M; rw [hα, hp]
  rw [hKlev, R.promote_val m a hc, hMm, hp, hclk]
  rcases hga with h | h
  · exact absurd h hna
  · exact h.mono (Nat.cast_nonneg _) (Klev_le R a hna)

theorem step (m : N) (ih : ∀ m', R.ord m' < R.ord m → Good R m') : Good R m := by
  cases hc : R.con m with
  | pre => exact step_pre R m hc
  | bare => exact Or.inl hc
  | split a k => exact step_split R m a k hc ih
  | off a k => exact step_off R m a k hc ih
  | gen w c₁ c₂ k => exact step_gen R m w c₁ c₂ k hc ih
  | resid w ts k => exact step_resid R m w ts k hc ih
  | word a v k => exact step_word R m a v k hc ih
  | promote a => exact step_promote R m a hc ih

/-- Every name satisfies the induction claim. -/
theorem good (m : N) : Good R m := by
  induction hm : R.ord m using Nat.strong_induction_on generalizing m with
  | _ j ih => exact step R m fun m' hm' => ih (R.ord m') (hm ▸ hm') m' rfl

/-! ## 3. W7 (consumer form) -/

/-- **W7, consumer form** (IB §1 W7 l.140–152, 5.4; `iso2.md` Proposition W): for every grade `q ≥ 1`
the pointed sum over all positive atoms and pending names is `Π_x(q) ≤ b̃^q`, and
`Σ_q Π_x(q) ≤ b̃/(1 − b̃) ≤ 1/2`. -/
theorem w7 [Fintype N] {q : ℕ} (hq : 1 ≤ q) : R.Pi Finset.univ q ≤ C.bt ^ q :=
  Pi_le R Finset.univ (fun β _ hpt => der_le_K R (R.pt_nb β hpt) (good R β)) hq

theorem w7_sum [Fintype N] :
    ∑ β ∈ (Finset.univ : Finset N).filter (fun β => R.pt β = true), ‖R.der β‖ ≤ 1 / 2 :=
  sum_pointed_le R Finset.univ fun β _ hpt => der_le_K R (R.pt_nb β hpt) (good R β)

end I1BW4
