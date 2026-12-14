import imbrie.PZAdmitted
import imbrie.RPPrefix
import imbrie.SHRun

/-! # SK · the norm half of admission at the rule's window

`PZ.norm_A_le_tS` assumes `1 ≤ rq`. Along the rule's run only `τ_0 ≤ rq` holds
(`SH.rq_ge_ruleRun`). Here the same statement under `0 < τ_0 ≤ 1`, `τ_0 ≤ rq`, proved through
the general shell bound `RT.T2g_window` (window `b = τ_0 δ_n`, factor `b^{-3} = τ_0^{-3} δ_n^{-3}`).

What changes: the factor `τ_0^{-3}` multiplies the shell bound, hence the constant `2 Ksh χ ε²`
becomes `2 Ksh χ τ_0^{-3} ε²`. In `norm_A_le_tS_tau`, the conclusion `‖A_t‖ ≤ tS` is unchanged,
with the smallness `2 ε² ≤ 1` of `CCrowd` replaced by `τ_0^{-3} · (2 ε²) ≤ 1` (given
`Ksh χ ≤ P.Ksh`). -/

open scoped Classical Matrix.Norms.L2Operator

namespace PX.SK

open MBL ImbrieModel PX.RS PX.RP

/-! ## The shell bound on the window `τ_0 δ_n` -/

/-- (T2g) with the factor `τ_0^{-3}`: if `τ_0 ≤ rq` (and `0 < τ_0 ≤ 1`) then the shell bound of
`PZ.T2g_cube` holds with an extra `τ_0^{-3}`. -/
theorem T2g_tau {L : ℕ} {P : Params} {τ0 : ℝ} (hτ : 0 < τ0) (hτ1 : τ0 ≤ 1)
    (hε : 0 < P.ε) (hε1 : P.ε ≤ 1) (hκ : 0 ≤ P.κ)
    (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx)
    (hrq : τ0 ≤ P.rq L X.part (X.ord.entry i).book X.k) :
    ‖Weak.A P X i t‖ ≤
      PZ.Ksh P.χ * ((τ0⁻¹) ^ 3 * ((P.δ (X.ord.entry i).grade)⁻¹) ^ 3) *
        ‖Weak.goff X i‖ * (t.conns.map fun j => ‖(X.atom j).op‖).prod := by
  set δn := P.δ (X.ord.entry i).grade with hδn
  have hδ : 0 < δn := Real.rpow_pos_of_pos hε _
  have hδ1 : δn ≤ 1 := Real.rpow_le_one hε.le hε1 (mul_nonneg hκ (Nat.cast_nonneg _))
  have hb : 0 < τ0 * δn := mul_pos hτ hδ
  have hb1 : τ0 * δn ≤ 1 := (mul_le_of_le_one_left hδ.le hτ1).trans hδ1
  have hwin : τ0 * δn ≤ Weak.win P X i := by
    show τ0 * δn ≤ P.rq L X.part (X.ord.entry i).book X.k * δn
    exact mul_le_mul_of_nonneg_right hrq hδ.le
  have hwpos : 0 < Weak.win P X i := lt_of_lt_of_le hb hwin
  have h := RT.T2g_window P.χ X i t hb hb1 hwin
  rw [RT.AdW_eq_Ad P.χ hwpos.ne', PZ.Ad_eq_A P X i t hwpos.ne'] at h
  rw [mul_inv, mul_pow] at h
  exact h

/-! ## The master bound -/

/-- Master bound at the window `τ_0 δ_n`: under `2 Ksh χ τ_0^{-3} ε² ≤ K'` and `0 ≤ K'`,
every shell of a crowded principal has `‖A_t‖ ≤ K' · (α_g α_c) δ_aux^{n-P_g} γ^{P_g+d}`
(`K' = P.Ksh` gives `tS`, see `tS_eq`). -/
theorem norm_A_core {L : ℕ} {P : Params} {X : State L} {τ0 K' : ℝ}
    (hP : P.Valid) (hτ : 0 < τ0) (hτ1 : τ0 ≤ 1)
    (hmargin : 3 + 3 * P.κ ≤ (P.B - 1) * (1 - P.β))
    (hεδ : P.ε ≤ P.δaux)
    (hKeps : 2 * PZ.Ksh P.χ * (τ0⁻¹) ^ 3 * P.ε ^ 2 ≤ K') (hK' : 0 ≤ K')
    (h4 : J4 P X) (h6 : J6 P X)
    {i : X.ord.idx} (hc : Weak.Crowded P X i)
    (hrq : τ0 ≤ P.rq L X.part (X.ord.entry i).book X.k)
    {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) :
    ‖Weak.A P X i t‖ ≤ K' * ((X.ord.entry i).weight * (t.conns.map fun j => (X.atom j).weight).prod) *
      (P.δaux ^ ((X.ord.entry i).grade - Weak.reset P X i) *
        P.γ ^ (Weak.reset P X i + (t.conns.map fun j => (X.atom j).grade).sum)) := by
  set n := (X.ord.entry i).grade
  set Pg := Weak.reset P X i
  set d := (t.conns.map fun j => (X.atom j).grade).sum
  set αg := (X.ord.entry i).weight
  set αc := (t.conns.map fun j => (X.atom j).weight).prod
  have hε0 : 0 < P.ε := hP.ε_pos
  have hε1 : P.ε ≤ 1 := hP.ε_lt_one.le
  have hΓ_pos : 0 < P.Γ := Real.rpow_pos_of_pos hε0 _
  have hτi : 0 ≤ (τ0⁻¹) ^ 3 := pow_nonneg (inv_nonneg.mpr hτ.le) 3
  have hord : ‖(X.ord.entry i).op‖ ≤ αg * P.Γ ^ n := h6.ord i
  have hαg_nn : 0 ≤ αg :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hord) (pow_pos hΓ_pos _)
  have hgoff : ‖Weak.goff X i‖ ≤ 2 * (αg * P.Γ ^ n) :=
    (PX.NormR.norm_goff_le i).trans (mul_le_mul_of_nonneg_left hord (by norm_num))
  have hc_list : ∀ j ∈ t.conns,
      ‖(X.atom j).op‖ ≤ (X.atom j).weight * P.Γ ^ (X.atom j).grade ∧
        0 ≤ (X.atom j).weight := by
    intro j hj
    have hp := PZ.pos_atom_bounds hΓ_pos h4 h6
      (PZ.isPos_of_mem_conn X i (PZ.mem_conn_of_mem_shells X i ht hj))
    exact ⟨hp.1, hp.2.1⟩
  obtain ⟨hprod, hαc_nn⟩ := PZ.prod_conn_norm_le hΓ_pos.le t.conns hc_list
  have hT2g := T2g_tau hτ hτ1 hε0 hε1 hP.κ_pos.le X i t hrq
  have hK0 : 0 ≤ PZ.Ksh P.χ := PZ.Ksh_nonneg P.χ
  have hδ_pos : 0 < P.δ n := Real.rpow_pos_of_pos hε0 _
  have hδi : 0 ≤ ((P.δ n)⁻¹) ^ 3 := pow_nonneg (inv_nonneg.mpr hδ_pos.le) 3
  have hstep1 : ‖Weak.A P X i t‖ ≤
      (2 * PZ.Ksh P.χ * (τ0⁻¹) ^ 3) * (αg * αc) * (((P.δ n)⁻¹) ^ 3 * P.Γ ^ (n + d)) := by
    refine hT2g.trans ?_
    have hprod_nn : 0 ≤ (t.conns.map fun j => ‖(X.atom j).op‖).prod :=
      List.prod_nonneg (by intro r hr; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg _)
    have hpre : 0 ≤ PZ.Ksh P.χ * ((τ0⁻¹) ^ 3 * ((P.δ n)⁻¹) ^ 3) :=
      mul_nonneg hK0 (mul_nonneg hτi hδi)
    calc PZ.Ksh P.χ * ((τ0⁻¹) ^ 3 * ((P.δ n)⁻¹) ^ 3) * ‖Weak.goff X i‖ *
            (t.conns.map fun j => ‖(X.atom j).op‖).prod
        ≤ PZ.Ksh P.χ * ((τ0⁻¹) ^ 3 * ((P.δ n)⁻¹) ^ 3) * (2 * (αg * P.Γ ^ n)) *
            (αc * P.Γ ^ d) := by
          refine mul_le_mul ?_ hprod hprod_nn ?_
          · exact mul_le_mul_of_nonneg_left hgoff hpre
          · exact mul_nonneg hpre (mul_nonneg (by norm_num) (mul_nonneg hαg_nn (pow_nonneg hΓ_pos.le _)))
      _ = (2 * PZ.Ksh P.χ * (τ0⁻¹) ^ 3) * (αg * αc) * (((P.δ n)⁻¹) ^ 3 * P.Γ ^ (n + d)) := by
          rw [pow_add]; ring
  have hPg_le_n : Pg ≤ n := Weak.reset_le_grade P X hP (h4.ord i)
  have hPg_real : (Pg : ℝ) ≤ P.β * n := by
    have hf := Weak.reset_le_floor P X hP hc (h4.ord i)
    exact (Nat.cast_le.mpr hf).trans (Nat.floor_le (mul_nonneg hP.β_pos.le (Nat.cast_nonneg n)))
  have hsub_real : (1 - P.β) * (n : ℝ) ≤ ((n - Pg : ℕ) : ℝ) := by
    rw [Nat.cast_sub hPg_le_n]
    linarith
  have hnd : (n : ℝ) + (d : ℝ) ≤ 3 * (n : ℝ) - 2 := PZ.grade_add_conn_sum_le hP h4 i ht
  set E_L : ℝ := (P.B - 1) * ((n : ℝ) + (d : ℝ)) - 3 * P.κ * (n : ℝ)
  set E_R : ℝ := ((n - Pg : ℕ) : ℝ) + P.B * ((Pg : ℝ) + (d : ℝ))
  have hexp_cmp : E_R + 2 ≤ E_L := by
    have hB1 : 0 ≤ P.B - 1 := by linarith [hP.one_lt_B]
    have h1 : (P.B - 1) * ((1 - P.β) * (n : ℝ)) ≤ (P.B - 1) * ((n - Pg : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hsub_real hB1
    have h2 : (3 + 3 * P.κ) * (n : ℝ) ≤ (P.B - 1) * (1 - P.β) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg n)
    have hsub_eq : ((n - Pg : ℕ) : ℝ) = (n : ℝ) - (Pg : ℝ) := Nat.cast_sub hPg_le_n
    have h12 : (3 + 3 * P.κ) * (n : ℝ) ≤ (P.B - 1) * ((n : ℝ) - (Pg : ℝ)) := by
      rw [← hsub_eq]
      exact h2.trans (by rw [mul_assoc]; exact h1)
    dsimp only [E_L, E_R]
    rw [hsub_eq]
    linarith
  have hLHS_rpow : ((P.δ n)⁻¹) ^ 3 * P.Γ ^ (n + d) = P.ε ^ E_L := by
    have hδ_eq : ((P.δ n)⁻¹) ^ 3 = P.ε ^ (-(3 * P.κ * (n : ℝ))) := by
      dsimp only [Params.δ]
      rw [← Real.rpow_neg hε0.le, ← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
      exact congrArg (P.ε ^ ·) (by push_cast; ring)
    have hΓ_eq : P.Γ ^ (n + d) = P.ε ^ ((P.B - 1) * ((n : ℝ) + (d : ℝ))) := by
      dsimp only [Params.Γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
      exact congrArg (P.ε ^ ·) (by push_cast; ring)
    rw [hδ_eq, hΓ_eq, ← Real.rpow_add hε0]
    exact congrArg (P.ε ^ ·) (by dsimp only [E_L]; ring)
  have hRHS_rpow : P.ε ^ E_R ≤ P.δaux ^ (n - Pg) * P.γ ^ (Pg + d) := by
    have h1 : P.ε ^ (((n - Pg : ℕ) : ℝ)) ≤ P.δaux ^ (n - Pg) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ hε0.le hεδ _
    have h2 : P.ε ^ (P.B * ((Pg : ℝ) + (d : ℝ))) = P.γ ^ (Pg + d) := by
      dsimp only [Params.γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
      exact congrArg (P.ε ^ ·) (by push_cast; ring)
    calc P.ε ^ E_R
        = P.ε ^ (((n - Pg : ℕ) : ℝ)) * P.ε ^ (P.B * ((Pg : ℝ) + (d : ℝ))) :=
          Real.rpow_add hε0 _ _
      _ ≤ P.δaux ^ (n - Pg) * P.γ ^ (Pg + d) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (Real.rpow_nonneg hε0.le _) _)
  have hε_le : P.ε ^ E_L ≤ P.ε ^ 2 * P.ε ^ E_R := by
    calc P.ε ^ E_L
        ≤ P.ε ^ (E_R + 2) := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hexp_cmp
      _ = P.ε ^ E_R * P.ε ^ (2 : ℝ) := Real.rpow_add hε0 E_R 2
      _ = P.ε ^ 2 * P.ε ^ E_R := by rw [show P.ε ^ (2 : ℝ) = P.ε ^ 2 by norm_cast, mul_comm]
  have hc0 : 0 ≤ 2 * PZ.Ksh P.χ * (τ0⁻¹) ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num) hK0) hτi
  calc ‖Weak.A P X i t‖
      ≤ (2 * PZ.Ksh P.χ * (τ0⁻¹) ^ 3) * (αg * αc) * P.ε ^ E_L := by rwa [hLHS_rpow] at hstep1
    _ ≤ (2 * PZ.Ksh P.χ * (τ0⁻¹) ^ 3) * (αg * αc) * (P.ε ^ 2 * P.ε ^ E_R) :=
        mul_le_mul_of_nonneg_left hε_le (mul_nonneg hc0 (mul_nonneg hαg_nn hαc_nn))
    _ = (2 * PZ.Ksh P.χ * (τ0⁻¹) ^ 3 * P.ε ^ 2) * (αg * αc) * P.ε ^ E_R := by ring
    _ ≤ K' * (αg * αc) * (P.δaux ^ (n - Pg) * P.γ ^ (Pg + d)) := by
        refine mul_le_mul ?_ hRHS_rpow (Real.rpow_nonneg hε0.le _) ?_
        · exact mul_le_mul_of_nonneg_right hKeps (mul_nonneg hαg_nn hαc_nn)
        · exact mul_nonneg hK' (mul_nonneg hαg_nn hαc_nn)

theorem tS_eq {L : ℕ} (P : Params) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    Weak.tS P X i t =
      P.Ksh * ((X.ord.entry i).weight * (t.conns.map fun j => (X.atom j).weight).prod) *
        (P.δaux ^ ((X.ord.entry i).grade - Weak.reset P X i) *
          P.γ ^ (Weak.reset P X i + (t.conns.map fun j => (X.atom j).grade).sum)) := by
  unfold Weak.tS Params.S Weak.tWeight Weak.tGrade
  ring

/-! ## `‖A_t‖ ≤ tS` -/

/-- `PZ.norm_A_le_tS_of_two_Ksh_eps_sq` with `τ_0 ≤ rq`: the smallness is
`2 Ksh χ τ_0^{-3} ε² ≤ P.Ksh`. -/
theorem norm_A_le_tS_of_two_Ksh_eps_sq_tau {L : ℕ} {P : Params} {X : State L} {τ0 : ℝ}
    (hP : P.Valid) (hτ : 0 < τ0) (hτ1 : τ0 ≤ 1)
    (hmargin : 3 + 3 * P.κ ≤ (P.B - 1) * (1 - P.β)) (hεδ : P.ε ≤ P.δaux)
    (hKeps : 2 * PZ.Ksh P.χ * (τ0⁻¹) ^ 3 * P.ε ^ 2 ≤ P.Ksh)
    (h4 : J4 P X) (h6 : J6 P X)
    {i : X.ord.idx} (hc : Weak.Crowded P X i)
    (hrq : τ0 ≤ P.rq L X.part (X.ord.entry i).book X.k)
    {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) :
    ‖Weak.A P X i t‖ ≤ Weak.tS P X i t := by
  rw [tS_eq]
  exact norm_A_core hP hτ hτ1 hmargin hεδ hKeps (by linarith [hP.Ksh]) h4 h6 hc hrq ht

/-- **`PZ.norm_A_le_tS` at the rule's window, same conclusion**: as `PZ.norm_A_le_tS` with
`1 ≤ rq` replaced by `0 < τ_0 ≤ 1`, `τ_0 ≤ rq`, and the smallness `2 ε² ≤ 1` of `CCrowd` replaced
by `τ_0^{-3} (2 ε²) ≤ 1` (with `Ksh χ ≤ P.Ksh`; the first two clauses of `CCrowd` stay). -/
theorem norm_A_le_tS_tau {L : ℕ} {P : Params} {X : State L} {τ0 : ℝ}
    (hP : P.Valid) (hK : PZ.Ksh P.χ ≤ P.Ksh)
    (hmargin : 3 + 3 * P.κ ≤ (P.B - 1) * (1 - P.β)) (hεδ : P.ε ≤ P.δaux)
    (hτ : 0 < τ0) (hτ1 : τ0 ≤ 1) (hsm : (τ0⁻¹) ^ 3 * (2 * P.ε ^ 2) ≤ 1)
    (h4 : J4 P X) (h6 : J6 P X)
    {i : X.ord.idx} (hc : Weak.Crowded P X i)
    (hrq : τ0 ≤ P.rq L X.part (X.ord.entry i).book X.k)
    {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) :
    ‖Weak.A P X i t‖ ≤ Weak.tS P X i t := by
  have hKeps : 2 * PZ.Ksh P.χ * (τ0⁻¹) ^ 3 * P.ε ^ 2 ≤ P.Ksh := by
    calc 2 * PZ.Ksh P.χ * (τ0⁻¹) ^ 3 * P.ε ^ 2
        = PZ.Ksh P.χ * ((τ0⁻¹) ^ 3 * (2 * P.ε ^ 2)) := by ring
      _ ≤ PZ.Ksh P.χ * 1 := mul_le_mul_of_nonneg_left hsm (PZ.Ksh_nonneg P.χ)
      _ = PZ.Ksh P.χ := mul_one _
      _ ≤ P.Ksh := hK
  exact norm_A_le_tS_of_two_Ksh_eps_sq_tau hP hτ hτ1 hmargin hεδ hKeps h4 h6 hc hrq ht

/-! ## Along the rule's run from the prefix -/

section Run
variable {L : ℕ} {P : Params} {par : PP.RegParams} (D : Diag L) (gate : GateRule L)
  {n : Birth.Stage.Numerics} {ω : Disorder} {o : ℤ} {plus : Config L} (bp : BoxPar)

/-- **`‖A_t‖ ≤ tS` along the rule's run from the prefix, at the rule's window**: at
`RT.withRq bp P ω o`, for every crowded record `i` at every step `j`, every shell `t`. Hypotheses:
those of `SH.H4_ruleRun` (they give `J4`, `J6` at every step through `RP.ruleRunS_inv`), `0 < τ_0 ≤ 1`
(`τ_0 = n.τ0`), `Ksh χ ≤ P.Ksh`, the first two clauses of `CCrowd` and `τ_0^{-3}(2ε²) ≤ 1`.
`τ_0 ≤ rq` comes from `SH.rq_ge_ruleRun`. -/
theorem norm_A_le_tS_ruleRun (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid)
    (hSm : (RT.withRq bp P ω o).Small θ0) (hK : (RT.withRq bp P ω o).Compat K)
    (hω : AJGood.UnitBox ω) (hS : Sched (RT.withRq bp P ω o) par)
    (h0 : StartInv (RT.withRq bp P ω o) ω o par (SB.start (RT.withRq bp P ω o) n ω o L par plus)
      (SB.startReg (RT.withRq bp P ω o) n ω o L par))
    (hτ : 0 < n.τ0) (hτ1 : n.τ0 ≤ 1)
    (hKsh : PZ.Ksh P.χ ≤ P.Ksh)
    (hmargin : 3 + 3 * P.κ ≤ (P.B - 1) * (1 - P.β)) (hεδ : P.ε ≤ P.δaux)
    (hsm : (n.τ0⁻¹) ^ 3 * (2 * P.ε ^ 2) ≤ 1) (j : ℕ)
    (i : (PX.SH.runX (RT.withRq bp P ω o) par D gate n ω o plus j).st.ord.idx)
    (hc : Weak.Crowded (RT.withRq bp P ω o)
      (PX.SH.runX (RT.withRq bp P ω o) par D gate n ω o plus j).st i)
    (t : ShellIx (PX.SH.runX (RT.withRq bp P ω o) par D gate n ω o plus j).st.aIdx)
    (ht : t ∈ Weak.shells (PX.SH.runX (RT.withRq bp P ω o) par D gate n ω o plus j).st i) :
    ‖Weak.A (RT.withRq bp P ω o) (PX.SH.runX (RT.withRq bp P ω o) par D gate n ω o plus j).st i t‖ ≤
      Weak.tS (RT.withRq bp P ω o) (PX.SH.runX (RT.withRq bp P ω o) par D gate n ω o plus j).st i t := by
  have hG := (ruleRunS_inv D gate θ0 K (PX.SH.withRq_valid bp hP) hSm hK hω hS h0 j).2.1
  have hrq := PX.SH.rq_ge_ruleRun (plus := plus) D gate bp hP hτ j i
  exact norm_A_le_tS_tau (P := RT.withRq bp P ω o) (PX.SH.withRq_valid bp hP) hKsh hmargin hεδ hτ
    hτ1 hsm hG.wf.j4 hG.wf.j6 hc hrq ht

end Run

/-! ## Non-vacuity of the smallness hypotheses -/

/-- At the calibrated `PZ.P2 χ` (`Valid`, `CCrowd`, `Ksh χ ≤ Ksh`, `k_c = 2`, so crowded records
exist in principle) the new smallness `τ_0^{-3}(2ε²) ≤ 1` holds for `τ_0 = 1/2`
(`ε ≤ 10^{-12}`). `withRq` changes only `rq`, so the same holds at `RT.withRq bp (P2 χ) ω o`. -/
theorem P2_small_tau (χ : Birth.Stage.Cutoff) :
    (((1 : ℝ) / 2)⁻¹) ^ 3 * (2 * (PZ.P2 χ).ε ^ 2) ≤ 1 := by
  have h1 : PZ.ε2 χ ≤ 1 / 10 ^ 12 := (PZ.ε2_le_θ2 χ).trans (PZ.θ2_le_θ0 χ)
  have h0 : 0 ≤ PZ.ε2 χ := (PZ.ε2_pos χ).le
  show (((1 : ℝ) / 2)⁻¹) ^ 3 * (2 * (PZ.ε2 χ) ^ 2) ≤ 1
  have hsq : (PZ.ε2 χ) ^ 2 ≤ (1 / 10 ^ 12 : ℝ) ^ 2 := sq_le_sq' (by linarith) h1
  norm_num
  linarith

end PX.SK
