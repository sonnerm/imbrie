import imbrie.PPA0
import imbrie.PPA2
import imbrie.PPA3
import imbrie.PPA5Constants

/-!
# PPA5b: the excursion lemma (`rule_spec.md` 3.a.6), stops (a) and (b)

The strengthened loop invariant of the closure (`Inv`: the chain of cores that extended each
side, with the excursion bound `≤ H_exc t^p`), the geometric-series step, and the three
statements `gap`, `masses`, `a_bounds`.
-/

namespace PP.A5b

open PP.A5Constants

/-! ## Small facts -/

theorem len_cast (I : Iv) : (I.len : ℤ) = I.hi - I.lo + 1 := by
  have := I.le
  unfold Iv.len
  omega

theorem len_le_of_sub {I J : Iv} (h : I.Sub J) : I.len ≤ J.len := by
  unfold Iv.len Iv.Sub at *
  omega

theorem gap_right {I J : Iv} (h : I.hi < J.lo) : (I.gap J : ℤ) = J.lo - I.hi - 1 :=
  (gap_spec I J).2.1 h

theorem gap_left {I J : Iv} (h : J.hi < I.lo) : (I.gap J : ℤ) = I.lo - J.hi - 1 :=
  (gap_spec I J).2.2.1 h

theorem gap_comm (I J : Iv) : I.gap J = J.gap I := (gap_spec I J).2.2.2

theorem not_meets_of_noCut {R : Reg} {B : Iv} (hB : R.NoCut B) {P : Core} (hP : P ∈ R.cores)
    (h : ¬ P.iv.Sub B) : P.iv.hi < B.lo ∨ B.hi < P.iv.lo := by
  by_contra hc
  push Not at hc
  exact h (hB P hP ⟨by omega, by omega⟩)

theorem a_strictMono (par : RegParams) : StrictMono par.a := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := par.lo_ratio n
  have hn : (0 : ℝ) < par.a n := by exact_mod_cast par.a_pos n
  have : (par.a n : ℝ) < par.a (n + 1) :=
    lt_of_lt_of_le (lt_mul_of_one_lt_left hn par.qm_gt) h
  exact_mod_cast this

/-- tags of cores in a `TagSched` register: distinct tags differ by a factor `≥ q_-`. -/
theorem tag_ratio (par : RegParams) (k : ℕ) (R : Reg) (hts : R.TagSched par k) {P Q : Core}
    (hP : P ∈ R.cores) (hQ : Q ∈ R.cores) (h : P.tag < Q.tag) :
    par.qm * (P.tag : ℝ) ≤ Q.tag := by
  obtain ⟨j, _, _, hj⟩ := hts P hP
  obtain ⟨j', _, _, hj'⟩ := hts Q hQ
  rw [hj, hj'] at h
  have hjj : j < j' := (a_strictMono par).lt_iff_lt.mp h
  have h1 : par.a (j + 1) ≤ par.a j' := (a_strictMono par).monotone hjj
  have h2 := par.lo_ratio j
  have h3 : (par.a (j + 1) : ℝ) ≤ par.a j' := by exact_mod_cast h1
  rw [hj, hj']
  linarith

theorem tag_one_le (par : RegParams) {k : ℕ} {R : Reg} (hts : R.TagSched par k) {P : Core}
    (hP : P ∈ R.cores) : (1 : ℝ) ≤ P.tag := by
  obtain ⟨j, _, _, hj⟩ := hts P hP
  have := par.a_pos j
  rw [hj]
  exact_mod_cast this

theorem A_nonneg' (par : RegParams) : 0 ≤ par.A := (A_pos par).le

/-- the (K1) separation, symmetric. -/
theorem k1_sym (par : RegParams) (R : Reg) (hk1 : R.K1 par) {P Q : Core}
    (hP : P ∈ R.cores) (hQ : Q ∈ R.cores) (hne : P ≠ Q) :
    par.A * ((min P.tag Q.tag : ℕ) : ℝ) ^ par.p < (P.iv.gap Q.iv : ℝ) := by
  have : Std.Symm (fun X Y : Core =>
      par.A * ((min X.tag Y.tag : ℕ) : ℝ) ^ par.p < (X.iv.gap Y.iv : ℝ)) := by
    refine ⟨fun X Y h => ?_⟩
    rw [min_comm, gap_comm]
    exact h
  exact hk1.forall hP hQ hne

theorem len_le_G_tag (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) {P : Core}
    (hP : P ∈ R.cores) : (P.iv.len : ℝ) ≤ par.G * P.tag := by
  obtain ⟨h1, h2⟩ := hWF.k3 P hP
  have := len_le_of_sub h1
  have h3 : (P.iv.len : ℝ) ≤ P.guard.len := by exact_mod_cast this
  linarith

theorem one_le_G (par : RegParams) : 1 ≤ par.G := by
  have h := par.G_ge
  have hu := one_sub_inv_qm_pos par
  have hlt : 1 - 1 / par.qm ≤ 1 := by
    have : 0 < 1 / par.qm := one_div_pos.mpr (qm_pos par)
    linarith
  have hD := par.D0_gt
  have hK := K0_pos par
  have hq := qp_pos par
  have hC0 := par.C0_eq
  have : 1 ≤ 2 * par.C0 / (1 - 1 / par.qm) := by
    rw [le_div_iff₀ hu]
    unfold sCells at hC0
    push_cast at hC0
    linarith
  linarith

/-! ## The geometric step -/

theorem hexc_mul (par : RegParams) :
    par.Hexc * (1 - par.qm ^ (-par.p)) = par.A + par.G + 2 := by
  unfold RegParams.Hexc
  have := (one_sub_qm_rpow_pos par).ne'
  field_simp

theorem A_add_G_le_Hexc (par : RegParams) : par.A + par.G ≤ par.Hexc := by
  have h1 := hexc_mul par
  have h3 := Hexc_pos par
  have h4 : 0 < par.qm ^ (-par.p) := Real.rpow_pos_of_pos (qm_pos par) _
  have h5 : 0 < par.Hexc * par.qm ^ (-par.p) := mul_pos h3 h4
  have h6 : par.Hexc * (1 - par.qm ^ (-par.p)) = par.Hexc - par.Hexc * par.qm ^ (-par.p) := by
    rw [mul_sub, mul_one]
  linarith

/-- one step of the chain: from `E ≤ H t^p`, `q_- t ≤ t'`, a step of length `≤ (A+G) t'^p`. -/
theorem geom_step (par : RegParams) (E t t' s : ℝ) (hE : E ≤ par.Hexc * t ^ par.p)
    (ht : 0 < t) (hq : par.qm * t ≤ t') (hs : s ≤ (par.A + par.G) * t' ^ par.p) :
    E + s ≤ par.Hexc * t' ^ par.p := by
  have hqm := qm_pos par
  have hp := p_pos par
  have ht1 : t ≤ t' / par.qm := by rw [le_div_iff₀ hqm]; linarith
  have h1 : t ^ par.p ≤ (t' / par.qm) ^ par.p := Real.rpow_le_rpow ht.le ht1 hp.le
  have ht' : 0 ≤ t' := (mul_pos hqm ht).le.trans hq
  have h2 : (t' / par.qm) ^ par.p = t' ^ par.p * par.qm ^ (-par.p) := by
    rw [Real.div_rpow ht' hqm.le, Real.rpow_neg hqm.le, div_eq_mul_inv]
  have hH := Hexc_pos par
  have h3 : par.Hexc * t ^ par.p ≤ par.Hexc * (t' ^ par.p * par.qm ^ (-par.p)) := by
    rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hH.le
  have h4 := hexc_mul par
  have h5 : 0 ≤ t' ^ par.p := Real.rpow_nonneg ht' _
  have h6 : par.Hexc * t' ^ par.p - par.Hexc * (t' ^ par.p * par.qm ^ (-par.p)) =
      (par.A + par.G) * t' ^ par.p + 2 * t' ^ par.p := by
    calc par.Hexc * t' ^ par.p - par.Hexc * (t' ^ par.p * par.qm ^ (-par.p))
        = par.Hexc * (1 - par.qm ^ (-par.p)) * t' ^ par.p := by ring
      _ = (par.A + par.G + 2) * t' ^ par.p := by rw [h4]
      _ = (par.A + par.G) * t' ^ par.p + 2 * t' ^ par.p := by ring
  linarith

theorem geom_base (par : RegParams) (t s : ℝ) (ht : 0 ≤ t) (hs : s ≤ (par.A + par.G) * t ^ par.p) :
    s ≤ par.Hexc * t ^ par.p :=
  hs.trans (mul_le_mul_of_nonneg_right (A_add_G_le_Hexc par) (Real.rpow_nonneg ht _))

/-! ## The chain invariant -/

/-- Right side of the invariant: `lr = none` iff the right end is untouched; otherwise `lr` is a
core `P` inside `B` ending at the right end of `B`, beyond `B0`, and the excursion
`B.hi - B0.hi` is at most `H_exc t_P^p`. -/
def InvR (par : RegParams) (R : Reg) (B0 B : Iv) : Option Core → Prop
  | none => B.hi = B0.hi
  | some P => P ∈ R.cores ∧ P.iv.Sub B ∧ P.iv.hi = B.hi ∧ B0.hi < P.iv.lo ∧
      (((B.hi - B0.hi : ℤ)) : ℝ) ≤ par.Hexc * (P.tag : ℝ) ^ par.p

/-- Left side of the invariant. -/
def InvL (par : RegParams) (R : Reg) (B0 B : Iv) : Option Core → Prop
  | none => B.lo = B0.lo
  | some P => P ∈ R.cores ∧ P.iv.Sub B ∧ P.iv.lo = B.lo ∧ P.iv.hi < B0.lo ∧
      (((B0.lo - B.lo : ℤ)) : ℝ) ≤ par.Hexc * (P.tag : ℝ) ^ par.p

/-- **The strengthened loop invariant** of the closure, started at `B0`. -/
def Inv (par : RegParams) (R : Reg) (B0 B : Iv) (ll lr : Option Core) : Prop :=
  R.NoCut B ∧ B.lo ≤ B0.lo ∧ B0.hi ≤ B.hi ∧ InvL par R B0 B ll ∧ InvR par R B0 B lr

theorem step_right (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (B0 B : Iv)
    (hB0 : B0.hi ≤ B.hi) (lr : Option Core) (hI : InvR par R B0 B lr) (P : Core)
    (hP : P ∈ R.cores) (hPB : B.hi < P.iv.lo)
    (hgap : B.gap P.iv ≤ ⌊par.A * (P.tag : ℝ) ^ par.p⌋₊) :
    InvR par R B0 (B.hull P.iv) (some P) := by
  have hPle := P.iv.le
  have hh : (B.hull P.iv).hi = P.iv.hi := max_eq_right (by omega)
  have hgapR : (B.gap P.iv : ℝ) ≤ par.A * (P.tag : ℝ) ^ par.p :=
    (Nat.le_floor_iff (mul_nonneg (A_nonneg' par)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))).mp hgap
  have hlen := len_le_G_tag par k R hWF hP
  have ht1 := tag_one_le par hWF.tag_sched hP
  have htt : (P.tag : ℝ) ≤ (P.tag : ℝ) ^ par.p :=
    Real.self_le_rpow_of_one_le ht1 par.p_gt.le
  have hG := G_pos par
  have hstepZ : (P.iv.hi - B.hi : ℤ) = (B.gap P.iv : ℤ) + P.iv.len := by
    have := gap_right hPB
    have := len_cast P.iv
    omega
  have hstep : ((P.iv.hi - B.hi : ℤ) : ℝ) ≤ (par.A + par.G) * (P.tag : ℝ) ^ par.p := by
    rw [hstepZ]
    push_cast
    have hGt : par.G * (P.tag : ℝ) ≤ par.G * (P.tag : ℝ) ^ par.p :=
      mul_le_mul_of_nonneg_left htt hG.le
    rw [add_mul]
    linarith
  refine ⟨hP, ⟨min_le_right _ _, hh.symm.le⟩, hh.symm, by omega, ?_⟩
  rw [hh]
  cases lr with
  | none =>
    have h0 : B.hi = B0.hi := hI
    rw [← h0]
    exact geom_base par _ _ (by linarith) hstep
  | some Q =>
    obtain ⟨hQ, hQB, hQh, _, hE⟩ := hI
    have hne : Q ≠ P := by
      intro h
      subst h
      have := hQB.2
      omega
    have hk := k1_sym par R hWF.k1 hQ hP hne
    have hg : Q.iv.gap P.iv = B.gap P.iv := by
      have h1 := gap_right (I := Q.iv) (J := P.iv) (by have := hQB.2; omega)
      have h2 := gap_right hPB
      omega
    rw [hg] at hk
    have hlt : Q.tag < P.tag := by
      by_contra hc
      push Not at hc
      rw [min_eq_right hc] at hk
      linarith
    have hq := tag_ratio par k R hWF.tag_sched hQ hP hlt
    have h1Q := tag_one_le par hWF.tag_sched hQ
    have := geom_step par _ _ _ _ hE (by linarith) hq hstep
    have e : (((P.iv.hi - B0.hi : ℤ)) : ℝ) =
        (((B.hi - B0.hi : ℤ)) : ℝ) + (((P.iv.hi - B.hi : ℤ)) : ℝ) := by push_cast; ring
    rw [e]
    exact this

theorem step_left (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (B0 B : Iv)
    (hB0 : B.lo ≤ B0.lo) (ll : Option Core) (hI : InvL par R B0 B ll) (P : Core)
    (hP : P ∈ R.cores) (hPB : P.iv.hi < B.lo)
    (hgap : B.gap P.iv ≤ ⌊par.A * (P.tag : ℝ) ^ par.p⌋₊) :
    InvL par R B0 (B.hull P.iv) (some P) := by
  have hPle := P.iv.le
  have hh : (B.hull P.iv).lo = P.iv.lo := min_eq_right (by omega)
  have hgapR : (B.gap P.iv : ℝ) ≤ par.A * (P.tag : ℝ) ^ par.p :=
    (Nat.le_floor_iff (mul_nonneg (A_nonneg' par)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))).mp hgap
  have hlen := len_le_G_tag par k R hWF hP
  have ht1 := tag_one_le par hWF.tag_sched hP
  have htt : (P.tag : ℝ) ≤ (P.tag : ℝ) ^ par.p :=
    Real.self_le_rpow_of_one_le ht1 par.p_gt.le
  have hG := G_pos par
  have hstepZ : (B.lo - P.iv.lo : ℤ) = (B.gap P.iv : ℤ) + P.iv.len := by
    have := gap_left (I := B) (J := P.iv) hPB
    have := len_cast P.iv
    omega
  have hstep : ((B.lo - P.iv.lo : ℤ) : ℝ) ≤ (par.A + par.G) * (P.tag : ℝ) ^ par.p := by
    rw [hstepZ]
    push_cast
    have hGt : par.G * (P.tag : ℝ) ≤ par.G * (P.tag : ℝ) ^ par.p :=
      mul_le_mul_of_nonneg_left htt hG.le
    rw [add_mul]
    linarith
  refine ⟨hP, ⟨hh.le, le_max_right _ _⟩, hh.symm, by omega, ?_⟩
  rw [hh]
  cases ll with
  | none =>
    have h0 : B.lo = B0.lo := hI
    rw [← h0]
    exact geom_base par _ _ (by linarith) hstep
  | some Q =>
    obtain ⟨hQ, hQB, hQl, _, hE⟩ := hI
    have hne : Q ≠ P := by
      intro h
      subst h
      have := hQB.1
      omega
    have hk := k1_sym par R hWF.k1 hQ hP hne
    have hg : Q.iv.gap P.iv = B.gap P.iv := by
      have h1 := gap_left (I := Q.iv) (J := P.iv) (by have := hQB.1; omega)
      have h2 := gap_left (I := B) (J := P.iv) hPB
      omega
    rw [hg] at hk
    have hlt : Q.tag < P.tag := by
      by_contra hc
      push Not at hc
      rw [min_eq_right hc] at hk
      linarith
    have hq := tag_ratio par k R hWF.tag_sched hQ hP hlt
    have h1Q := tag_one_le par hWF.tag_sched hQ
    have := geom_step par _ _ _ _ hE (by linarith) hq hstep
    have e : (((B0.lo - P.iv.lo : ℤ)) : ℝ) =
        (((B0.lo - B.lo : ℤ)) : ℝ) + (((B.lo - P.iv.lo : ℤ)) : ℝ) := by push_cast; ring
    rw [e]
    exact this

theorem invL_transport {par : RegParams} {R : Reg} {B0 B B' : Iv} {ll : Option Core}
    (h : InvL par R B0 B ll) (hlo : B'.lo = B.lo) (hhi : B.hi ≤ B'.hi) :
    InvL par R B0 B' ll := by
  cases ll with
  | none => exact hlo.trans h
  | some Q =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ⟨hlo ▸ h2.1, h2.2.trans hhi⟩, h3.trans hlo.symm, h4, ?_⟩
    rw [hlo]
    exact h5

theorem invR_transport {par : RegParams} {R : Reg} {B0 B B' : Iv} {lr : Option Core}
    (h : InvR par R B0 B lr) (hhi : B'.hi = B.hi) (hlo : B'.lo ≤ B.lo) :
    InvR par R B0 B' lr := by
  cases lr with
  | none => exact hhi.trans h
  | some Q =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ⟨hlo.trans h2.1, hhi ▸ h2.2⟩, h3.trans hhi.symm, h4, ?_⟩
    rw [hhi]
    exact h5

/-- one closure step preserves the invariant. -/
theorem inv_step (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (B0 B : Iv)
    (ll lr : Option Core) (hI : Inv par R B0 B ll lr) (P : Core) (hP : P ∈ R.cores)
    (hPB : ¬ P.iv.Sub B) (hgap : B.gap P.iv ≤ ⌊par.A * (P.tag : ℝ) ^ par.p⌋₊) :
    Inv par R B0 (B.hull P.iv)
      (if (B.hull P.iv).lo < B.lo then some P else ll)
      (if B.hi < (B.hull P.iv).hi then some P else lr) := by
  obtain ⟨hNC, hlo0, hhi0, hL, hR⟩ := hI
  have hcore : ∀ P ∈ R.cores, R.NoCut P.iv := fun P hP => A2_core_noCut par R hWF.k1 P hP
  have hNC' : R.NoCut (B.hull P.iv) := A2.A2_hull_noCut' R B P.iv hNC (hcore P hP)
  have hPle := P.iv.le
  have hBle := B.le
  rcases not_meets_of_noCut hNC hP hPB with h | h
  · -- left
    have hPlo : P.iv.lo < B.lo := lt_of_le_of_lt hPle h
    have hPhi : P.iv.hi ≤ B.hi := le_trans h.le hBle
    have ehlo : (B.hull P.iv).lo = P.iv.lo := min_eq_right hPlo.le
    have ehhi : (B.hull P.iv).hi = B.hi := max_eq_left hPhi
    have e1 : (B.hull P.iv).lo < B.lo := ehlo ▸ hPlo
    have e2 : ¬ B.hi < (B.hull P.iv).hi := ehhi ▸ lt_irrefl B.hi
    simp only [e1, e2, ↓reduceIte]
    exact ⟨hNC', ehlo ▸ hPlo.le.trans hlo0, ehhi ▸ hhi0,
      step_left par k R hWF B0 B hlo0 ll hL P hP h hgap,
      invR_transport hR ehhi (ehlo ▸ hPlo.le)⟩
  · -- right
    have hPlo : B.lo ≤ P.iv.lo := le_trans hBle h.le
    have hPhi : B.hi < P.iv.hi := lt_of_lt_of_le h hPle
    have ehlo : (B.hull P.iv).lo = B.lo := min_eq_left hPlo
    have ehhi : (B.hull P.iv).hi = P.iv.hi := max_eq_right hPhi.le
    have e1 : ¬ (B.hull P.iv).lo < B.lo := ehlo ▸ lt_irrefl B.lo
    have e2 : B.hi < (B.hull P.iv).hi := ehhi ▸ hPhi
    simp only [e1, e2, ↓reduceIte]
    exact ⟨hNC', ehlo ▸ hlo0, ehhi ▸ hhi0.trans hPhi.le,
      invL_transport hL ehlo (ehhi ▸ hPhi.le),
      step_right par k R hWF B0 B hhi0 lr hR P hP h hgap⟩

/-- What the closure loop says about its stops. -/
def Out (par : RegParams) (c : StepCfg) (R : Reg) (others : List Iv) (B0 : Iv) :
    Reg.CandOut → Prop
  | .stopA u => u ∈ others ∧ ∃ B ll lr, Inv par R B0 B ll lr ∧ B.gap u = 0
  | .stopB P => ∃ B ll lr, Inv par R B0 B ll lr ∧ c.span < qcount R.cells B ∧
      ((qcountZ R.cells (B0.hi + 1) B.hi ≤ qcountZ R.cells B.lo (B0.lo - 1) ∧ ll = some P) ∨
       (¬ qcountZ R.cells (B0.hi + 1) B.hi ≤ qcountZ R.cells B.lo (B0.lo - 1) ∧ lr = some P))
  | .stopC1 u => u ∈ others
  | _ => True

/-- **The strengthened loop invariant, propagated**: from a state satisfying `Inv`, every stop (a)
and (b) of the closure loop is at a state satisfying `Inv` (chain of cores on each side, excursion
`≤ H_exc t^p`). -/
theorem loop_spec (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (others : List Iv)
    (B0 : Iv) :
    ∀ (f : ℕ) (B : Iv) (ll lr : Option Core), Inv par R B0 B ll lr →
      Out par (par.cfg k) R others B0 (R.closureLoop (par.cfg k) others B0 f B ll lr) := by
  intro f
  induction f with
  | zero =>
    intro B ll lr hI
    unfold Reg.closureLoop
    split
    · rename_i u hu
      exact ⟨List.mem_of_find?_eq_some hu, B, ll, lr, hI, by
        have := List.find?_some hu
        simpa using this⟩
    · split
      · rename_i hsp
        dsimp only
        split
        · rename_i P hP
          refine ⟨B, ll, lr, hI, hsp, ?_⟩
          by_cases hc : qcountZ R.cells (B0.hi + 1) B.hi ≤ qcountZ R.cells B.lo (B0.lo - 1)
          · left
            refine ⟨hc, ?_⟩
            simpa [hc] using hP
          · right
            refine ⟨hc, ?_⟩
            simpa [hc] using hP
        · exact trivial
      · split
        · exact trivial
        · split
          · rename_i u hu
            exact List.mem_of_find?_eq_some hu
          · exact trivial
  | succ f ih =>
    intro B ll lr hI
    unfold Reg.closureLoop
    split
    · rename_i u hu
      exact ⟨List.mem_of_find?_eq_some hu, B, ll, lr, hI, by
        have := List.find?_some hu
        simpa using this⟩
    · split
      · rename_i hsp
        dsimp only
        split
        · rename_i P hP
          refine ⟨B, ll, lr, hI, hsp, ?_⟩
          by_cases hc : qcountZ R.cells (B0.hi + 1) B.hi ≤ qcountZ R.cells B.lo (B0.lo - 1)
          · left
            refine ⟨hc, ?_⟩
            simpa [hc] using hP
          · right
            refine ⟨hc, ?_⟩
            simpa [hc] using hP
        · exact trivial
      · split
        · rename_i P hP
          have hPm := A2.firstCore_mem hP
          rw [List.mem_filter] at hPm
          obtain ⟨hPc, hPf⟩ := hPm
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq] at hPf
          exact ih _ _ _ (inv_step par k R hWF B0 B ll lr hI P hPc hPf.1 hPf.2)
        · split
          · rename_i u hu
            exact List.mem_of_find?_eq_some hu
          · exact trivial

/-! ## Counting cells -/

theorem qcountZ_le_cast (cells : List Iv) (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (lo hi E : ℤ) (h : hi + 1 - lo ≤ E) (h0 : 0 ≤ E) : (qcountZ cells lo hi : ℝ) ≤ (E : ℝ) := by
  rw [qcountZ_eq_card cells hd]
  have h1 : ((Finset.Icc lo hi).image (cellIdx cells)).card ≤ (Finset.Icc lo hi).card :=
    Finset.card_image_le
  rw [Int.card_Icc] at h1
  have h2 : (((Finset.Icc lo hi).image (cellIdx cells)).card : ℤ) ≤ E := by omega
  exact_mod_cast h2

theorem qcountZ_split (cells : List Iv) (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (lo hi a b : ℤ) :
    qcountZ cells lo hi ≤ qcountZ cells lo (a - 1) + qcountZ cells a b + qcountZ cells (b + 1) hi := by
  rw [qcountZ_eq_card cells hd, qcountZ_eq_card cells hd, qcountZ_eq_card cells hd,
    qcountZ_eq_card cells hd]
  have hsub : Finset.Icc lo hi ⊆ Finset.Icc lo (a - 1) ∪ Finset.Icc a b ∪ Finset.Icc (b + 1) hi := by
    intro x hx
    simp only [Finset.mem_Icc, Finset.mem_union] at hx ⊢
    omega
  calc ((Finset.Icc lo hi).image (cellIdx cells)).card
      ≤ ((Finset.Icc lo (a - 1) ∪ Finset.Icc a b ∪ Finset.Icc (b + 1) hi).image
          (cellIdx cells)).card := Finset.card_le_card (Finset.image_subset_image hsub)
    _ ≤ _ := by
      rw [Finset.image_union, Finset.image_union]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)

/-! ## The collar -/

theorem collar_facts (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (U : Wait)
    (hm : U.mass ≤ par.a (k + 1)) :
    UnionOfCells R.cells (preimage R.cells U.iv (par.cfg k).collar) ∧
    U.iv.Sub (preimage R.cells U.iv (par.cfg k).collar) ∧
    (qcount R.cells (preimage R.cells U.iv (par.cfg k).collar) : ℝ) ≤
      (par.a (k + 1) : ℝ) + 2 * ((par.cfg k).collar : ℝ) ∧
    ((preimage R.cells U.iv (par.cfg k).collar).len : ℝ) ≤ par.G * par.a (k + 1) := by
  have hd := hWF.cells_disjoint
  obtain ⟨hU1, hU2⟩ := unionOfCells_preimage R.cells hd U.iv (par.cfg k).collar
  have hs := (unionOfCells_snap R.cells hd U.iv).2
  have hq := qcount_preimage R.cells hd U.iv (par.cfg k).collar
  have hqC : qcount R.cells U.iv ≤ U.iv.len := by
    have := qcountZ_le_cast R.cells hd U.iv.lo U.iv.hi ((U.iv.len : ℤ)) (by have := len_cast U.iv; omega)
      (by omega)
    have h2 : (qcount R.cells U.iv : ℝ) ≤ ((U.iv.len : ℤ) : ℝ) := this
    exact_mod_cast h2
  have hlen : U.iv.len ≤ par.a (k + 1) := (le_max_left _ _).trans hm
  have hq2 : (qcount R.cells (preimage R.cells U.iv (par.cfg k).collar) : ℝ) ≤
      (par.a (k + 1) : ℝ) + 2 * ((par.cfg k).collar : ℝ) := by
    rw [hq]
    have : qcount R.cells U.iv ≤ par.a (k + 1) := hqC.trans hlen
    have h3 : (qcount R.cells U.iv : ℝ) ≤ par.a (k + 1) := by exact_mod_cast this
    push_cast
    linarith
  refine ⟨hU1, A2.sub_trans hs hU2, hq2, ?_⟩
  apply A3_Uprime par k R hWF _ hU1
  have hC0 := par.C0_eq
  have hD := par.D0_gt
  have hq1 : (1 : ℝ) ≤ par.a (k + 1) := by exact_mod_cast par.a_pos (k + 1)
  have hce : ((par.cfg k).collar : ℝ) < par.K0 * par.a (k + 1) + 1 := by
    show (⌈par.K0 * (par.a (k + 1) : ℝ)⌉₊ : ℝ) < _
    exact Nat.ceil_lt_add_one (mul_nonneg (K0_pos par).le (by linarith))
  have hqp := qp_pos par
  unfold sCells at hC0
  push_cast at hC0
  have hle : 1 + 2 * par.K0 + 2 ≤ par.C0 := by linarith
  have hmul : (1 + 2 * par.K0 + 2) * (par.a (k + 1) : ℝ) ≤ par.C0 * par.a (k + 1) :=
    mul_le_mul_of_nonneg_right hle (by linarith)
  have hexp : (1 + 2 * par.K0 + 2) * (par.a (k + 1) : ℝ) =
      (par.a (k + 1) : ℝ) + 2 * (par.K0 * par.a (k + 1)) + 2 * par.a (k + 1) := by ring
  linarith

theorem cand_out (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (C : Iv) :
    Out par (par.cfg k) R
      (sortIvs ((R.waiting.filter (fun w => decide (w.iv ≠ C))).map Wait.iv))
      (preimage R.cells C (par.cfg k).collar) (R.cand (par.cfg k) C) := by
  have hB0 : R.NoCut (preimage R.cells C (par.cfg k).collar) :=
    A2.A2_unionOfCells_noCut' R hWF.k2 _
      (unionOfCells_preimage R.cells hWF.cells_disjoint C _).1
  unfold Reg.cand
  dsimp only
  exact loop_spec par k R hWF _ _ _ _ none none ⟨hB0, le_rfl, le_rfl, rfl, rfl⟩

/-- the two sides together gained more than `2 δ_cut a` cells. -/
theorem span_gain (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (U : Wait)
    (hm : U.mass ≤ par.a (k + 1)) (B : Iv)
    (hsp : (par.cfg k).span < qcount R.cells B) :
    2 * par.deltaCut * (par.a (k + 1) : ℝ) <
      (qcountZ R.cells B.lo ((preimage R.cells U.iv (par.cfg k).collar).lo - 1) : ℝ) +
      (qcountZ R.cells ((preimage R.cells U.iv (par.cfg k).collar).hi + 1) B.hi : ℝ) := by
  have hd := hWF.cells_disjoint
  obtain ⟨_, _, hq0, _⟩ := collar_facts par k R hWF U hm
  set B0 := preimage R.cells U.iv (par.cfg k).collar with hB0
  have hsplit := qcountZ_split R.cells hd B.lo B.hi B0.lo B0.hi
  have h1 : (par.cfg k).span <
      qcountZ R.cells B.lo (B0.lo - 1) + qcount R.cells B0 +
        qcountZ R.cells (B0.hi + 1) B.hi := by
    have : qcount R.cells B = qcountZ R.cells B.lo B.hi := rfl
    have h0 : qcount R.cells B0 = qcountZ R.cells B0.lo B0.hi := rfl
    omega
  have h2 : ((par.cfg k).span : ℝ) + 1 ≤
      (qcountZ R.cells B.lo (B0.lo - 1) : ℝ) + (qcount R.cells B0 : ℝ) +
        (qcountZ R.cells (B0.hi + 1) B.hi : ℝ) := by
    have : (par.cfg k).span + 1 ≤ _ := h1
    exact_mod_cast this
  have h3 : par.D0 * (par.a (k + 1) : ℝ) < ((par.cfg k).span : ℝ) + 1 := by
    show par.D0 * (par.a (k + 1) : ℝ) < (⌊par.D0 * (par.a (k + 1) : ℝ)⌋₊ : ℝ) + 1
    exact Nat.lt_floor_add_one _
  have hq1 : (1 : ℝ) ≤ par.a (k + 1) := by exact_mod_cast par.a_pos (k + 1)
  have hce : ((par.cfg k).collar : ℝ) < par.K0 * par.a (k + 1) + 1 := by
    show (⌈par.K0 * (par.a (k + 1) : ℝ)⌉₊ : ℝ) < _
    exact Nat.ceil_lt_add_one (mul_nonneg (K0_pos par).le (by linarith))
  have hdel : par.deltaCut = (par.D0 - 1 - 2 * par.K0 - 4) / 2 := rfl
  have hexp : 2 * par.deltaCut * (par.a (k + 1) : ℝ) =
      par.D0 * par.a (k + 1) - par.a (k + 1) - 2 * (par.K0 * par.a (k + 1)) - 4 * par.a (k + 1) := by
    rw [hdel]; ring
  linarith

theorem stopB_data (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (U : Wait) (hm : U.mass ≤ par.a (k + 1)) (P : Core)
    (h : R.cand (par.cfg k) U.iv = .stopB P) :
    P ∈ R.cores ∧ ∃ E : ℝ, par.deltaCut * (par.a (k + 1) : ℝ) < E ∧
      E ≤ par.Hexc * (P.tag : ℝ) ^ par.p ∧
      (U.iv.gap P.iv : ℝ) ≤ par.G * par.a (k + 1) + E ∧
      E + 1 ≤ ((U.iv.hull P.iv).len : ℝ) := by
  have hd := hWF.cells_disjoint
  have hout := cand_out par k R hWF U.iv
  rw [h] at hout
  obtain ⟨B, ll, lr, ⟨hNC, hlo, hhi, hL, hR⟩, hsp, hside⟩ := hout
  obtain ⟨_, hCsub, _, hlen0⟩ := collar_facts par k R hWF U hm
  have hgain := span_gain par k R hWF U hm B hsp
  set B0 := preimage R.cells U.iv (par.cfg k).collar with hB0
  have hCle := U.iv.le
  have hB0len := len_cast B0
  obtain ⟨hC1, hC2⟩ := hCsub
  have hhl := len_cast (U.iv.hull P.iv)
  rcases hside with ⟨hc, hl⟩ | ⟨hc, hl⟩
  · -- left side
    subst hl
    obtain ⟨hPc, hPB, hPlo, hPhi, hE⟩ := hL
    refine ⟨hPc, (((B0.lo - B.lo : ℤ)) : ℝ), ?_, hE, ?_, ?_⟩
    · have hgl := qcountZ_le_cast R.cells hd B.lo (B0.lo - 1) (B0.lo - B.lo) (by omega)
        (by omega)
      have hle : (qcountZ R.cells (B0.hi + 1) B.hi : ℝ) ≤
          (qcountZ R.cells B.lo (B0.lo - 1) : ℝ) := by exact_mod_cast hc
      linarith
    · have hg := gap_left (I := U.iv) (J := P.iv) (by omega)
      have : (U.iv.gap P.iv : ℤ) ≤ (B0.len : ℤ) + (B0.lo - B.lo) := by
        have := P.iv.le
        omega
      have h2 : (U.iv.gap P.iv : ℝ) ≤ ((B0.len : ℤ) : ℝ) + (((B0.lo - B.lo : ℤ)) : ℝ) := by
        exact_mod_cast this
      rw [Int.cast_natCast] at h2
      linarith
    · have hulo' : (U.iv.hull P.iv).lo ≤ P.iv.lo := min_le_right _ _
      have huhi' : U.iv.hi ≤ (U.iv.hull P.iv).hi := le_max_left _ _
      have : ((B0.lo - B.lo : ℤ) : ℤ) + 1 ≤ ((U.iv.hull P.iv).len : ℤ) := by
        have := P.iv.le
        omega
      exact_mod_cast this
  · -- right side
    subst hl
    obtain ⟨hPc, hPB, hPhi, hPlo, hE⟩ := hR
    refine ⟨hPc, (((B.hi - B0.hi : ℤ)) : ℝ), ?_, hE, ?_, ?_⟩
    · have hgr := qcountZ_le_cast R.cells hd (B0.hi + 1) B.hi (B.hi - B0.hi) (by omega)
        (by omega)
      have hlt : (qcountZ R.cells B.lo (B0.lo - 1) : ℝ) <
          (qcountZ R.cells (B0.hi + 1) B.hi : ℝ) := by
        exact_mod_cast (not_le.mp hc)
      linarith
    · have hg := gap_right (I := U.iv) (J := P.iv) (by omega)
      have : (U.iv.gap P.iv : ℤ) ≤ (B0.len : ℤ) + (B.hi - B0.hi) := by
        have := P.iv.le
        omega
      have h2 : (U.iv.gap P.iv : ℝ) ≤ ((B0.len : ℤ) : ℝ) + (((B.hi - B0.hi : ℤ)) : ℝ) := by
        exact_mod_cast this
      rw [Int.cast_natCast] at h2
      linarith
    · have hulo' : (U.iv.hull P.iv).lo ≤ U.iv.lo := min_le_left _ _
      have huhi' : P.iv.hi ≤ (U.iv.hull P.iv).hi := le_max_right _ _
      have : ((B.hi - B0.hi : ℤ) : ℤ) + 1 ≤ ((U.iv.hull P.iv).len : ℤ) := by
        have := P.iv.le
        omega
      exact_mod_cast this

/-! ## The three statements -/

/-- **A5 stop (b), (i)** (`3.a.6`): `gap(C_U, K_P) ≤ H_exc (1 + (G+2)/δ_cut) r^p`, `r = t_P`. -/
theorem gap (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (U : Wait) (hU : U ∈ R.waiting) (hm : U.mass ≤ par.a (k + 1))
    (P : Core) (h : R.cand (par.cfg k) U.iv = .stopB P) :
    (U.iv.gap P.iv : ℝ) ≤
      par.Hexc * (1 + (par.G + 2) / par.deltaCut) * (P.tag : ℝ) ^ par.p := by
  have _ := hS
  have _ := hU
  obtain ⟨_, E, hE1, hE2, hE3, _⟩ := stopB_data par k R hWF U hm P h
  have hdel := deltaCut_pos par
  have hG := G_pos par
  have hq1 : (0 : ℝ) < par.a (k + 1) := by exact_mod_cast par.a_pos (k + 1)
  have h1 : (par.a (k + 1) : ℝ) < E / par.deltaCut := by
    rw [lt_div_iff₀ hdel]; linarith
  have h2 : (par.G + 2) * (par.a (k + 1) : ℝ) ≤ (par.G + 2) * (E / par.deltaCut) :=
    mul_le_mul_of_nonneg_left h1.le (by linarith)
  have h3 : (par.G + 2) * (E / par.deltaCut) = (par.G + 2) / par.deltaCut * E := by ring
  have h4 : 0 ≤ (par.G + 2) / par.deltaCut := div_nonneg (by linarith) hdel.le
  have h6 : (1 + (par.G + 2) / par.deltaCut) * E ≤
      (1 + (par.G + 2) / par.deltaCut) * (par.Hexc * (P.tag : ℝ) ^ par.p) :=
    mul_le_mul_of_nonneg_left hE2 (by linarith)
  have hexp : (1 + (par.G + 2) / par.deltaCut) * E = E + (par.G + 2) / par.deltaCut * E := by
    rw [add_mul, one_mul]
  calc (U.iv.gap P.iv : ℝ) ≤ par.G * par.a (k + 1) + E := hE3
    _ ≤ (par.G + 2) * (par.a (k + 1) : ℝ) + E := by rw [add_mul]; linarith
    _ ≤ (1 + (par.G + 2) / par.deltaCut) * E := by linarith
    _ ≤ _ := h6
    _ = _ := by ring

/-- **A5 stop (b), (ii)** (`3.a.6`): `r ≤ min(x, y)` and `y ≤ G x`, with `x = m_U`,
`y = max(|K_P|, r)`. -/
theorem masses (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (U : Wait) (hU : U ∈ R.waiting) (hm : U.mass ≤ par.a (k + 1))
    (P : Core) (h : R.cand (par.cfg k) U.iv = .stopB P) :
    P.tag ≤ U.mass ∧ P.tag ≤ P.mass ∧ (P.mass : ℝ) ≤ par.G * U.mass := by
  have _ := hS
  obtain ⟨hP, _⟩ := stopB_data par k R hWF U hm P h
  have h1 : P.tag ≤ U.mass := (hWF.k5 P hP).trans (hWF.w U hU).le
  have h2 : P.tag ≤ P.mass := le_max_right _ _
  refine ⟨h1, h2, ?_⟩
  have hl := len_le_G_tag par k R hWF hP
  have hG := one_le_G par
  have ht : (P.tag : ℝ) ≤ U.mass := by exact_mod_cast h1
  have hpos : (0 : ℝ) ≤ P.tag := Nat.cast_nonneg _
  have hmG : (P.mass : ℝ) ≤ par.G * P.tag := by
    unfold Core.mass
    rw [Nat.cast_max]
    exact max_le hl (le_mul_of_one_le_left hpos hG)
  exact hmG.trans (mul_le_mul_of_nonneg_left ht (by linarith))

/-! ## Stop (a) -/

theorem waitOf_mem (R : Reg) {w : Wait} (hw : w ∈ R.waiting) :
    R.waitOf w.iv ∈ R.waiting := by
  unfold Reg.waitOf
  cases hf : R.waiting.find? (fun x => decide (x.iv = w.iv)) with
  | none =>
    have := List.find?_eq_none.mp hf w hw
    simp at this
  | some w' => exact List.mem_of_find?_eq_some hf

theorem wait_not_meets (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) {U V : Wait}
    (hU : U ∈ R.waiting) (hV : V ∈ R.waiting) (hne : U ≠ V) : ¬ U.iv.Meets V.iv := by
  have : Std.Symm (fun X Y : Wait => ¬ X.iv.Meets Y.iv) :=
    ⟨fun _ _ h hm => h (A2.meets_symm hm)⟩
  exact hWF.wait_disjoint.forall hU hV hne

theorem a_le_succ (par : RegParams) (k : ℕ) : par.a k ≤ par.a (k + 1) :=
  (a_strictMono par).monotone (Nat.le_succ k)

theorem excursion_R (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (B0 B : Iv)
    (lr : Option Core) (h : InvR par R B0 B lr) :
    (((B.hi - B0.hi : ℤ)) : ℝ) ≤ par.Hexc * (par.a (k + 1) : ℝ) ^ par.p := by
  have hH := Hexc_pos par
  cases lr with
  | none =>
    have : B.hi = B0.hi := h
    rw [this]
    simp only [sub_self, Int.cast_zero]
    exact mul_nonneg hH.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  | some P =>
    obtain ⟨hP, _, _, _, hE⟩ := h
    have h1 : (P.tag : ℝ) ≤ par.a (k + 1) := by
      exact_mod_cast (hWF.k5 P hP).trans (a_le_succ par k)
    have h2 : (P.tag : ℝ) ^ par.p ≤ (par.a (k + 1) : ℝ) ^ par.p :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (p_pos par).le
    exact hE.trans (mul_le_mul_of_nonneg_left h2 hH.le)

theorem excursion_L (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (B0 B : Iv)
    (ll : Option Core) (h : InvL par R B0 B ll) :
    (((B0.lo - B.lo : ℤ)) : ℝ) ≤ par.Hexc * (par.a (k + 1) : ℝ) ^ par.p := by
  have hH := Hexc_pos par
  cases ll with
  | none =>
    have : B.lo = B0.lo := h
    rw [this]
    simp only [sub_self, Int.cast_zero]
    exact mul_nonneg hH.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  | some P =>
    obtain ⟨hP, _, _, _, hE⟩ := h
    have h1 : (P.tag : ℝ) ≤ par.a (k + 1) := by
      exact_mod_cast (hWF.k5 P hP).trans (a_le_succ par k)
    have h2 : (P.tag : ℝ) ^ par.p ≤ (par.a (k + 1) : ℝ) ^ par.p :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (p_pos par).le
    exact hE.trans (mul_le_mul_of_nonneg_left h2 hH.le)

/-- **A5 stop (a)** (`3.a.6`, [rev] reach): the witness `U'` is a waiting interval `≠ C_U`,
`gap(C_U, C′) ≤ (G + H_exc + 2) a^p`, and both masses exceed `a/q_+`. -/
theorem a_bounds (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (U : Wait) (hU : U ∈ R.waiting) (hm : U.mass ≤ par.a (k + 1))
    (U' : Iv) (h : R.cand (par.cfg k) U.iv = .stopA U') :
    R.waitOf U' ∈ R.waiting ∧ U' ≠ U.iv ∧
    (U.iv.gap U' : ℝ) ≤ (par.G + par.Hexc + 2) * (par.a (k + 1) : ℝ) ^ par.p ∧
    (par.a (k + 1) : ℝ) / par.qp < U.mass ∧ (par.a (k + 1) : ℝ) / par.qp < (R.waitOf U').mass := by
  have _ := hS
  have hout := cand_out par k R hWF U.iv
  rw [h] at hout
  obtain ⟨hu, B, ll, lr, ⟨hNC, hlo, hhi, hL, hR⟩, hg⟩ := hout
  obtain ⟨_, hCsub, _, hlen0⟩ := collar_facts par k R hWF U hm
  set B0 := preimage R.cells U.iv (par.cfg k).collar with hB0
  rw [A6.mem_sortIvs] at hu
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hu
  obtain ⟨w, ⟨hw, hwne⟩, rfl⟩ := hu
  have hwo := waitOf_mem R hw
  have hwiv : (R.waitOf w.iv).iv = w.iv := A6.waitOf_iv R w.iv
  have hne : U ≠ R.waitOf w.iv := by
    intro hc
    apply hwne
    rw [← hwiv, ← hc]
  have hdis := wait_not_meets par k R hWF hU hwo hne
  rw [hwiv] at hdis
  have hEL := excursion_L par k R hWF B0 B ll hL
  have hER := excursion_R par k R hWF B0 B lr hR
  have hq1 : (1 : ℝ) ≤ par.a (k + 1) := by exact_mod_cast par.a_pos (k + 1)
  have hap : (par.a (k + 1) : ℝ) ≤ (par.a (k + 1) : ℝ) ^ par.p :=
    Real.self_le_rpow_of_one_le hq1 par.p_gt.le
  have hap0 : 0 ≤ (par.a (k + 1) : ℝ) ^ par.p := Real.rpow_nonneg (by linarith) _
  have hG := G_pos par
  have hCle := U.iv.le
  have hB0len := len_cast B0
  obtain ⟨hC1, hC2⟩ := hCsub
  refine ⟨hwo, hwne, ?_, ?_, ?_⟩
  · have hgZ : (U.iv.gap w.iv : ℤ) ≤ (B0.len : ℤ) +
        (max (B.hi - B0.hi) (B0.lo - B.lo)) := by
      unfold Iv.Meets at hdis
      have := w.iv.le
      rcases not_and_or.mp hdis with h1 | h1
      · have h1' : w.iv.hi < U.iv.lo := by omega
        have hgapU := gap_left (I := U.iv) (J := w.iv) h1'
        have hBlo : B.lo ≤ w.iv.hi + 1 := by
          by_cases hlt : w.iv.hi < B.lo
          · have hgapB := gap_left (I := B) (J := w.iv) hlt
            omega
          · omega
        have hmax := le_max_right (B.hi - B0.hi) (B0.lo - B.lo)
        omega
      · have h1' : U.iv.hi < w.iv.lo := by omega
        have hgapU := gap_right h1'
        have hBhi : w.iv.lo ≤ B.hi + 1 := by
          by_cases hlt : B.hi < w.iv.lo
          · have hgapB := gap_right (I := B) (J := w.iv) hlt
            omega
          · omega
        have hmax := le_max_left (B.hi - B0.hi) (B0.lo - B.lo)
        omega
    have hmx : ((max (B.hi - B0.hi) (B0.lo - B.lo) : ℤ) : ℝ) ≤
        par.Hexc * (par.a (k + 1) : ℝ) ^ par.p := by
      rcases max_choice (B.hi - B0.hi) (B0.lo - B.lo) with h1 | h1
      · rw [h1]; exact hER
      · rw [h1]; exact hEL
    have h2 : (U.iv.gap w.iv : ℝ) ≤ ((B0.len : ℤ) : ℝ) +
        ((max (B.hi - B0.hi) (B0.lo - B.lo) : ℤ) : ℝ) := by exact_mod_cast hgZ
    rw [Int.cast_natCast] at h2
    have hGa : par.G * (par.a (k + 1) : ℝ) ≤ par.G * (par.a (k + 1) : ℝ) ^ par.p :=
      mul_le_mul_of_nonneg_left hap hG.le
    have hexp : (par.G + par.Hexc + 2) * (par.a (k + 1) : ℝ) ^ par.p =
        par.G * (par.a (k + 1) : ℝ) ^ par.p + par.Hexc * (par.a (k + 1) : ℝ) ^ par.p +
          2 * (par.a (k + 1) : ℝ) ^ par.p := by ring
    linarith
  · have hb := par.hi_ratio k
    have hqp := qp_pos par
    have hw1 : (par.a k : ℝ) < U.mass := by exact_mod_cast hWF.w U hU
    rw [div_lt_iff₀ hqp, mul_comm]
    exact hb.trans_lt (mul_lt_mul_of_pos_left hw1 hqp)
  · have hb := par.hi_ratio k
    have hqp := qp_pos par
    have hw1 : (par.a k : ℝ) < (R.waitOf w.iv).mass := by exact_mod_cast hWF.w _ hwo
    rw [div_lt_iff₀ hqp, mul_comm]
    exact hb.trans_lt (mul_lt_mul_of_pos_left hw1 hqp)

end PP.A5b
