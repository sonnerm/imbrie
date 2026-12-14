import imbrie.PZFourier
import imbrie.PXRunParams
import imbrie.PYCrowdInstance

/-! # PZ · Crowded Shell Connector Helpers, `(C-crowd)`, and Calibrated `P2 χ`

1. **Connector helpers and `(C-crowd)`**:
   `mem_conn_of_mem_shells`, `isPos_of_mem_conn`, `pos_atom_bounds`, `prod_conn_norm_le`,
   `one_le_a`, `grade_add_conn_sum_le`, and `CCrowd P`
   (`3 + 3 * P.κ ≤ (P.B - 1) * (1 - P.β)`, `P.ε ≤ P.δaux`, `2 * P.ε ^ 2 ≤ 1`).

2. **Calibrated parameter family `P2 χ`**:
   `Ksh2`, `Kb2`, `θ2`, `C2`, `K2`, `Ci2`, `ε2`, and `P2 χ` (setting `Ksh := max 1 (Ksh χ)`
   and `B := 13`, with `θ2_pos`, `θ2_le_θ0`, `Ci2_ge`, `ε2_pos`, `ε2_le_θ2`).
-/

noncomputable section

open scoped Classical Matrix.Norms.L2Operator

namespace PZ

open ImbrieModel Birth.Stage

/-! ## 1. Connector bounds and `(C-crowd)` -/

/-- Every connector listed in `t.conns` of an admissible shell `t ∈ PX.Weak.shells X i` belongs to
`PX.Weak.conn X i`. -/
theorem mem_conn_of_mem_shells {L : ℕ} (X : PX.State L) (i : X.ord.idx)
    {t : PX.ShellIx X.aIdx} (ht : t ∈ PX.Weak.shells X i)
    {j : X.aIdx} (hj : j ∈ t.conns) :
    j ∈ PX.Weak.conn X i := by
  unfold PX.Weak.shells PX.ShellIx.admissible at ht
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product] at ht
  rcases ht with (((((rfl | ⟨⟨l, j'⟩, ⟨⟨_, hj'⟩, _⟩, rfl⟩) |
    ⟨⟨r, j'⟩, ⟨⟨_, hj'⟩, _⟩, rfl⟩) |
    ⟨⟨l, r, j'⟩, ⟨⟨_, _, hj'⟩, _⟩, rfl⟩) |
    ⟨⟨l, r, j', k'⟩, ⟨⟨_, _, hj', hk'⟩, _⟩, rfl⟩) |
    ⟨⟨l, r, j', k'⟩, ⟨⟨_, _, hj', hk'⟩, _⟩, rfl⟩)
  · simp [PX.ShellIx.conns] at hj
  · simp [PX.ShellIx.conns] at hj; subst hj; exact hj'
  · simp [PX.ShellIx.conns] at hj; subst hj; exact hj'
  · simp [PX.ShellIx.conns] at hj; subst hj; exact hj'
  · simp [PX.ShellIx.conns] at hj; rcases hj with rfl | rfl <;> assumption
  · simp [PX.ShellIx.conns] at hj; rcases hj with rfl | rfl <;> assumption

/-- Every connector in `PX.Weak.conn X i` is a positive atom. -/
theorem isPos_of_mem_conn {L : ℕ} (X : PX.State L) (i : X.ord.idx)
    {j : X.aIdx} (hj : j ∈ PX.Weak.conn X i) :
    (X.atom j).IsPos := by
  unfold PX.Weak.conn PV.Frame.conn PX.State.posSet at hj
  exact (Finset.mem_filter.mp hj).2.1

/-- From `(J6)` and `0 < P.Γ`, a positive atom satisfies `‖op‖ ≤ weight * Γ ^ grade` and
`0 ≤ weight`, and under `(J4)` also `grade < P.a X.k`. -/
theorem pos_atom_bounds {L : ℕ} {P : PX.Params} {X : PX.State L}
    (hΓ : 0 < P.Γ) (h4 : PX.J4 P X) (h6 : PX.J6 P X)
    {j : X.aIdx} (hpos : (X.atom j).IsPos) :
    ‖(X.atom j).op‖ ≤ (X.atom j).weight * P.Γ ^ (X.atom j).grade ∧
      0 ≤ (X.atom j).weight ∧ (X.atom j).grade < P.a X.k := by
  obtain ⟨p, x, α, I0, hk⟩ := hpos
  have hnorm := h6.pos j p x α I0 hk
  have hp := h4.pos j p x α I0 hk
  have hg : (X.atom j).grade = p := by simp [PX.Atom.grade, hk]
  have hw : (X.atom j).weight = α := by simp [PX.Atom.weight, hk]
  rw [PX.Params.M, ← hg, ← hw] at hnorm
  have hw0 : 0 ≤ (X.atom j).weight :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hnorm) (pow_pos hΓ _)
  exact ⟨hnorm, hw0, hg ▸ hp⟩

/-- Product of connector norms vs. product of connector weights times `Γ ^ (sum of grades)`. -/
theorem prod_conn_norm_le {L : ℕ} {P : PX.Params} {X : PX.State L} (hΓ : 0 ≤ P.Γ)
    (cs : List X.aIdx)
    (hc : ∀ j ∈ cs, ‖(X.atom j).op‖ ≤ (X.atom j).weight * P.Γ ^ (X.atom j).grade ∧
      0 ≤ (X.atom j).weight) :
    (cs.map fun j => ‖(X.atom j).op‖).prod ≤
      (cs.map fun j => (X.atom j).weight).prod *
        P.Γ ^ (cs.map fun j => (X.atom j).grade).sum ∧
      0 ≤ (cs.map fun j => (X.atom j).weight).prod := by
  induction cs with
  | nil => simp
  | cons j js ih =>
    have hj := hc j List.mem_cons_self
    have hjs := ih (fun k hk => hc k (List.mem_cons_of_mem j hk))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨?_, mul_nonneg hj.2 hjs.2⟩
    calc ‖(X.atom j).op‖ * (js.map fun k => ‖(X.atom k).op‖).prod
        ≤ ((X.atom j).weight * P.Γ ^ (X.atom j).grade) *
            ((js.map fun k => (X.atom k).weight).prod *
              P.Γ ^ (js.map fun k => (X.atom k).grade).sum) :=
          mul_le_mul hj.1 hjs.1
            (List.prod_nonneg (by
              intro r hr; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg _))
            (mul_nonneg hj.2 (pow_nonneg hΓ _))
      _ = ((X.atom j).weight * (js.map fun k => (X.atom k).weight).prod) *
            P.Γ ^ ((X.atom j).grade + (js.map fun k => (X.atom k).grade).sum) := by
          rw [pow_add]; ring

/-- Under `P.Valid`, `1 ≤ P.a k` for all `k`. -/
theorem one_le_a {P : PX.Params} (hP : P.Valid) (k : ℕ) : 1 ≤ P.a k := by
  have h0 := hP.one_le_a0
  have h := hP.a_mono.monotone (Nat.zero_le k)
  omega

/-- Under `(J4)` and `P.Valid`, any shell `t ∈ PX.Weak.shells X i` has connector grade sum
`d ≤ 2 * (n - 1)`, so `n + d ≤ 3 * n - 2`. -/
theorem grade_add_conn_sum_le {L : ℕ} {P : PX.Params} {X : PX.State L}
    (hP : P.Valid) (h4 : PX.J4 P X) (i : X.ord.idx)
    {t : PX.ShellIx X.aIdx} (ht : t ∈ PX.Weak.shells X i) :
    ((X.ord.entry i).grade : ℝ) + ((t.conns.map fun j => (X.atom j).grade).sum : ℕ) ≤
      3 * ((X.ord.entry i).grade : ℝ) - 2 := by
  set n := (X.ord.entry i).grade
  have ha : P.a X.k ≤ n := h4.ord i
  have hn1 : 1 ≤ n := (one_le_a hP X.k).trans ha
  have hlt : ∀ j ∈ t.conns, (X.atom j).grade < n := by
    intro j hj
    have hpos := isPos_of_mem_conn X i (mem_conn_of_mem_shells X i ht hj)
    obtain ⟨p, x, α, I0, hk⟩ := hpos
    have hp := h4.pos j p x α I0 hk
    have hg : (X.atom j).grade = p := by simp [PX.Atom.grade, hk]
    omega
  have hd_nat : (t.conns.map fun j => (X.atom j).grade).sum ≤ 2 * (n - 1) := by
    cases t with
    | base => simp [PX.ShellIx.conns]
    | oneL l j =>
      have := hlt j (by simp [PX.ShellIx.conns])
      simp only [PX.ShellIx.conns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    | oneR r j =>
      have := hlt j (by simp [PX.ShellIx.conns])
      simp only [PX.ShellIx.conns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    | mixD l r j =>
      have := hlt j (by simp [PX.ShellIx.conns])
      simp only [PX.ShellIx.conns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    | mixBC l r j k =>
      have hj := hlt j (by simp [PX.ShellIx.conns])
      have hk := hlt k (by simp [PX.ShellIx.conns])
      simp only [PX.ShellIx.conns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    | mixBE l r j k =>
      have hj := hlt j (by simp [PX.ShellIx.conns])
      have hk := hlt k (by simp [PX.ShellIx.conns])
      simp only [PX.ShellIx.conns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  have hd_real : (((t.conns.map fun j => (X.atom j).grade).sum : ℕ) : ℝ) ≤
      2 * ((n : ℝ) - 1) := by
    have h1 : (((t.conns.map fun j => (X.atom j).grade).sum : ℕ) : ℝ) ≤
        ((2 * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hd_nat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn1, Nat.cast_one] at h1
    exact h1
  linarith

/-- Crowded margin condition `(C-crowd)` from `PX_spec_crowding.md` 2.6. -/
def CCrowd (P : PX.Params) : Prop :=
  3 + 3 * P.κ ≤ (P.B - 1) * (1 - P.β) ∧ P.ε ≤ P.δaux ∧ 2 * P.ε ^ 2 ≤ 1

/-! ## 2. Calibrated family `P2 χ` -/

/-- Calibrated shell constant `max 1 (Ksh χ)`. -/
def Ksh2 (χ : Cutoff) : ℝ := max 1 (Ksh χ)

theorem one_le_Ksh2 (χ : Cutoff) : 1 ≤ Ksh2 χ := le_max_left 1 _

/-- Base counting constants with calibrated `Ksh2 χ`. -/
def Kb2 (χ : Cutoff) : PX.Count.Consts := ⟨3, 3, 27, Ksh2 χ, 0⟩

/-- Calibrated `θ2 χ ≤ min (10^{-12}) (theta0 (Kb2 χ))`, shrinking inversely with `Ksh2 χ` so that
`(C-res)` (`Yc * sig5 ≤ 1/2`) holds for arbitrary `χ`. -/
def θ2 (χ : Cutoff) : ℝ := min PX.RunInst.θ0 (PX.Count.theta0 (Kb2 χ))

theorem θ2_pos (χ : Cutoff) : 0 < θ2 χ := by
  unfold θ2 PX.Count.theta0 Kb2
  refine lt_min PX.RunInst.θ0_pos ?_
  have := one_le_Ksh2 χ
  positivity

theorem θ2_le_θ0 (χ : Cutoff) : θ2 χ ≤ PX.RunInst.θ0 := min_le_left _ _

/-- Calibrated residual constant closing both 6.42 and `(C-lo)`. -/
def C2 (χ : Cutoff) : ℝ :=
  max (PX.Count.CresOf (Kb2 χ) (θ2 χ))
    (AHMultiplier.cost (AHMultiplier.residualBump χ) / 16)

/-- Counting constants for `P2 χ`. -/
def K2 (χ : Cutoff) : PX.Count.Consts := ⟨3, 3, 27, Ksh2 χ, C2 χ⟩

/-- Calibrated inventory exponent. -/
def Ci2 (χ : Cutoff) : ℝ := PX.Count.Cinvt ((K2 χ).crowd 2)

theorem Ci2_ge (χ : Cutoff) : 15 ≤ Ci2 χ := le_max_left _ _

/-- Calibrated coupling base `ε2 χ`. -/
def ε2 (χ : Cutoff) : ℝ := θ2 χ * Real.exp (-(Ci2 χ * PX.Count.Lam PX.CrowdInst.ash1))

theorem ε2_pos (χ : Cutoff) : 0 < ε2 χ := by
  unfold ε2; have := θ2_pos χ; positivity

theorem ε2_le_θ2 (χ : Cutoff) : ε2 χ ≤ θ2 χ := by
  unfold ε2
  have hexp : Real.exp (-(Ci2 χ * PX.Count.Lam PX.CrowdInst.ash1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [Ci2_ge χ]) PX.CrowdInst.Lam_nonneg)
  calc θ2 χ * Real.exp (-(Ci2 χ * PX.Count.Lam PX.CrowdInst.ash1))
      ≤ θ2 χ * 1 := mul_le_mul_of_nonneg_left hexp (θ2_pos χ).le
    _ = θ2 χ := mul_one _

/-- **Calibrated parameter set `P2 χ`**: sets `Ksh := max 1 (Ksh χ)` and `B := 13` (so
`(B - 1)(1 - β) = 6 = 3 + 3κ` at `β = 1/2, κ = 1`), and adjusts `θ2 χ` so that `Valid`, `Compat`,
`Small`, `CCrowd`, and `Ksh χ ≤ (P2 χ).Ksh` all hold simultaneously. -/
def P2 (χ : Cutoff) : PX.Params where
  s := 3
  a := PX.CrowdInst.a1
  Cph := 3
  χ := χ
  Ksh := Ksh2 χ
  Cres := C2 χ
  Cref := 3 + PX.Count.cplus (K2 χ) (θ2 χ) + C2 χ * PX.Count.sig5 (θ2 χ)
  Cinvt := Ci2 χ
  κ := 1
  B := 13
  ε := ε2 χ
  β := 1 / 2
  kc := 2
  δaux := ε2 χ

end PZ
