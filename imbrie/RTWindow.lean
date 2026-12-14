import imbrie.RTBox
import imbrie.PZT2g

/-! # RT · decision T, milestones M2 and M3: the window at radius zero, hard sites, shells

* **M2, the zero-radius convention** (W4ʰ: `f_0(x) := 1/x` for `x ≠ 0` if `r_Q = 0`). `PX.fW χ δ`
  (`PXWeak.lean`) is `x ↦ x⁻¹` at `δ = 0` and `χ.fδ δ` otherwise (`Cutoff.fδ` itself is not
  changed). `fW_of_ne`: off zero it is `fδ`, so on every positive window the two agree. `winG`,
  `fdW`: the window and the rule's `f_δ` of a record; `withRq`: `P` with `rq := rqW` (M4), at
  which `Weak.win`, `Weak.fd`, `Weak.A` are `winG`, `fdW`, `AdW` by definition.
* **M2, a hard site bounds the radius**: a hard site `|Γ_{o+x}| ≥ τ_0` in the physical booking of a
  record lies in its box read from the partition (`rqW_ge_of_hard`); hence the window is
  `≥ τ_0 ε^{κ p_g} > 0` (`window_ge_of_hard`, `window_pos_of_hard`). `HardBooked` names the
  hypothesis "every record of the ordinary ledger has a hard site in its physical booking"; it is
  **not** a theorem about the run in Lean (`RT_log.md` §2: no Lean object records which letters a
  record carries, and the gate's hard site lies in `Q_B`, which gives nothing at the first regular
  clock).
* **M3, the shell estimate** from `PZ.T2g_general`: for `0 < b ≤ 1` and `b ≤ δ`,
  `‖A_t(δ)‖ ≤ K_sh(χ) b^{−3} ‖g^off‖ ∏ ‖C‖` (`T2g_window`). -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace PX.RT

open MBL ImbrieModel PX.PW PX.RS PX.RP
open Birth.Stage (Cutoff)

/-! ## §1 The window function at radius zero (M2) -/

/-! The rule's `f_δ` is `PX.fW` (`PXWeak.lean`, moved there by M4): `χ(x/δ)/x` for `δ ≠ 0`, and
`f_0(x) = 1/x` (`x⁻¹`; Lean's `0⁻¹ = 0` at `x = 0`, where W4ʰ specifies nothing). On the window
`δ = r_Q ε^{κ n}` with `ε > 0`, `δ = 0` iff `r_Q = 0`. -/

section Win
variable (bp : BoxPar) (P : Params)

/-- **The window of W4ʰ read from the partition**: `δ_g = rq · ε^{κ p_g}`. -/
def winG (ω : Disorder) (o : ℤ) {L : ℕ} (X : State L) (i : X.ord.idx) : ℝ :=
  rqW bp P ω o L X.part (X.ord.entry i).book X.k * P.δ (X.ord.entry i).grade

/-- **The rule's `f_δ` of a record** (the function the radius-scaled pass uses). -/
def fdW (ω : Disorder) (o : ℤ) {L : ℕ} (X : State L) (i : X.ord.idx) : ℝ → ℝ :=
  fW P.χ (winG bp P ω o X i)

/-- **The rule's parameters for a sample and an origin** (M4): `P` with the radius field `rqW`. -/
def withRq (ω : Disorder) (o : ℤ) : Params := { P with rq := rqW bp P ω o }

/-- **M4 + M1**: on a coherent register and state, the window of the shared pass at `withRq` is
the rule's `thrG = r_{Q_g} ε^{κ p_g}`, for every record. -/
theorem win_withRq_eq_thrG {bp P} {L : ℕ} {ω : Disorder} {o : ℤ} {par : PP.RegParams}
    {Y : GState L} {R : PP.Reg} (h : RInv par Y R) (i : Y.st.ord.idx) :
    Weak.win (withRq bp P ω o) Y.st i = thrG bp P ω o R Y.st i :=
  RInv.rqW_mul_eq_thrG h i

end Win

/-! ## §2 A hard site in the booking bounds the radius (M2) -/

/-- A site of `Λ` inside the context lies in the box. -/
theorem mem_boxOf_sites {o : ℤ} {L : ℕ} {J : PP.Iv} (r : ℕ) {y : ℤ} (h1 : J.lo ≤ y) (h2 : y ≤ J.hi)
    (h3 : 0 ≤ y) (h4 : y ≤ (L : ℤ) - 1) : o + y ∈ (boxOf o L J r).sites := by
  have hJ := J.le
  unfold boxOf absIv Birth.Geometry.Ival.clip Birth.Geometry.Ival.pad Birth.Geometry.Ival.ofEnds
    Birth.Geometry.Ival.sites
  simp only [Birth.Geometry.Ival.hi, Finset.mem_Icc]
  push_cast
  omega

theorem ivOf_mem {L : ℕ} {S : Finset (Fin L)} {x : Fin L} (hx : x ∈ S) :
    (ivOf S).lo ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ (ivOf S).hi := by
  have hS : S.Nonempty := ⟨x, hx⟩
  unfold ivOf
  split_ifs
  simp only
  have h1 := Fin.le_def.1 (S.min'_le x hx)
  have h2 := Fin.le_def.1 (S.le_max' x hx)
  omega

/-- A site of the physical booking lies in the box of the context `preimage cells (ivOf …) d`,
for any list of cells and any padding. -/
theorem mem_box_of_mem_phys {o : ℤ} {L : ℕ} (cells : List PP.Iv) (d r : ℕ) (S : Finset (Fin L))
    {x : Fin L} (hx : x ∈ S) :
    o + (x.val : ℤ) ∈ (boxOf o L (PP.preimage cells (ivOf S) d) r).sites := by
  obtain ⟨h1, h2⟩ := ivOf_mem hx
  have a1 := preimage_lo_le cells (ivOf S) d
  have a2 := le_preimage_hi cells (ivOf S) d
  have := x.isLt
  exact mem_boxOf_sites r (by omega) (by omega) (by omega) (by omega)

section Hard
variable {bp : BoxPar} {P : Params}

/-- **A hard site in the booking bounds the radius read from the partition.** -/
theorem rqW_ge_of_hard {ω : Disorder} {o : ℤ} {L : ℕ} {Q : Partition L} {book : Finset (Fin Q.n)}
    {k : ℕ} {τ0 : ℝ} (hτ : 0 ≤ τ0) {x : Fin L} (hx : x ∈ Q.phys book)
    (h : τ0 ≤ |transverse ω (o + x.val)|) : τ0 ≤ rqW bp P ω o L Q book k :=
  radius_ge_of_hard hτ (mem_box_of_mem_phys _ _ _ _ hx) h

/-- **The hypothesis that the run does not yet supply in Lean**: every record of the ordinary
ledger (the records the weak pass selects from) has a hard site in its physical booking. -/
def HardBooked (τ0 : ℝ) (ω : Disorder) (o : ℤ) {L : ℕ} (X : State L) : Prop :=
  ∀ i : X.ord.idx, ∃ x ∈ X.part.phys (X.ord.entry i).book, τ0 ≤ |transverse ω (o + x.val)|

theorem window_ge_of_hard {ω : Disorder} {o : ℤ} {L : ℕ} {X : State L} {τ0 : ℝ} (hτ : 0 ≤ τ0)
    (hP : 0 < P.ε) (hH : HardBooked τ0 ω o X) (i : X.ord.idx) :
    τ0 * P.δ (X.ord.entry i).grade ≤ winG bp P ω o X i := by
  obtain ⟨x, hx, hh⟩ := hH i
  have hδ : 0 ≤ P.δ (X.ord.entry i).grade := (Real.rpow_pos_of_pos hP _).le
  exact mul_le_mul_of_nonneg_right (rqW_ge_of_hard hτ hx hh) hδ

/-- **M2**: on a record with a hard site, `r_{Q_g} ≥ τ_0 > 0`, the window is positive and the
rule's `f_δ` is Lean's `fδ` of the window. -/
theorem window_pos_of_hard {ω : Disorder} {o : ℤ} {L : ℕ} {X : State L} {τ0 : ℝ} (hτ : 0 < τ0)
    (hP : 0 < P.ε) (hH : HardBooked τ0 ω o X) (i : X.ord.idx) :
    τ0 ≤ rqW bp P ω o L X.part (X.ord.entry i).book X.k ∧ 0 < winG bp P ω o X i ∧
      fdW bp P ω o X i = P.χ.fδ (winG bp P ω o X i) := by
  obtain ⟨x, hx, hh⟩ := hH i
  have hr := rqW_ge_of_hard (bp := bp) (P := P) (k := X.k) hτ.le hx hh
  have hδ : 0 < P.δ (X.ord.entry i).grade := Real.rpow_pos_of_pos hP _
  have hw : 0 < winG bp P ω o X i := mul_pos (lt_of_lt_of_le hτ hr) hδ
  exact ⟨hr, hw, fW_of_ne _ hw.ne'⟩

end Hard

/-! ## §3 The shell estimate on a window bounded below (M3) -/

/-- The shell operator of `PZ.Ad` with the rule's `f_δ` (`fW`). -/
def AdW {L : ℕ} (χ : Cutoff) (δ : ℝ) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx) : Op L :=
  antisym (Transfer.pull X.part
    (t.pv (Weak.frame X i) (fW χ δ) (Transfer.lift X.part (Weak.goff X i))))

theorem AdW_eq_Ad {L : ℕ} (χ : Cutoff) {δ : ℝ} (hδ : δ ≠ 0) (X : State L) (i : X.ord.idx)
    (t : ShellIx X.aIdx) : AdW χ δ X i t = PZ.Ad χ δ X i t := by
  unfold AdW PZ.Ad; rw [fW_of_ne χ hδ]

/-- **M3, (T2g) on a window bounded below**: for `0 < b ≤ 1` and `b ≤ δ`, every shell is bounded
with the factor `b^{−3}` (`δ^{−m} ≤ b^{−m} ≤ b^{−3}`, `1 ≤ m ≤ 3`). -/
theorem T2g_window {L : ℕ} (χ : Cutoff) (X : State L) (i : X.ord.idx) (t : ShellIx X.aIdx)
    {δ b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hbδ : b ≤ δ) :
    ‖AdW χ δ X i t‖ ≤
      PZ.Ksh χ * (b⁻¹) ^ 3 * ‖Weak.goff X i‖ * (t.conns.map fun j => ‖(X.atom j).op‖).prod := by
  have hδ : 0 < δ := lt_of_lt_of_le hb hbδ
  rw [AdW_eq_Ad χ hδ.ne']
  refine (PZ.T2g_general χ X i hδ t).trans ?_
  have hinv : δ⁻¹ ≤ b⁻¹ := inv_anti₀ hb hbδ
  have hb1' : 1 ≤ b⁻¹ := one_le_inv₀ hb |>.mpr hb1
  have hpow : (δ⁻¹) ^ (PZ.ShellIx.res t) ≤ (b⁻¹) ^ 3 :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hinv _).trans
      (pow_le_pow_right₀ hb1' (PZ.ShellIx.res_le_three t))
  have hprod_nn : 0 ≤ (t.conns.map fun j => ‖(X.atom j).op‖).prod :=
    List.prod_nonneg (by intro r hr; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (PZ.Ksh_nonneg χ))
      (norm_nonneg _)) hprod_nn

end PX.RT
