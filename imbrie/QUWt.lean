import imbrie.QPBXWO
import imbrie.QUBxSize
import imbrie.QXFinal3
import imbrie.QPRun
import imbrie.QPT2Cover

/-! # QUWt · run-level inputs of WEIGHT (BX Theorem B) at the family `F3`

Round QA against upstream (2026-12-07), assignment of 16:35, prefix `QUWt`. Log: `imbrie/QU_WT_log.md`.
Work order: `BX_workorder.md` §2.8 (WEIGHT), `BX_design2.md` §4 (risk 7).
Only facts about the RUN; the per-term bound (TERMS/REC) is upstream's and stays a hypothesis.

* **(1) Windows at erased copies (risk 7).** `window_run`: at every clock `t` and every record `g` of
  the canonical run, `0 < win(g)` and `τ₀ ε^{κ p_g} ≤ win(g)` (`RT.window_ge_of_hard` with
  `FC.hardInv_runY`; hypotheses `P.Valid`, `τ₀ > 0`, `ε > 0` only, every sample); `window_F3`,
  `window_F3g`.
* **(2) Leaf majorants.** `ginv_runAt`, `wf_runAt` (`RP.ruleRunS_inv` from `startY`), `leafMaj_run`,
  `leafMaj_F3`, `leafMaj_F3g`: J6 (ordinary and pending records `‖F‖ ≤ α Γ^p`, connectors
  `‖C‖ ≤ α Γ^p`, tables `‖F_τ‖ ≤ ρ_τ`), J9 (atoms diagonal), J2 (atoms supported on their bookings),
  at every clock.
* **(3) Counts.** `tsum_F3`, `tsum_F3g`: `T = Σ_{ℓ<b} 1/a′_ℓ ≤ 1/8` uniformly; `size_F3`, `size_F3g`:
  colleagues `≤ n/8`, leaves + words + colleagues + connector slots `≤ (3/2) n`; `grade_ge_F3`,
  `grade_ge_F3g` (`n ≥ 40`).
* **(4) Kept rows & constants.** `rowF_nonneg`, `rowF_le_keptFactor` (`rowF δ F ≤ max(1, |F|⁻¹)` for
  `F ≠ 0`), `hV_F3`, `hCbx_F3` (constant rows at `cBX q`, `e₀ ≤ 32`, `d₀ + e₀ ≤ 120`,
  `log K, log C_χ ≤ 10^5`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX PX.PW QPRun QPT2Cover

namespace QUWt

/-! ## 0. The family `F3`: the floors, and `T = Σ 1/a′_ℓ ≤ 1/8` -/

section Family
variable (P : DisorderLaw) (q : QXFinal3.Par)

theorem F3_ashell (γ : ℝ) (ω : Disorder) (k : ℕ) :
    ((QXFinal3.F3 P q).Pr γ ω).ashell k = QPConstEx.ashT k := by
  show (QPConstEx.PT (QPConstEx.epsOf γ)).ashell k = _
  exact QPConstEx.PT_ashell _ k

theorem inv_ashT_le (k : ℕ) :
    1 / (QPConstEx.ashT k : ℝ) ≤ 20 / (19 * 22) * (10 / 17 : ℝ) ^ k := by
  have h1 := QPConstEx.ashT_ge k
  have h2 := QPConstEx.aT_ge_pow k
  have hp : (0 : ℝ) < (17 / 10 : ℝ) ^ k := by positivity
  have hpos : (0 : ℝ) < 19 / 20 * (22 * (17 / 10 : ℝ) ^ k) := by positivity
  have hle : 19 / 20 * (22 * (17 / 10 : ℝ) ^ k) ≤ QPConstEx.ashT k := by linarith
  calc 1 / (QPConstEx.ashT k : ℝ) ≤ 1 / (19 / 20 * (22 * (17 / 10 : ℝ) ^ k)) :=
        one_div_le_one_div_of_le hpos hle
    _ = 20 / (19 * 22) * (10 / 17 : ℝ) ^ k := by
        rw [show (10 / 17 : ℝ) = (17 / 10)⁻¹ by norm_num, inv_pow]
        field_simp

/-- **`T = Σ_{ℓ < b} 1/a′_ℓ ≤ 1/8` at `F3`, uniformly in `b`, `γ`, `ω`.** -/
theorem tsum_F3 (γ : ℝ) (ω : Disorder) (b : ℕ) :
    QUBxSize.Tsum ((QXFinal3.F3 P q).Pr γ ω).ashell b ≤ 1 / 8 := by
  unfold QUBxSize.Tsum
  have hterm : ∀ ℓ ∈ Finset.range b, 1 / ((((QXFinal3.F3 P q).Pr γ ω).ashell ℓ : ℕ) : ℝ) ≤
      20 / (19 * 22) * (10 / 17 : ℝ) ^ ℓ := fun ℓ _ => by
    rw [F3_ashell]; exact inv_ashT_le ℓ
  have hg : ∑ ℓ ∈ Finset.range b, (10 / 17 : ℝ) ^ ℓ ≤ (10 / 17 : ℝ) ^ 0 / (1 - 10 / 17) := by
    rw [Finset.range_eq_Ico]
    exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
  calc ∑ ℓ ∈ Finset.range b, 1 / ((((QXFinal3.F3 P q).Pr γ ω).ashell ℓ : ℕ) : ℝ)
      ≤ ∑ ℓ ∈ Finset.range b, 20 / (19 * 22) * (10 / 17 : ℝ) ^ ℓ := Finset.sum_le_sum hterm
    _ = 20 / (19 * 22) * ∑ ℓ ∈ Finset.range b, (10 / 17 : ℝ) ^ ℓ := by rw [Finset.mul_sum]
    _ ≤ 20 / (19 * 22) * ((10 / 17 : ℝ) ^ 0 / (1 - 10 / 17)) :=
        mul_le_mul_of_nonneg_left hg (by norm_num)
    _ ≤ 1 / 8 := by norm_num

end Family

/-! ## 1. Windows at erased copies (risk 7): `win ≥ τ₀ ε^{κ p_g} > 0` at every clock -/

section Windows
variable {F : RuleFam} {γ : ℝ}

/-- **The window of every record of the run, at every clock** (`RT.window_ge_of_hard` with
`FC.hardInv_runY`): positive and at least `τ₀ ε^{κ p_g}`. Hypotheses: `P.Valid`, `τ₀ > 0`, `ε > 0`
(no unit box, no register condition: `HardInv` holds along the run from `startY` for every sample). -/
theorem window_run (hP : (F.P γ).Valid) (hτ : 0 < (F.n γ).τ0) (hε : 0 < (F.P γ).ε) (ω : Disorder)
    (L t : ℕ) (g : (St F γ ω L t).ord.idx) :
    0 < Weak.win (F.Pr γ ω) (St F γ ω L t) g ∧
      (F.n γ).τ0 * (F.P γ).ε ^ ((F.P γ).κ * (((St F γ ω L t).ord.entry g).grade : ℝ)) ≤
        Weak.win (F.Pr γ ω) (St F γ ω L t) g := by
  have hH : SH.HardInv (F.n γ).τ0 ω 0 (F.runAt γ ω L t).1 :=
    FC.hardInv_runY (F.plus L) (F.D L) (F.gate γ ω L) (SH.withRq_valid F.bp hP) t
  exact ⟨(RT.window_pos_of_hard (bp := F.bp) (P := F.P γ) hτ hε hH.ord g).2.1,
    RT.window_ge_of_hard (bp := F.bp) (P := F.P γ) hτ.le hε hH.ord g⟩

end Windows

section WindowsF3
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- `window_run` at `F3` on the range. -/
theorem window_F3 (hγ : (QXFinal3.F3 P q).InRange γ) (ω : Disorder) (L t : ℕ)
    (g : (St (QXFinal3.F3 P q) γ ω L t).ord.idx) :
    0 < Weak.win ((QXFinal3.F3 P q).Pr γ ω) (St (QXFinal3.F3 P q) γ ω L t) g ∧
      ((QXFinal3.F3 P q).n γ).τ0 *
          ((QXFinal3.F3 P q).P γ).ε ^ (((QXFinal3.F3 P q).P γ).κ *
            (((St (QXFinal3.F3 P q) γ ω L t).ord.entry g).grade : ℝ)) ≤
        Weak.win ((QXFinal3.F3 P q).Pr γ ω) (St (QXFinal3.F3 P q) γ ω L t) g :=
  window_run (QXFinal.legal_X _ hγ).valid (QPConstEx.τT_pos _) (QXFinal.eps_X hγ).1 ω L t g

end WindowsF3

/-! ## 2. Leaf majorants: the J-invariants of `WellFormed` along the run -/

section Leaves
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- `GInv` at every clock of the canonical run (`RP.ruleRunS_inv` from `startY`). -/
theorem ginv_runAt (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L t : ℕ) : GInv (F.Pr γ ω) ω 0 (F.runAt γ ω L t).1 := by
  have hH := SJ.withRq_hyp F.bp (F.P γ) ω 0 (h.hypY hω).hyp
  exact (RP.ruleRunS_inv (F.D L) (F.gate γ ω L) θ0 K hH.valid
    (SJ.withRq_small F.bp (F.P γ) ω 0 h.small_θ) (SJ.withRq_compat F.bp (F.P γ) ω 0 h.compat) hω
    hH.sched (FC.startY_inv_withRq_of h F.bp hω 0 L (F.plus L)) t).2.1

/-- `WellFormed` at every clock of the canonical run. -/
theorem wf_runAt (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L t : ℕ) : WellFormed (F.Pr γ ω) ω 0 (St F γ ω L t) :=
  (ginv_runAt h hω L t).wf

/-- **The leaf majorants of the run at every clock** (J6, J9, J2): ordinary and pending records
`‖F‖ ≤ α Γ^p`, positive atoms (connectors) `‖C‖ ≤ α Γ^p`, tables `‖F_τ‖ ≤ ρ_τ`; every atom is
diagonal and supported on its booking. -/
theorem leafMaj_run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L t : ℕ) :
    (∀ i, ‖((St F γ ω L t).ord.entry i).op‖ ≤
      (F.P γ).M ((St F γ ω L t).ord.entry i).weight ((St F γ ω L t).ord.entry i).grade) ∧
    (∀ q, ‖((St F γ ω L t).pend.entry q).op‖ ≤
      (F.P γ).M ((St F γ ω L t).pend.entry q).weight ((St F γ ω L t).pend.entry q).grade) ∧
    (∀ j p x α I0, ((St F γ ω L t).atom j).kind = .pos p x α I0 →
      ‖((St F γ ω L t).atom j).op‖ ≤ (F.P γ).M α p) ∧
    (∀ j Kc ρ, ((St F γ ω L t).atom j).kind = .table Kc ρ → ‖((St F γ ω L t).atom j).op‖ ≤ ρ) ∧
    (∀ j, ((St F γ ω L t).atom j).op.IsDiag) ∧
    (∀ j, MFI.SupportedOn ((St F γ ω L t).part.phys ((St F γ ω L t).atom j).book)
      ((St F γ ω L t).atom j).op) := by
  have hX := wf_runAt h hω L t
  exact ⟨hX.j6.ord, hX.j6.pend, hX.j6.pos, hX.j6.table, hX.j9.diag,
    fun j => ShellA.atom_supported hX j⟩

end Leaves

section LeavesF3
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- `leafMaj_run` at `F3` on the range and the unit box. -/
theorem leafMaj_F3 (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω)
    (L t : ℕ) :
    (∀ i, ‖((St (QXFinal3.F3 P q) γ ω L t).ord.entry i).op‖ ≤
      ((QXFinal3.F3 P q).P γ).M ((St (QXFinal3.F3 P q) γ ω L t).ord.entry i).weight
        ((St (QXFinal3.F3 P q) γ ω L t).ord.entry i).grade) ∧
    (∀ q', ‖((St (QXFinal3.F3 P q) γ ω L t).pend.entry q').op‖ ≤
      ((QXFinal3.F3 P q).P γ).M ((St (QXFinal3.F3 P q) γ ω L t).pend.entry q').weight
        ((St (QXFinal3.F3 P q) γ ω L t).pend.entry q').grade) ∧
    (∀ j p x α I0, ((St (QXFinal3.F3 P q) γ ω L t).atom j).kind = .pos p x α I0 →
      ‖((St (QXFinal3.F3 P q) γ ω L t).atom j).op‖ ≤ ((QXFinal3.F3 P q).P γ).M α p) ∧
    (∀ j Kc ρ, ((St (QXFinal3.F3 P q) γ ω L t).atom j).kind = .table Kc ρ →
      ‖((St (QXFinal3.F3 P q) γ ω L t).atom j).op‖ ≤ ρ) ∧
    (∀ j, ((St (QXFinal3.F3 P q) γ ω L t).atom j).op.IsDiag) ∧
    (∀ j, MFI.SupportedOn
      ((St (QXFinal3.F3 P q) γ ω L t).part.phys ((St (QXFinal3.F3 P q) γ ω L t).atom j).book)
      ((St (QXFinal3.F3 P q) γ ω L t).atom j).op) :=
  leafMaj_run (QXFinal.legal_X _ hγ) hω L t

end LeavesF3

/-! ## 3. Node and copy counts from the size of the actual tree -/

section Counts
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- **The actual tree of every record at `F3`** (`QUBxSize.size_runTrees` with `T ≤ 1/8`): colleagues
`≤ n/8`, leaves + words + colleagues + connector slots `≤ (3/2) n`, `n` the record's grade. -/
theorem size_F3 (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω)
    (L j : ℕ) (i : ((QXFinal3.F3 P q).runAt γ ω L j).1.st.ord.idx) :
    (((QUBxTree.runTrees (QXFinal3.F3 P q) γ ω L j).ord i).gens : ℝ) ≤
        1 / 8 * (((QXFinal3.F3 P q).runAt γ ω L j).1.st.ord.entry i).grade ∧
      ((((QUBxTree.runTrees (QXFinal3.F3 P q) γ ω L j).ord i).leaves +
          ((QUBxTree.runTrees (QXFinal3.F3 P q) γ ω L j).ord i).words +
          ((QUBxTree.runTrees (QXFinal3.F3 P q) γ ω L j).ord i).gens +
          ((QUBxTree.runTrees (QXFinal3.F3 P q) γ ω L j).ord i).nconn : ℕ) : ℝ) ≤
        3 / 2 * (((QXFinal3.F3 P q).runAt γ ω L j).1.st.ord.entry i).grade := by
  obtain ⟨h1, h2⟩ := QUBxSize.size_runTrees (QXFinal.legal_X _ hγ) hω L j i
  have hT := tsum_F3 P q γ ω (j + 1)
  have hn : (0 : ℝ) ≤ (((QXFinal3.F3 P q).runAt γ ω L j).1.st.ord.entry i).grade := Nat.cast_nonneg _
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hT hn), h2.trans ?_⟩
  have : 1 + 4 * QUBxSize.Tsum ((QXFinal3.F3 P q).Pr γ ω).ashell (j + 1) ≤ 3 / 2 := by linarith
  exact mul_le_mul_of_nonneg_right this hn

/-- **Every ordinary record of the run at `F3` has grade `≥ a_{j+1} ≥ 40`** (J4 at clock `j + 1`). -/
theorem grade_ge_F3 (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω)
    (L j : ℕ) (i : ((QXFinal3.F3 P q).runAt γ ω L j).1.st.ord.idx) :
    (40 : ℝ) ≤ (((QXFinal3.F3 P q).runAt γ ω L j).1.st.ord.entry i).grade := by
  have hX := wf_runAt (QXFinal.legal_X _ hγ) hω L j
  have hk := (QPT2Cover.run_clock_accepted (QXFinal.legal_X _ hγ) hω L j).1
  have h4 := hX.j4.ord i
  rw [hk] at h4
  have h40 : 40 ≤ ((QXFinal3.F3 P q).Pr γ ω).a (j + 1) := QPConstEx.aT_ge j
  exact_mod_cast le_trans h40 h4

end Counts

/-! ## 4. The kept rows: `rowF ≤ max(1, |F|⁻¹)` -/

section Rows

/-- `rowF` is nonnegative. -/
theorem rowF_nonneg (δ x : ℝ) : 0 ≤ QPBXW.rowF δ x :=
  inv_nonneg.mpr ((abs_nonneg x).trans (le_max_left _ _))

/-- **A kept row, real form**: `rowF δ F ≤ max(1, |F|⁻¹)` for `F ≠ 0` (every `δ`). -/
theorem rowF_le_keptFactor {x : ℝ} (hx : x ≠ 0) (δ : ℝ) : QPBXW.rowF δ x ≤ max 1 |x|⁻¹ :=
  (inv_anti₀ (abs_pos.mpr hx) (le_max_left _ _)).trans (le_max_right _ _)

end Rows

/-! ## 5. Constant rows at `cBX q` -/

section Iface

/-- The constant row `V_c ≤ V` at `cBX q` (`V = 317/266`), for `e₀ ≤ 32`. -/
theorem hV_F3 (q : QXFinal3.Par) {e₀ : ℕ} (he₀ : (e₀ : ℝ) ≤ 32) :
    3 / 8 + (e₀ : ℝ) / 40 ≤ (QXFinal3.cBX q).V := by
  show _ ≤ QPConstEx.VT2
  unfold QPConstEx.VT2
  linarith

/-- The constant row `C_v log K + V_c log C_χ ≤ C_bx` at `cBX q`
(`C_bx = 10^6/2`), for `log K, log C_χ ≤ 10^5` and `d₀ + e₀ ≤ 120`. -/
theorem hCbx_F3 (q : QXFinal3.Par) {d₀ e₀ : ℕ} (hde : (d₀ : ℝ) + e₀ ≤ 120) {K Cχ : ℝ}
    (hK : Real.log K ≤ 10 ^ 5) (hχ : Real.log Cχ ≤ 10 ^ 5) (hK1 : 1 ≤ K) (hχ1 : 1 ≤ Cχ) :
    (3 / 2 + (d₀ : ℝ) / 40) * Real.log K + (3 / 8 + (e₀ : ℝ) / 40) * Real.log Cχ ≤
      (QXFinal3.cBX q).Cbx := by
  show _ ≤ QPConstEx.CT2 / 2
  unfold QPConstEx.CT2
  have _ := hK1
  have _ := hχ1
  have hd0 : (0 : ℝ) ≤ d₀ := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e₀ := Nat.cast_nonneg _
  have a1 : (3 / 2 + (d₀ : ℝ) / 40) * Real.log K ≤ (3 / 2 + (d₀ : ℝ) / 40) * 10 ^ 5 :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have a2 : (3 / 8 + (e₀ : ℝ) / 40) * Real.log Cχ ≤ (3 / 8 + (e₀ : ℝ) / 40) * 10 ^ 5 :=
    mul_le_mul_of_nonneg_left hχ (by positivity)
  linarith

end Iface

end QUWt

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QUWt
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : QXFinal3.Par)

theorem F3_ashellg (γ : ℝ) (ω : Disorder) (k : ℕ) :
    ((QXFinal3.F3g Crec P q).Pr γ ω).ashell k = QPConstEx.ashT k := by
  show (QPConstEx.PT (QPConstEx.epsOf γ)).ashell k = _
  exact QPConstEx.PT_ashell _ k

theorem tsum_F3g (γ : ℝ) (ω : Disorder) (b : ℕ) :
    QUBxSize.Tsum ((QXFinal3.F3g Crec P q).Pr γ ω).ashell b ≤ 1 / 8 := by
  unfold QUBxSize.Tsum
  have hterm : ∀ ℓ ∈ Finset.range b, 1 / ((((QXFinal3.F3g Crec P q).Pr γ ω).ashell ℓ : ℕ) : ℝ) ≤
      20 / (19 * 22) * (10 / 17 : ℝ) ^ ℓ := fun ℓ _ => by
    rw [F3_ashellg (Crec := Crec)]; exact inv_ashT_le ℓ
  have hg : ∑ ℓ ∈ Finset.range b, (10 / 17 : ℝ) ^ ℓ ≤ (10 / 17 : ℝ) ^ 0 / (1 - 10 / 17) := by
    rw [Finset.range_eq_Ico]
    exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
  calc ∑ ℓ ∈ Finset.range b, 1 / ((((QXFinal3.F3g Crec P q).Pr γ ω).ashell ℓ : ℕ) : ℝ)
      ≤ ∑ ℓ ∈ Finset.range b, 20 / (19 * 22) * (10 / 17 : ℝ) ^ ℓ := Finset.sum_le_sum hterm
    _ = 20 / (19 * 22) * ∑ ℓ ∈ Finset.range b, (10 / 17 : ℝ) ^ ℓ := by rw [Finset.mul_sum]
    _ ≤ 20 / (19 * 22) * ((10 / 17 : ℝ) ^ 0 / (1 - 10 / 17)) :=
        mul_le_mul_of_nonneg_left hg (by norm_num)
    _ ≤ 1 / 8 := by norm_num

end QUWt

namespace QUWt
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem window_F3g (hγ : (QXFinal3.F3g Crec P q).InRange γ) (ω : Disorder) (L t : ℕ)
    (g : (St (QXFinal3.F3g Crec P q) γ ω L t).ord.idx) :
    0 < Weak.win ((QXFinal3.F3g Crec P q).Pr γ ω) (St (QXFinal3.F3g Crec P q) γ ω L t) g ∧
      ((QXFinal3.F3g Crec P q).n γ).τ0 *
          ((QXFinal3.F3g Crec P q).P γ).ε ^ (((QXFinal3.F3g Crec P q).P γ).κ *
            (((St (QXFinal3.F3g Crec P q) γ ω L t).ord.entry g).grade : ℝ)) ≤
        Weak.win ((QXFinal3.F3g Crec P q).Pr γ ω) (St (QXFinal3.F3g Crec P q) γ ω L t) g :=
  window_run (QXFinal.legal_X _ hγ).valid (QPConstEx.τT_pos _) (QXFinal.eps_X hγ).1 ω L t g

theorem leafMaj_F3g (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω)
    (L t : ℕ) :
    (∀ i, ‖((St (QXFinal3.F3g Crec P q) γ ω L t).ord.entry i).op‖ ≤
      ((QXFinal3.F3g Crec P q).P γ).M ((St (QXFinal3.F3g Crec P q) γ ω L t).ord.entry i).weight
        ((St (QXFinal3.F3g Crec P q) γ ω L t).ord.entry i).grade) ∧
    (∀ q', ‖((St (QXFinal3.F3g Crec P q) γ ω L t).pend.entry q').op‖ ≤
      ((QXFinal3.F3g Crec P q).P γ).M ((St (QXFinal3.F3g Crec P q) γ ω L t).pend.entry q').weight
        ((St (QXFinal3.F3g Crec P q) γ ω L t).pend.entry q').grade) ∧
    (∀ j p x α I0, ((St (QXFinal3.F3g Crec P q) γ ω L t).atom j).kind = .pos p x α I0 →
      ‖((St (QXFinal3.F3g Crec P q) γ ω L t).atom j).op‖ ≤ ((QXFinal3.F3g Crec P q).P γ).M α p) ∧
    (∀ j Kc ρ, ((St (QXFinal3.F3g Crec P q) γ ω L t).atom j).kind = .table Kc ρ →
      ‖((St (QXFinal3.F3g Crec P q) γ ω L t).atom j).op‖ ≤ ρ) ∧
    (∀ j, ((St (QXFinal3.F3g Crec P q) γ ω L t).atom j).op.IsDiag) ∧
    (∀ j, MFI.SupportedOn
      ((St (QXFinal3.F3g Crec P q) γ ω L t).part.phys ((St (QXFinal3.F3g Crec P q) γ ω L t).atom j).book)
      ((St (QXFinal3.F3g Crec P q) γ ω L t).atom j).op) :=
  leafMaj_run (QXFinal.legal_X _ hγ) hω L t

theorem size_F3g (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω)
    (L j : ℕ) (i : ((QXFinal3.F3g Crec P q).runAt γ ω L j).1.st.ord.idx) :
    (((QUBxTree.runTrees (QXFinal3.F3g Crec P q) γ ω L j).ord i).gens : ℝ) ≤
        1 / 8 * (((QXFinal3.F3g Crec P q).runAt γ ω L j).1.st.ord.entry i).grade ∧
      ((((QUBxTree.runTrees (QXFinal3.F3g Crec P q) γ ω L j).ord i).leaves +
          ((QUBxTree.runTrees (QXFinal3.F3g Crec P q) γ ω L j).ord i).words +
          ((QUBxTree.runTrees (QXFinal3.F3g Crec P q) γ ω L j).ord i).gens +
          ((QUBxTree.runTrees (QXFinal3.F3g Crec P q) γ ω L j).ord i).nconn : ℕ) : ℝ) ≤
        3 / 2 * (((QXFinal3.F3g Crec P q).runAt γ ω L j).1.st.ord.entry i).grade := by
  obtain ⟨h1, h2⟩ := QUBxSize.size_runTrees (QXFinal.legal_X _ hγ) hω L j i
  have hT := tsum_F3g (Crec := Crec) P q γ ω (j + 1)
  have hn : (0 : ℝ) ≤ (((QXFinal3.F3g Crec P q).runAt γ ω L j).1.st.ord.entry i).grade := Nat.cast_nonneg _
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hT hn), h2.trans ?_⟩
  have : 1 + 4 * QUBxSize.Tsum ((QXFinal3.F3g Crec P q).Pr γ ω).ashell (j + 1) ≤ 3 / 2 := by linarith
  exact mul_le_mul_of_nonneg_right this hn

theorem grade_ge_F3g (hγ : (QXFinal3.F3g Crec P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω)
    (L j : ℕ) (i : ((QXFinal3.F3g Crec P q).runAt γ ω L j).1.st.ord.idx) :
    (40 : ℝ) ≤ (((QXFinal3.F3g Crec P q).runAt γ ω L j).1.st.ord.entry i).grade := by
  have hX := wf_runAt (QXFinal.legal_X _ hγ) hω L j
  have hk := (QPT2Cover.run_clock_accepted (QXFinal.legal_X _ hγ) hω L j).1
  have h4 := hX.j4.ord i
  rw [hk] at h4
  have h40 : 40 ≤ ((QXFinal3.F3g Crec P q).Pr γ ω).a (j + 1) := QPConstEx.aT_ge j
  exact_mod_cast le_trans h40 h4

end QUWt
