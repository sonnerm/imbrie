import imbrie.QUCovWeight
import imbrie.QUBxSize
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QUBxTree
import imbrie.QXFinal3

/-! # QUY2Count · CP2-B (4.1) on the actual trees of the run: at most `V n` inverse copies per term

Round QA against upstream (2026-12-07), worker **QUY2** (Theorem Y, second part). Log:
`imbrie/QU_Y2_log.md`.

**Target.** The per-term input "copies `≤ V_c n`" of `QUCovGoal4.TermIface` (the field
`(cs.length : ℝ) ≤ Vc * grade …`, CP2-T (6.3), CP2-B (4.1)); `Spec.erased_len` follows from it
(`QUCovGoal4.length_erasedN_le`) under the constant row `V_c ≤ V`.

**Paper.** CP2-B §4: "every regular noncrowded shell owns at most three inverse copies …
same-stage shell occurrences are an antichain … summing the regular antichain counts over the
geometric stage sequence, including a possible outer occurrence, gives (4.1)
`#{inverse copies} ≤ V n`, `V = 1 + 3q₋/(β′a_0(q₋ − 1))`". The `1` pays the prefix units.

**The Lean route.** The actual tree of the principal (`QUBxTree.runTrees`, verified) has at most
`T · n` colleagues (`QUBxSize.size_runTrees`, `T = Σ_{ℓ ≤ j} 1/a′_ℓ`). Here:
* `tsum_le_Tinf`: `T_b ≤ T_∞ = 1/a′_0 + q₋/(β′a_1(q₋ − 1))` for every `b` (from `LegalRunHyp.beta`,
  `β′a_ℓ ≤ a′_ℓ`, and `RegParams.lo_ratio`, `a_{ℓ+1} ≥ q₋ a_ℓ`);
* the root shell is paid by its own stage: `a′_{j+1} ≤ n` (the principal is selected at PX clock
  `j + 1`), so `colleagues + 1 ≤ T_{j+2} n`;
* **`copies_le_of_len`**: `#copies ≤ 3 T_∞ · n` at every actual capped shell from
  `#copies ≤ 3 (colleagues + 1)`;
* **`copies_le_F3_of_len`** (and `copies_le_F3_of_leng`): at the family of the assembly
  (`QXFinal3.F3` / `F3g`), `#copies ≤ V_T n` with `V_T = 3/22 + 51/266 ≈ 0.33`, and
  **`VcT_le_VT2`**: `V_T ≤ V = 317/266` (CONST's `VT2`), so the constant row of `goal4_of_iface`
  holds for this input. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QPRun QPT2Cover QUBxTree QUBxSize QUCovWeight

namespace QUY2Count

/-! ## The colleague constant is uniform in the clock -/

variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- `a_{ℓ+1} ≥ a_1 q₋^ℓ` (`RegParams.lo_ratio`). -/
theorem a_ge_geom (par : PP.RegParams) (ℓ : ℕ) : (par.a 1 : ℝ) * par.qm ^ ℓ ≤ par.a (ℓ + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have h := par.lo_ratio (ℓ + 1)
    have hq : 0 ≤ par.qm := by linarith [par.qm_gt]
    calc (par.a 1 : ℝ) * par.qm ^ (ℓ + 1) = par.qm * ((par.a 1 : ℝ) * par.qm ^ ℓ) := by ring
      _ ≤ par.qm * par.a (ℓ + 1) := mul_le_mul_of_nonneg_left ih hq
      _ ≤ par.a (ℓ + 1 + 1) := h

/-- **The uniform colleague constant** `T_∞ = 1/a′_0 + q₋/(β′ a_1 (q₋ − 1))` (CP2-B (4.1)'s
`q₋/(β′a_0(q₋ − 1))`, with the paper's `a_0` the rule's `a_1`, and the clock-`0` term `1/a′_0`). -/
def Tinf (F : RuleFam) (γ β' : ℝ) : ℝ :=
  1 / ((F.P γ).ashell 0 : ℝ) + F.par.qm / (β' * F.par.a 1 * (F.par.qm - 1))

theorem Tinf_nonneg (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) : 0 ≤ Tinf F γ β' := by
  have hq := F.par.qm_gt
  have ha : (0 : ℝ) < F.par.a 1 := by exact_mod_cast F.par.a_pos 1
  have hb := h.β'_pos
  unfold Tinf
  have h1 : (0 : ℝ) ≤ 1 / ((F.P γ).ashell 0 : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ F.par.qm / (β' * F.par.a 1 * (F.par.qm - 1)) := by
    apply div_nonneg (by linarith)
    have : (0 : ℝ) < F.par.qm - 1 := by linarith
    positivity
  linarith

/-- **`T_b ≤ T_∞` for every clock bound `b`** (`LegalRunHyp.beta`: `β′ a_ℓ ≤ a′_ℓ` for `ℓ ≥ 1`;
geometric growth `a_{ℓ+1} ≥ q₋ a_ℓ`). -/
theorem tsum_le_Tinf (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (ω : Disorder) (b : ℕ) :
    Tsum (F.Pr γ ω).ashell b ≤ Tinf F γ β' := by
  have hq := F.par.qm_gt
  have ha1 : (0 : ℝ) < F.par.a 1 := by exact_mod_cast F.par.a_pos 1
  have hb := h.β'_pos
  rcases b with _ | b
  · simpa [Tsum] using Tinf_nonneg h
  · unfold Tsum
    rw [Finset.sum_range_succ']
    -- the terms `ℓ + 1`
    have hterm : ∀ ℓ ∈ Finset.range b, 1 / (((F.Pr γ ω).ashell (ℓ + 1) : ℕ) : ℝ) ≤
        1 / (β' * F.par.a 1) * (1 / F.par.qm) ^ ℓ := by
      intro ℓ _
      have hbeta : β' * F.par.a (ℓ + 1) ≤ ((F.Pr γ ω).ashell (ℓ + 1) : ℝ) := h.beta ℓ
      have hgeom := a_ge_geom F.par ℓ
      have hpos : 0 < β' * ((F.par.a 1 : ℝ) * F.par.qm ^ ℓ) := by positivity
      have hle : β' * ((F.par.a 1 : ℝ) * F.par.qm ^ ℓ) ≤ ((F.Pr γ ω).ashell (ℓ + 1) : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hgeom hb.le) hbeta
      calc 1 / (((F.Pr γ ω).ashell (ℓ + 1) : ℕ) : ℝ) ≤ 1 / (β' * ((F.par.a 1 : ℝ) * F.par.qm ^ ℓ)) :=
            one_div_le_one_div_of_le hpos hle
        _ = 1 / (β' * F.par.a 1) * (1 / F.par.qm) ^ ℓ := by
            rw [one_div_pow]; field_simp
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    have hr0 : (0 : ℝ) ≤ 1 / F.par.qm := by positivity
    have hr1 : 1 / F.par.qm < 1 := by rw [div_lt_one (by linarith)]; exact hq
    have hgs : ∑ ℓ ∈ Finset.range b, (1 / F.par.qm) ^ ℓ ≤ 1 / (1 - 1 / F.par.qm) := by
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := b) hr0 hr1
      rwa [← Finset.range_eq_Ico, pow_zero] at this
    have hinv : 1 / (1 - 1 / F.par.qm) = F.par.qm / (F.par.qm - 1) := by
      have : F.par.qm ≠ 0 := by linarith
      have : F.par.qm - 1 ≠ 0 := by linarith
      field_simp
    rw [hinv] at hgs
    have hc : (0 : ℝ) ≤ 1 / (β' * F.par.a 1) := by positivity
    have h3 : 1 / (β' * F.par.a 1) * ∑ ℓ ∈ Finset.range b, (1 / F.par.qm) ^ ℓ ≤
        1 / (β' * F.par.a 1) * (F.par.qm / (F.par.qm - 1)) :=
      mul_le_mul_of_nonneg_left hgs hc
    have e : 1 / (β' * F.par.a 1) * (F.par.qm / (F.par.qm - 1)) =
        F.par.qm / (β' * F.par.a 1 * (F.par.qm - 1)) := by
      have : (F.par.qm - 1) ≠ 0 := by linarith
      field_simp
    have h0 : 1 / (((F.Pr γ ω).ashell 0 : ℕ) : ℝ) = 1 / ((F.P γ).ashell 0 : ℝ) := rfl
    unfold Tinf
    linarith

/-! ## The root shell is paid by its own stage -/

/-- The clock of the state after `j` steps of the canonical run is `1 + j`. -/
theorem k_St (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) : (St F γ ω L j).k = 1 + j := by
  have := runStW_clock (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j
  exact this

/-- **A selected principal has grade `≥ a′_{j+1}`**: `a′_{j+1} ≤ a_{j+1} ≤ n`. -/
theorem ashell_le_grade (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} (hi : i ∈ Weak.sel (F.Pr γ ω) (St F γ ω L j)) :
    (F.Pr γ ω).ashell (j + 1) ≤ grade F γ ω L j i := by
  have hs := (QUBxTreeRun.mem_sel (F.Pr γ ω) hi).1
  rw [k_St, Nat.add_comm] at hs
  exact le_trans (Params.ashell_le_a (SH.withRq_valid F.bp h.valid) (j + 1)) hs

/-! ## (4.1) on the actual trees -/

/-- **CP2-B (4.1) on the actual trees of the run, from the copy count per colleague**: at every actual
capped shell, a list of copies with at most `3 (colleagues + 1)` entries (colleagues of the
principal's actual tree) has at most `3 T_∞ · n` entries. -/
theorem copies_le_of_len (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) {cs : List Copy}
    (hl : cs.length ≤ 3 * (((runTrees F γ ω L j).ord i).gens + 1)) :
    (cs.length : ℝ) ≤ 3 * Tinf F γ β' * grade F γ ω L j i := by
  have hω : AJGood.UnitBox ω := hf.1
  have hsz := (size_runTrees h hω L j i).1
  have hroot := ashell_le_grade h hf.2.2.1
  have hval := SH.withRq_valid (ω := ω) (o := 0) F.bp h.valid
  have hpos : (0 : ℝ) < (F.Pr γ ω).ashell (j + 1) := by
    exact_mod_cast hval.one_le_ashell (j + 1)
  have hroot' : ((F.Pr γ ω).ashell (j + 1) : ℝ) ≤ grade F γ ω L j i := by exact_mod_cast hroot
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have hone : (1 : ℝ) ≤ 1 / ((F.Pr γ ω).ashell (j + 1) : ℝ) * grade F γ ω L j i := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]; linarith
  have h2 : (((runTrees F γ ω L j).ord i).gens : ℝ) + 1 ≤
      Tsum (F.Pr γ ω).ashell (j + 1 + 1) * grade F γ ω L j i := by
    rw [Tsum_succ]
    have e : (Tsum (F.Pr γ ω).ashell (j + 1) + 1 / ((F.Pr γ ω).ashell (j + 1) : ℝ)) *
        grade F γ ω L j i = Tsum (F.Pr γ ω).ashell (j + 1) * grade F γ ω L j i +
          1 / ((F.Pr γ ω).ashell (j + 1) : ℝ) * grade F γ ω L j i := by ring
    rw [e]
    linarith
  have h3 := tsum_le_Tinf h ω (j + 1 + 1)
  have hl' : (cs.length : ℝ) ≤ 3 * ((((runTrees F γ ω L j).ord i).gens : ℝ) + 1) := by
    exact_mod_cast hl
  calc (cs.length : ℝ) ≤ 3 * ((((runTrees F γ ω L j).ord i).gens : ℝ) + 1) := hl'
    _ ≤ 3 * (Tsum (F.Pr γ ω).ashell (j + 1 + 1) * grade F γ ω L j i) := by linarith
    _ ≤ 3 * (Tinf F γ β' * grade F γ ω L j i) := by
        have := mul_le_mul_of_nonneg_right h3 hn
        linarith
    _ = 3 * Tinf F γ β' * grade F γ ω L j i := by ring

/-! ## At the family of the assembly -/

/-- `V_T = 3 T_∞` at T\*: `3 (1/22 + (17/10)/((19/20) · 40 · (17/10 − 1))) = 3/22 + 51/266`. -/
def VcT : ℝ := 3 * (1 / 22 + (17 / 10) / ((19 / 20) * 40 * (17 / 10 - 1)))

/-- **The constant row of `goal4_of_iface` for this input**: `V_T ≤ V = 317/266` (CONST's `VT2`). The
paper's `1` (prefix units) is not used: the start's records are opaque leaves of the actual trees. -/
theorem VcT_le_VT2 : VcT ≤ QPConstEx.VT2 := by
  norm_num [VcT, QPConstEx.VT2]

theorem VcT_eq : VcT = 3 / 22 + 51 / 266 := by norm_num [VcT]

/-- `T_∞` at the family `QXFinal3.F3` (`β′ = 19/20`, `a′_0 = a_pre = 22`, `q₋ = 17/10`, `a_1 = 40`). -/
theorem Tinf_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    3 * Tinf (QXFinal3.F3 P q) γ (19 / 20) = VcT := by
  have h0 : ((QXFinal3.F3 P q).P γ).ashell 0 = 22 := by
    show (QPConstEx.PT (QPConstEx.epsOf γ)).ashell 0 = 22
    rw [QPConstEx.PT_ashell]; rfl
  have hq : (QXFinal3.F3 P q).par.qm = 17 / 10 := rfl
  have ha : (QXFinal3.F3 P q).par.a 1 = 40 := rfl
  unfold Tinf VcT
  rw [h0, hq, ha]
  norm_num

/-- **CP2-B (4.1) at the family of the assembly**, from the copy count per colleague. -/
theorem copies_le_F3_of_len (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) {cs : List Copy}
    (hl : cs.length ≤ 3 * (((runTrees (QXFinal3.F3 P q) γ ω L j).ord i).gens + 1)) :
    (cs.length : ℝ) ≤ VcT * grade (QXFinal3.F3 P q) γ ω L j i := by
  have h := QXFinal.legal_X P.densityBound hγ
  have := copies_le_of_len h hf hl
  rwa [Tinf_F3] at this

end QUY2Count

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QUY2Count
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem Tinf_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    3 * Tinf (QXFinal3.F3g Crec P q) γ (19 / 20) = VcT := by
  have h0 : ((QXFinal3.F3g Crec P q).P γ).ashell 0 = 22 := by
    show (QPConstEx.PT (QPConstEx.epsOf γ)).ashell 0 = 22
    rw [QPConstEx.PT_ashell]; rfl
  have hq : (QXFinal3.F3g Crec P q).par.qm = 17 / 10 := rfl
  have ha : (QXFinal3.F3g Crec P q).par.a 1 = 40 := rfl
  unfold Tinf VcT
  rw [h0, hq, ha]
  norm_num

theorem copies_le_F3_of_leng (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t) {cs : List Copy}
    (hl : cs.length ≤ 3 * (((runTrees (QXFinal3.F3g Crec P q) γ ω L j).ord i).gens + 1)) :
    (cs.length : ℝ) ≤ VcT * grade (QXFinal3.F3g Crec P q) γ ω L j i := by
  have h := QXFinal.legal_X P.densityBound hγ
  have := copies_le_of_len h hf hl
  rwa [Tinf_F3g (Crec := Crec)] at this

end QUY2Count
