import imbrie.QPBXTCCertYH
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.I1Gate
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPFRow
import imbrie.QPFRowII
import imbrie.QPFRowA8
import imbrie.QUO2aRun
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPMembers
import imbrie.QPConstExFam
import imbrie.QPConstExRule
import imbrie.QPConstExGeom
import imbrie.QPT1Def
import imbrie.QPRLT2

/-! # QPGateL · a deeper gate for the Type II family: gate `1` ⇒ slice gaps `> λ g_B`

Round of 2026-12-08. Log: `QP_GATEL_log.md`. New file; no existing file edited.

**Scope finding (log §1).** There is no parameter for the gate's depth. The threshold is hard-coded twice:
`I1WRun.gB` (`g_B = r_{Q_B} ε^{κ_B a}/2`, the factor `1/2` is a literal) and the exponent `I1FRun.pGate`
(`p_B = I1Gate.pB (2^{|S∖B|}) (2^{|B|})`); `I1WRun.birthGate` reads both, `I1WRun.setGates`/`wRun` store it, and
the rule's own gate `PX.RP.thrB = r_{Q_B} ε^{κ_B a} = 2 g_B` (G5) is what makes the formal gates one on the actual
run (`I1WAgree.birthGate_one` from `GapOK`, gaps `≥ 2 g_B`). `ϑ` is a parameter but cannot help: it must be `1`
on `(−∞, 1/4]` (`I1FRun.Params.ϑ_one`), so at best `(Δ/g)^{2p} ≥ 7`, `Δ ≥ 7^{1/(2p)} g → g` as `p_B → ∞`.
`κ_B` cannot help either: it is the same constant in `CoreLeadR` and in `g_B` (`QPBXTCCertYH.κB_T3_eq_bp`).

**The smallest change** (this file, §2): a family `wRunL λ p` that differs from `I1WRun.wRun` ONLY in the gate
value stored at a birth, `χ'_B = ϑ(𝖲_{p}(λ g_B))` (exponent rule `p`, threshold `λ g_B`); the stored `g_B` (read by
the filter `ψ(ad K/g_B)` of the core) is unchanged. `wRunL_one`: at `λ = 1`, `p = p_B` it IS `wRun`.

Two ways to keep the open side (Lemma G, `I1WAgree.birthGate_one`: the rule's gated births have gate one):
* **(A) same rule, `λ < 2`, sharper exponent** `p_λ = pL (2/λ)` (`(2/λ)^{2p} ≥ 4Md(d−1)`):
  `birthGateL_one_of_gapOK` — the rule's `GapOK` (gaps `≥ 2 g_B`) still gives `χ'_B = 1`. The rule, its raises and
  the COUNT side are untouched. Any `λ ∈ (8/5, 2)` gives `cg = λ/2 > 4/5`; `λ = 2` is impossible on this route.
* **(B) `λ = 2`, rule threshold doubled**: `birthGateL_one_of_gapC2` — gaps `≥ 2λ g_B` (`= 2 thrB` at `λ = 2`) give
  `χ'_B = 1` at the old `p_B`. Needs a new rule (`RP.thrB` doubled); its gap price is §4.

* **(C) no new gate: the gap test as a clause of `D_c`** (§5, recommended). The cover's gate field
  `QPRLT2.rl_gate` is proved from `GapOK` at the pivot births (`RLT2Hyp.tests_loc`); keeping that `GapOK` in the
  domain (`DomGap`) gives `cg = 1` (`λ = 2`) with the run, the rule and Dan's side untouched.

**Proved here.**
* §1 gate algebra at ratio `μ`: `fp_le_of_le_abs`, `gateSum_le_ratio`, `le_pow_pL`, `gateSum_le_quarter_pL`,
  `gate_one_of_ratio`; at threshold `λ g`: `gap_of_gateL_one` (closed side), `gateA_one` (A), `gateB_one` (B);
  `witnessA` (route (A) at `λ = 5/3` is not vacuous).
* §5 route (C): `GapClause`, `DomGap`, `domRGap`, `MeasGap` (FROZEN), `rl_gapOK` (cover clause, same hypotheses as
  `rl_gate`), `mem_domGap_of`, `zG_rowII_eq`, `gapC2_of_domGap`, `gap_norm_of_gapC`, `coreGap_one_of_domGap`,
  `CoreGapRGap`, `coreGapRGap_of` (`CoreLeadR`'s gap clause at every `G.cg ≤ 1` on `D_c^{gap}`).
* §2 the family: `birthGateL`, `setGatesL`, `wStepL`, `wRunL`, `wRunL_one`; `gap_of_birthGateL`, `gapC_of_birthGateL`
  (A8 at factor `λ`), `birthGateL_one_of_gapOK` (A), `birthGateL_one_of_gapC2` (B).
* §3 at `rowII` (the deeper gate of the birth matrix of the row's state `zG`): `a8DL`, `testGapDL`,
  `testGap_rowII_two`, `gap_norm_rowIIL` (`cg = λ/2`), `coreGap_lam_of_gate`, `coreGap_one_of_gate` (`cg = 1`),
  `coreGapR_of_gateL`, `coreGapR_one_of_gate` (`CoreLeadR`'s gap clause at every `G.cg ≤ 1`).
* §4 the gap price of route (B): `gapThrL`, `gapThrL_le`, `gapThrL_eq_sq`, `gap_bound_L`, `GapIneqL`,
  `gap_cutoffL` (at `FT ρ0`, every `λ ≥ 1`: the cutoff `L_g` grows by `log λ/κ_B`, `γ₀` shrinks; nothing else).

**Caveat on §3.** `GateGL` evaluates the deeper gate on the states `zG` of the EXISTING row run. In the deeper
family the states are those of `wRunL`; the two runs agree as long as every stored gate read by the pass agrees
(e.g. on the set where all gates of both families are one), which is not proved here.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat

namespace QPGateL

/-! ## 1. Gate algebra at ratio `μ` and at threshold `λ g` -/

section Alg
open I1Gate
variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

/-- `|x| ≥ μ > 0` gives `f_p(x) ≤ 1/μ^{2p}`. -/
theorem fp_le_of_le_abs (p : ℕ) {μ x : ℝ} (hμ : 0 < μ) (hx : μ ≤ |x|) : fp p x ≤ 1 / μ ^ (2 * p) := by
  have h1 : μ ^ (2 * p) ≤ x ^ (2 * p) := by
    rw [← (even_two_mul p).pow_abs x]
    exact pow_le_pow_left₀ hμ.le hx _
  exact one_div_le_one_div_of_le (pow_pos hμ _) (h1.trans (le_add_of_nonneg_left zero_le_one))

/-- All gaps `≥ μ g`: each of the `M d (d−1)` terms is `≤ μ^{−2p}`. -/
theorem gateSum_le_ratio (p : ℕ) {g μ : ℝ} (hg : 0 < g) (hμ : 0 < μ) (lam : ι → d → ℝ)
    (h : ∀ y a a', a ≠ a' → μ * g ≤ |lam y a - lam y a'|) :
    gateSum p g lam ≤
      ((Fintype.card ι * (Fintype.card d * (Fintype.card d - 1)) : ℕ) : ℝ) / μ ^ (2 * p) := by
  have hterm : ∀ y a, ∀ a' ∈ Finset.univ.erase a,
      fp p ((lam y a - lam y a') / g) ≤ 1 / μ ^ (2 * p) := by
    intro y a a' ha'
    apply fp_le_of_le_abs p hμ
    rw [abs_div, abs_of_pos hg, le_div_iff₀ hg]
    exact h y a a' (Finset.ne_of_mem_erase ha').symm
  calc gateSum p g lam
      ≤ ∑ _y : ι, ∑ a : d, ∑ _a' ∈ Finset.univ.erase a, (1 / μ ^ (2 * p) : ℝ) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun a' ha' => hterm y a a' ha'
    _ = ((Fintype.card ι * (Fintype.card d * (Fintype.card d - 1)) : ℕ) : ℝ) / μ ^ (2 * p) := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
        ring

/-- **The exponent at ratio `μ`**: `p_μ(M, d) = max{1, ⌈log(4Md(d−1)) / (2 log μ)⌉}` (`p_2 = p_B`). -/
def pL (μ : ℝ) (M d : ℕ) : ℕ :=
  max 1 ⌈Real.log ((4 * (M * (d * (d - 1))) : ℕ) : ℝ) / (2 * Real.log μ)⌉₊

/-- `p_2 = p_B`. -/
theorem pL_two (M d : ℕ) : pL 2 M d = pB M d := rfl

/-- `4Md(d−1) ≤ μ^{2 p_μ}` for `μ > 1`. -/
theorem le_pow_pL {μ : ℝ} (hμ : 1 < μ) (M d : ℕ) :
    ((4 * (M * (d * (d - 1))) : ℕ) : ℝ) ≤ μ ^ (2 * pL μ M d) := by
  set N : ℕ := 4 * (M * (d * (d - 1))) with hN
  have hμ0 : 0 < μ := lt_trans one_pos hμ
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hpos
    have hlogμ : 0 < Real.log μ := Real.log_pos hμ
    have h1 : Real.log (N : ℝ) / (2 * Real.log μ) ≤ ((pL μ M d : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by unfold pL; exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : Real.log (N : ℝ) ≤ Real.log (μ ^ (2 * pL μ M d)) := by
      rw [Real.log_pow]; push_cast; linarith
    exact (Real.log_le_log_iff hNpos (by positivity)).1 h2

/-- All gaps `≥ μ g`, `μ > 1`, at `p = p_μ`: `𝖲 ≤ 1/4`. -/
theorem gateSum_le_quarter_pL {g μ : ℝ} (hg : 0 < g) (hμ : 1 < μ) (lam : ι → d → ℝ)
    (h : ∀ y a a', a ≠ a' → μ * g ≤ |lam y a - lam y a'|) :
    gateSum (pL μ (Fintype.card ι) (Fintype.card d)) g lam ≤ 1 / 4 := by
  have hμ0 : 0 < μ := lt_trans one_pos hμ
  have h1 := gateSum_le_ratio (pL μ (Fintype.card ι) (Fintype.card d)) hg hμ0 lam h
  have h2 := le_pow_pL hμ (Fintype.card ι) (Fintype.card d)
  push_cast at h2
  have h4 : (0 : ℝ) < μ ^ (2 * pL μ (Fintype.card ι) (Fintype.card d)) := by positivity
  refine h1.trans ?_
  rw [div_le_iff₀ h4]
  push_cast
  linarith

/-- **The open side at ratio `μ`**: all gaps `≥ μ g` (`μ > 1`) and `p = p_μ` give `ϑ(𝖲) = 1`. -/
theorem gate_one_of_ratio {g μ : ℝ} (hg : 0 < g) (hμ : 1 < μ) (lam : ι → d → ℝ) (ϑ : ℝ → ℝ)
    (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1) (h : ∀ y a a', a ≠ a' → μ * g ≤ |lam y a - lam y a'|) :
    ϑ (gateSum (pL μ (Fintype.card ι) (Fintype.card d)) g lam) = 1 :=
  hϑ _ (gateSum_le_quarter_pL hg hμ lam h)

/-- **The closed side at threshold `λ g`** (any `p`): `ϑ(𝖲_p(λ g)) = 1` gives every gap `> λ g`. -/
theorem gap_of_gateL_one {ϑ : ℝ → ℝ} (hϑ : ∀ s, 1 / 2 ≤ s → ϑ s = 0) (p : ℕ) {lamF g : ℝ}
    (hl : 0 < lamF) (hg : 0 < g) (lam : ι → d → ℝ) (h1 : ϑ (gateSum p (lamF * g) lam) = 1) :
    ∀ y a a', a ≠ a' → lamF * g < |lam y a - lam y a'| :=
  QPFRowA8.gap_of_gate_one hϑ p (mul_pos hl hg) lam h1

/-- **Route (A), open side**: `0 < λ < 2`, gaps `≥ 2g` (the rule's test) and `p = p_{2/λ}` give
`ϑ(𝖲_p(λ g)) = 1`. -/
theorem gateA_one {lamF g : ℝ} (hl : 0 < lamF) (hl2 : lamF < 2) (hg : 0 < g) (lam : ι → d → ℝ)
    (ϑ : ℝ → ℝ) (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1) (h : ∀ y a a', a ≠ a' → 2 * g ≤ |lam y a - lam y a'|) :
    ϑ (gateSum (pL (2 / lamF) (Fintype.card ι) (Fintype.card d)) (lamF * g) lam) = 1 := by
  have hμ : 1 < 2 / lamF := (one_lt_div hl).2 hl2
  refine gate_one_of_ratio (mul_pos hl hg) hμ lam ϑ hϑ fun y a a' haa => ?_
  have e : 2 / lamF * (lamF * g) = 2 * g := by rw [← mul_assoc, div_mul_cancel₀ _ hl.ne']
  rw [e]; exact h y a a' haa

/-- **Route (B), open side**: gaps `≥ 2λ g` give `ϑ(𝖲_{p_B}(λ g)) = 1`. -/
theorem gateB_one {lamF g : ℝ} (hl : 0 < lamF) (hg : 0 < g) (lam : ι → d → ℝ) (ϑ : ℝ → ℝ)
    (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1)
    (h : ∀ y a a', a ≠ a' → 2 * lamF * g ≤ |lam y a - lam y a'|) :
    ϑ (gateSum (pB (Fintype.card ι) (Fintype.card d)) (lamF * g) lam) = 1 :=
  gate_eq_one (mul_pos hl hg) lam ϑ hϑ fun y a a' haa => by rw [← mul_assoc]; exact h y a a' haa

/-- **Non-vacuity of route (A)** at `λ = 5/3` (`cg = 5/6 > 4/5`): one block, levels `0, 2`, `g = 1` (so the rule's
gap `2 = 2g` holds), the admissible `ϑhalf`, `p = p_{6/5}`: the deeper gate is one and the gap exceeds `λ g`. -/
theorem witnessA :
    QPFRowA8.ϑhalf (gateSum (pL (2 / (5 / 3)) (Fintype.card (Fin 1)) (Fintype.card (Fin 2))) (5 / 3 * 1)
        (fun (_ : Fin 1) => ![(0 : ℝ), 2])) = 1 ∧
      5 / 3 * 1 < |(![(0 : ℝ), 2] 0) - ![(0 : ℝ), 2] 1| := by
  refine ⟨gateA_one (by norm_num) (by norm_num) one_pos _ _ QPFRowA8.ϑhalf_one ?_, by norm_num⟩
  intro y a a' haa
  fin_cases a <;> fin_cases a' <;> simp_all

end Alg

/-! ## 2. The deeper family on the carrier of the completed run -/

section Family
open I1OpStep I1OpRun I1WRun
variable {L : ℕ}

/-- An exponent rule `p(B, S∖B)` of the gate. -/
abbrev PRule (L : ℕ) := Finset (Fin L) → Finset (Fin L) → ℕ

/-- The present rule `p_B` (`I1FRun.pGate`). -/
def pOld : PRule L := fun B c => I1FRun.pGate B c

/-- Route (A)'s rule at ratio `μ`: `p_μ(2^{|S∖B|}, 2^{|B|})`. -/
def pA (μ : ℝ) : PRule L := fun B c => pL μ (2 ^ c.card) (2 ^ B.card)

theorem pA_eq (μ : ℝ) (B S : Finset (Fin L)) :
    pA μ B (S \ B) = pL μ (Fintype.card (I1FEmb.Cfg (S \ B))) (Fintype.card (BHFibers.Inside B)) := by
  rw [pA, I1FFam.card_cfg, card_inside]

/-- **The deeper gate of a birth**: `(ϑ(𝖲_{p}(λ g_B)), g_B)` — only the gate value changes; the stored `g_B`
(the filter's scale) is the old one. -/
def birthGateL (lamF : ℝ) (p : PRule L) (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L)
    (q : PP.Iv × PP.Iv × PP.Iv) : ℝ × ℝ :=
  (W.ϑ (I1Gate.gateSum (p (clip L q.2.1) (clip L q.2.2 \ clip L q.2.1))
      (lamF * gB W ω o L Z.st.k q.2.2)
      (lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2))),
    gB W ω o L Z.st.k q.2.2)

/-- The gates after the births `bs`, deeper family. -/
def setGatesL (lamF : ℝ) (p : PRule L) (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L)
    (gt : PP.Iv → ℝ × ℝ) (bs : List (PP.Iv × PP.Iv × PP.Iv)) : PP.Iv → ℝ × ℝ :=
  bs.foldl (fun g q => Function.update g q.2.1 (birthGateL lamF p W ω o Z q)) gt

/-- One clock of the deeper family (as `I1WRun.wStep`, with `setGatesL`). -/
def wStepL (lamF : ℝ) (p : PRule L) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : WSt L) : WSt L :=
  ⟨(opStep W.P D (cfg W.par x.Y.st.k) (wPass W x) x.F bs).1,
    (opStep W.P D (cfg W.par x.Y.st.k) (wPass W x) x.F bs).2,
    setGatesL lamF p W ω o (wPass W x) x.gt bs⟩

/-- **The completed run of the deeper family** (as `I1WRun.wRun`). -/
def wRunL (lamF : ℝ) (p : PRule L) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) : ℕ → WSt L
  | 0 => wStart Y0 F0
  | j + 1 => wStepL lamF p W D ω o (birthsAt H j) (wRunL lamF p W D ω o Y0 F0 H j)

theorem birthGateL_one (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) (q : PP.Iv × PP.Iv × PP.Iv) :
    birthGateL 1 pOld W ω o Z q = birthGate W ω o Z q := by
  simp only [birthGateL, one_mul, pOld]
  rfl

/-- **At `λ = 1`, `p = p_B` the deeper family is the present one.** -/
theorem wRunL_one (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) : wRunL 1 pOld W D ω o Y0 F0 H = wRun W D ω o Y0 F0 H := by
  have hS : ∀ (Z : GState L) (gt : PP.Iv → ℝ × ℝ) (bs : List (PP.Iv × PP.Iv × PP.Iv)),
      setGatesL 1 pOld W ω o Z gt bs = setGates W ω o Z gt bs := by
    intro Z gt bs
    unfold setGatesL setGates
    simp only [birthGateL_one]
  funext j
  induction j with
  | zero => rfl
  | succ j ih =>
    show wStepL 1 pOld W D ω o (birthsAt H j) (wRunL 1 pOld W D ω o Y0 F0 H j) =
      wStep W D ω o (birthsAt H j) (wRun W D ω o Y0 F0 H j)
    rw [ih]
    unfold wStepL wStep
    rw [hS]

/-- **Closed side of the deeper gate**: `χ'_B = 1`, `g_B > 0` give every slice gap `> λ g_B`. -/
theorem gap_of_birthGateL {W : WPar} (hϑ : ∀ s, 1 / 2 ≤ s → W.ϑ s = 0) {lamF : ℝ} (hl : 0 < lamF)
    (p : PRule L) {ω : Disorder} {o : ℤ} {Z : GState L} {q : PP.Iv × PP.Iv × PP.Iv}
    (hpos : 0 < gB W ω o L Z.st.k q.2.2) (hG : (birthGateL lamF p W ω o Z q).1 = 1) :
    ∀ y a a', a ≠ a' → lamF * gB W ω o L Z.st.k q.2.2 <
      |lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) y a -
        lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) y a'| :=
  gap_of_gateL_one hϑ _ hl hpos _ hG

/-- **A8 at factor `λ`** for one birth: `χ'_B = 1` and `g_B > 0` give `GapC … λ`. -/
theorem gapC_of_birthGateL {W : WPar} (hϑ : ∀ s, 1 / 2 ≤ s → W.ϑ s = 0) {lamF : ℝ} (hl : 0 < lamF)
    (p : PRule L) {ω : Disorder} {o : ℤ} {Z : GState L} {q : PP.Iv × PP.Iv × PP.Iv}
    (hpos : 0 < gB W ω o L Z.st.k q.2.2) (hG : (birthGateL lamF p W ω o Z q).1 = 1) :
    QPFRow.GapC W ω o Z q lamF :=
  ⟨hpos, fun y a a' haa => (gap_of_birthGateL hϑ hl p hpos hG y a a' haa).le⟩

/-- **Route (A): Lemma G's input survives with the rule unchanged.** For `0 < λ < 2` and `p = p_{2/λ}`, the
rule's test `GapOK` (gaps `≥ 2 g_B`) gives `χ'_B = 1`. -/
theorem birthGateL_one_of_gapOK {W : WPar} (hϑ : ∀ s, s ≤ 1 / 4 → W.ϑ s = 1) {lamF : ℝ}
    (hl : 0 < lamF) (hl2 : lamF < 2) {ω : Disorder} {o : ℤ} {Z : GState L} {q : PP.Iv × PP.Iv × PP.Iv}
    (h : I1WAgree.GapOK W ω o Z q) : (birthGateL lamF (pA (2 / lamF)) W ω o Z q).1 = 1 := by
  show W.ϑ (I1Gate.gateSum (pA (2 / lamF) (clip L q.2.1) (clip L q.2.2 \ clip L q.2.1))
      (lamF * gB W ω o L Z.st.k q.2.2)
      (lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2))) = 1
  rw [pA_eq]
  exact gateA_one hl hl2 h.1 _ W.ϑ hϑ h.2

/-- **Route (B): the doubled test gives the deeper gate at the old exponent.** Gaps `≥ 2λ g_B` (at `λ = 2`:
`≥ 2 r_{Q_B} ε^{κ_B a}`, twice the rule's `thrB`) give `χ'_B = 1` at `p = p_B`. -/
theorem birthGateL_one_of_gapC2 {W : WPar} (hϑ : ∀ s, s ≤ 1 / 4 → W.ϑ s = 1) {lamF : ℝ}
    (hl : 0 < lamF) {ω : Disorder} {o : ℤ} {Z : GState L} {q : PP.Iv × PP.Iv × PP.Iv}
    (h : QPFRow.GapC W ω o Z q (2 * lamF)) : (birthGateL lamF pOld W ω o Z q).1 = 1 := by
  show W.ϑ (I1Gate.gateSum (I1FRun.pGate (clip L q.2.1) (clip L q.2.2 \ clip L q.2.1))
      (lamF * gB W ω o L Z.st.k q.2.2)
      (lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2))) = 1
  rw [pGate_eq]
  exact gateB_one hl h.1 _ W.ϑ hϑ h.2

end Family

/-! ## 3. At `rowII`: A8 at factor `λ`, `cg = λ/2` -/

section Row
open QPFRow QPFRowA8 QUO2aRun QPBXTCCert QPBXTCCertP QPBXTCCertYH

/-- **The deeper gate of a birth `b` at the input `x`** of a row, evaluated on the row's state `zG ρ x b.1`
(see the caveat in the module docstring). -/
def GateGL (ρ : FormalRow) (lamF : ℝ) (p : PRule ρ.L) (x : ρ.κ → ℝ) (b : Bix) : Prop :=
  (birthGateL lamF p (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2).1 = 1

/-- **A8 at factor `λ` on a domain** (the deeper gate in place of `GateG`). -/
theorem a8DL (ρ : FormalRow) {lamF : ℝ} (hl : 0 < lamF) (p : PRule ρ.L) (D : Set (ρ.κ → ℝ))
    (hP : PosG ρ D) :
    ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GateGL ρ lamF p x b →
      GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 lamF :=
  fun x hx b hb ht hG => gapC_of_birthGateL ρ.par'.ϑ_zero hl p (hP x hx b hb ht) hG

/-- **The gap test at factor `λ` on a domain where the deeper gates of the tested births are one.** -/
theorem testGapDL (ρ : FormalRow) {lamF : ℝ} (hl : 0 < lamF) (p : PRule ρ.L) (D : Set (ρ.κ → ℝ))
    (hP : PosG ρ D) (hG : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GateGL ρ lamF p x b) : TestGapD ρ D lamF :=
  fun x hx b hb ht => a8DL ρ hl p D hP x hx b hb ht (hG x hx b hb ht)

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class} {n : ℕ}
  {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}

/-- **`testGap_rowII_two`**: on any `D` where the deeper gates (`λ = 2`, any exponent rule) of the tested births
are one and `g_B > 0`, the gap test holds at factor `2` (the old `GapOK`, Type I's factor). -/
theorem testGap_rowII_two (h : KRow) (p : PRule L) (D : Set (crd (QuC e) → ℝ))
    (hP : PosG (rowII T F γ L e c h) D)
    (hG : ∀ x ∈ D, ∀ b ∈ bixG (rowII T F γ L e c h), bixRec b ∈ c.piv →
      GateGL (rowII T F γ L e c h) 2 p x b) :
    TestGapD (rowII T F γ L e c h) D 2 :=
  testGapDL (rowII T F γ L e c h) two_pos p D hP fun x hx b hb ht => hG x hx b hb ht

private theorem gap_scale {cf ε x r : ℝ} (hc : 0 ≤ cf) (he : 0 ≤ ε) (hr : x ≤ r) :
    cf / 2 * ε * x ≤ cf * (r * ε / 2) := by
  refine (mul_le_mul_of_nonneg_left hr (mul_nonneg (div_nonneg hc zero_le_two) he)).trans_eq ?_
  ring

/-- **The normalised gap of the deeper gate at `rowII`**: every slice gap of the birth matrix exceeds
`(λ/2) ε^{κ_B a_{b.1+1}} |x_k|` for every coordinate `k` on a site of the birth box, i.e. `cg = λ/2`. -/
theorem gap_norm_rowIIL (h : KRow) {lamF : ℝ} (hl : 0 < lamF) (p : PRule L) (x : crd (QuC e) → ℝ)
    (b : Bix) (hε : 0 ≤ (F.P γ).ε) (hpos : 0 < gBG (rowII T F γ L e c h) x b)
    (hG : GateGL (rowII T F γ L e c h) lamF p x b)
    (k : crd (QuC e)) (hk : k.1.1 ∈ QUBxRowsRef.bbox F γ L b.1 b.2.2.2 ∨
      (k.1 = ((-1 : ℤ), 2) ∧ (0 : ℤ) ∈ QUBxRowsRef.bbox F γ L b.1 b.2.2.2)) :
    ∀ y a a', a ≠ a' → lamF / 2 * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) * |x k| <
      |I1WRun.lam (birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.1) b.2.1 b.2.2.1)
          (clip L b.2.2.1) (clip L b.2.2.2) y a -
        I1WRun.lam (birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.1) b.2.1 b.2.2.1)
          (clip L b.2.2.1) (clip L b.2.2.2) y a'| := by
  intro y a a' haa
  have hlt := gap_of_birthGateL (rowII T F γ L e c h).par'.ϑ_zero hl p hpos hG y a a' haa
  refine lt_of_le_of_lt ?_ hlt
  have hk' : (zG (rowII T F γ L e c h) x b.1).st.k = b.1 + 1 := zG_k_rowII h x b.1
  have hr : |x k| ≤ rad (ofSample (QuC e) x)
      (I1WRun.boxS F.bp (F.Pr γ (ofSample (QuC e) x)) 0 L (b.1 + 1) b.2.2.2) := by
    rw [← QPBXTCCertP.rd_ofSample (QuC e) x k]
    exact abs_rd_le_radius_R1 _ _ k.1 hk
  have he : 0 ≤ (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) := Real.rpow_nonneg hε _
  show lamF / 2 * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) * |x k| ≤
    lamF * I1WRun.gB (W (rowII T F γ L e c h) x) ((rowII T F γ L e c h).emb x) 0 L
      (zG (rowII T F γ L e c h) x b.1).st.k b.2.2.2
  unfold I1WRun.gB
  rw [hk']
  show lamF / 2 * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) * |x k| ≤
    lamF * (rad (ofSample (QuC e) x)
      (I1WRun.boxS F.bp (F.Pr γ (ofSample (QuC e) x)) 0 L (b.1 + 1) b.2.2.2) *
        (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) / 2)
  exact gap_scale hl.le he hr

/-- **What the deeper gate gives at a core own block, in `CoreLeadR`'s variables**: every slice gap of `b`'s
birth matrix exceeds `(λ/2) ε^{κ_B m_v} N` (mirror of `QPBXTCCertYH.coreGap_half_of_gate`). -/
theorem coreGap_lam_of_gate (hκ : (kOf T F γ).κB = F.bp.κB) (hε : 0 ≤ (F.P γ).ε) {lamF : ℝ}
    (hl : 0 < lamF) (p : PRule L)
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (b : PX.FH.BirthRec)
    (hcore : CoreOwnAtP G P v b) (x : crd (QuC e) → ℝ)
    (hpos : 0 < gBG (rowII T F γ L e c (c.rows.get v)) x (bixRec.symm b))
    (hG : GateGL (rowII T F γ L e c (c.rows.get v)) lamF p x (bixRec.symm b)) (N : ℝ)
    (hN : ImbrieModel.SLRows.IsNorm (P.d.pivot (P.d.group v)) x v N) :
    ∀ y a a', a ≠ a' → lamF / 2 * (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) * N <
      |I1WRun.lam (birthOp (W (rowII T F γ L e c (c.rows.get v)) x).P
            (zG (rowII T F γ L e c (c.rows.get v)) x b.k) b.C b.B) (clip L b.B) (clip L b.S) y a -
        I1WRun.lam (birthOp (W (rowII T F γ L e c (c.rows.get v)) x).P
            (zG (rowII T F γ L e c (c.rows.get v)) x b.k) b.C b.B) (clip L b.B) (clip L b.S) y a'| := by
  intro y a a' haa
  obtain ⟨k, hk, hkN⟩ := hN.2
  have hk' := (hcore.2.2.2.2.1 k).mp hk
  have hg := gap_norm_rowIIL (T := T) (F := F) (γ := γ) (L := L) (e := e) (c := c) (c.rows.get v) hl p x
    (bixRec.symm b) hε hpos hG k hk' y a a' haa
  have htag : P.d.tag v = (F.P γ).a (b.k + 1) := hcore.2.2.2.2.2.1
  rw [htag, hκ, ← hkN]
  exact hg

/-- **`coreGap_one_of_gate`**: at `λ = 2` the deeper gate gives `cg = 1`. -/
theorem coreGap_one_of_gate (hκ : (kOf T F γ).κB = F.bp.κB) (hε : 0 ≤ (F.P γ).ε) (p : PRule L)
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (b : PX.FH.BirthRec)
    (hcore : CoreOwnAtP G P v b) (x : crd (QuC e) → ℝ)
    (hpos : 0 < gBG (rowII T F γ L e c (c.rows.get v)) x (bixRec.symm b))
    (hG : GateGL (rowII T F γ L e c (c.rows.get v)) 2 p x (bixRec.symm b)) (N : ℝ)
    (hN : ImbrieModel.SLRows.IsNorm (P.d.pivot (P.d.group v)) x v N) :
    ∀ y a a', a ≠ a' → (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) * N <
      |I1WRun.lam (birthOp (W (rowII T F γ L e c (c.rows.get v)) x).P
            (zG (rowII T F γ L e c (c.rows.get v)) x b.k) b.C b.B) (clip L b.B) (clip L b.S) y a -
        I1WRun.lam (birthOp (W (rowII T F γ L e c (c.rows.get v)) x).P
            (zG (rowII T F γ L e c (c.rows.get v)) x b.k) b.C b.B) (clip L b.B) (clip L b.S) y a'| := by
  intro y a a' haa
  have h := coreGap_lam_of_gate hκ hε two_pos p P v b hcore x hpos hG N hN y a a' haa
  have e2 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [e2, one_mul] at h
  exact h

/-- **The deeper gate's side conditions** at the pivot births read by the kept rows: `g_B > 0` and `χ'_B = 1`
on `D_c` (what a family with the deeper gate in `D_c` would provide, as `domGated_rowII` does now). -/
def GateSideL (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (lamF : ℝ)
    (p : PRule L) : Prop :=
  ∀ h ∈ c.rows, ∀ b ∈ c.piv, b.k < h.t → ∀ x ∈ domR T F γ L e c,
    0 < gBG (rowII T F γ L e c h) x (bixRec.symm b) ∧ GateGL (rowII T F γ L e c h) lamF p x (bixRec.symm b)

/-- **`CoreLeadR`'s gap clause at every `G` with `cg ≤ λ/2`**, from the deeper gate and `LamGapLink`. -/
theorem coreGapR_of_gateL {Λp : QPBXTCCertP.LeadProv} {lamF : ℝ} (hl : 0 < lamF) (p : PRule L)
    (hcg : G.cg ≤ lamF / 2) (hκ : (kOf T F γ).κB = F.bp.κB) (hε : 0 ≤ (F.P γ).ε)
    (hS : GateSideL T F γ L e c lamF p) (hL : LamGapLink Λp T F γ L e c) :
    CoreGapR T F γ G C dstar Λp L e n c := by
  intro P _ v b hb x hx N hN
  have hrow : c.rows.get v ∈ c.rows := List.get_mem _ _
  obtain ⟨hpos, hG⟩ := hS _ hrow b hb.1 hb.2.1 x hx
  obtain ⟨y, a, a', hle, haa⟩ := hL _ hrow b hb.1 x hx
  have hlt := coreGap_lam_of_gate hκ hε hl p P v b hb x hpos hG N hN y a a' haa
  have hN0 : 0 ≤ N := by
    obtain ⟨k, _, hk⟩ := hN.2
    rw [← hk]; exact abs_nonneg _
  have hE : 0 ≤ (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) := Real.rpow_nonneg hε _
  have h1 : G.cg * (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) * N ≤
      lamF / 2 * (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) * N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcg hE) hN0
  exact h1.trans (hlt.le.trans hle)

/-- **`CoreLeadR`'s gap clause at every `G` with `cg ≤ 1`** (the old Y-TRI threshold `YThrF3.cg_ge : 1 ≤ cg`),
from the deeper gate at `λ = 2`. -/
theorem coreGapR_one_of_gate {Λp : QPBXTCCertP.LeadProv} (p : PRule L) (hcg : G.cg ≤ 1)
    (hκ : (kOf T F γ).κB = F.bp.κB) (hε : 0 ≤ (F.P γ).ε)
    (hS : GateSideL T F γ L e c 2 p) (hL : LamGapLink Λp T F γ L e c) :
    CoreGapR T F γ G C dstar Λp L e n c :=
  coreGapR_of_gateL two_pos p (by norm_num; exact hcg) hκ hε hS hL

end Row

/-! ## 4. Route (B): the gap price at the doubled rule threshold -/

section Price
open QPMembers QPConstEx

/-- The threshold of the gap member at the rule threshold `λ r_{Q_B} ε^{κ_B a}`:
`δ_a^λ = (λ√(C_dim a) + 1) ε^{κ_B a}` (`QPCI`: `thrB ≤ √(C_dim a) ε^{κ_B a}`, plus the comparison's `ε^{κ_B a}`). -/
def gapThrL (lamF Cdim ε κB : ℝ) (a : ℕ) : ℝ := (lamF * Real.sqrt (Cdim * a) + 1) * ε ^ (κB * a)

theorem gapThrL_one (Cdim ε κB : ℝ) (a : ℕ) : gapThrL 1 Cdim ε κB a = gapThr Cdim ε κB a := by
  simp [gapThrL, gapThr]

/-- `δ_a^λ ≤ λ δ_a` for `λ ≥ 1`. -/
theorem gapThrL_le {lamF Cdim ε κB : ℝ} (hl : 1 ≤ lamF) (hε : 0 ≤ ε) (a : ℕ) :
    gapThrL lamF Cdim ε κB a ≤ lamF * gapThr Cdim ε κB a := by
  unfold gapThrL gapThr
  have he : 0 ≤ ε ^ (κB * (a : ℝ)) := Real.rpow_nonneg hε _
  rw [← mul_assoc, mul_add, mul_one]
  exact mul_le_mul_of_nonneg_right (add_le_add_right hl _) he

/-- `δ_a^λ = δ_a` at `C_dim' = λ² C_dim` (the cheap but lossy reading: `C_dim` quadruples at `λ = 2`). -/
theorem gapThrL_eq_sq {lamF Cdim ε κB : ℝ} (hl : 0 ≤ lamF) (a : ℕ) :
    gapThrL lamF Cdim ε κB a = gapThr (lamF ^ 2 * Cdim) ε κB a := by
  unfold gapThrL gapThr
  congr 2
  rw [mul_assoc, Real.sqrt_mul (sq_nonneg lamF), Real.sqrt_sq hl]

/-- **The gap price at the deeper rule threshold** from one logarithmic condition: `QPConstEx.gap_bound`'s with
`λ` replaced by `λ + ν log λ_F` (a constant factor `λ_F^ν` per gap key). -/
theorem gap_bound_L {Cd κ lam ν C ε lamF : ℝ} {cc : ℕ} (hCd : 0 ≤ Cd) (hν : 0 < ν) (hC : 1 ≤ C)
    (hε0 : 0 < ε) (hl : 1 ≤ lamF)
    (hlog : ν * (Cd + 1) + ν * κ * Real.log ε + cc * Real.log C + (lam + ν * Real.log lamF) +
      Real.log 6 ≤ 0)
    (a : ℕ) (ha : 1 ≤ a) (n : ℕ) (hn : n ≤ cc * a) :
    gapThrL lamF Cd ε κ a ^ ν * C ^ n ≤ Real.exp (-lam * a) / 6 := by
  have h0 := QPConstEx.gap_bound hCd hν hC hε0 hlog a ha n hn
  have hl0 : 0 < lamF := lt_of_lt_of_le one_pos hl
  have hT0 : 0 ≤ gapThr Cd ε κ a := (gapThr_pos hε0 a).le
  have hTL0 : 0 ≤ gapThrL lamF Cd ε κ a := by
    unfold gapThrL
    have := Real.sqrt_nonneg (Cd * a)
    have := Real.rpow_pos_of_pos hε0 (κ * a)
    positivity
  have h1 : gapThrL lamF Cd ε κ a ^ ν ≤ lamF ^ ν * gapThr Cd ε κ a ^ ν := by
    rw [← Real.mul_rpow hl0.le hT0]
    exact Real.rpow_le_rpow hTL0 (gapThrL_le hl hε0.le a) hν.le
  have hx : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hL0 : 0 ≤ Real.log lamF := Real.log_nonneg hl
  have h3 : lamF ^ ν * Real.exp (-(lam + ν * Real.log lamF) * a) ≤ Real.exp (-lam * a) := by
    rw [Real.rpow_def_of_pos hl0, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith only [le_mul_of_one_le_right (mul_nonneg hν.le hL0) hx]
  have hCn : 0 ≤ C ^ n := by positivity
  have hlν : 0 ≤ lamF ^ ν := Real.rpow_nonneg hl0.le _
  calc gapThrL lamF Cd ε κ a ^ ν * C ^ n ≤ lamF ^ ν * gapThr Cd ε κ a ^ ν * C ^ n :=
        mul_le_mul_of_nonneg_right h1 hCn
    _ = lamF ^ ν * (gapThr Cd ε κ a ^ ν * C ^ n) := mul_assoc ..
    _ ≤ lamF ^ ν * (Real.exp (-(lam + ν * Real.log lamF) * a) / 6) :=
        mul_le_mul_of_nonneg_left h0 hlν
    _ ≤ Real.exp (-lam * a) / 6 := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right h3 (by norm_num)

/-- **The normalized gap inequality at the deeper rule threshold** (`QPLadder.GapIneq` with `δ_a^λ`). -/
def GapIneqL (F : RuleFam) (lamF lam ν C γ : ℝ) : Prop :=
  ∀ k n : ℕ, n ≤ F.Ccmp * F.par.a (k + 1) →
    gapThrL lamF F.Cdim (F.P γ).ε F.bp.κB (F.par.a (k + 1)) ^ ν * C ^ n ≤
      Real.exp (-lam * F.par.a (k + 1)) / 6

theorem gapIneqL_one {F : RuleFam} {lam ν C γ : ℝ} : GapIneqL F 1 lam ν C γ ↔ QPLadder.GapIneq F lam ν C γ := by
  unfold GapIneqL QPLadder.GapIneq
  simp only [gapThrL_one]

/-- The cutoff `L_g^λ = L_g + log λ / κ_B` on `log(1/ε)`. -/
def LgL (lamF ν C : ℝ) : ℝ :=
  (ν * ((434935 : ℝ) + 1) + (CcmpT : ℝ) * Real.log C + (lamT + ν * Real.log lamF) + Real.log 6) /
    (ν * κBT)

theorem LgL_eq (lamF ν C : ℝ) (hν : 0 < ν) : LgL lamF ν C = Lg ν C + Real.log lamF / κBT := by
  unfold LgL Lg
  have := κBT_pos
  field_simp
  ring

/-- **`gap_cutoff` at the deeper rule threshold** (route (B), every `λ ≥ 1`), for the family `FT ρ0`:
`γ₀ = min(γ_b, e^{−162 L_g^λ})`. -/
theorem gap_cutoffL (ρ0 : NNReal) {lamF : ℝ} (hl : 1 ≤ lamF) : ∀ ν C : ℝ, 0 < ν → 1 ≤ C →
    ∃ γ₀, 0 < γ₀ ∧ γ₀ ≤ (FT ρ0).γb ∧
      ∀ γ, 0 < |γ| → |γ| < γ₀ → GapIneqL (FT ρ0) lamF lamT ν C γ := by
  intro ν C hν hC
  refine ⟨min (γbT ρ0) (Real.exp (-(162 * LgL lamF ν C))), lt_min (γbT_pos ρ0) (Real.exp_pos _),
    min_le_left _ _, ?_⟩
  intro γ hγ0 hγ k n hn
  have hε0 := epsOf_pos hγ0
  have hlogε : Real.log (epsOf γ) ≤ -LgL lamF ν C := by
    unfold epsOf
    rw [Real.log_rpow hγ0]
    have h1 : Real.log |γ| < -(162 * LgL lamF ν C) := by
      have := lt_of_lt_of_le hγ (min_le_right _ _)
      rw [← Real.exp_log hγ0] at this
      exact Real.exp_lt_exp.1 this
    have : (162 : ℝ)⁻¹ * Real.log |γ| ≤ (162 : ℝ)⁻¹ * -(162 * LgL lamF ν C) := by
      apply mul_le_mul_of_nonneg_left h1.le (by norm_num)
    linarith
  have hνκ : 0 < ν * κBT := mul_pos hν κBT_pos
  have hlog : ν * ((434935 : ℝ) + 1) + ν * κBT * Real.log (epsOf γ) + (CcmpT : ℝ) * Real.log C +
      (lamT + ν * Real.log lamF) + Real.log 6 ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hlogε hνκ.le
    have e : ν * κBT * -LgL lamF ν C =
        -(ν * ((434935 : ℝ) + 1) + (CcmpT : ℝ) * Real.log C + (lamT + ν * Real.log lamF) +
          Real.log 6) := by
      unfold LgL; field_simp [κBT_pos.ne']
    linarith
  have ha : 1 ≤ aT (k + 1) := le_trans (by norm_num) (aT_ge k)
  exact gap_bound_L (by norm_num) hν hC hε0 hl hlog (aT (k + 1)) ha n hn

end Price

/-! ## 5. Route (C): the gap test as a clause of `D_c` (no new run, no new rule)

`QPRLT2.rl_gate` (the cover's gate field) is proved from the local birth tests `RLT2Hyp.tests_loc`, which give
`GapOK` (gaps `≥ 2 g_B`) at the pivot births of the class's formal run, and then `I1WAgree.birthGate_one`. So the
cover already has the factor `2` in hand and throws it away. Route (C) keeps it: `DomGap = D_c ∩ {GapOK at every
pivot birth}`. On `DomGap`, `cg = 1` at the old gate; the cover clause is `rl_gapOK` (same hypotheses as
`rl_gate`). The run, the rule and Dan's class run are untouched; the Type II event changes (its domain). -/

section RouteC
open QPFRow QPFRowA8 QPT1Def QUO2aRun QPT2Cover QPT2Code QPRLT2 QPBXTCCert QPBXTCCertP QPBXTCCertYH

/-- **The gap clause** of a class at a sample: every recorded pivot birth passes `GapOK` (gaps `≥ 2 g_B`) at the
state after the completed pass of its clock in the class's formal run. -/
def GapClause (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (Q : Finset ℤ) (c : T2Class) : Set Disorder :=
  {ω | (∀ p ∈ c.piv, I1WAgree.GapOK (wpar T F γ ω) ω 0
    (FC.wPassC T.fp (wpar T F γ ω) (frun T F γ L Q c ω p.k)) (p.C, p.B, p.S)) ∧
    ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k, QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Q →
      I1WAgree.GapOK (wpar T F γ ω) ω 0
        (FC.wPassC T.fp (wpar T F γ ω) (frun T F γ L Q c ω k)) q}

/-- **The deeper class domain** `D_c^{gap} = D_c ∩ GapClause`. -/
def DomGap (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (Q : Finset ℤ) (c : T2Class) : Set Disorder :=
  Dom T F γ L Q c ∩ GapClause T F γ L Q c

/-- The record domain in local coordinates (`domR` with `DomGap`). -/
def domRGap (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) :
    Set (crd (QuC e) → ℝ) :=
  {x | ofSample (QuC e) x ∈ DomGap T F γ L (Qu e) c}

theorem domRGap_sub (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) :
    domRGap T F γ L e c ⊆ domR T F γ L e c := fun _ hx => hx.1

/-- FROZEN (not proved): measurability of `D_c^{gap}` in local coordinates (the analogue of `MeasStmt`'s
`D_c` clause; the gap clause reads the spectra of the birth matrices and `r_{Q_B}`, as `QPMRGapOK` does). -/
def MeasGap (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) : Prop :=
  MeasurableSet (domRGap T F γ L e c)

variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-- **The cover clause of route (C)** (same hypotheses as `QPRLT2.rl_gate`): at every actual capped shell, every
record's pivot births pass `GapOK` in the class's formal run at `ext Q ω`. -/
theorem rl_gapOK (X : ActualBX F γ) (R : RLT2Hyp T F γ) (hX : PivOK T X) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
        ext (QuC (key F γ ω L j i)) ω ∈ GapClause T F γ L (Qu (key F γ ω L j i)) (toClass p.2) := by
  intro L ω j i t hf p hp
  have hloc := locData_of_rec X hp
  refine ⟨fun b hb => ?_, fun k q hq hbx => ?_⟩
  · have hbh := piv_mem_hist X hp hb
    have hq : (b.C, b.B, b.S) ∈ I1OpRun.birthsAt (toClass p.2).hist b.k :=
      I1TAdm.mem_birthsAt.2 ⟨b, hbh, rfl, rfl⟩
    exact R.tests_loc L ω j i t hf _ hloc b.k _ hq (hX L ω j i t hf p hp b hb _ hq rfl)
  · refine R.tests_loc L ω j i t hf _ hloc k q hq ?_
    rw [QUBxRowsRef.locBox_eq]
    exact hbx

/-- **With the gate clause (`rl_gate`), the actual sample lies in `D_c^{gap}`** whenever it lies in `D_c`. -/
theorem mem_domGap_of (X : ActualBX F γ) (R : RLT2Hyp T F γ) (hX : PivOK T X) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {p : List QPT2Cat.Op × MSt} (hp : p ∈ recs X L ω j i t)
    (hD : ext (QuC (key F γ ω L j i)) ω ∈ Dom T F γ L (Qu (key F γ ω L j i)) (toClass p.2)) :
    ext (QuC (key F γ ω L j i)) ω ∈ DomGap T F γ L (Qu (key F γ ω L j i)) (toClass p.2) :=
  ⟨hD, rl_gapOK X R hX L ω j i t hf p hp⟩

variable {L : ℕ} {e : CD.Key} {c : T2Class} {n : ℕ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}

theorem wpar_eq (hϑ : T.ϑ = T.fp.ϑ) (ω : Disorder) : wpar T F γ ω = WT F T.fp γ ω := by
  unfold wpar WT
  rw [hϑ]
  rfl

/-- The row's post-pass state is the class run's post-pass state. -/
theorem zG_rowII_eq (hϑ : T.ϑ = T.fp.ϑ) (h : KRow) (x : crd (QuC e) → ℝ) (k : ℕ) :
    zG (rowII T F γ L e c h) x k =
      FC.wPassC T.fp (wpar T F γ (ofSample (QuC e) x)) (frun T F γ L (Qu e) c (ofSample (QuC e) x) k) := by
  unfold zG
  rw [runG_own_rowII hϑ, wpar_eq hϑ]
  rfl

/-- **A8 at factor `2` on `D_c^{gap}`**: at every pivot birth, `GapC … 2` in the row's run. -/
theorem gapC2_of_domGap (hϑ : T.ϑ = T.fp.ϑ) (h : KRow) (x : crd (QuC e) → ℝ)
    (hx : x ∈ domRGap T F γ L e c) (b : PX.FH.BirthRec) (hb : b ∈ c.piv) :
    GapC (W (rowII T F γ L e c h) x) (ofSample (QuC e) x) 0 (zG (rowII T F γ L e c h) x b.k)
      (b.C, b.B, b.S) 2 := by
  rw [zG_rowII_eq hϑ h x b.k]
  have h2 := hx.2.1 b hb
  rw [wpar_eq hϑ] at h2
  exact h2

/-- **The normalised gap from `GapC … c`** at `rowII` (`c ≥ 0`): every slice gap is `≥ (c/2) ε^{κ_B a} |x_k|`
for every coordinate on a site of the birth box. -/
theorem gap_norm_of_gapC (h : KRow) (x : crd (QuC e) → ℝ) (b : Bix) (hε : 0 ≤ (F.P γ).ε) {cf : ℝ}
    (hc : 0 ≤ cf)
    (hg : GapC (W (rowII T F γ L e c h) x) (ofSample (QuC e) x) 0 (zG (rowII T F γ L e c h) x b.1) b.2 cf)
    (k : crd (QuC e)) (hk : k.1.1 ∈ QUBxRowsRef.bbox F γ L b.1 b.2.2.2 ∨
      (k.1 = ((-1 : ℤ), 2) ∧ (0 : ℤ) ∈ QUBxRowsRef.bbox F γ L b.1 b.2.2.2)) :
    ∀ y a a', a ≠ a' → cf / 2 * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) * |x k| ≤
      |I1WRun.lam (birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.1) b.2.1 b.2.2.1)
          (clip L b.2.2.1) (clip L b.2.2.2) y a -
        I1WRun.lam (birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.1) b.2.1 b.2.2.1)
          (clip L b.2.2.1) (clip L b.2.2.2) y a'| := by
  intro y a a' haa
  refine le_trans ?_ (hg.2 y a a' haa)
  have hk' : (zG (rowII T F γ L e c h) x b.1).st.k = b.1 + 1 := zG_k_rowII h x b.1
  have hr : |x k| ≤ rad (ofSample (QuC e) x)
      (I1WRun.boxS F.bp (F.Pr γ (ofSample (QuC e) x)) 0 L (b.1 + 1) b.2.2.2) := by
    rw [← QPBXTCCertP.rd_ofSample (QuC e) x k]
    exact abs_rd_le_radius_R1 _ _ k.1 hk
  have he : 0 ≤ (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) := Real.rpow_nonneg hε _
  show cf / 2 * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) * |x k| ≤
    cf * I1WRun.gB (W (rowII T F γ L e c h) x) (ofSample (QuC e) x) 0 L
      (zG (rowII T F γ L e c h) x b.1).st.k b.2.2.2
  unfold I1WRun.gB
  rw [hk']
  show cf / 2 * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) * |x k| ≤
    cf * (rad (ofSample (QuC e) x)
      (I1WRun.boxS F.bp (F.Pr γ (ofSample (QuC e) x)) 0 L (b.1 + 1) b.2.2.2) *
        (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) / 2)
  exact gap_scale hc he hr

/-- **`cg = 1` at a core own block on `D_c^{gap}`** (route (C), no new gate): every slice gap of `b`'s birth
matrix is `≥ ε^{κ_B m_v} N`. -/
theorem coreGap_one_of_domGap (hϑ : T.ϑ = T.fp.ϑ) (hκ : (kOf T F γ).κB = F.bp.κB) (hε : 0 ≤ (F.P γ).ε)
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (b : PX.FH.BirthRec)
    (hcore : CoreOwnAtP G P v b) (x : crd (QuC e) → ℝ) (hx : x ∈ domRGap T F γ L e c) (N : ℝ)
    (hN : ImbrieModel.SLRows.IsNorm (P.d.pivot (P.d.group v)) x v N) :
    ∀ y a a', a ≠ a' → (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) * N ≤
      |I1WRun.lam (birthOp (W (rowII T F γ L e c (c.rows.get v)) x).P
            (zG (rowII T F γ L e c (c.rows.get v)) x b.k) b.C b.B) (clip L b.B) (clip L b.S) y a -
        I1WRun.lam (birthOp (W (rowII T F γ L e c (c.rows.get v)) x).P
            (zG (rowII T F γ L e c (c.rows.get v)) x b.k) b.C b.B) (clip L b.B) (clip L b.S) y a'| := by
  intro y a a' haa
  obtain ⟨k, hk, hkN⟩ := hN.2
  have hk' := (hcore.2.2.2.2.1 k).mp hk
  have hg2 := gapC2_of_domGap hϑ (c.rows.get v) x hx b hcore.1
  have hg := gap_norm_of_gapC (T := T) (F := F) (γ := γ) (L := L) (e := e) (c := c) (c.rows.get v) x
    (bixRec.symm b) hε (cf := 2) (by norm_num) hg2 k hk' y a a' haa
  have htag : P.d.tag v = (F.P γ).a (b.k + 1) := hcore.2.2.2.2.2.1
  have e2 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [e2, one_mul] at hg
  rw [htag, hκ, ← hkN]
  exact hg

/-- **`CoreLeadR`'s gap clause on `D_c^{gap}`** (`CoreGapR` with `domRGap` in place of `domR`). -/
def CoreGapRGap (T2 : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)
    (Λp : QPBXTCCertP.LeadProv) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T2 F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b → ∀ x ∈ domRGap T2 F γ L e c, ∀ N,
      ImbrieModel.SLRows.IsNorm (P.d.pivot (P.d.group v)) x v N →
        G.cg * (F.P γ).ε ^ ((kOf T2 F γ).κB * P.d.tag v) * N ≤ |Λp.lam L e c (c.rows.get v) b x|

/-- **Route (C) gives `CoreLeadR`'s gap clause at every `G.cg ≤ 1`** on `D_c^{gap}`, from `LamGapLink` alone
(no `GateSide`: the gap clause is in the domain). -/
theorem coreGapRGap_of {Λp : QPBXTCCertP.LeadProv} (hcg : G.cg ≤ 1) (hϑ : T.ϑ = T.fp.ϑ)
    (hκ : (kOf T F γ).κB = F.bp.κB) (hε : 0 ≤ (F.P γ).ε) (hL : LamGapLink Λp T F γ L e c) :
    CoreGapRGap T F γ G C dstar Λp L e n c := by
  intro P _ v b hb x hx N hN
  have hrow : c.rows.get v ∈ c.rows := List.get_mem _ _
  obtain ⟨y, a, a', hle, haa⟩ := hL _ hrow b hb.1 x (domRGap_sub T F γ L e c hx)
  have hlt := coreGap_one_of_domGap hϑ hκ hε P v b hb x hx N hN y a a' haa
  have hN0 : 0 ≤ N := by
    obtain ⟨k, _, hk⟩ := hN.2
    rw [← hk]; exact abs_nonneg _
  have hE : 0 ≤ (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) := Real.rpow_nonneg hε _
  have h1 : G.cg * (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) * N ≤
      1 * (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) * N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcg hE) hN0
  rw [one_mul] at h1
  exact h1.trans (hlt.trans hle)

end RouteC

end QPGateL
