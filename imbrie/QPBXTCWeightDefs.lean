import imbrie.QPBXTCStruct
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCLinkF3
import imbrie.QUBxTree
import imbrie.QPBXYConst

/-! # QPBXTCWeightDefs · package C4 WEIGHT, design round (frozen statements)

Round QA (2026-12-08), package **C4 WEIGHT** of `BX_workorder5_termsC.md`; work order
`BX_workorder6_weight.md` (read it first: verdict, route, risks).

**Verdict on the frozen WEIGHT** (`QPBXTC.WeightStmtC`, at `YRuleF3CO`): **not provable; re-freeze.**
`symW (toL τ) = Π_words 1/m!` is the same number for every labeling of the root
(`QPBXTCFiber.symW_toL`), while `wN` already carries each word's coefficient `|coef| ≤ 1/m!` once and
`M_t` carries the run's `c_m = 2^m/m!` once. Term by term the two `1/m!` cancel, and WEIGHT asks for a
second one: `wN ≤ symW · M_t · …` is `Π_w m_w! · wN ≤ M_t e^{C_w n} ε^{(1−ρ_w) n}`. PX words have
no length cap (`Weak.Word`), the actual tree has up to `n/8` colleagues (`QUWt.size_F3`), and the
only slack is `ε^{−(ρ_w n − W)}`. So `Π m_w!` with `m ≍ n/8` must be absorbed by `e^{C n}`:
false once the leaves are near their majorants and `n` is large (`exists_factorial_gt_exp`). The
second factor is not needed by the run's weights; it is FIBERSYM's way of paying the up to `Π m!`
labeled terms of one sorted code (`toTermC` sorts the colleague slots by `(anchor, code)`), and
those terms exist (equal-anchor colleague slots, e.g. one shell repeated in a word, with different
labels on their principal slots).

**Replacement** (this file, §1): WEIGHT without `symW` (`WeightStmtC0`), and FIBER's count as a
fiber length (`FiberLenStmtC`, `≤ 1` expected once the encoder breaks anchor ties by slot index,
not by code; work order §2). `fiber_of_splitC0` (proved) is `fiber_of_splitC` for this split.

**The route to `WeightStmtC0`** (§§2–4, frozen statements): the monomial weight `wCut` (labels do
not enter `wN`), the run-level majorant `CoreStmt` (induction along the run, as `linv_run`), the
inputs `PrefixSharpStmt` (prefix leaves strong without `τ₀`), `ResOneCellStmt` (residual leaves
are one-cell, hence weak stops of class `StopClass23`), and the proved arithmetic: the crowd reserve
(`crowd_reserve`), the constant rows (`cw_row`, `rho_row0`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cover QPBXT
  QPBXTC QPBXTCLink QUBxTree

namespace QPBXTCWeight

open CLEx

/-! ## 0. The verdict, formally: `m!` is not `e^{O(m)}` -/

/-- A product of numbers in `[0, 1]` is at most `1`. -/
theorem prod_fin_le_one : ∀ {m : ℕ} (f : Fin m → ℝ), (∀ k, 0 ≤ f k) → (∀ k, f k ≤ 1) →
    ∏ k, f k ≤ 1
  | 0, _, _, _ => by simp
  | m + 1, f, h0, h1 => by
      rw [Fin.prod_univ_succ]
      have ih := prod_fin_le_one (fun k : Fin m => f k.succ) (fun k => h0 _) fun k => h1 _
      have hp : 0 ≤ ∏ k : Fin m, f k.succ := Finset.prod_nonneg fun k _ => h0 _
      calc f 0 * ∏ k : Fin m, f k.succ ≤ 1 * 1 := mul_le_mul (h1 0) ih hp zero_le_one
        _ = 1 := one_mul 1

/-- `symW ≤ 1` for every labeled term. -/
theorem symW_le_one {L : ℕ} : ∀ τ : LEx L, QPBXY.symW τ ≤ 1
  | .opq _ => by simp [QPBXY.symW]
  | .un _ _ _ _ a => by simpa [QPBXY.symW] using symW_le_one a
  | .word _ _ _ _ a0 m _ _ _ as => by
      simp only [QPBXY.symW]
      have hf1 : (1 : ℝ) ≤ ((m.factorial : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos m)
      have h1 : ((m.factorial : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf1
      have h0 : 0 ≤ ((m.factorial : ℕ) : ℝ)⁻¹ := by positivity
      have h2 := symW_le_one a0
      have h2' := (QPBXY.symW_pos a0).le
      have h3 : ∏ k : Fin m, QPBXY.symW (as k) ≤ 1 :=
        prod_fin_le_one _ (fun k => (QPBXY.symW_pos (as k)).le) fun k => symW_le_one (as k)
      have h3' : 0 ≤ ∏ k : Fin m, QPBXY.symW (as k) :=
        Finset.prod_nonneg fun k _ => (QPBXY.symW_pos (as k)).le
      calc ((m.factorial : ℕ) : ℝ)⁻¹ * QPBXY.symW a0 * ∏ k : Fin m, QPBXY.symW (as k)
          ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by ring

/-- **A word with `m` colleagues has `symW ≤ 1/m!`**: the frozen WEIGHT at a term whose shadow is
such a word demands `m! · wN ≤ M_t e^{C_w n} ε^{n − ρ_w n}`. -/
theorem symW_word_le {L : ℕ} (c : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : LEx L) (m : ℕ)
    (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → LEx L) :
    QPBXY.symW (.word c S0 z0 z0' a0 m S z z' as) ≤ ((m.factorial : ℕ) : ℝ)⁻¹ := by
  simp only [QPBXY.symW]
  have h0 : 0 ≤ ((m.factorial : ℕ) : ℝ)⁻¹ := by positivity
  have h2 := symW_le_one a0
  have h2' := (QPBXY.symW_pos a0).le
  have h3 : ∏ k : Fin m, QPBXY.symW (as k) ≤ 1 :=
    prod_fin_le_one _ (fun k => (QPBXY.symW_pos (as k)).le) fun k => symW_le_one (as k)
  have h3' : 0 ≤ ∏ k : Fin m, QPBXY.symW (as k) :=
    Finset.prod_nonneg fun k _ => (QPBXY.symW_pos (as k)).le
  calc ((m.factorial : ℕ) : ℝ)⁻¹ * QPBXY.symW a0 * ∏ k : Fin m, QPBXY.symW (as k)
      ≤ ((m.factorial : ℕ) : ℝ)⁻¹ * 1 * 1 := by gcongr
    _ = _ := by ring

/-- **No exponential pays a factorial**: for every `C` there is `m` with `e^{C m} < m!`. With
`n ≥ 8m` (a word with `m ≍ n/8` colleagues) no constant `C_w` makes the frozen WEIGHT follow
from per-leaf majorants. -/
theorem exists_factorial_gt_exp (C : ℝ) : ∃ m : ℕ, Real.exp (C * m) < (m.factorial : ℝ) := by
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop (Real.exp C)
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨m, hm⟩ := hev
  refine ⟨m, ?_⟩
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have e1 : Real.exp (C * m) = Real.exp C ^ m := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [e1]
  rwa [div_lt_one hf] at hm

/-! ## 1. The replacement split -/

section Replace
variable {F : RuleFam} {γ : ℝ}

/-- **WEIGHT, re-frozen** (`WeightStmtC` without `symW`): at every capped shell, every surviving
term's row-free weight is at most `M_t e^{C_w n} ε^{n − ρ_w n}`. Paper: CP2-B (10.1), factor by
factor along the tree (work order §3). -/
def WeightStmtC0 (Y : YRuleC F γ) (K Cw ρw : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
        QPBXY.wN K (toL τ) ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
          Real.exp (Cw * grade F γ ω L j i) *
          (F.P γ).ε ^ ((grade F γ ω L j i : ℝ) - ρw * grade F γ ω L j i)

/-- **FIBER-LEN** (replaces FIBERSYM): every fiber of a capped shell has at most `e^{C_f n}`
terms. Expected with `C_f = 0` (length `≤ 1`) after the encoder change of work order §2; at the
current `toTermC` the fibers reach `Π m!` (not proved; see the module doc). -/
def FiberLenStmtC (Y : YRuleC F γ) (Cf : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ T ∈ codesC (toLExpC Y) L ω j i t,
        ((((ltsC (toLExpC Y) L ω j i t).filter
          fun τ => decide ((toLExpC Y).code L ω j i t τ = T)).length : ℕ) : ℝ) ≤
          Real.exp (Cf * grade F γ ω L j i)

/-- **FIBER from STRUCT, KEPT, WEIGHT0, FIBER-LEN and the budget** (the replacement of
`QPBXTC.fiber_of_splitC`). -/
theorem fiber_of_splitC0 {Y : YRuleC F γ} {c : QPBX.Consts} {K Cw Cf ρw : ℝ} (hK0 : 0 ≤ K)
    (hS : StructStmtC Y K) (hK : KeptStmtC Y) (hW : WeightStmtC0 Y K Cw ρw)
    (hF : FiberLenStmtC Y Cf) (hB : BudgetStmtC Y c) (hCw : Cw + Cf ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) : FiberStmtC Y c := by
  intro L ω j i t hf T hT
  set X := toLExpC Y
  set n := grade F γ ω L j i with hn
  set U := QPBXA.ubound (F := F) (γ := γ) c L ω j i t
  set kf := QPBX.keptFac F γ L ω j i T
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hkf : 0 ≤ kf := QPBXY.keptFac_nonneg F γ L ω j i T
  set fl := (ltsC X L ω j i t).filter fun τ => decide (X.code L ω j i t τ = T)
  set e := Real.exp (-(Cf * n)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hper : ∀ τ ∈ fl, ‖lEvalC τ‖ ≤ e * (U * kf) := by
    intro τ hτ
    obtain ⟨hτl, hτc⟩ := List.mem_filter.mp hτ
    have hcode : X.code L ω j i t τ = T := by simpa using hτc
    set eF := QPBXY.eFac F γ (ersYC Y L ω j i t τ)
    have heF : 0 ≤ eF := QPBXY.eFac_nonneg hε0 hτ0 _
    have h1 := hS L ω j i t hf τ hτl
    have h2 := hK L ω j i t hf τ hτl
    rw [hcode] at h2
    have h3 := hW L ω j i t hf τ hτl
    have hwN := QPBXY.wN_nonneg hK0 (toL τ)
    have hexp := Real.exp_pos (Cw * n)
    have hεp := Real.rpow_pos_of_pos hε0 ((n : ℝ) - ρw * n)
    have hM : 0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t := by
      by_contra hneg
      push Not at hneg
      have : Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (Cw * n) *
          (F.P γ).ε ^ ((n : ℝ) - ρw * n) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hexp) hεp
      linarith
    have hub := QPBXA.perTerm_le_ubound (F := F) (γ := γ) c (L := L) (ω := ω) (j := j) (i := i)
      (t := t) hε0 hε1 hτ0 hτ1 hκ hM (ρw * n) (ersYC Y L ω j i t τ)
      (mul_le_mul_of_nonneg_right hρ hn0) (hB L ω j i t τ).1 (hB L ω j i t τ).2
    have hexp' : Real.exp ((Cw + Cf) * n) ≤ Real.exp (c.Cbx * n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCw hn0)
    have hsplit : Real.exp (Cw * n) = e * Real.exp ((Cw + Cf) * n) := by
      rw [he, ← Real.exp_add]; ring_nf
    calc ‖lEvalC τ‖
        ≤ QPBXY.wN K (toL τ) * QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) := h1
      _ ≤ QPBXY.wN K (toL τ) * (kf * eF) := mul_le_mul_of_nonneg_left h2 hwN
      _ ≤ (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (Cw * n) *
            (F.P γ).ε ^ ((n : ℝ) - ρw * n)) * (kf * eF) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg hkf heF)
      _ = e * ((Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp ((Cw + Cf) * n) *
            (F.P γ).ε ^ ((n : ℝ) - ρw * n) * eF) * kf) := by rw [hsplit]; ring
      _ ≤ e * ((Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (c.Cbx * n) *
            (F.P γ).ε ^ ((n : ℝ) - ρw * n) * eF) * kf) := by
          gcongr
      _ ≤ e * (U * kf) := by
          gcongr
          exact hub
  have hU : 0 ≤ U * kf := by
    obtain ⟨τ, hτ, hcode⟩ := mem_codesC X L ω j i t hT
    have hτf : τ ∈ fl := List.mem_filter.mpr ⟨hτ, by simpa using hcode⟩
    have h := (norm_nonneg _).trans (hper τ hτf)
    by_contra hc
    push Not at hc
    have := mul_neg_of_pos_of_neg he0 hc
    linarith
  have hsum : (fl.map fun τ => ‖lEvalC τ‖).sum ≤ (fl.map fun _ => e * (U * kf)).sum :=
    List.sum_le_sum fun τ hτ => hper τ hτ
  have hconst : (fl.map fun _ => e * (U * kf)).sum = (fl.length : ℝ) * (e * (U * kf)) := by
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  have hlen : (fl.length : ℝ) ≤ Real.exp (Cf * n) := hF L ω j i t hf T hT
  have hee : Real.exp (Cf * n) * e = 1 := by
    rw [he, ← Real.exp_add]; simp
  calc ‖fiberC X L ω j i t T‖
      = ‖(fl.map lEvalC).sum‖ := rfl
    _ ≤ (fl.map fun τ => ‖lEvalC τ‖).sum := by
        have := QPBXY.norm_list_sum_le (fl.map lEvalC)
        simpa [List.map_map, Function.comp_def] using this
    _ ≤ (fl.length : ℝ) * (e * (U * kf)) := hsum.trans_eq hconst
    _ ≤ Real.exp (Cf * n) * (e * (U * kf)) :=
        mul_le_mul_of_nonneg_right hlen (mul_nonneg he0.le hU)
    _ = U * kf := by rw [← mul_assoc, hee, one_mul]

end Replace

section ReplaceF3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **FIBER at `YRuleF3CO` from the re-frozen split** (budget proved; the replacement of
`QPBXTCLink.fiber_F3_of_splitCO`). -/
theorem fiber_F3_of_splitCO0 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {K Cw Cf ρw : ℝ}
    (hK0 : 0 ≤ K) (hS : StructStmtC (YRuleF3CO (P := P) (q := q) γ) K)
    (hK : KeptStmtC (YRuleF3CO (P := P) (q := q) γ))
    (hW : WeightStmtC0 (YRuleF3CO (P := P) (q := q) γ) K Cw ρw)
    (hF : FiberLenStmtC (YRuleF3CO (P := P) (q := q) γ) Cf)
    (hCw : Cw + Cf ≤ QPConstEx.CT2 / 2) (hρ : ρw ≤ QPConstEx.ρT2) :
    FiberStmtC (YRuleF3CO (P := P) (q := q) γ) (QXFinal3.cBX q) := by
  have hε := QXFinal.eps_X hγ
  refine fiber_of_splitC0 hK0 hS hK hW hF
    (QPBXTCStop.budget_YRuleYCx _ _ _ _ _ (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2])
      (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2])) hCw hρ hε.1 hε.2 ?_ ?_ ?_
  · exact QPConstEx.τT_pos _
  · exact QPConstEx.τT_le_one _
  · exact QPConstEx.κT_pos.le

end ReplaceF3

/-! ## 2. The monomial weight with a cut (labels do not enter `wN`) -/

section Mono
variable {L : ℕ}

/-- **The row-free weight of a monomial under a cut**: `wN` of any of its labelings (`WNEqStmt`).
Opaque factors (old subtrees, leaves, residuals, cut notes) by their norms; `pinch` `1`, `offd` `2`,
`conj T` `‖T‖‖T*‖`; a word `|c| 2^m`; a shell (carrier word of `toL`) `2^n |c| K`. -/
def wCut (K : ℝ) (cut : Note L → Bool) : CEx L → ℝ
  | .tex e => ‖CEx.ceval (.tex e)‖
  | .leaf k X => ‖CEx.ceval (.leaf k X)‖
  | .pinch e => wCut K cut e
  | .offd e => 2 * wCut K cut e
  | .res lg e n sh D => ‖CEx.ceval (.res lg e n sh D)‖
  | .conj T e => ‖T‖ * ‖star T‖ * wCut K cut e
  | .word c s m sh => |c| * 2 ^ m * wCut K cut s * ∏ k : Fin m, wCut K cut (sh k)
  | .shell _ c _ p n _ cs => 2 ^ n * (|c| * K) * wCut K cut p * ∏ k : Fin n, wCut K cut (cs k)
  | .note m e => if cut m then ‖CEx.ceval (.note m e)‖ else wCut K cut e

/-- **WNEQ** (mechanical): `wN` is the same for every labeling of a monomial, and equals `wCut`.
Route: induction on `e` along `labelingsC`; `QPBXTCStruct.wN_toL_shell` at shells; `kB` values. -/
def WNEqStmt : Prop :=
  ∀ (L : ℕ) (K : ℝ) (cut : Note L → Bool) (e : CEx L),
    ∀ τ ∈ labelingsC (stdPlanC cut) e, QPBXY.wN K (toL τ) = wCut K cut e

end Mono

/-! ## 3. Stops, leaves, the run-level majorant -/

/-- **A weak-stop family below `q`**: positions extending `q`, a `Stops23` family. -/
def StopsBelow (t : AT) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ) (q : List ℕ) (Fs : Finset (List ℕ)) : Prop :=
  (∀ p ∈ Fs, q <+: p) ∧ QUY1Sharp.Stops23 t ρ s θ Fs

section Run
variable (F : RuleFam) (γ : ℝ)

/-- **PREFIX-S1** (prefix leaves strong, without the `τ₀^{−(p−1)}` of `PrefixStrongStmt`): every
ordinary record, pending record and positive atom of the start obeys
`‖F‖ ≤ α (Γε)^p (ε^{κ_pre})^{−(p−1)}`. Route: `QPBXYPre.prefixStrong_of` with `τ := 1` (its
arithmetic `p2_le_strong` allows any `0 < τ ≤ 1`); for pending records and atoms the same P2 (c)
bound, if `I1YP2` gives it for their roster names (**unverified**). -/
def PrefixSharpStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω →
    (∀ x : (St F γ ω L 0).ord.idx,
      ‖((St F γ ω L 0).ord.entry x).op‖ ≤ ((St F γ ω L 0).ord.entry x).weight *
        ((F.P γ).Γ * (F.P γ).ε) ^ ((St F γ ω L 0).ord.entry x).grade *
        (((F.n γ).ε ^ (F.n γ).κpre)⁻¹) ^ (((St F γ ω L 0).ord.entry x).grade - 1)) ∧
    (∀ x : (St F γ ω L 0).pend.idx,
      ‖((St F γ ω L 0).pend.entry x).op‖ ≤ ((St F γ ω L 0).pend.entry x).weight *
        ((F.P γ).Γ * (F.P γ).ε) ^ ((St F γ ω L 0).pend.entry x).grade *
        (((F.n γ).ε ^ (F.n γ).κpre)⁻¹) ^ (((St F γ ω L 0).pend.entry x).grade - 1)) ∧
    (∀ a : (St F γ ω L 0).aIdx, ((St F γ ω L 0).atom a).IsPos →
      ‖((St F γ ω L 0).atom a).op‖ ≤ ((St F γ ω L 0).atom a).weight *
        ((F.P γ).Γ * (F.P γ).ε) ^ ((St F γ ω L 0).atom a).grade *
        (((F.n γ).ε ^ (F.n γ).κpre)⁻¹) ^ (((St F γ ω L 0).atom a).grade - 1))

/-- **RES-ONE**: every residual leaf of the tree of a capped root is one-cell in the root's
partition (CP2-B §1: "aggregate origins: one cell after retirement"; `QUTreeLeaf`'s release step
`lb_release`). So residual leaves are weak stops of class `StopClass23`. -/
def ResOneCellStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (p : List ℕ) (ms c : ℕ) (iv : Finset ℕ),
        QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p = some (.leaf .res ms c iv) →
          QUY1Sharp.OneCell (QPBXY.rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j)) p

/-- The right side of CORE for a record of weight `α`, grade `p`, tree `y`, stop family `Fs` in `t`. -/
def coreRHS (B : ℝ) (y t : AT) (Fs : Finset (List ℕ)) (α : ℝ) (p : ℕ) : ℝ :=
  B ^ y.gens * α * (F.P γ).Γ ^ p *
    (F.P γ).ε ^ ((p : ℝ) - (QUY1Tree.wMass t Fs : ℝ) - (F.P γ).κ * p)

/-- **CORE** (the run-level weight majorant; CP2-B (10.1) before the root): for every record (ordinary,
pending, positive atom) of every state of the run, placed at a position `q` of any tree `t` whose
`Cls` positions and residual leaves are weak-stop positions, and matched there by `TL` at any cut:
its monomial weight is at most `B^{gens} α Γ^p ε^{p − W − κ p}`, `W` the mass of a weak-stop family
below `q`. Route: induction along the run (`linv_run`'s pattern: start, pass, step), inner induction on
the constructors (work order §3). Expected with `B = 8 K_st` (one factor per colleague shell). -/
def CoreStmt (K B : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω → F.HardIn L ω →
    ∀ (j : ℕ) (cut : Note L → Bool) (t : AT) (Cls : List ℕ → Prop) (ρ : ℕ → ℕ) (s : ℕ) (θ : ℝ),
      (∀ p, Cls p → QUY1Sharp.StopClass23 t ρ s θ p) →
      (∀ p ms c iv, QUY1Tree.sub t p = some (.leaf .res ms c iv) →
        QUY1Sharp.StopClass23 t ρ s θ p) →
      (∀ (i : (St F γ ω L j).ord.idx) (q : List ℕ),
        QUY1Tree.sub t q = some ((runTrees F γ ω L j).ord i) →
        TL t cut Cls q ((texCAt F γ ω L j).ord i) →
        ∃ Fs, StopsBelow t ρ s θ q Fs ∧
          wCut K cut ((texCAt F γ ω L j).ord i) ≤
            coreRHS F γ B ((runTrees F γ ω L j).ord i) t Fs
              ((St F γ ω L j).ord.entry i).weight ((St F γ ω L j).ord.entry i).grade) ∧
      (∀ (x : (St F γ ω L j).pend.idx) (q : List ℕ),
        QUY1Tree.sub t q = some ((runTrees F γ ω L j).pend x) →
        TL t cut Cls q ((texCAt F γ ω L j).pend x) →
        ∃ Fs, StopsBelow t ρ s θ q Fs ∧
          wCut K cut ((texCAt F γ ω L j).pend x) ≤
            coreRHS F γ B ((runTrees F γ ω L j).pend x) t Fs
              ((St F γ ω L j).pend.entry x).weight ((St F γ ω L j).pend.entry x).grade) ∧
      (∀ (a : (St F γ ω L j).aIdx) (q : List ℕ), ((St F γ ω L j).atom a).IsPos →
        QUY1Tree.sub t q = some ((runTrees F γ ω L j).atom a) →
        TL t cut Cls q ((texCAt F γ ω L j).atom a) →
        ∃ Fs, StopsBelow t ρ s θ q Fs ∧
          wCut K cut ((texCAt F γ ω L j).atom a) ≤
            coreRHS F γ B ((runTrees F γ ω L j).atom a) t Fs
              ((St F γ ω L j).atom a).weight ((St F γ ω L j).atom a).grade)

end Run

/-! ## 4. Arithmetic (proved) -/

/-- **The crowd reserve pays** (doubt 2): with `Γ = ε^{161}` (`B = 162`), `ε ≤ δ_aux ≤ 1`,
`ε ≤ 1/2`, reserve `d = n_g − P_g ≥ 1` and paid grade `P ≤ 39 d` (`β = 39/40`): the crowd leaf's
weak bound at the original grade, `2 α Γ^{P+d}` (the `2` of `offd`), is at most the strong bound at
the paid grade with the reserve, `α δ_aux^d Γ^P ε^P` (`δ_aux ≤ 1` is not needed). -/
theorem crowd_reserve {ε δ : ℝ} (h0 : 0 < ε) (hεδ : ε ≤ δ) (hε2 : ε ≤ 1 / 2)
    {d P : ℕ} (hd : 1 ≤ d) (hP : P ≤ 39 * d) :
    2 * (ε ^ 161) ^ (P + d) ≤ δ ^ d * (ε ^ 161) ^ P * ε ^ P := by
  have hε1 : ε ≤ 1 := by linarith
  have hδd : ε ^ d ≤ δ ^ d := pow_le_pow_left₀ h0.le hεδ d
  -- `2 ε^{161 d} ≤ ε^{d + P}`: the exponent gap `160 d − P ≥ 121 d ≥ 1`
  set k := 160 * d - P with hkdef
  have hk : 1 ≤ k := by omega
  have hgap : 2 * ε ^ k ≤ 1 := by
    have : ε ^ k ≤ ε ^ 1 := pow_le_pow_of_le_one h0.le hε1 hk
    linarith [pow_one ε]
  have hk' : 161 * (P + d) = 161 * P + (d + P + k) := by omega
  have e1 : (ε ^ 161) ^ (P + d) = ε ^ (161 * P) * (ε ^ (d + P) * ε ^ k) := by
    rw [← pow_mul, hk', pow_add, pow_add ε (d + P) k]
  have e2 : (ε ^ 161) ^ P = ε ^ (161 * P) := by rw [← pow_mul]
  rw [e1, e2]
  have hA : 0 ≤ ε ^ (161 * P) := by positivity
  have hB : 0 ≤ ε ^ (d + P) := by positivity
  calc 2 * (ε ^ (161 * P) * (ε ^ (d + P) * ε ^ k))
      = ε ^ (161 * P) * ε ^ (d + P) * (2 * ε ^ k) := by ring
    _ ≤ ε ^ (161 * P) * ε ^ (d + P) * 1 := by gcongr
    _ = ε ^ d * ε ^ (161 * P) * ε ^ P := by rw [pow_add]; ring
    _ ≤ δ ^ d * ε ^ (161 * P) * ε ^ P := by gcongr

/-- `log (8 K_st) ≤ 100` (`8 K_st ≈ 1.59·10¹¹ ≤ 2^{100} ≤ e^{100}`). -/
theorem log_8Kst_le : Real.log (8 * QPBXTCStruct.Kst) ≤ 100 := by
  have hpos : (0 : ℝ) < 8 * QPBXTCStruct.Kst := by norm_num [QPBXTCStruct.Kst]
  rw [Real.log_le_iff_le_exp hpos]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h100 : (2 : ℝ) ^ 100 ≤ Real.exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num) h2 100
  rw [← Real.exp_nat_mul] at h100
  have : (8 * QPBXTCStruct.Kst : ℝ) ≤ 2 ^ 100 := by norm_num [QPBXTCStruct.Kst]
  calc (8 * QPBXTCStruct.Kst : ℝ) ≤ 2 ^ 100 := this
    _ ≤ Real.exp ((100 : ℕ) * 1) := h100
    _ = Real.exp 100 := by norm_num

/-- **The `C` row**: `C_w = (1/8 + 1/40) log(8 K_st) + 1` (one `8K_st` per colleague, `≤ n/8`
colleagues, plus the root's `8 K_st/K_sh` absorbed by `n ≥ 40`) with `C_f = 0` fits `C_T2/2`. -/
theorem cw_row : (1 / 8 + 1 / 40) * Real.log (8 * QPBXTCStruct.Kst) + 1 + 0 ≤ QPConstEx.CT2 / 2 := by
  have h := log_8Kst_le
  have : (1 / 8 + 1 / 40) * Real.log (8 * QPBXTCStruct.Kst) ≤ (1 / 8 + 1 / 40) * 100 := by
    gcongr
  norm_num [QPConstEx.CT2] at this ⊢
  linarith

/-- **The `ρ` row**: `W ≤ 3n/20` (`QUTreeF3.wMass_F3`) plus the prefix loss `κ n` (`κ = κ_pre =
5·10⁻⁶`) is at most `ρ_wT = 3/20 + 2·10⁻⁵ ≤ ρ_T2 = 9/25`. -/
theorem rho_row0 : (3 / 20 : ℝ) + QPConstEx.κT ≤ QPBXY.ρwT ∧ QPBXY.ρwT ≤ QPConstEx.ρT2 :=
  ⟨by norm_num [QPConstEx.κT, QPBXY.ρwT], QPBXY.rho_row⟩

end QPBXTCWeight
