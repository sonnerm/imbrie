import imbrie.QPBXTCCertYC
import imbrie.QPFRowA8
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCSel
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertB
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertY
import imbrie.QPFRow
import imbrie.QPFRowII
import imbrie.I1Gate
import imbrie.QPDRCert
import imbrie.QUBxRowsDR

/-! # QPBXTCCertYH · Y-TRI against the gate's core gap `cg = 1/2`

Round of 2026-12-08. Log: `QP_CERTYH_log.md`. Context: `QPBXTCCertY` proved Y-TRI (`yTri_F3`) under
`YThrF3.cg_ge : 1 ≤ G.cg`; the gate gives `cg = 1/2` only (`QPFRowA8.gap_norm_rowII`, `gate_one_not_two`).

**§0 Step 0 (proved).**
* `κB_T3_eq_bp`: the `κ_B` of `CoreLeadR` (`(kOf T3 F3 γ).κB = T3.K.κB`) and the `κ_B` of the gate threshold
  (`F3.bp.κB`) are the same constant, by `rfl`; its value is `2.5·10⁻⁶` (`κB_T3_val`).
* `coreGap_half_of_gate`: at a core own block `(v, b)` of a plan (`CoreOwnAtP`), on `D_c`, every slice gap of
  `b`'s birth matrix in `x`'s own run (at `rowII`, clock `b.k`) is `> (1/2) ε^{κ_B m_v} N`, `m_v = P.d.tag v`,
  `N` the sup norm of `x` on `v`'s pivot block (`IsNorm`), i.e. exactly `CoreLeadR`'s exponent and norm.
* `coreGapR_of_gate`: `CoreLeadR`'s gap clause (`CoreGapR`) at every `G` with `G.cg ≤ 1/2`, from the gate's
  side conditions (`GateSide`: the birth is in `bixG`, `UniqB`, `B ∩ Λ ≠ ∅`) and the one missing link
  `LamGapLink` (`|Λp.lam|` dominates some slice gap of the birth matrix; `Λp` is abstract).
* `gate_one_not_g0`: the gate does not deliver `cg = 4/5` either (gated gap `(3/4) r ε^{κ_B m}`);
  `two_le_pB`: `p_B ≥ 2` whenever the block has `≥ 2` levels, so the sharp factor `3^{1/(2p_B)}/2 ≤ 3^{1/4}/2 < 0.66`.

**§1 The obstruction (proved).** `g0_lt_cg_of_core`: in every triangular plan, a row with a core own block at
`G` (`CoreOwnP`) forces `g₀ < G.cg` (when `0 < ε`, `0 < b̃`): `slope_ge` (`s_v ≥ g₀ ε^{κ_B m}`, a field of
`TriPlan`, i.e. of the target `YTriStmtP`) and `slope_le` (`s_v ≤ g'_v − own block`, `g'_v ≤ cg ε^{κ_B m}`).
At `T3` (`g₀ = 4/5`): `allFree_of_cg_le` (if `G.cg ≤ 4/5`, every row of every admissible plan is free) and
`yTri_allFree_of_cg_le` (so `YTriStmtP` at such `G` asks for plans with free own blocks ONLY). No choice of
`B`, `ρ`, `c₁` enters: Y-TRI with core pivots does not close at `cg = 1/2` at `T3`.

**§2 Y-TRI at `cg ≥ c₀` for any `c₀ > 4/5` (proved).** `kcNum_T3C` (`B = 4`, `ρ = 1/12`, `c₁ = 14`
unchanged; DR (10.3) with `η₀ = c₀ − 4/5` in place of `1/5`), `YThrF3C`, `yTri_F3C`, `selCert_field_YC`,
`yTri_F3C_selY`, `selCertField_selYC`; `c0_gt_of_yThrF3C` (`4/5 < c₀` is forced), `yThrF3C_of_yThrF3` (the old
thresholds are the case `c₀ = 1`).

**§3 The free-only route at `cg ≥ 1/2` (proved, conditional on a strengthened slot statement).**
`YSlotsFreeR` (`YSlotsR` with every own block free), `YThrF3H` (`cg_ge : 1/2 ≤ G.cg`), `yTri_F3H`,
`selCert_field_YH`, `yTri_F3H_selY`, `selCertField_selYH`. By §1 this is the only form Y-TRI can take at
`cg < 4/5`.

**§4 Lowering `g₀` instead (numerics only).** `alt_g0_numerics`: at `g₀ = 2/5 < 1/2`, `B = 15/2`, `ρ = 1/21`,
`c₁ = 14` satisfy the three KC conditions. Not wired: `g₀` is a field of `T3` (moment constant
`K_m = max(1, C_R/g₀)`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS QPRun QPT2Cat QPT2Cover QPBXT QPBXTCStop

namespace QPBXTCCertYH

open QPBXTC.CLEx QPBXTCSel QPBXTCCert QPBXTCCertB QPBXTCCertP QPBXTCCertY QPBXTCCertYC

/-! ## 0. Step 0: the two `κ_B`, and what the gate gives `CoreLeadR` -/

section Step0

/-- **The `κ_B` of `CoreLeadR` is the `κ_B` of the gate threshold** at `T3`, `F3` (definitional). -/
theorem κB_T3_eq_bp (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB = (QXFinal3.F3 P q).bp.κB := rfl

/-- Its value: `κ_B = κ_T/2 = 2.5·10⁻⁶`. -/
theorem κB_T3_val (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB = 1 / 400000 := by
  show QPConstEx.κBT = _
  norm_num [QPConstEx.κBT, QPConstEx.κT]

/-- `g₀ = 4/5` at `T3`. -/
theorem g0_T3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).g0 = 4 / 5 := rfl

end Step0

section Gate
open QPFRow QPFRowA8
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
  {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}

/-- **The gate's side conditions at the pivot births** read by the kept rows (A8's `UniqT`, `B ∩ Λ ≠ ∅`, and
that the pivot birth is a birth of the row's history before its clock, `bixG`). -/
def GateSide (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) : Prop :=
  ∀ h ∈ c.rows, ∀ b ∈ c.piv, b.k < h.t →
    bixRec.symm b ∈ bixG (rowII T F γ L e c h) ∧ UniqB (rowII T F γ L e c h) (bixRec.symm b) ∧
      (clip L b.B).Nonempty

/-- **What the gate gives at a core own block, in `CoreLeadR`'s variables.** At a core own block `(v, b)` of a
plan and `x ∈ D_c`: every slice gap of `b`'s birth matrix in `x`'s own run exceeds `(1/2) ε^{κ_B m_v} N`, with
`κ_B = (kOf T F γ).κB` (given `hκ`, true at `T3`/`F3` by `κB_T3_eq_bp`), `m_v = P.d.tag v = a_{b.k+1}`, and `N`
the sup norm of `x` on `v`'s pivot block (the norm of `CoreLeadR`). -/
theorem coreGap_half_of_gate (hκ : (kOf T F γ).κB = F.bp.κB) (hϑ : T.ϑ = T.fp.ϑ) (hε : 0 ≤ (F.P γ).ε)
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (b : PX.FH.BirthRec)
    (hcore : CoreOwnAtP G P v b)
    (hbix : bixRec.symm b ∈ bixG (rowII T F γ L e c (c.rows.get v)))
    (hU : UniqB (rowII T F γ L e c (c.rows.get v)) (bixRec.symm b)) (hB : (clip L b.B).Nonempty)
    (x : crd (QuC e) → ℝ) (hx : x ∈ domR T F γ L e c) (N : ℝ)
    (hN : ImbrieModel.SLRows.IsNorm (P.d.pivot (P.d.group v)) x v N) :
    ∀ y a a', a ≠ a' → 1 / 2 * (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) * N <
      |I1WRun.lam (birthOp (W (rowII T F γ L e c (c.rows.get v)) x).P
            (zG (rowII T F γ L e c (c.rows.get v)) x b.k) b.C b.B) (clip L b.B) (clip L b.S) y a -
        I1WRun.lam (birthOp (W (rowII T F γ L e c (c.rows.get v)) x).P
            (zG (rowII T F γ L e c (c.rows.get v)) x b.k) b.C b.B) (clip L b.B) (clip L b.S) y a'| := by
  intro y a a' haa
  obtain ⟨k, hk, hkN⟩ := hN.2
  have hk' := (hcore.2.2.2.2.1 k).mp hk
  have htst : bixRec (bixRec.symm b) ∈ c.piv := by rw [Equiv.apply_symm_apply]; exact hcore.1
  have hG := domGated_rowII hϑ (c.rows.get v) x hx (bixRec.symm b) hbix htst
  have hpos := gB_pos_of_gate (rowII T F γ L e c (c.rows.get v)) x (bixRec.symm b) hbix hU hε hB hG
  have hg := gap_norm_rowII (T := T) (F := F) (γ := γ) (L := L) (e := e) (c := c) (c.rows.get v) x
    (bixRec.symm b) hbix hU hε hpos hG k hk' y a a' haa
  have htag : P.d.tag v = (F.P γ).a (b.k + 1) := hcore.2.2.2.2.2.1
  rw [htag, hκ, ← hkN]
  exact hg

/-- **The missing link** (not in Lean: `Λp` is abstract): at every pivot birth `b` read by a kept row `h` and
every `x ∈ D_c`, `|Λp.lam|` dominates some slice gap of `b`'s birth matrix in `x`'s own run. -/
def LamGapLink (Λp : QPBXTCCertP.LeadProv) (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (c : T2Class) : Prop :=
  ∀ h ∈ c.rows, ∀ b ∈ c.piv, ∀ x ∈ domR T F γ L e c, ∃ y a a',
    |I1WRun.lam (birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.k) b.C b.B)
          (clip L b.B) (clip L b.S) y a -
        I1WRun.lam (birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.k) b.C b.B)
          (clip L b.B) (clip L b.S) y a'| ≤ |Λp.lam L e c h b x| ∧ a ≠ a'

/-- **`CoreLeadR`'s gap clause** (the second conjunct, without the homogeneity clause). -/
def CoreGapR (T2 : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)
    (Λp : QPBXTCCertP.LeadProv) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T2 F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b → ∀ x ∈ domR T2 F γ L e c, ∀ N, ImbrieModel.SLRows.IsNorm (P.d.pivot (P.d.group v)) x v N →
      G.cg * (F.P γ).ε ^ ((kOf T2 F γ).κB * P.d.tag v) * N ≤ |Λp.lam L e c (c.rows.get v) b x|

/-- `CoreLeadR`'s two clauses: homogeneity and `CoreGapR`. -/
theorem coreGapR_of_coreLeadR {Λp : QPBXTCCertP.LeadProv}
    (h : CoreLeadR T F γ G C dstar Λp L e n c) : CoreGapR T F γ G C dstar Λp L e n c :=
  fun P hA v b hb => (h P hA v b hb).2

/-- **`CoreLeadR`'s gap clause at every `G` with `cg ≤ 1/2`, from the gate** (A8 at `rowII`), given the gate's
side conditions and the link `LamGapLink`. -/
theorem coreGapR_of_gate {Λp : QPBXTCCertP.LeadProv} (hcg : G.cg ≤ 1 / 2)
    (hκ : (kOf T F γ).κB = F.bp.κB) (hϑ : T.ϑ = T.fp.ϑ) (hε : 0 ≤ (F.P γ).ε)
    (hS : GateSide T F γ L e c) (hL : LamGapLink Λp T F γ L e c) :
    CoreGapR T F γ G C dstar Λp L e n c := by
  intro P _ v b hb x hx N hN
  have hrow : c.rows.get v ∈ c.rows := List.get_mem _ _
  obtain ⟨hbix, hU, hB⟩ := hS _ hrow b hb.1 hb.2.1
  obtain ⟨y, a, a', hle, haa⟩ := hL _ hrow b hb.1 x hx
  have hlt := coreGap_half_of_gate hκ hϑ hε P v b hb hbix hU hB x hx N hN y a a' haa
  have hN0 : 0 ≤ N := by
    obtain ⟨k, _, hk⟩ := hN.2
    rw [← hk]; exact abs_nonneg _
  have hE : 0 ≤ (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) := Real.rpow_nonneg hε _
  have h1 : G.cg * (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) * N ≤
      1 / 2 * (F.P γ).ε ^ ((kOf T F γ).κB * P.d.tag v) * N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcg hE) hN0
  linarith

end Gate

section GateSharp
open I1Gate QPFRowA8

/-- **The gate does not deliver `cg = 4/5` either**: for the admissible `ϑhalf`, one block of two levels
`0, 3/2`, `g = 1`, `p = p_B(1,2) = 2`, the gate is `1` while the gap is `3/2 < (8/5) g`. With `g = r ε^{κ_B m}/2`
the gated gap is `(3/4) r ε^{κ_B m}`, and `r = N` in the worst case: normalised factor `3/4 < g₀ = 4/5`. -/
theorem gate_one_not_g0 :
    ϑhalf (gateSum (pB (Fintype.card (Fin 1)) (Fintype.card (Fin 2))) 1
        (fun (_ : Fin 1) => ![(0 : ℝ), 3 / 2])) = 1 ∧
      |(![(0 : ℝ), 3 / 2] 0) - ![(0 : ℝ), 3 / 2] 1| < 2 * (4 / 5) * 1 := by
  refine ⟨gate_one_not_two.1, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **`p_B ≥ 2`** as soon as the block has `≥ 2` levels (`d ≥ 2`, `M ≥ 1`): `4 M d(d−1) ≥ 8 > 4`. Hence the sharp
gate factor `3^{1/(2p_B)}/2 ≤ 3^{1/4}/2 < 0.66` never reaches `g₀ = 4/5` (`p = 1` would give `√3/2 > 4/5`). -/
theorem two_le_pB {M d : ℕ} (hM : 1 ≤ M) (hd : 2 ≤ d) : 2 ≤ pB M d := by
  unfold pB
  refine le_trans ?_ (le_max_right _ _)
  have h8 : (8 : ℝ) ≤ ((4 * (M * (d * (d - 1))) : ℕ) : ℝ) := by
    have : 8 ≤ 4 * (M * (d * (d - 1))) := by
      have h1 : 2 ≤ d * (d - 1) := by
        have : 1 ≤ d - 1 := by omega
        calc 2 = 2 * 1 := by norm_num
          _ ≤ d * (d - 1) := Nat.mul_le_mul hd this
      have h2 : 2 ≤ M * (d * (d - 1)) := le_trans h1 (Nat.le_mul_of_pos_left _ hM)
      omega
    exact_mod_cast this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 3 * Real.log 2 ≤ Real.log ((4 * (M * (d * (d - 1))) : ℕ) : ℝ) := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by rw [show ((2 : ℝ) ^ (3 : ℝ)) = 8 by norm_num]; exact h8)
  have hq : (1 : ℝ) < Real.log ((4 * (M * (d * (d - 1))) : ℕ) : ℝ) / (2 * Real.log 2) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have := Nat.lt_ceil.mpr (by exact_mod_cast hq : ((1 : ℕ) : ℝ) < _)
  omega

end GateSharp

/-! ## 1. The obstruction: a core own block needs `cg > g₀` -/

section Obstr
open QPDR QUBxRowsDR
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
  {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}

/-- **Strict form: a core own block forces `g₀ < cg`** (`0 < ε`, `0 < b̃`): the own block costs
`|block| · 3 b̃^{τ m} > 0` of the slope. -/
theorem g0_lt_cg_of_core (TP : TriPlan T F γ L e n c C dstar) (v : Fin c.rows.length)
    (hv : CoreOwnP G TP.toPlan v) (hε : 0 < (F.P γ).ε) (hbt : 0 < C.bt) : (kOf T F γ).g0 < G.cg := by
  obtain ⟨b, hb⟩ := hv
  have h1 := TP.slope_ge v
  have h2 := TP.slope_le v
  have h3 : TP.g' v ≤ G.cg * (F.P γ).ε ^ ((kOf T F γ).κB * TP.d.tag v) := hb.2.2.2.2.2.2.2
  obtain ⟨k₀, hk₀⟩ := TP.pivot_ne v
  have hkind : TP.kind v k₀ = .core (TP.d.tag v) := hb.2.2.2.2.2.2.1 k₀ hk₀
  have hr : 0 < (TP.kind v k₀).rate C dstar := by
    rw [hkind]
    show 0 < 3 * C.bt ^ (min 1 (dstar / C.Cbox) * (TP.d.tag v : ℝ))
    have := Real.rpow_pos_of_pos hbt (min 1 (dstar / C.Cbox) * (TP.d.tag v : ℝ))
    linarith
  have h4 : (TP.kind v k₀).rate C dstar ≤
      blk (TP.d.pivot (TP.d.group v)) (fun v k => (TP.kind v k).rate C dstar) v v := by
    unfold blk
    refine Finset.single_le_sum (f := fun k => (TP.kind v k).rate C dstar)
      (fun _ _ => PK.rate_nonneg C dstar _) ?_
    exact (@Finset.mem_filter _ (fun a => TP.d.pivot (TP.d.group v) a = some v)
      (fun a => Option.instDecidableEq _ _) _ _).2 ⟨Finset.mem_univ _, hk₀⟩
  have hX : 0 < (F.P γ).ε ^ ((kOf T F γ).κB * TP.d.tag v) := Real.rpow_pos_of_pos hε _
  exact lt_of_mul_lt_mul_right (by linarith) hX.le

/-- **At `T3` (`g₀ = 4/5`): if `cg ≤ 4/5`, every row of every admissible triangular plan is free.** -/
theorem allFree_of_cg_le {P : DisorderLaw} {q : QXFinal3.Par} {e : CD.Key} {c : T2Class}
    (hcg : G.cg ≤ 4 / 5) (hε : 0 < ((QXFinal3.F3 P q).P γ).ε) (hbt : 0 < C.bt)
    (TP : TriPlan (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ L e n c C dstar) (hA : AdmP G TP.toPlan) :
    ∀ v, FreeOwn TP.toPlan v := by
  intro v
  rcases (hA.1 v).1 with h | h
  · exact h
  · have := g0_lt_cg_of_core TP v h hε hbt
    rw [g0_T3] at this
    exact absurd hcg (not_le.mpr this)

/-- **`YTriStmtP` at `T3`, `F3` with `cg ≤ 4/5` asks for free own blocks only**: every plan it provides has only
free rows. (Hence Y-TRI with core pivots cannot hold at the gate's `cg = 1/2`.) -/
theorem yTri_allFree_of_cg_le (P : DisorderLaw) {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) {cut : CutFam (QXFinal3.F3 P q) γ} {k : QUY2Erase.YConsts}
    (hY : YTriStmtP (QXFinal3.F3 P q) γ cut (QXFinal3.T3 P q) k G C dstar)
    (hcg : G.cg ≤ 4 / 5) (hbt : 0 < C.bt) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
        CapFail (QXFinal3.F3 P q) γ L ω j i t → ∀ τ ∈ ltYCx (QXFinal3.F3 P q) γ cut L ω j i t,
          lEvalC τ ≠ 0 → ∃ keep : SInfo L → Bool,
            Nonempty (QUY2Erase.YCert (copiesOf (plusRun (QXFinal3.F3 P q) γ ω L)
              (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) keep (toL τ)) (grade (QXFinal3.F3 P q) γ ω L j i) k) ∧
            ∃ TP : TriPlan (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ L (key (QXFinal3.F3 P q) γ ω L j i)
              (grade (QXFinal3.F3 P q) γ ω L j i) (recC (QXFinal3.F3 P q) γ L ω j i pv keep τ) C dstar,
              AdmP G TP.toPlan ∧ ∀ v, FreeOwn TP.toPlan v := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hY L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, hYc, TP, hA⟩ := hpv hf τ hτ hne
  exact ⟨keep, hYc, TP, hA, allFree_of_cg_le hcg (QXFinal.eps_X hγ).1 hbt TP hA⟩

end Obstr

/-! ## 2. Y-TRI at `cg ≥ c₀` for every `c₀ > 4/5` -/

section ParamC
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- **KC's numeric conditions at `T3`, `F3` for `cg ≥ c₀`** (`B = 4`, `ρ = 1/12`, `c₁ = 14` as in `kcNum_T3`; none
of these depends on `cg`). The only change: DR (10.3)'s second condition with `η₀ = c₀ − g₀ = c₀ − 4/5` in place
of `1/5` (`hsm`). It forces `c₀ > 4/5` (`c0_gt_of_yThrF3C`). -/
def kcNum_T3C (hγ : (QXFinal3.F3 P q).InRange γ) {C : I1BRun.Consts} {dstar cg βB c0 : ℝ} (u v' K δ0 : ℝ)
    (hbt : 0 < C.bt)
    (hDR : QPDRA.DRConsts C ((QXFinal3.F3 P q).P γ).ε βB dstar
      (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).CR (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB)
    (hsm : 3 * (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).CR * 1 *
      ((QXFinal3.F3 P q).P γ).ε ^ ((βB * min 1 (dstar / C.Cbox) / 2 -
        (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB) * 1) ≤ c0 - 4 / 5)
    (hcg : c0 ≤ cg) (htag : ∀ k : ℕ, 1 ≤ ((QXFinal3.F3 P q).P γ).a (k + 1))
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v') (hK0 : 0 ≤ K) (hδ0 : 0 < δ0)
    (hu : 2 * (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB * Real.log (1 / ((QXFinal3.F3 P q).P γ).ε) +
      14 ≤ Real.log (1 / C.bt) / C.Cbox * u)
    (hv : (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB * Real.log (1 / ((QXFinal3.F3 P q).P γ).ε) +
      28 ≤ Real.log (1 / C.bt) / C.Cbox * v')
    (hK : (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB * Real.log (1 / ((QXFinal3.F3 P q).P γ).ε) +
      14 ≤ Real.log (1 / C.bt) / C.Cbox * K)
    (hδ : 2 * Real.log 12 ≤ Real.log (1 / C.bt) / C.Cbox * δ0) :
    KCNum (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ C dstar cg :=
  let N := kcNum_T3 hγ (cg := 1) u v' K δ0 hbt hDR le_rfl htag hu0 hv0 hK0 hδ0 hu hv hK hδ
  { N with
    own_core := fun m hm => by
      set τ := min 1 (dstar / C.Cbox) with hτdef
      have hτ : 0 ≤ τ := le_min zero_le_one (div_nonneg hDR.dstar_nonneg C.hCbox.le)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have ht := QPDR.tail_le (ε := ((QXFinal3.F3 P q).P γ).ε) (b := C.bt) (τ := τ) (βB := βB)
        (κB := (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB)
        (δ := βB * τ / 2 - (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB)
        (C := 3 * (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).CR) (η₀ := c0 - 4 / 5) (a₀ := 1)
        (m := (m : ℝ))
        hDR.eps_pos hDR.bt_pos.le hDR.bt_eps hτ rfl one_pos hm1 hDR.hlog
        (mul_nonneg (by norm_num) hDR.CQ_nonneg) hsm
      have hg0 : (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).g0 = 4 / 5 := rfl
      have he : 0 ≤ ((QXFinal3.F3 P q).P γ).ε ^ ((kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).κB * m) :=
        Real.rpow_nonneg hDR.eps_pos.le _
      show (kOf (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ).CR * m * (3 * C.bt ^ (τ * m)) ≤ _
      rw [hg0, ← mul_assoc, mul_comm _ (3 : ℝ), ← mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hcg _) he) }

/-- **The numeric thresholds of Y-TRI at `F3 P qStar`, `γ`, for `cg ≥ c₀`** (`YThrF3` with `cg_ge : c₀ ≤ G.cg`
and DR (10.3)'s smallness at `η₀ = c₀ − 4/5`, `small_c0`). -/
structure YThrF3C (P : DisorderLaw) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar βB c0 u v' K δ0 : ℝ) :
    Prop where
  bt_pos : 0 < C.bt
  bt_six : C.bt ≤ 1 / 6
  bt_eps : C.bt ≤ ((QXFinal3.F3 P QUConst.qStar).P γ).ε ^ (βB / 2)
  dstar_nonneg : 0 ≤ dstar
  delta : 1 / 40000 ≤ βB * min 1 (dstar / C.Cbox) / 2 -
    (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB
  small_c0 : 3 * (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).CR * 1 *
    ((QXFinal3.F3 P QUConst.qStar).P γ).ε ^ ((βB * min 1 (dstar / C.Cbox) / 2 -
      (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB) * 1) ≤ c0 - 4 / 5
  cg_ge : c0 ≤ G.cg
  tag_one : ∀ k : ℕ, 1 ≤ ((QXFinal3.F3 P QUConst.qStar).P γ).a (k + 1)
  u_nonneg : 0 ≤ u
  v_nonneg : 0 ≤ v'
  K_nonneg : 0 ≤ K
  δ0_pos : 0 < δ0
  up_u : 2 * (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB *
    Real.log (1 / ((QXFinal3.F3 P QUConst.qStar).P γ).ε) + 14 ≤ Real.log (1 / C.bt) / C.Cbox * u
  up_v : (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB *
    Real.log (1 / ((QXFinal3.F3 P QUConst.qStar).P γ).ε) + 28 ≤ Real.log (1 / C.bt) / C.Cbox * v'
  up_K : (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB *
    Real.log (1 / ((QXFinal3.F3 P QUConst.qStar).P γ).ε) + 14 ≤ Real.log (1 / C.bt) / C.Cbox * K
  up_δ : 2 * Real.log 12 ≤ Real.log (1 / C.bt) / C.Cbox * δ0

/-- **`YThrF3C` forces `c₀ > 4/5`** (the left side of `small_c0` is positive). -/
theorem c0_gt_of_yThrF3C (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar βB c0 u v' K δ0 : ℝ}
    (hT : YThrF3C P γ G C dstar βB c0 u v' K δ0) : 4 / 5 < c0 := by
  have hCR : (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).CR = 180745 := by
    show QPConstEx.CRT2 = _; norm_num [QPConstEx.CRT2]
  have hp := Real.rpow_pos_of_pos (QXFinal.eps_X hγ).1 ((βB * min 1 (dstar / C.Cbox) / 2 -
      (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB) * 1)
  have h := hT.small_c0
  rw [hCR] at h
  linarith

/-- **The old thresholds are the case `c₀ = 1`**: `YThrF3 ⇒ YThrF3C` at `c₀ = 1` (DR (10.3)'s `1/5 = 1 − 4/5`). -/
theorem yThrF3C_of_yThrF3 (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar βB u v' K δ0 : ℝ}
    (hT : YThrF3 P γ G C dstar βB u v' K δ0) : YThrF3C P γ G C dstar βB 1 u v' K δ0 where
  bt_pos := hT.bt_pos
  bt_six := hT.bt_six
  bt_eps := hT.bt_eps
  dstar_nonneg := hT.dstar_nonneg
  delta := hT.delta
  small_c0 := by
    have h := (drConsts_T3 P hγ hT.bt_pos hT.bt_six hT.bt_eps hT.dstar_nonneg hT.delta).hsmall
    linarith
  cg_ge := hT.cg_ge
  tag_one := hT.tag_one
  u_nonneg := hT.u_nonneg
  v_nonneg := hT.v_nonneg
  K_nonneg := hT.K_nonneg
  δ0_pos := hT.δ0_pos
  up_u := hT.up_u
  up_v := hT.up_v
  up_K := hT.up_K
  up_δ := hT.up_δ

/-- **Y-TRI at `F3 P qStar` for every `G` with `G.cg ≥ c₀`** (`c₀ > 4/5` forced by `YThrF3C`), from `YCertR`,
`YSlotsR`, `YInertR` and `YThrF3C`. -/
theorem yTri_F3C (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar βB c0 u v' K δ0 : ℝ}
    (hT : YThrF3C P γ G C dstar βB c0 u v' K δ0)
    (sel : SelRule (QXFinal3.F3 P QUConst.qStar) γ)
    (hY : YCertR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT sel)
    (hS : YSlotsR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G sel
      u v' K δ0)
    (hI : YInertR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G) :
    YTriStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT G C dstar :=
  yTriStmtP_of_parts
    (kcNum_T3C hγ (cg := G.cg) u v' K δ0 hT.bt_pos
      (drConsts_T3 P hγ hT.bt_pos hT.bt_six hT.bt_eps hT.dstar_nonneg hT.delta) hT.small_c0 hT.cg_ge
      hT.tag_one hT.u_nonneg hT.v_nonneg hT.K_nonneg hT.δ0_pos hT.up_u hT.up_v hT.up_K hT.up_δ)
    rfl sel hY hS hI

/-- **The field `sel_cert` at `cg ≥ c₀`** (`selCert_field_Y` with `YThrF3C`). -/
theorem selCert_field_YC (P : DisorderLaw)
    (h : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB c0 u v' K δ0 : ℝ)
        (sel : SelRule (QXFinal3.F3 P QUConst.qStar) γ),
        YThrF3C P γ G C dstar βB c0 u v' K δ0 ∧
        YCertR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT sel ∧
        YSlotsR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G sel
          u v' K δ0 ∧
        YInertR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G ∧
        LinesPairStmtP (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
          G C dstar) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
        (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
        QPBXY.kT := by
  refine selCert_field_P P fun γ hγ => ?_
  obtain ⟨G, C, dstar, βB, c0, u, v', K, δ0, sel, hT, hY, hS, hI, hL⟩ := h γ hγ
  exact ⟨G, C, dstar, yTri_F3C P hγ hT sel hY hS hI, hL⟩

/-- **Y-TRI at `cg ≥ c₀` with the selection `selY kT cls`** (`YCertR` discharged). -/
theorem yTri_F3C_selY (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar βB c0 u v' K δ0 : ℝ}
    (hT : YThrF3C P γ G C dstar βB c0 u v' K δ0) (cls : YClassR (QXFinal3.F3 P QUConst.qStar) γ)
    (hS : YSlotsR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G
      (selY (QXFinal3.F3 P QUConst.qStar) γ QPBXY.kT cls) u v' K δ0)
    (hI : YInertR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G) :
    YTriStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT G C dstar :=
  yTri_F3C P hγ hT _ (yCertR_selY_F3 P γ cls) hS hI

/-- **The field `sel_cert` at `cg ≥ c₀` with `YCertR` discharged** (`selCertField_selY` with `YThrF3C`). -/
theorem selCertField_selYC (P : DisorderLaw)
    (h : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB c0 u v' K δ0 : ℝ)
        (cls : YClassR (QXFinal3.F3 P QUConst.qStar) γ),
        YThrF3C P γ G C dstar βB c0 u v' K δ0 ∧
        YSlotsR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G
          (selY (QXFinal3.F3 P QUConst.qStar) γ QPBXY.kT cls) u v' K δ0 ∧
        YInertR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G ∧
        LinesPairStmtP (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
          G C dstar) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCSel.SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
        (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
        QPBXY.kT := by
  refine selCert_field_YC P fun γ hγ => ?_
  obtain ⟨G, C, dstar, βB, c0, u, v', K, δ0, cls, hT, hS, hI, hL⟩ := h γ hγ
  exact ⟨G, C, dstar, βB, c0, u, v', K, δ0, selY _ γ QPBXY.kT cls, hT, yCertR_selY_F3 P γ cls, hS, hI, hL⟩

end ParamC

/-! ## 3. The free-only route at `cg ≥ 1/2` -/

section Free
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
  {C : I1BRun.Consts} {dstar : ℝ}

/-- `G` with its core gap replaced by `x` (same distance, `safe`, `inert`). -/
def withCg (G : DRGeoP) (x : ℝ) : DRGeoP := ⟨G.dist, x, G.safe, G.inert⟩

/-- Structural slots do not see `cg`. -/
def slotsG_toCg {G : DRGeoP} (S : SlotsG T F γ L e n c G) (x : ℝ) : SlotsG T F γ L e n c (withCg G x) :=
  ⟨S.D, S.D_pos, S.D_le, S.grp, S.pos, S.pos_inj, S.own, S.own_ok, S.blk_ne, S.disj, S.tags, S.dims⟩

/-- **Slot data with free own blocks only do not see `cg`.** -/
def slots_ofCgFree {G : DRGeoP} {x : ℝ} (S : Slots T F γ L e n c (withCg G x) C dstar)
    (hfree : ∀ v, ∃ s, S.own v = .free s) : Slots T F γ L e n c G C dstar where
  D := S.D
  D_pos := S.D_pos
  D_le := S.D_le
  grp := S.grp
  pos := S.pos
  pos_inj := S.pos_inj
  own := S.own
  own_ok := S.own_ok
  blk_ne := S.blk_ne
  disj := S.disj
  tags := S.tags
  dims := S.dims
  s := S.s
  s_ge := S.s_ge
  s_le := fun v => by
    obtain ⟨s, hs⟩ := hfree v
    have h := S.s_le v
    rw [hs] at h ⊢
    exact h
  s_nonneg := S.s_nonneg
  b := S.b
  b_ge := S.b_ge
  B := S.B
  ρ := S.ρ
  B_nonneg := S.B_nonneg
  ρ_pos := S.ρ_pos
  ρ_lt := S.ρ_lt
  eta_le := S.eta_le
  lower := S.lower
  upper := S.upper

variable (F γ) in
/-- **Y-SLOTS with free own blocks only** (`YSlotsR` strengthened: every own-block witness is a free site).
By `yTri_allFree_of_cg_le` this is what Y-TRI amounts to at `cg ≤ 4/5`. Unverified, believed false at records
with a row whose active sites all lie in quantum intervals of earlier births (`OwnOK` of a free witness). -/
def YSlotsFreeR (cut : CutFam F γ) (T2 : T2Par) (G : DRGeoP) (sel : SelRule F γ) (u v' K δ0 : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ S : SlotsG T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
          (recC F γ L ω j i (fun _ => true) (sel L ω j i t τ) τ) G,
          S.DistLin u v' K δ0 ∧ ∀ v, ∃ s, S.own v = .free s

/-- **Y-TRI from free-only slots, at any `G`** (KC's numerics at the auxiliary core gap `1`, which free rows do
not read). -/
theorem yTriStmtP_of_free {cut : CutFam F γ} {T2 : T2Par} {k : QUY2Erase.YConsts} {G : DRGeoP} {cg : ℝ}
    (N : KCNum T2 F γ C dstar cg) (sel : SelRule F γ) (hY : YCertR F γ cut k sel)
    (hS : YSlotsFreeR F γ cut T2 G sel N.u N.v' N.K N.δ0) (hI : YInertR F γ cut G) :
    YTriStmtP F γ cut T2 k G C dstar := by
  refine yTriStmtP_of_ladder F γ cut T2 k G C dstar (GoodS T2 F γ G C dstar) ?_
    (yPlanR_goodS F γ T2 G C dstar) hI
  intro L ω j i t hf τ hτ hne
  obtain ⟨S, hD, hfree⟩ := hS L ω j i t hf τ hτ hne
  have hD' : (slotsG_toCg S cg).DistLin N.u N.v' N.K N.δ0 := hD
  exact ⟨sel L ω j i t τ, hY L ω j i t hf τ hτ hne,
    ⟨slots_ofCgFree ((slotsG_toCg S cg).ofKC N rfl hD') hfree⟩⟩

/-- **The thresholds at `cg ≥ 1/2` for the free-only route** (`YThrF3` with `cg_ge : 1/2 ≤ G.cg`; the bound on
`cg` is not used: free rows do not read `cg`). -/
structure YThrF3H (P : DisorderLaw) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar βB u v' K δ0 : ℝ) :
    Prop where
  bt_pos : 0 < C.bt
  bt_six : C.bt ≤ 1 / 6
  bt_eps : C.bt ≤ ((QXFinal3.F3 P QUConst.qStar).P γ).ε ^ (βB / 2)
  dstar_nonneg : 0 ≤ dstar
  delta : 1 / 40000 ≤ βB * min 1 (dstar / C.Cbox) / 2 -
    (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB
  cg_ge : 1 / 2 ≤ G.cg
  tag_one : ∀ k : ℕ, 1 ≤ ((QXFinal3.F3 P QUConst.qStar).P γ).a (k + 1)
  u_nonneg : 0 ≤ u
  v_nonneg : 0 ≤ v'
  K_nonneg : 0 ≤ K
  δ0_pos : 0 < δ0
  up_u : 2 * (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB *
    Real.log (1 / ((QXFinal3.F3 P QUConst.qStar).P γ).ε) + 14 ≤ Real.log (1 / C.bt) / C.Cbox * u
  up_v : (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB *
    Real.log (1 / ((QXFinal3.F3 P QUConst.qStar).P γ).ε) + 28 ≤ Real.log (1 / C.bt) / C.Cbox * v'
  up_K : (kOf (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ).κB *
    Real.log (1 / ((QXFinal3.F3 P QUConst.qStar).P γ).ε) + 14 ≤ Real.log (1 / C.bt) / C.Cbox * K
  up_δ : 2 * Real.log 12 ≤ Real.log (1 / C.bt) / C.Cbox * δ0

/-- **Y-TRI at `F3` and `cg ≥ 1/2`, free-only route**: from `YCertR`, `YSlotsFreeR`, `YInertR`, `YThrF3H`. -/
theorem yTri_F3H (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar βB u v' K δ0 : ℝ}
    (hT : YThrF3H P γ G C dstar βB u v' K δ0)
    (sel : SelRule (QXFinal3.F3 P QUConst.qStar) γ)
    (hY : YCertR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT sel)
    (hS : YSlotsFreeR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G sel
      u v' K δ0)
    (hI : YInertR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G) :
    YTriStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT G C dstar :=
  yTriStmtP_of_free
    (kcNum_T3 hγ (cg := 1) u v' K δ0 hT.bt_pos
      (drConsts_T3 P hγ hT.bt_pos hT.bt_six hT.bt_eps hT.dstar_nonneg hT.delta) le_rfl hT.tag_one
      hT.u_nonneg hT.v_nonneg hT.K_nonneg hT.δ0_pos hT.up_u hT.up_v hT.up_K hT.up_δ)
    sel hY hS hI

/-- **The field `sel_cert` at `cg ≥ 1/2`, free-only route.** -/
theorem selCert_field_YH (P : DisorderLaw)
    (h : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB u v' K δ0 : ℝ)
        (sel : SelRule (QXFinal3.F3 P QUConst.qStar) γ),
        YThrF3H P γ G C dstar βB u v' K δ0 ∧
        YCertR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT sel ∧
        YSlotsFreeR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G sel
          u v' K δ0 ∧
        YInertR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G ∧
        LinesPairStmtP (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
          G C dstar) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
        (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
        QPBXY.kT := by
  refine selCert_field_P P fun γ hγ => ?_
  obtain ⟨G, C, dstar, βB, u, v', K, δ0, sel, hT, hY, hS, hI, hL⟩ := h γ hγ
  exact ⟨G, C, dstar, yTri_F3H P hγ hT sel hY hS hI, hL⟩

/-- **Y-TRI at `cg ≥ 1/2`, free-only route, with `selY kT cls`** (`YCertR` discharged). -/
theorem yTri_F3H_selY (P : DisorderLaw) {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    {G : DRGeoP} {C : I1BRun.Consts} {dstar βB u v' K δ0 : ℝ}
    (hT : YThrF3H P γ G C dstar βB u v' K δ0) (cls : YClassR (QXFinal3.F3 P QUConst.qStar) γ)
    (hS : YSlotsFreeR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G
      (selY (QXFinal3.F3 P QUConst.qStar) γ QPBXY.kT cls) u v' K δ0)
    (hI : YInertR (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G) :
    YTriStmtP (QXFinal3.F3 P QUConst.qStar) γ
      (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
      QPBXY.kT G C dstar :=
  yTri_F3H P hγ hT _ (yCertR_selY_F3 P γ cls) hS hI

/-- **The field `sel_cert` at `cg ≥ 1/2`, free-only route, `YCertR` discharged.** -/
theorem selCertField_selYH (P : DisorderLaw)
    (h : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB u v' K δ0 : ℝ)
        (cls : YClassR (QXFinal3.F3 P QUConst.qStar) γ),
        YThrF3H P γ G C dstar βB u v' K δ0 ∧
        YSlotsFreeR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) G
          (selY (QXFinal3.F3 P QUConst.qStar) γ QPBXY.kT cls) u v' K δ0 ∧
        YInertR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G ∧
        LinesPairStmtP (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
          G C dstar) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCSel.SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
        (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
        QPBXY.kT := by
  refine selCert_field_YH P fun γ hγ => ?_
  obtain ⟨G, C, dstar, βB, u, v', K, δ0, cls, hT, hS, hI, hL⟩ := h γ hγ
  exact ⟨G, C, dstar, βB, u, v', K, δ0, selY _ γ QPBXY.kT cls, hT, yCertR_selY_F3 P γ cls, hS, hI, hL⟩

end Free

/-! ## 4. Lowering `g₀` instead: the KC numerics at `g₀ = 2/5` -/

/-- **KC's three constant conditions at `g₀ = 2/5`** (below the gate's `1/2`): `B = 15/2`, `ρ = 1/21`, `c₁ = 14`
give `2Bρ/(1−ρ) = 3/4 ≤ η_J`, `3 ≤ B g₀ = 3`, `1 + log(3C_R/(Bg₀)) = 1 + log C_R ≤ 14`. -/
theorem alt_g0_numerics :
    2 * (15 / 2 : ℝ) * (1 / 21) / (1 - 1 / 21) ≤ 3 / 4 ∧ (3 : ℝ) ≤ 15 / 2 * (2 / 5) ∧
      1 + Real.log (3 * QPConstEx.CRT2 / (15 / 2 * (2 / 5))) ≤ 14 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hx : (0 : ℝ) < 3 * QPConstEx.CRT2 / (15 / 2 * (2 / 5)) := by norm_num [QPConstEx.CRT2]
  have hl : Real.log (3 * QPConstEx.CRT2 / (15 / 2 * (2 / 5))) ≤ 13 := by
    rw [Real.log_le_iff_le_exp hx]
    have h1 : (2.7 : ℝ) ^ 13 ≤ Real.exp 1 ^ 13 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 13
    have h2 : Real.exp 1 ^ 13 = Real.exp 13 := by rw [← Real.exp_nat_mul]; norm_num
    rw [← h2]
    refine le_trans ?_ h1
    norm_num [QPConstEx.CRT2]
  linarith

end QPBXTCCertYH

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXTCCertYH
set_option linter.unusedSectionVars false
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem κB_T3_eq_bpg (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB = (QXFinal3.F3g Crec P q).bp.κB := rfl

theorem κB_T3_valg (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB = 1 / 400000 := by
  show QPConstEx.κBT = _
  norm_num [QPConstEx.κBT, QPConstEx.κT]

end QPBXTCCertYH
namespace QPBXTCCertYH
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open QPBXTCCertP QPBXTCCertY
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

def kcNum_T3Cg (hγ : (QXFinal3.F3g Crec P q).InRange γ) {C : I1BRun.Consts} {dstar cg βB c0 : ℝ} (u v' K δ0 : ℝ)
    (hbt : 0 < C.bt)
    (hDR : QPDRA.DRConsts C ((QXFinal3.F3g Crec P q).P γ).ε βB dstar
      (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).CR (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB)
    (hsm : 3 * (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).CR * 1 *
      ((QXFinal3.F3g Crec P q).P γ).ε ^ ((βB * min 1 (dstar / C.Cbox) / 2 -
        (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB) * 1) ≤ c0 - 4 / 5)
    (hcg : c0 ≤ cg) (htag : ∀ k : ℕ, 1 ≤ ((QXFinal3.F3g Crec P q).P γ).a (k + 1))
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v') (hK0 : 0 ≤ K) (hδ0 : 0 < δ0)
    (hu : 2 * (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB * Real.log (1 / ((QXFinal3.F3g Crec P q).P γ).ε) +
      14 ≤ Real.log (1 / C.bt) / C.Cbox * u)
    (hv : (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB * Real.log (1 / ((QXFinal3.F3g Crec P q).P γ).ε) +
      28 ≤ Real.log (1 / C.bt) / C.Cbox * v')
    (hK : (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB * Real.log (1 / ((QXFinal3.F3g Crec P q).P γ).ε) +
      14 ≤ Real.log (1 / C.bt) / C.Cbox * K)
    (hδ : 2 * Real.log 12 ≤ Real.log (1 / C.bt) / C.Cbox * δ0) :
    KCNum (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ C dstar cg :=
  let N := (kcNum_T3g Crec) hγ (cg := 1) u v' K δ0 hbt hDR le_rfl htag hu0 hv0 hK0 hδ0 hu hv hK hδ
  { N with
    own_core := fun m hm => by
      set τ := min 1 (dstar / C.Cbox) with hτdef
      have hτ : 0 ≤ τ := le_min zero_le_one (div_nonneg hDR.dstar_nonneg C.hCbox.le)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have ht := QPDR.tail_le (ε := ((QXFinal3.F3g Crec P q).P γ).ε) (b := C.bt) (τ := τ) (βB := βB)
        (κB := (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB)
        (δ := βB * τ / 2 - (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB)
        (C := 3 * (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).CR) (η₀ := c0 - 4 / 5) (a₀ := 1)
        (m := (m : ℝ))
        hDR.eps_pos hDR.bt_pos.le hDR.bt_eps hτ rfl one_pos hm1 hDR.hlog
        (mul_nonneg (by norm_num) hDR.CQ_nonneg) hsm
      have hg0 : (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).g0 = 4 / 5 := rfl
      have he : 0 ≤ ((QXFinal3.F3g Crec P q).P γ).ε ^ ((kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).κB * m) :=
        Real.rpow_nonneg hDR.eps_pos.le _
      show (kOf (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ).CR * m * (3 * C.bt ^ (τ * m)) ≤ _
      rw [hg0, ← mul_assoc, mul_comm _ (3 : ℝ), ← mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hcg _) he) }

structure YThrF3Cg (P : DisorderLaw) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar βB c0 u v' K δ0 : ℝ) :
    Prop where
  bt_pos : 0 < C.bt
  bt_six : C.bt ≤ 1 / 6
  bt_eps : C.bt ≤ ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^ (βB / 2)
  dstar_nonneg : 0 ≤ dstar
  delta : 1 / 40000 ≤ βB * min 1 (dstar / C.Cbox) / 2 -
    (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB
  small_c0 : 3 * (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).CR * 1 *
    ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^ ((βB * min 1 (dstar / C.Cbox) / 2 -
      (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB) * 1) ≤ c0 - 4 / 5
  cg_ge : c0 ≤ G.cg
  tag_one : ∀ k : ℕ, 1 ≤ ((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 1)
  u_nonneg : 0 ≤ u
  v_nonneg : 0 ≤ v'
  K_nonneg : 0 ≤ K
  δ0_pos : 0 < δ0
  up_u : 2 * (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB *
    Real.log (1 / ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε) + 14 ≤ Real.log (1 / C.bt) / C.Cbox * u
  up_v : (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB *
    Real.log (1 / ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε) + 28 ≤ Real.log (1 / C.bt) / C.Cbox * v'
  up_K : (kOf (QXFinal3.T3g Crec P QUConst.qStar) (QXFinal3.F3g Crec P QUConst.qStar) γ).κB *
    Real.log (1 / ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε) + 14 ≤ Real.log (1 / C.bt) / C.Cbox * K
  up_δ : 2 * Real.log 12 ≤ Real.log (1 / C.bt) / C.Cbox * δ0

end QPBXTCCertYH
