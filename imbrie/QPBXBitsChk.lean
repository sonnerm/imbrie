import imbrie.QPBXRunBits
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTermsCAsm
import imbrie.QUBxTree

/-! # QPBXBitsChk · BITS-RUN truth check: the reduction `bitsRun_of_tree` at every `Kb ≥ 7217`

Round QA (2026-12-08), truth check of BITS-RUN; log `QP_BITSCHK_log.md`.

**Verdict of the check** (log §§1–3): no mechanism makes `BitsRunStmtC` grow with the volume `L`
at fixed grade. The flagged risk (a word with a physically long seed whose colleague anchors are
spread over a length not bounded by its mass) is ruled out on the actual trees by
`QUPortWord.word_runTrees`: every word node of the actual trees, including words seeded by a
refused (`IsLongPhys`) record, has a creation booking that is an interval of `≤ B₀ · mass` sites
(the seed's base has `≤ 10 s p_g` *cells*, `QUPortWord.sBook_card10` / `PW.base_card'`, and Lemma N
`QUPortLen.leafOK_of_booking` turns cells into sites; `IsLongPhys` only says `|I(Σ)| > C_ph p`,
which is below `B₀ p`). The colleagues' bookings lie inside it (`QUBxGeo.geo_runTrees`), and the
sorted-gap cost of all words of the tree is `≤ Λ_{j+1} n` (`QUPortFlow.gapCost_runTrees`).
`BitsTreeStmt` is left frozen as it is.

**Proved here** (no hypothesis beyond the frozen `BitsTreeStmt`):
* `bitsRun_mono`: `BitsRunStmtC` is monotone in the constant;
* **`bitsRun_of_tree_K`**: `BitsTreeStmt Y ⇒ BitsRunStmtC Y Kb` for every `Kb ≥ 7217`. Including
  the term `A (j+1) ≤ 1000 n` gives `1000 + 1000·4/22 + 2000 + 3760 + 275 < 7217`;
* `bitsRun_F3O_K`, and the corollaries at `45000` (the new assembly `QPBXLab.bx_nowLab`) and `10⁵`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPBXTC QUBxTree
  QPBXRun

namespace QPBXBitsChk

/-- **`BitsRunStmtC` is monotone in its constant** (grades are nonnegative). -/
theorem bitsRun_mono {F : RuleFam} {γ : ℝ} {Y : YRuleC F γ} {K K' : ℝ}
    (h : BitsRunStmtC Y K) (hK : K ≤ K') : BitsRunStmtC Y K' := by
  intro L ω j i t hf τ hτ
  exact (h L ω j i t hf τ hτ).trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **BITS-RUN at every constant `Kb ≥ 7217` from BITS against the tree** (every rule of `F3`):
`bits ≤ D + C + 2B(j+1) + (j+1)(A + B(j+1)) + Wb n ≤ (275 + 2000 + 1000 + 1000·4/22 + 3760) n`. -/
theorem bitsRun_of_tree_K {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (Y : YRuleC (QXFinal3.F3 P q) γ) (h : BitsTreeStmt Y) {Kb : ℝ} (hKb : 7217 ≤ Kb) :
    BitsRunStmtC Y Kb := by
  obtain ⟨A, B, C, K, D, hA, hA', hB, hB', hC, hC', hK, hK', hD, hD', hT⟩ := h
  intro L ω j i t hf τ hτ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hKb (Nat.cast_nonneg _))
  have hω : AJGood.UnitBox ω := hf.1
  have h0 := hT L ω j i t hf τ hτ
  have hG := QUBxTreeRun.good_runTrees (QXFinal.legal_X _ hγ) hω L j
  have hg : ∀ ℓ, 1 ≤ ((QXFinal3.F3 P q).Pr γ ω).ashell ℓ := fun ℓ =>
    (SH.withRq_valid (QXFinal3.F3 P q).bp (QXFinal.legal_X _ hγ).valid).one_le_ashell ℓ
  have h1 := (phiB_le hA hB hC hK hg (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i)).1 (j + 1) (j + 1)
    (j + 1) (hG.cord i) (hG.ford i _) (hG.sord i)
  have hm : (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i).mass = grade (QXFinal3.F3 P q) γ ω L j i :=
    hG.mord i
  rw [hm] at h1
  have hW := Wb_F3_le P q γ ω hA hA' hB hB' hC hC' hK hK' (j + 1)
  have hjn : j + 1 ≤ grade (QXFinal3.F3 P q) γ ω L j i := clock_le_grade hγ hω L j i
  have hn40 : (40 : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := QUWt.grade_ge_F3 hγ hω L j i
  have hjn' : ((j + 1 : ℕ) : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := by exact_mod_cast hjn
  have hsq : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 4 / 22 * grade (QXFinal3.F3 P q) γ ω L j i := by
    have h2 := sq_le_pow (j + 1)
    have h3 := QPConstEx.aT_ge_pow (j + 1)
    have hX := QUWt.wf_runAt (QXFinal.legal_X _ hγ) hω L j
    have hk := (QPT2Cover.run_clock_accepted (QXFinal.legal_X _ hγ) hω L j).1
    have h4 := hX.j4.ord i
    rw [hk] at h4
    have h5 : QPConstEx.aT (j + 1) ≤ grade (QXFinal3.F3 P q) γ ω L j i := h4
    have h5' : (QPConstEx.aT (j + 1) : ℝ) ≤ grade (QXFinal3.F3 P q) γ ω L j i := by
      exact_mod_cast h5
    nlinarith
  set n : ℝ := (grade (QXFinal3.F3 P q) γ ω L j i : ℝ) with hn
  set k : ℝ := ((j + 1 : ℕ) : ℝ) with hkdef
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : k * (A + B * k) ≤ 1000 * n + 1000 * (4 / 22 * n) := by
    have : k * (A + B * k) = A * k + B * k ^ 2 := by ring
    rw [this]
    have := mul_le_mul hA' hjn' hk0 (by norm_num : (0 : ℝ) ≤ 1000)
    have := mul_le_mul hB' hsq (by positivity) (by norm_num : (0 : ℝ) ≤ 1000)
    linarith
  have e2 : 2 * B * k ≤ 2000 * n := by nlinarith
  have e3 : Wb A B C K ((QXFinal3.F3 P q).Pr γ ω).ashell (j + 1) * n ≤ 3760 * n :=
    mul_le_mul_of_nonneg_right hW hn0
  have h1' : phiB A B C K ((QXFinal3.F3 P q).Pr γ ω).ashell (j + 1)
      (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) ≤ k * (A + B * k) +
        Wb A B C K ((QXFinal3.F3 P q).Pr γ ω).ashell (j + 1) * n := h1
  linarith

/-- **BITS-RUN at `YRuleF3CO`, every `Kb ≥ 7217`**, from the frozen geometric half. -/
theorem bitsRun_F3O_K (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (h : BitsTreeStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ)) {Kb : ℝ} (hKb : 7217 ≤ Kb) :
    BitsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) Kb :=
  bitsRun_of_tree_K hγ _ h hKb

/-- **BITS-RUN at `YRuleF3CO`, `45000`** (the constant asked by `QPBXLab.bx_nowLab`). -/
theorem bitsRun_F3O_45000 (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (h : BitsTreeStmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ)) :
    BitsRunStmtC (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) 45000 :=
  bitsRun_F3O_K γ hγ h (by norm_num)

/-- `bitsRun_of_tree` (at `10⁵`) recovered from the parametrized form. -/
theorem bitsRun_of_tree_100000 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (Y : YRuleC (QXFinal3.F3 P q) γ) (h : BitsTreeStmt Y) : BitsRunStmtC Y 100000 :=
  bitsRun_of_tree_K hγ Y h (by norm_num)

end F3

end QPBXBitsChk

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPBXBitsChk
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par}

theorem bitsRun_of_tree_Kg {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (Y : YRuleC (QXFinal3.F3g Crec P q) γ) (h : (BitsTreeStmtg Crec) Y) {Kb : ℝ} (hKb : 7217 ≤ Kb) :
    BitsRunStmtC Y Kb := by
  obtain ⟨A, B, C, K, D, hA, hA', hB, hB', hC, hC', hK, hK', hD, hD', hT⟩ := h
  intro L ω j i t hf τ hτ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hKb (Nat.cast_nonneg _))
  have hω : AJGood.UnitBox ω := hf.1
  have h0 := hT L ω j i t hf τ hτ
  have hG := QUBxTreeRun.good_runTrees (QXFinal.legal_X _ hγ) hω L j
  have hg : ∀ ℓ, 1 ≤ ((QXFinal3.F3g Crec P q).Pr γ ω).ashell ℓ := fun ℓ =>
    (SH.withRq_valid (QXFinal3.F3g Crec P q).bp (QXFinal.legal_X _ hγ).valid).one_le_ashell ℓ
  have h1 := (phiB_le hA hB hC hK hg (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i)).1 (j + 1) (j + 1)
    (j + 1) (hG.cord i) (hG.ford i _) (hG.sord i)
  have hm : (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i).mass = grade (QXFinal3.F3g Crec P q) γ ω L j i :=
    hG.mord i
  rw [hm] at h1
  have hW := (Wb_F3_leg (Crec := Crec)) P q γ ω hA hA' hB hB' hC hC' hK hK' (j + 1)
  have hjn : j + 1 ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := clock_le_gradeg hγ hω L j i
  have hn40 : (40 : ℝ) ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := QUWt.grade_ge_F3g hγ hω L j i
  have hjn' : ((j + 1 : ℕ) : ℝ) ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := by exact_mod_cast hjn
  have hsq : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 4 / 22 * grade (QXFinal3.F3g Crec P q) γ ω L j i := by
    have h2 := sq_le_pow (j + 1)
    have h3 := QPConstEx.aT_ge_pow (j + 1)
    have hX := QUWt.wf_runAt (QXFinal.legal_X _ hγ) hω L j
    have hk := (QPT2Cover.run_clock_accepted (QXFinal.legal_X _ hγ) hω L j).1
    have h4 := hX.j4.ord i
    rw [hk] at h4
    have h5 : QPConstEx.aT (j + 1) ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := h4
    have h5' : (QPConstEx.aT (j + 1) : ℝ) ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := by
      exact_mod_cast h5
    nlinarith
  set n : ℝ := (grade (QXFinal3.F3g Crec P q) γ ω L j i : ℝ) with hn
  set k : ℝ := ((j + 1 : ℕ) : ℝ) with hkdef
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : k * (A + B * k) ≤ 1000 * n + 1000 * (4 / 22 * n) := by
    have : k * (A + B * k) = A * k + B * k ^ 2 := by ring
    rw [this]
    have := mul_le_mul hA' hjn' hk0 (by norm_num : (0 : ℝ) ≤ 1000)
    have := mul_le_mul hB' hsq (by positivity) (by norm_num : (0 : ℝ) ≤ 1000)
    linarith
  have e2 : 2 * B * k ≤ 2000 * n := by nlinarith
  have e3 : Wb A B C K ((QXFinal3.F3g Crec P q).Pr γ ω).ashell (j + 1) * n ≤ 3760 * n :=
    mul_le_mul_of_nonneg_right hW hn0
  have h1' : phiB A B C K ((QXFinal3.F3g Crec P q).Pr γ ω).ashell (j + 1)
      (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i) ≤ k * (A + B * k) +
        Wb A B C K ((QXFinal3.F3g Crec P q).Pr γ ω).ashell (j + 1) * n := h1
  linarith

theorem bitsRun_F3O_Kg (γ : ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (h : (BitsTreeStmtg Crec) (QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ)) {Kb : ℝ} (hKb : 7217 ≤ Kb) :
    BitsRunStmtC (QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ) Kb :=
  bitsRun_of_tree_Kg hγ _ h hKb

end QPBXBitsChk
