import imbrie.QPBX
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCStopRule
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QR3PEncA
import imbrie.QR3PEncB
import imbrie.QR3PEncD
import imbrie.QREBRot
import imbrie.QREBRotCW
import imbrie.QRGFCert
import imbrie.QXFinal3

/-! # QRGFBX · the BX theorem with the Y filter on the filtered class semantics `semF Φ`

Log: `imbrie/QR_GF_log.md`. New file; nothing edited.

* `SpecGF Φ T E c` = `QPGateC.SpecG T E c` with the one field `kept_filtG` replaced by `kept_filtF`
  (`filtS (semF Φ)`); `BXTheoremGF Φ T F γ c := ∃ E, SpecGF Φ T E c`.
* the actual expansion `actualBXGF`, the budget and the fields of `CountHyp`/`RowsOK`/`PivOK`/certificate
  (copies of `QPGateCBX`'s, which read only the non-filter fields);
* Y's rule on `semF Φ` (`YRuleYCxGF`), `drSel_F3OGgF`, `dr_of_referenceMF`, `flowMgF` and **`bx_of_flowMgF`**
  (`QR3P.Gen.bx_of_flowMg` with the filter on `semF Φ`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code QPBX QPBXTC CLEx
open QPBXTCLink QPBXTCStop QXFinal3

namespace QRGF

variable {F : RuleFam} {γ : ℝ}

/-- **The BX specification on the filtered class semantics**: `QPGateC.SpecG` with `kept_filtG` replaced by the
Y filter `filtS (semF Φ)`. -/
structure SpecGF (Φ : QPGhE.ClsFl) (T : T2Par) (E : Exp F γ) (c : Consts) : Prop where
  count : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ((E.terms L ω j i t).length : ℝ) ≤ Real.exp (c.Cbx * grade F γ ω L j i)
  weight : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ‖E.op L ω j i t τ‖ ≤ termBound E c L ω j i t τ
  wstop_le : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      E.wstop L ω j i t τ ≤ c.ρ * grade F γ ω L j i
  erased_sum : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      (((E.erased L ω j i t τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i
  erased_len : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ((E.erased L ω j i t τ).length : ℝ) ≤ c.V * grade F γ ω L j i
  rows_ok : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ∀ r ∈ keptRows F γ L ω j i τ, QPRLT2.RowOK F γ L ω j i r
  piv_ok : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ∀ b ∈ (toClass (recSt F γ L ω j i τ)).piv,
        ∀ q ∈ I1OpRun.birthsAt (toClass (recSt F γ L ω j i τ)).hist b.k, q.2.1 = b.B →
          QPRLT2.locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i))
            (toClass (recSt F γ L ω j i τ)) ω b.k q ⊆ Qu (key F γ ω L j i)
  /-- **THE ONE CHANGED FIELD**: the Y filter on the filtered class semantics `semF Φ` -/
  kept_filtF : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      QPGhE.filtS (QPGhE.semF T F γ Φ) T F γ L (key F γ ω L j i) (grade F γ ω L j i)
        (toClass (recSt F γ L ω j i τ))
  flow_ops : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ((compile τ.flow).length : ℝ) ≤ c.cO * grade F γ ω L j i
  flow_bits : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      (((compile τ.flow).map fbits).sum : ℝ) ≤ c.cB * grade F γ ω L j i
  flow_win : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      (((compile τ.flow).map wlen).sum : ℝ) ≤ c.cW * grade F γ ω L j i

/-- **BX Theorem B on the filtered class semantics.** -/
def BXTheoremGF (Φ : QPGhE.ClsFl) (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : Prop :=
  ∃ E : Exp F γ, SpecGF Φ T E c

variable {Φ : QPGhE.ClsFl} {T : T2Par}

def actualExpGF (Φ : QPGhE.ClsFl) (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : Exp F γ :=
  if h : BXTheoremGF Φ T F γ c then Classical.choose h else trivExp F γ

def actualBXGF (Φ : QPGhE.ClsFl) (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : ActualBX F γ :=
  (actualExpGF Φ T F γ c).toActualBX

theorem specGF_actual {c : Consts} (h : BXTheoremGF Φ T F γ c) : SpecGF Φ T (actualExpGF Φ T F γ c) c := by
  have e : actualExpGF Φ T F γ c = Classical.choose h := by
    unfold actualExpGF; simp only [h, ↓reduceDIte]
  rw [e]
  exact Classical.choose_spec h

section Budget
variable {E : Exp F γ} {c : Consts} {L : ℕ} {ω : Disorder} {j : ℕ}
  {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}

theorem tM_nonnegGF (hS : SpecGF Φ T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
    (hτ0 : 0 < (F.n γ).τ0) {τ : Term} (hτ : τ ∈ E.terms L ω j i t) :
    0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t := by
  have h0 : 0 ≤ termBound E c L ω j i t τ := (norm_nonneg _).trans (hS.weight L ω j i t hf τ hτ)
  rw [termBound_eq τ hε0] at h0
  have hk := keptFac_pos L ω j i τ
  have h1 := Real.rpow_pos_of_pos hε0 ((grade F γ ω L j i : ℝ) - E.wstop L ω j i t τ)
  have h2 := Real.rpow_pos_of_pos hε0
    (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ)))
  have h3 := pow_pos (inv_pos.mpr hτ0) (E.erased L ω j i t τ).length
  have h4 := Real.exp_pos (c.Cbx * grade F γ ω L j i)
  have hp : 0 < Real.exp (c.Cbx * grade F γ ω L j i) *
      (F.P γ).ε ^ ((grade F γ ω L j i : ℝ) - E.wstop L ω j i t τ) *
      (((F.n γ).τ0)⁻¹ ^ (E.erased L ω j i t τ).length *
        (F.P γ).ε ^ (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ)))) *
      keptFac F γ L ω j i τ := by positivity
  exact nonneg_of_mul_nonneg_left h0 hp

theorem norm_op_leGF (hS : SpecGF Φ T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1) (hκ : 0 ≤ (F.P γ).κ)
    {τ : Term} (hτ : τ ∈ E.terms L ω j i t) :
    ‖E.op L ω j i t τ‖ ≤ Bu F γ c L ω j i t * keptFac F γ L ω j i τ := by
  refine (hS.weight L ω j i t hf τ hτ).trans ?_
  rw [termBound_eq τ hε0]
  have htM := tM_nonnegGF hS hf hε0 hτ0 hτ
  set n := grade F γ ω L j i
  have hW := hS.wstop_le L ω j i t hf τ hτ
  have hEs := hS.erased_sum L ω j i t hf τ hτ
  have hEl := hS.erased_len L ω j i t hf τ hτ
  have hτinv : 1 ≤ ((F.n γ).τ0)⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  have h1 : (F.P γ).ε ^ ((n : ℝ) - E.wstop L ω j i t τ) ≤ (F.P γ).ε ^ ((n : ℝ) - c.ρ * n) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith)
  have h2 : ((F.n γ).τ0)⁻¹ ^ (E.erased L ω j i t τ).length ≤
      ((F.n γ).τ0)⁻¹ ^ ⌊c.V * n⌋₊ :=
    pow_le_pow_right₀ hτinv (Nat.le_floor hEl)
  have h3 : (F.P γ).ε ^ (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ))) ≤
      (F.P γ).ε ^ (-((F.P γ).κ * (c.CE * n))) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (neg_le_neg (mul_le_mul_of_nonneg_left hEs hκ))
  have hk := (keptFac_pos L ω j i τ).le
  have he := (Real.exp_pos (c.Cbx * n)).le
  have hA := (Real.rpow_pos_of_pos hε0 ((n : ℝ) - E.wstop L ω j i t τ)).le
  have hC0 := (Real.rpow_pos_of_pos hε0
    (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ)))).le
  have hB0 : 0 ≤ ((F.n γ).τ0)⁻¹ ^ (E.erased L ω j i t τ).length := by positivity
  have hpow : 0 ≤ ((F.n γ).τ0)⁻¹ ^ ⌊c.V * n⌋₊ := by positivity
  have hρpos := (Real.rpow_pos_of_pos hε0 ((n : ℝ) - c.ρ * n)).le
  have key : Real.exp (c.Cbx * n) * (F.P γ).ε ^ ((n : ℝ) - E.wstop L ω j i t τ) *
        (((F.n γ).τ0)⁻¹ ^ (E.erased L ω j i t τ).length *
          (F.P γ).ε ^ (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ)))) *
        keptFac F γ L ω j i τ ≤
      Real.exp (c.Cbx * n) * (F.P γ).ε ^ ((n : ℝ) - c.ρ * n) *
        (((F.n γ).τ0)⁻¹ ^ ⌊c.V * n⌋₊ * (F.P γ).ε ^ (-((F.P γ).κ * (c.CE * n)))) *
        keptFac F γ L ω j i τ := by
    gcongr
  calc Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * (Real.exp (c.Cbx * n) *
          (F.P γ).ε ^ ((n : ℝ) - E.wstop L ω j i t τ) *
          (((F.n γ).τ0)⁻¹ ^ (E.erased L ω j i t τ).length *
            (F.P γ).ε ^ (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ)))) *
          keptFac F γ L ω j i τ)
      ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * (Real.exp (c.Cbx * n) *
          (F.P γ).ε ^ ((n : ℝ) - c.ρ * n) *
          (((F.n γ).τ0)⁻¹ ^ ⌊c.V * n⌋₊ * (F.P γ).ε ^ (-((F.P γ).κ * (c.CE * n)))) *
          keptFac F γ L ω j i τ) := mul_le_mul_of_nonneg_left key htM
    _ = Bu F γ c L ω j i t * keptFac F γ L ω j i τ := by unfold Bu; ring

theorem norm_A_leGF (hS : SpecGF Φ T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1) (hκ : 0 ≤ (F.P γ).κ) :
    ∃ τs ∈ E.terms L ω j i t, 0 ≤ Bu F γ c L ω j i t ∧
      ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
        Real.exp (c.Cbx * grade F γ ω L j i) * Bu F γ c L ω j i t * keptFac F γ L ω j i τs := by
  set X := E.toActualBX
  set terms := X.terms L ω j i t
  have hne : terms ≠ [] := by
    intro h0
    have := recs_ne_nil X hf
    rw [← List.length_pos_iff, recs_length] at this
    rw [show X.terms L ω j i t = [] from h0] at this
    exact absurd this (by simp)
  obtain ⟨τs, hτs, hmax⟩ := terms.toFinset.exists_max_image (keptFac F γ L ω j i)
    ((List.toFinset_nonempty_iff terms).mpr hne)
  rw [List.mem_toFinset] at hτs
  have hB0 : 0 ≤ Bu F γ c L ω j i t := by
    have hle := (norm_nonneg _).trans (norm_op_leGF hS hf hε0 hε1 hτ0 hτ1 hκ hτs)
    exact nonneg_of_mul_nonneg_left hle (keptFac_pos L ω j i τs)
  refine ⟨τs, hτs, hB0, ?_⟩
  rw [X.expand L ω j i t hf]
  refine (norm_list_sum_le' _).trans ?_
  have h1 : ((terms.map (X.op L ω j i t)).map norm).sum ≤
      (terms.map fun _ => Bu F γ c L ω j i t * keptFac F γ L ω j i τs).sum := by
    rw [List.map_map]
    refine List.sum_le_sum fun τ hτ => ?_
    exact (norm_op_leGF hS hf hε0 hε1 hτ0 hτ1 hκ hτ).trans (mul_le_mul_of_nonneg_left
      (hmax τ (List.mem_toFinset.mpr hτ)) hB0)
  refine h1.trans ?_
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  have hc := hS.count L ω j i t hf
  have hk := (keptFac_pos L ω j i τs).le
  calc (terms.length : ℝ) * (Bu F γ c L ω j i t * keptFac F γ L ω j i τs)
      ≤ Real.exp (c.Cbx * grade F γ ω L j i) * (Bu F γ c L ω j i t * keptFac F γ L ω j i τs) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg hB0 hk)
    _ = _ := by ring

end Budget

theorem budget_of_specGF {E : Exp F γ} {c : Consts} (hS : SpecGF Φ T E c)
    (hC : 2 * c.Cbx ≤ T.K.C) (hρ : c.ρ ≤ T.K.ρ) (hCE : c.CE ≤ T.K.CE) (hV : c.V ≤ T.K.V)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
          ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
              Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
            ((recs E.toActualBX L ω j i t).map
              fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr max 0 := by
  intro L ω j i t hf
  obtain ⟨τs, hτs, hB0, hA⟩ := norm_A_leGF hS hf hε0 hε1 hτ0 hτ1 hκ
  have htM := tM_nonnegGF hS hf hε0 hτ0 hτs
  have hexp := exp_Bu_le (T := T) hC hρ hCE hV hε0 hε1 hτ0 hτ1 hκ htM
  have hZ := ofReal_keptFac_le L ω j i τs
  have hfold := le_foldr_max (f := fun p : List QPT2Cat.Op × MSt =>
    Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)) (rec_mem_recs (X := E.toActualBX) (t := t) hτs)
  refine ennreal_chain (hA.trans (mul_le_mul_of_nonneg_right hexp (keptFac_pos L ω j i τs).le))
    (mul_nonneg (mul_nonneg htM (Real.exp_pos _).le) (pow_pos hε0 _).le)
    (mul_nonneg (Real.rpow_pos_of_pos hε0 _).le
      (Real.rpow_pos_of_pos (show 0 < (kOf T F γ).τ0 from hτ0) _).le) ?_
  refine le_trans ?_ hfold
  exact mul_le_mul_right hZ _

/-! ## The fields -/

section Fields
variable {c : Consts}

theorem budget_actualGF (hB : BXTheoremGF Φ T F γ c)
    (hC : 2 * c.Cbx ≤ T.K.C) (hρ : c.ρ ≤ T.K.ρ) (hCE : c.CE ≤ T.K.CE) (hV : c.V ≤ T.K.V)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
          ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
              Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
            ((recs (actualBXGF Φ T F γ c) L ω j i t).map
              fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr max 0 :=
  budget_of_specGF (specGF_actual hB) hC hρ hCE hV hε0 hε1 hτ0 hτ1 hκ

theorem rowsOK_actualGF (hB : BXTheoremGF Φ T F γ c) : QPRLT2.RowsOK (actualBXGF Φ T F γ c) := by
  intro L ω j i t hf p hp r hr
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2] at hr
  exact (specGF_actual hB).rows_ok L ω j i t hf τ hτ r hr

theorem pivOK_actualGF (hB : BXTheoremGF Φ T F γ c) : QPRLT2.PivOK T (actualBXGF Φ T F γ c) := by
  intro L ω j i t hf p hp
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2]
  exact (specGF_actual hB).piv_ok L ω j i t hf τ hτ

theorem cert_actualGF (hB : BXTheoremGF Φ T F γ c) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ p ∈ recs (actualBXGF Φ T F γ c) L ω j i t,
          QPGhE.filtS (QPGhE.semF T F γ Φ) T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2) := by
  intro L ω j i t hf p hp
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2]
  exact (specGF_actual hB).kept_filtF L ω j i t hf τ hτ

theorem flow_actualGF (hB : BXTheoremGF Φ T F γ c) :
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBXGF Φ T F γ c).terms L ω j i t,
          ((compile τ.flow).length : ℝ) ≤ c.cO * grade F γ ω L j i) ∧
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBXGF Φ T F γ c).terms L ω j i t,
          (((compile τ.flow).map fbits).sum : ℝ) ≤ c.cB * grade F γ ω L j i) ∧
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBXGF Φ T F γ c).terms L ω j i t,
          (((compile τ.flow).map wlen).sum : ℝ) ≤ c.cW * grade F γ ω L j i) :=
  ⟨(specGF_actual hB).flow_ops, (specGF_actual hB).flow_bits, (specGF_actual hB).flow_win⟩

theorem countHyp_actualGF {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed) (M : ℕ) (hB : BXTheoremGF Φ T F γ c) :
    CountHyp (actualBXGF Φ T F γ c) Cseed (QPBX.hOf F.par Cseed) (QPBX.hBOf F.par Cseed M) c.cO c.cB c.cW :=
  ⟨QPBX.box_actual h hR1 hS, QPBX.hist_card_actual h hR1 hS, QPBX.hist_bits_actual h hR1 hS M,
    (flow_actualGF hB).1, (flow_actualGF hB).2.1, (flow_actualGF hB).2.2⟩

end Fields

end QRGF

namespace QRGF

/-! ## 1. The pieces on `semF Φ` -/

section Pieces
variable {F : RuleFam} {γ : ℝ}

/-- **DR-LINK on `semF Φ`**: per surviving term, the Y filter `filtS (semF Φ)` of its record. -/
def DRBCGF (Φ : QPGhE.ClsFl) (T2 : T2Par) (X : LExpC F γ) : Prop :=
  PerTermC X fun L ω j i _ T =>
    QPGhE.filtS (QPGhE.semF T2 F γ Φ) T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
      (toClass (QPBX.recSt F γ L ω j i T))

variable {X : LExpC F γ} {c : QPBX.Consts} {Φ : QPGhE.ClsFl}

theorem spec_of_piecesCGF {T2 : T2Par} (hS : SumBC X) (hW : FiberBC X c) (hC : CountBC X c)
    (hR : RowsBC X) (hP : PivBC T2 X) (hD : DRBCGF Φ T2 X) (hF : FlowBC X c) (hCE : 0 ≤ c.CE)
    (hV : 0 ≤ c.V) : SpecGF Φ T2 (toExpC X hS c) c where
  count := fun L ω j i t hf =>
    le_trans (by exact_mod_cast List.length_filter_le _ _) (hC L ω j i t hf)
  weight := fun L ω j i t hf T hT => by
    rw [termBound_toExpC]
    exact hW L ω j i t hf T (mem_toExpC hT)
  wstop_le := fun _ _ _ _ _ _ _ _ => le_rfl
  erased_sum := fun L ω j i t _ _ _ => by
    have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
    have h1 := QPBXA.ersMax_sum_le c (grade F γ ω L j i)
    have h2 : ((⌊c.CE * grade F γ ω L j i⌋₊ : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i :=
      Nat.floor_le (mul_nonneg hCE hn)
    exact le_trans (by exact_mod_cast h1) h2
  erased_len := fun L ω j i t _ _ _ => by
    have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
    show ((QPBXA.ersMax c (grade F γ ω L j i)).length : ℝ) ≤ _
    rw [QPBXA.ersMax_length]
    exact Nat.floor_le (mul_nonneg hV hn)
  rows_ok := perTerm_toExpC (hS := hS) hR
  piv_ok := perTerm_toExpC (hS := hS) hP
  kept_filtF := perTerm_toExpC (hS := hS) hD
  flow_ops := fun L ω j i t hf T hT => (perTerm_toExpC (hS := hS) hF L ω j i t hf T hT).1
  flow_bits := fun L ω j i t hf T hT => (perTerm_toExpC (hS := hS) hF L ω j i t hf T hT).2.1
  flow_win := fun L ω j i t hf T hT => (perTerm_toExpC (hS := hS) hF L ω j i t hf T hT).2.2

theorem bx_of_piecesCGF {T2 : T2Par} (hS : SumBC X) (hW : FiberBC X c) (hC : CountBC X c)
    (hR : RowsBC X) (hP : PivBC T2 X) (hD : DRBCGF Φ T2 X) (hF : FlowBC X c) (hCE : 0 ≤ c.CE)
    (hV : 0 ≤ c.V) : BXTheoremGF Φ T2 F γ c :=
  ⟨toExpC X hS c, spec_of_piecesCGF hS hW hC hR hP hD hF hCE hV⟩

def DRStmtCGF (Φ : QPGhE.ClsFl) (T2 : T2Par) (Y : YRuleC F γ) : Prop := DRBCGF Φ T2 (toLExpC Y)

/-- **A class filter family does not read the rows** (only the mask, the history and the pivots). Holds at the
ghost filter `zeroClsF` (`permInv_zeroClsF`). -/
def ClsFlPermInv (Φ : QPGhE.ClsFl) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (c c' : T2Class), c.mask = c'.mask → c.hist = c'.hist → c.piv = c'.piv →
    Φ L e c = Φ L e c'

theorem permInv_zeroClsF (T : T2Par) (F : RuleFam) (γ : ℝ) : ClsFlPermInv (QPGhE.zeroClsF T F γ) := by
  intro L e c c' hm hh hp
  obtain ⟨m, h, r, p⟩ := c
  obtain ⟨m', h', r', p'⟩ := c'
  simp only at hm hh hp
  subst hm hh hp
  rfl

/-- The class on `semF Φ` of a permuted record is the re-indexed class (twin of `QPGateC.toCertG_perm`). -/
theorem toCertS_perm {Φ : QPGhE.ClsFl} (hΦ : ClsFlPermInv Φ) (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (c c' : T2Class) (n : ℕ) (d : CertData (QuC e) c.rows.length) (hm : c.mask = c'.mask)
    (hh : c.hist = c'.hist) (hp : c.piv = c'.piv) (σ : Fin c'.rows.length ≃ Fin c.rows.length)
    (hσ : ∀ i, c'.rows.get i = c.rows.get (σ i)) :
    QPGhE.toCertS (QPGhE.semF T F γ Φ) T L e c' n (QPBXLabDR.reData σ d) =
      QPBXLabDR.reindex (QPGhE.toCertS (QPGhE.semF T F γ Φ) T L e c n d) σ := by
  have hΦ' := hΦ L e c c' hm hh hp
  obtain ⟨m, h, r, p⟩ := c
  obtain ⟨m', h', r', p'⟩ := c'
  simp only at hm hh hp
  subst hm hh hp
  simp only at hσ
  unfold QPGhE.toCertS QPBXLabDR.reindex
  have hdom : QPGhE.domF T F γ L e ⟨m, h, r', p⟩ Φ = QPGhE.domF T F γ L e ⟨m, h, r, p⟩ Φ := by
    simp only [QPGhE.domF, QPGhE.frunF, QPGhE.zF, ← hΦ']
    rfl
  have hrow : ∀ (k : KRow) (x : crd (QuC e) → ℝ), QPGhE.valF (QPFRow.rowII T F γ L e ⟨m, h, r', p⟩ k)
      (Φ L e ⟨m, h, r', p⟩) x = QPGhE.valF (QPFRow.rowII T F γ L e ⟨m, h, r, p⟩ k) (Φ L e ⟨m, h, r, p⟩) x := by
    intro k x
    rw [← hΦ']
    rfl
  simp only [QPGhE.semF, hdom]
  congr 1
  funext i x
  simp only [hrow]
  rw [hσ i]

/-- **DR-PERM on `semF Φ`** (twin of `QPGateC.drPermG`). -/
theorem drPermGF {Φ : QPGhE.ClsFl} (hΦ : ClsFlPermInv Φ) (T2 : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (n : ℕ) (c c' : T2Class)
    (hm : c.mask = c'.mask) (hh : c.hist = c'.hist) (hp : c.piv = c'.piv) (hperm : c.rows.Perm c'.rows)
    (hf : QPGhE.filtS (QPGhE.semF T2 F γ Φ) T2 F γ L e n c) :
    QPGhE.filtS (QPGhE.semF T2 F γ Φ) T2 F γ L e n c' := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨σ, hσ⟩ := QPBXLabDR.exists_equiv_of_perm hperm.symm
  have hT := toCertS_perm hΦ T2 F γ L e c c' n d hm hh hp σ hσ
  refine ⟨QPBXLabDR.reData σ d, ?_⟩
  rw [hT]
  exact QPBXF.cert_reindex (c := QPGhE.toCertS (QPGhE.semF T2 F γ Φ) T2 L e c n d) σ hd

end Pieces

/-! ## 2. Y's rule on `semF Φ` -/

section Sel
variable (Φ : QPGhE.ClsFl) (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (c : QPBX.Consts)

structure SelOKCGF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (pv : PX.FH.BirthRec → Bool) (τ : CLEx L) (keep : QPBXT.SInfo L → Bool) : Prop where
  sum_le : (((ersOfC F γ L ω keep τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i
  len_le : ((ersOfC F γ L ω keep τ).length : ℝ) ≤ c.V * grade F γ ω L j i
  rows : ∀ r ∈ QPBX.keptRows F γ L ω j i (codeOfC F γ L ω j i pv keep τ),
    QPRLT2.RowOK F γ L ω j i r
  cert : QPGhE.filtS (QPGhE.semF T2 F γ Φ) T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
    (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

def PivGoodCxGF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (pv : PX.FH.BirthRec → Bool) : Prop :=
  CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
    ∃ keep, SelOKCGF Φ F γ T2 c L ω j i pv τ keep

def pivYCxGF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : PX.FH.BirthRec → Bool :=
  if h : ∃ pv, PivGoodCxGF Φ F γ cut T2 c L ω j i t pv then Classical.choose h else fun _ => true

def keepYCxGF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : QPBXT.SInfo L → Bool :=
  if h : ∃ keep, SelOKCGF Φ F γ T2 c L ω j i (pivYCxGF Φ F γ cut T2 c L ω j i t) τ keep then
    Classical.choose h
  else fun _ => true

/-- **Y's rule at the cut `cut` on `semF Φ`** (chooses among `SelOKCGF` selections). -/
def YRuleYCxGF : YRuleC F γ where
  cut := cut
  keep := keepYCxGF Φ F γ cut T2 c
  piv := pivYCxGF Φ F γ cut T2 c

def SelStmtCxGF : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv, PivGoodCxGF Φ F γ cut T2 c L ω j i t pv

theorem selOK_of_selCxGF (h : SelStmtCxGF Φ F γ cut T2 c) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC (YRuleYCxGF Φ F γ cut T2 c)) L ω j i t) :
    SelOKCGF Φ F γ T2 c L ω j i (pivYCxGF Φ F γ cut T2 c L ω j i t) τ
      (keepYCxGF Φ F γ cut T2 c L ω j i t τ) := by
  have hm := List.mem_filter.mp hτ
  have hne : lEvalC τ ≠ 0 := by simpa using hm.2
  have hex : ∃ pv, PivGoodCxGF Φ F γ cut T2 c L ω j i t pv := h L ω j i t
  have hp : PivGoodCxGF Φ F γ cut T2 c L ω j i t (pivYCxGF Φ F γ cut T2 c L ω j i t) := by
    unfold pivYCxGF
    split_ifs
    exact Classical.choose_spec hex
  have hk : ∃ keep, SelOKCGF Φ F γ T2 c L ω j i (pivYCxGF Φ F γ cut T2 c L ω j i t) τ keep :=
    hp hf τ hm.1 hne
  unfold keepYCxGF
  split_ifs
  exact Classical.choose_spec hk

theorem rows_dr_of_selCxGF (h : SelStmtCxGF Φ F γ cut T2 c) :
    RowsStmtC (YRuleYCxGF Φ F γ cut T2 c) ∧ DRStmtCGF Φ T2 (YRuleYCxGF Φ F γ cut T2 c) :=
  ⟨fun _ _ _ _ _ hf _ hτ => (selOK_of_selCxGF Φ F γ cut T2 c h hf hτ).rows,
    fun _ _ _ _ _ hf _ hτ => (selOK_of_selCxGF Φ F γ cut T2 c h hf hτ).cert⟩

theorem ers_budgetCxGF (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) :
    (((ersOfC F γ L ω (keepYCxGF Φ F γ cut T2 c L ω j i t τ) τ).sum : ℕ) : ℝ) ≤
        c.CE * grade F γ ω L j i ∧
      ((ersOfC F γ L ω (keepYCxGF Φ F γ cut T2 c L ω j i t τ) τ).length : ℝ) ≤
        c.V * grade F γ ω L j i := by
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  unfold keepYCxGF
  split_ifs with hk
  · exact ⟨(Classical.choose_spec hk).sum_le, (Classical.choose_spec hk).len_le⟩
  · show (((QPBXY.ersOf F γ L ω (fun _ => true) (toL τ)).sum : ℕ) : ℝ) ≤ _ ∧
      ((QPBXY.ersOf F γ L ω (fun _ => true) (toL τ)).length : ℝ) ≤ _
    rw [QPBXY.ersOf_true]
    simp only [List.sum_nil, Nat.cast_zero, List.length_nil]
    exact ⟨mul_nonneg hCE hn, mul_nonneg hV hn⟩

theorem budget_YRuleYCxGF (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) :
    BudgetStmtC (YRuleYCxGF Φ F γ cut T2 c) c :=
  fun L ω j i t τ => ers_budgetCxGF Φ F γ cut T2 c hCE hV L ω j i t τ

def DRSelStmtCxGF : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : QPBXT.SInfo L → Bool,
          (((ersOfC F γ L ω keep τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i ∧
          ((ersOfC F γ L ω keep τ).length : ℝ) ≤ c.V * grade F γ ω L j i ∧
          QPGhE.filtS (QPGhE.semF T2 F γ Φ) T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

theorem sel_of_splitCxGF (hA : RowsAllStmtCx F γ cut) (hD : DRSelStmtCxGF Φ F γ cut T2 c) :
    SelStmtCxGF Φ F γ cut T2 c := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hD L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, h1, h2, h3⟩ := hpv hf τ hτ hne
  exact ⟨keep, ⟨h1, h2, rowOK_of_allCx F γ cut hA hf hτ pv keep, h3⟩⟩

end Sel

/-! ## 3. At `F3g Crec` -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}

/-- **Y's rule at `F3g Crec` on `semF Φ`** (same cut `cutYO` as `YRuleF3COGg`). -/
def YRuleF3COGgF (Φ : QPGhE.ClsFl) (γ : ℝ) : YRuleC (QXFinal3.F3g Crec P q) γ :=
  YRuleYCxGF Φ (QXFinal3.F3g Crec P q) γ (cutYO (QXFinal3.F3g Crec P q) γ (2 / 3)) (QXFinal3.T3g Crec P q)
    (QXFinal3.cBXg Crec q)

theorem yRuleF3COGgF_cut (Φ : QPGhE.ClsFl) (γ : ℝ) :
    (YRuleF3COGgF (Crec := Crec) (P := P) (q := q) Φ γ).cut = (YRuleF3COg Crec (P := P) (q := q) γ).cut := rfl

theorem kept_F3OGgF (Φ : QPGhE.ClsFl) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    KeptStmtC (YRuleF3COGgF (Crec := Crec) (P := P) (q := q) Φ γ) :=
  QPBXTCKept.kept (fun ω L t g => QUWt.window_F3g hγ ω L t g) (QXFinal.eps_X hγ).1
    (QPConstEx.τT_pos _) _

theorem drSel_of_piecesxGgF {Φ : QPGhE.ClsFl} {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    {cut : CutFam (QXFinal3.F3g Crec P q) γ}
    (hTL : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx), CapFail (QXFinal3.F3g Crec P q) γ L ω j i t →
        TL (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i) (cut L ω j i t)
          (QPBXY.StopAt (QXFinal3.F3g Crec P q) γ (2 / 3) L ω j i) []
          ((QPBXTC.texCAt (QXFinal3.F3g Crec P q) γ ω L j).ord i))
    (hS : SelCertFStmt (QXFinal3.F3g Crec P q) γ cut (QXFinal3.T3g Crec P q) (QPBXY.kTg Crec) Φ) :
    DRSelStmtCxGF Φ (QXFinal3.F3g Crec P q) γ cut (QXFinal3.T3g Crec P q) (QXFinal3.cBXg Crec q) := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hS L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, ⟨Y⟩, hdr⟩ := hpv hf τ hτ hne
  obtain ⟨h1, h2⟩ := QUFinO.budget_of_ycertxg hγ hf (hTL L ω j i t hf) hτ keep Y
  exact ⟨keep, h1, h2, hdr⟩

theorem drSel_F3OGgF {Φ : QPGhE.ClsFl} {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hSp : SpineStmt (QXFinal3.F3g Crec P q) γ) (hC : CoincStmt (QXFinal3.F3g Crec P q) γ (2 / 3))
    (hS : SelCertFStmt (QXFinal3.F3g Crec P q) γ (cutYO (QXFinal3.F3g Crec P q) γ (2 / 3))
      (QXFinal3.T3g Crec P q) (QPBXY.kTg Crec) Φ) :
    DRSelStmtCxGF Φ (QXFinal3.F3g Crec P q) γ (cutYO (QXFinal3.F3g Crec P q) γ (2 / 3)) (QXFinal3.T3g Crec P q)
      (QXFinal3.cBXg Crec q) :=
  drSel_of_piecesxGgF hγ (treeLink_F3O_ofg γ hγ hSp hC) hS

end F3g

/-! ## 4. The merged encoder along a cell map, on `semF Φ` -/

section Enc
open QR3P.Gen QREBRot QREBRotC

section Ref
variable {F : RuleFam} {γ : ℝ} {Y : YRuleC F γ} (cm : CellMap F γ) (pw : Wr) (hWr : WrOK pw)
include hWr

/-- `QR3P.Gen.dr_of_referenceM` on `semF Φ` (the class filter family is row-blind: `ClsFlPermInv`). -/
theorem dr_of_referenceMF {Φ : QPGhE.ClsFl} (hΦ : ClsFlPermInv Φ) {T2 : T2Par} (h : DRStmtCGF Φ T2 Y) :
    DRBCGF Φ T2 (toLExpM cm pw Y) := by
  intro L ω j i t hf τ hτ
  let T := (toLExpC Y).code L ω j i t τ
  let T' := (toLExpM cm pw Y).code L ω j i t τ
  refine drPermGF hΦ T2 F γ L _ _ (toClass (QPBX.recSt F γ L ω j i T))
    (toClass (QPBX.recSt F γ L ω j i T')) ?_ ?_ ?_ (keptRows_perm_M cm pw hWr Y hτ).symm
    (h L ω j i t hf τ hτ)
  · change (QPBX.recSt _ _ _ _ _ _ T).mask = (QPBX.recSt _ _ _ _ _ _ T').mask
    rw [QUBxRowsRef.recSt_mask, QUBxRowsRef.recSt_mask]
  · change (QPBX.recSt _ _ _ _ _ _ T).hist = (QPBX.recSt _ _ _ _ _ _ T').hist
    rw [QUBxRowsRef.recSt_hist, QUBxRowsRef.recSt_hist]
  · change (QPBX.recSt _ _ _ _ _ _ T).piv = (QPBX.recSt _ _ _ _ _ _ T').piv
    rw [QUBxRowsRef.recSt_piv, QUBxRowsRef.recSt_piv]
    rfl

end Ref

section G
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem fiber_at_qStarMgF {P : DisorderLaw} {γ : ℝ} (Φ : QPGhE.ClsFl)
    (cm : CellMap ((F3g Crec) P QUConst.qStar) γ)
    (pw : Wr) (hWr : WrOK pw) (hinv : CellInv cm) (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    FiberBC (toLExpM cm pw (YRuleF3COGgF (Crec := Crec) (P := P) (q := QUConst.qStar) Φ γ))
      (cBXg Crec QUConst.qStar) := by
  have hε := QXFinal.eps_X hγ
  exact fiber_of_physical_weightsM cm pw hWr hinv QPBXTCStruct.Kst_nonneg
    (QPBXTCStruct.struct_ruleg P _ γ hγ _)
    (kept_F3OGgF Φ hγ) (QPBXF.weight0_ofCut (yRuleF3COGgF_cut (Crec := Crec) (P := P) (q := QUConst.qStar) Φ γ)
      (QPBXTCWeightCore.weight0_F3Og γ hγ (QPBXTCCresFin.spine_F3g hγ) (QPBXTCCresFin.coinc_F3g hγ _)
        QPBXTCWeightEq.wNEq (QPBXTCWeightLeaf.resOneCell_F3g hγ) (QPBXTCWeightLeaf.prefixSharp_F3g hγ)))
    (budget_YRuleYCxGF _ _ _ _ _ _ (by show (0 : ℝ) ≤ Crec.CE; exact QRPC.Adm.CE_nonneg)
      (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2]))
    (QPBXTCWeightCore.cw_le_16.trans (by show (16 : ℝ) ≤ QPConstEx.CT2 / 2; norm_num [QPConstEx.CT2]))
    QPBXY.rho_row hε.1 hε.2 (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) QPConstEx.κT_pos.le

section Star
variable (P : DisorderLaw)
local notation "F" => (F3g Crec) P QUConst.qStar
local notation "Yref" γ => YRuleF3COg Crec (P := P) (q := QUConst.qStar) γ

/-- **FLOW along `cm` at the rule `YRuleF3COGgF`** (`QR3P.Gen.flowMg` with Y's rule on `semF Φ`). -/
theorem flowMgF (Φ : QPGhE.ClsFl) (hC : QREBAnc.CostEqStmt) (hB : QREBAnc.BitsCEqStmt) {γ : ℝ} (cm : CellMap F γ)
    (hops : OpsBoundMg Crec P γ cm 20000) (hb : AllRowsBitsBoundMg Crec P γ cm)
    (hw : LabelBoundMg Crec P γ cm 35000) :
    FlowBC (toLExpM cm chainP (YRuleF3COGgF (Crec := Crec) (P := P) (q := QUConst.qStar) Φ γ))
      (cBXg Crec QUConst.qStar) := by
  intro L ω j i t hf τ hτ
  let n := grade F γ ω L j i
  let Ysel := YRuleF3COGgF (Crec := Crec) (P := P) (q := QUConst.qStar) Φ γ
  let T := (toLExpM cm chainP Ysel).code L ω j i t τ
  have hcut := yRuleF3COGgF_cut (Crec := Crec) (P := P) (q := QUConst.qStar) Φ γ
  have href : τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t := by
    have h := QPCodex.CellAsm.survivors_of_cut (Yref γ) L ω j i t Ysel hcut
    rw [QPCodex.CellRule.ltsC_F3, QPCodex.CellRule.ltsC_F3] at h
    rw [ltsC_M cm chainP] at hτ
    rw [← h]
    exact hτ
  have hop : (QPT2Code.compile T.flow).length ≤ 20000 * n := by
    show (QPT2Code.compile (QREBRotC.toTermPC chainP (cm L ω j i t (YRuleC.cut Ysel L ω j i t) τ) _ _ _ _ _
      (toL τ)).flow).length ≤ _
    rw [hcut]
    exact hops L ω j i t hf τ href _ _ _ _ _
  have hbit : ((QPT2Code.compile T.flow).map fbits).sum ≤ 50000 * n :=
    (term_writtenBits_le_chainM cm (Yref γ) L ω j i t τ hC hB chainP Ysel rfl hcut).trans
      (hb L ω j i t hf τ href)
  have hwin : ((QPT2Code.compile T.flow).map wlen).sum = 2 * termLabelsM cm Ysel L ω j i t τ :=
    win_chain_labM cm Ysel L ω j i t τ hC
  rw [termLabelsM_of_cut cm (Yref γ) L ω j i t τ Ysel hcut] at hwin
  have hlab := hw L ω j i t hf τ href
  obtain ⟨hcO, hcB, hcW⟩ := (QUConst.condQ_qStarg (Crec := Crec) P).flow_eq
  change ((QPT2Code.compile T.flow).length : ℝ) ≤ QUConst.qStar.cO * n ∧
    (((QPT2Code.compile T.flow).map fbits).sum : ℝ) ≤ QUConst.qStar.cB * n ∧
    (((QPT2Code.compile T.flow).map wlen).sum : ℝ) ≤ QUConst.qStar.cW * n
  rw [hcO, hcB, hcW]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast hop
  · exact_mod_cast hbit
  · have h : ((QPT2Code.compile T.flow).map wlen).sum ≤ 70000 * n := by
      change _ ≤ _ * grade F γ ω L j i
      omega
    exact_mod_cast h

local notation "T2" => (T3g Crec) P QUConst.qStar
local notation "c" => (cBXg Crec) QUConst.qStar

/-- **`bx_of_flowMg` on `semF Φ`**: the merged selected encoder along `cm` supplies the Type II expansion with the
Y certificate `filtS (semF Φ)`.  Differences from `QR3P.Gen.bx_of_flowMg`: Y's rule is `YRuleF3COGgF Φ` (it chooses
among selections certified on `semF Φ`), `hSel` is `SelCertFStmt … Φ`, and `Φ` is row-blind (`hΦ`, true at
`zeroClsF`: `permInv_zeroClsF`). -/
theorem bx_of_flowMgF {γ : ℝ} {Φ : QPGhE.ClsFl} (hΦ : ClsFlPermInv Φ) (cm : CellMap F γ) (pw : Wr)
    (hWr : WrOK pw) (hinv : CellInv cm) (hγ : (F).InRange γ)
    (hf : FlowBC (toLExpM cm pw (YRuleF3COGgF (Crec := Crec) (P := P) (q := QUConst.qStar) Φ γ)) c)
    (hSel : SelCertFStmt F γ (cutYO F γ (2 / 3)) T2 (QPBXY.kTg Crec) Φ) : BXTheoremGF Φ T2 F γ c := by
  let Y := YRuleF3COGgF (Crec := Crec) (P := P) (q := QUConst.qStar) Φ γ
  have hsel := rows_dr_of_selCxGF _ _ _ _ _ _ (sel_of_splitCxGF _ _ _ _ _ _ (QPBXTCLink.rowsAll_F3Og γ hγ)
    (drSel_F3OGgF hγ (QPBXTCCresFin.spine_F3g hγ) (QPBXTCCresFin.coinc_F3g hγ _) hSel))
  refine bx_of_piecesCGF (X := toLExpM cm pw Y) (fun L ω j i t => sumBC_yrule Y L ω j i t)
    (fiber_at_qStarMgF Φ cm pw hWr hinv hγ) (countBC_of_code QPBXM4C.hCodeCount hf
      (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun L ω j i t τ => wordFlow_M cm pw hWr Y L ω j i t τ) (QPBXW3.grade_one_F3g hγ)
      (QUConst.condQ_qStarg (Crec := Crec) P).flow_nonneg (QUConst.condQ_qStarg (Crec := Crec) P).asm_row)
    (rowsM_of_rows cm pw hWr hsel.1) (pivotsM cm pw hWr T2 Y) (dr_of_referenceMF cm pw hWr hΦ hsel.2) hf ?_ ?_
  · show (0 : ℝ) ≤ Crec.CE
    exact QRPC.Adm.CE_nonneg
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

end Star
end G
end Enc

end QRGF
