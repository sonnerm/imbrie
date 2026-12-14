import imbrie.QPGateCCover
import imbrie.QPBXF
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBX
import imbrie.QPBXHist

/-! # QPGateCBX · route (C): the BX specification with the Y filter on `D_c^{gap}` (`BXTheoremG`)

Round of 2026-12-08. Log: `QP_GATEC_log.md`. New file; no existing file edited.

* **`SpecG T E c`** = `QPBXF.SpecF T E c` with the one field `kept_filt : filt` replaced by
  `kept_filtG : filtG` (the Y filter on `D_c^{gap}`). **`BXTheoremG T F γ c := ∃ E, SpecG T E c`.**
* `specG_of_specF`, `bxTheoremG_of_F`: the old interface gives the new one given `MeasGap` for the records
  (`QPGateCEv.filtG_of_filt`, restriction lemma).
* `actualExpG`, `actualBXG`; the budget (copy of `QPBXF`'s, which reads only `count`, `weight`, `wstop_le`,
  `erased_sum`, `erased_len`); `rowsOK/pivOK/cert/budget/flow_actualG`; **`restHyp_actualG`** (with
  `rl_gap`), **`countHyp_actualG`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal Matrix.Norms.L2Operator
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code QPBX

namespace QPGateC

variable {F : RuleFam} {γ : ℝ}

/-- **The BX specification of route (C)**: `QPBXF.SpecF` with the Y filter on `D_c^{gap}`. -/
structure SpecG (T : T2Par) (E : Exp F γ) (c : Consts) : Prop where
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
  /-- **THE ONE CHANGED FIELD**: the Y filter on `D_c^{gap}` -/
  kept_filtG : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      filtG T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass (recSt F γ L ω j i τ))
  flow_ops : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ((compile τ.flow).length : ℝ) ≤ c.cO * grade F γ ω L j i
  flow_bits : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      (((compile τ.flow).map fbits).sum : ℝ) ≤ c.cB * grade F γ ω L j i
  flow_win : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      (((compile τ.flow).map wlen).sum : ℝ) ≤ c.cW * grade F γ ω L j i

/-- **BX Theorem B of route (C)**: `QPBXF.BXTheoremF` with the Y filter on `D_c^{gap}`. -/
def BXTheoremG (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : Prop :=
  ∃ E : Exp F γ, SpecG T E c

variable {T : T2Par}

/-- **The records of the expansion have measurable `D_c^{gap}`** (what `filt ⇒ filtG` needs). -/
def MeasGapRecs (T : T2Par) (E : Exp F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      QPGateL.MeasGap T F γ L (key F γ ω L j i) (toClass (recSt F γ L ω j i τ))

/-- `SpecF` gives `SpecG` where `D_c^{gap}` is measurable. -/
theorem specG_of_specF {E : Exp F γ} {c : Consts} (hM : MeasGapRecs T E) (h : QPBXF.SpecF T E c) :
    SpecG T E c where
  count := h.count
  weight := h.weight
  wstop_le := h.wstop_le
  erased_sum := h.erased_sum
  erased_len := h.erased_len
  rows_ok := h.rows_ok
  piv_ok := h.piv_ok
  kept_filtG := fun L ω j i t hf τ hτ => filtG_of_filt (hM L ω j i t hf τ hτ) (h.kept_filt L ω j i t hf τ hτ)
  flow_ops := h.flow_ops
  flow_bits := h.flow_bits
  flow_win := h.flow_win

/-- **The new interface is no stronger than `BXTheoremF`** wherever every record has measurable
`D_c^{gap}` (e.g. under `∀ L e c, MeasGap T F γ L e c`). -/
theorem bxTheoremG_of_F {c : Consts}
    (hM : ∀ L e c, QPGateL.MeasGap T F γ L e c) (h : QPBXF.BXTheoremF T F γ c) :
    BXTheoremG T F γ c :=
  let ⟨E, hE⟩ := h
  ⟨E, specG_of_specF (fun _ _ _ _ _ _ _ _ => hM _ _ _) hE⟩

/-! ## The actual expansion -/

def actualExpG (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : Exp F γ :=
  if h : BXTheoremG T F γ c then Classical.choose h else trivExp F γ

def actualBXG (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : ActualBX F γ :=
  (actualExpG T F γ c).toActualBX

theorem specG_actual {c : Consts} (h : BXTheoremG T F γ c) : SpecG T (actualExpG T F γ c) c := by
  have e : actualExpG T F γ c = Classical.choose h := by
    unfold actualExpG; simp only [h, ↓reduceDIte]
  rw [e]
  exact Classical.choose_spec h

/-! ## The budget from `SpecG` (copy of `QPBXF`'s) -/

section Budget
variable {E : Exp F γ} {c : Consts} {L : ℕ} {ω : Disorder} {j : ℕ}
  {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}

theorem tM_nonnegG (hS : SpecG T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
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

theorem norm_op_leG (hS : SpecG T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1) (hκ : 0 ≤ (F.P γ).κ)
    {τ : Term} (hτ : τ ∈ E.terms L ω j i t) :
    ‖E.op L ω j i t τ‖ ≤ Bu F γ c L ω j i t * keptFac F γ L ω j i τ := by
  refine (hS.weight L ω j i t hf τ hτ).trans ?_
  rw [termBound_eq τ hε0]
  have htM := tM_nonnegG hS hf hε0 hτ0 hτ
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
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by nlinarith)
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

theorem norm_A_leG (hS : SpecG T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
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
    have hle := (norm_nonneg _).trans (norm_op_leG hS hf hε0 hε1 hτ0 hτ1 hκ hτs)
    exact nonneg_of_mul_nonneg_left hle (keptFac_pos L ω j i τs)
  refine ⟨τs, hτs, hB0, ?_⟩
  rw [X.expand L ω j i t hf]
  refine (norm_list_sum_le' _).trans ?_
  have h1 : ((terms.map (X.op L ω j i t)).map norm).sum ≤
      (terms.map fun _ => Bu F γ c L ω j i t * keptFac F γ L ω j i τs).sum := by
    rw [List.map_map]
    refine List.sum_le_sum fun τ hτ => ?_
    exact (norm_op_leG hS hf hε0 hε1 hτ0 hτ1 hκ hτ).trans (mul_le_mul_of_nonneg_left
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

theorem budget_of_specG {E : Exp F γ} {c : Consts} (hS : SpecG T E c)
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
  obtain ⟨τs, hτs, hB0, hA⟩ := norm_A_leG hS hf hε0 hε1 hτ0 hτ1 hκ
  have htM := tM_nonnegG hS hf hε0 hτ0 hτs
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

/-! ## The fields of `RestHypG` and `CountHyp` for `actualBXG` -/

section Fields
variable {c : Consts}

theorem budget_actualG (hB : BXTheoremG T F γ c)
    (hC : 2 * c.Cbx ≤ T.K.C) (hρ : c.ρ ≤ T.K.ρ) (hCE : c.CE ≤ T.K.CE) (hV : c.V ≤ T.K.V)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
          ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
              Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
            ((recs (actualBXG T F γ c) L ω j i t).map
              fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr max 0 :=
  budget_of_specG (specG_actual hB) hC hρ hCE hV hε0 hε1 hτ0 hτ1 hκ

theorem rowsOK_actualG (hB : BXTheoremG T F γ c) : QPRLT2.RowsOK (actualBXG T F γ c) := by
  intro L ω j i t hf p hp r hr
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2] at hr
  exact (specG_actual hB).rows_ok L ω j i t hf τ hτ r hr

theorem pivOK_actualG (hB : BXTheoremG T F γ c) : QPRLT2.PivOK T (actualBXG T F γ c) := by
  intro L ω j i t hf p hp
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2]
  exact (specG_actual hB).piv_ok L ω j i t hf τ hτ

theorem cert_actualG (hB : BXTheoremG T F γ c) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ p ∈ recs (actualBXG T F γ c) L ω j i t,
          filtG T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2) := by
  intro L ω j i t hf p hp
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2]
  exact (specG_actual hB).kept_filtG L ω j i t hf τ hτ

/-- **`RestHypG T (actualBXG T F γ c)`** from `BXTheoremG` (`rl_gap` from `QPGateL.rl_gapOK`). -/
theorem restHyp_actualG {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (R : QPRLT2.RLT2Hyp T F γ)
    (hB : BXTheoremG T F γ c)
    (hC : 2 * c.Cbx ≤ T.K.C) (hρ : c.ρ ≤ T.K.ρ) (hCE : c.CE ≤ T.K.CE) (hV : c.V ≤ T.K.V)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) : RestHypG T (actualBXG T F γ c) :=
  restHypG h hϑ hτ _ R (rowsOK_actualG hB) (pivOK_actualG hB) (cert_actualG hB)
    (budget_actualG hB hC hρ hCE hV hε0 hε1 hτ0 hτ1 hκ)

theorem flow_actualG (hB : BXTheoremG T F γ c) :
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBXG T F γ c).terms L ω j i t,
          ((compile τ.flow).length : ℝ) ≤ c.cO * grade F γ ω L j i) ∧
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBXG T F γ c).terms L ω j i t,
          (((compile τ.flow).map fbits).sum : ℝ) ≤ c.cB * grade F γ ω L j i) ∧
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBXG T F γ c).terms L ω j i t,
          (((compile τ.flow).map wlen).sum : ℝ) ≤ c.cW * grade F γ ω L j i) :=
  ⟨(specG_actual hB).flow_ops, (specG_actual hB).flow_bits, (specG_actual hB).flow_win⟩

theorem countHyp_actualG {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed) (M : ℕ) (hB : BXTheoremG T F γ c) :
    CountHyp (actualBXG T F γ c) Cseed (hOf F.par Cseed) (hBOf F.par Cseed M) c.cO c.cB c.cW :=
  ⟨box_actual h hR1 hS, hist_card_actual h hR1 hS, hist_bits_actual h hR1 hS M,
    (flow_actualG hB).1, (flow_actualG hB).2.1, (flow_actualG hB).2.2⟩

end Fields

end QPGateC
