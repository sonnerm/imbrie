import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBX
import imbrie.QPBXHist

/-! # QPBXF · the filter-level BX theorem `BXTheoremF` and its actual expansion

Log: `QP_BXF_log.md`.

`QPBX.BXTheorem T F γ c = ∃ E, QPBX.Spec T E c`. The only field of `Spec` that downstream reads
through `kept_dr` (DR's `QPDR.KeptRowsDR` per surviving term: a certificate WITH a `ClassSplit`) is
`QPBX.cert_actual`, which applies `QPDR.cert_of_kept` and keeps only the Y filter `QPDR.filt` (a
certificate, `∃ d, (toCert … d).Cert K ε n`). Here:

* **`SpecF T E c`**: `Spec T E c` with the one field `kept_dr` replaced by `kept_filt` (the Y filter
  `filt` of the record of every surviving term); every other field is verbatim.
  **`BXTheoremF T F γ c := ∃ E, SpecF T E c`.** This is DELIBERATELY WEAKER than `BXTheorem` in exactly
  this one field: `specF_of_spec`, `bxTheoremF_of_bxTheorem` (at `0 ≤ T.K.V`, via `QPDR.filt_of_kept`).
* `actualExpF`, `actualBXF` (by choice from `BXTheoremF`, as `QPBX.actualExp`/`actualBX`).
* The budget (`budget_of_specF`, a copy of `QPBX.budget_of_spec`: it reads `count`, `weight`,
  `wstop_le`, `erased_sum`, `erased_len` only), `rowsOK_actualF`, `pivOK_actualF`, **`cert_actualF`**
  (directly from `kept_filt`), **`restHyp_actualF`** (`QPRLT2.restHyp`, as `QPBX.restHyp_actual`),
  `flow_actualF`, **`countHyp_actualF`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal Matrix.Norms.L2Operator
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code QPBX

namespace QPBXF

variable {F : RuleFam} {γ : ℝ}

/-! ## 1. The filter-level specification -/

/-- **The BX specification at filter level**: `QPBX.Spec` with the field `kept_dr` (DR's
`KeptRowsDR`: certificate data, counts, measurability, slope floors AND the `ClassSplit` of the kept
rows) replaced by `kept_filt` (the Y filter `QPDR.filt`: some certificate data make the class a
certified T2B class, `CertClass.Cert`). Every other field is verbatim `Spec`'s. Weaker than `Spec`
in exactly this field (`specF_of_spec`). -/
structure SpecF (T : T2Par) (E : Exp F γ) (c : Consts) : Prop where
  /-- BX enumeration: at most `e^{C_bx n}` surviving terms -/
  count : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ((E.terms L ω j i t).length : ℝ) ≤ Real.exp (c.Cbx * grade F γ ω L j i)
  /-- BX Theorem B with (1.1) and the inverse-copy bound -/
  weight : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ‖E.op L ω j i t τ‖ ≤ termBound E c L ω j i t τ
  /-- CP2-B (3.1) -/
  wstop_le : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      E.wstop L ω j i t τ ≤ c.ρ * grade F γ ω L j i
  /-- CP2-B (9.1) -/
  erased_sum : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      (((E.erased L ω j i t τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i
  /-- CP2-B (4.1) -/
  erased_len : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ((E.erased L ω j i t τ).length : ℝ) ≤ c.V * grade F γ ω L j i
  /-- RL's `RowOK` -/
  rows_ok : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ∀ r ∈ keptRows F γ L ω j i τ, QPRLT2.RowOK F γ L ω j i r
  /-- RL's `PivOK` -/
  piv_ok : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ∀ b ∈ (toClass (recSt F γ L ω j i τ)).piv,
        ∀ q ∈ I1OpRun.birthsAt (toClass (recSt F γ L ω j i τ)).hist b.k, q.2.1 = b.B →
          QPRLT2.locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) (toClass (recSt F γ L ω j i τ)) ω b.k q ⊆
            Qu (key F γ ω L j i)
  /-- **THE ONE CHANGED FIELD**: the Y filter `filt` of the record (a certificate of the class,
  CP2-P §6.1), in place of `Spec.kept_dr`'s `KeptRowsDR` (a certificate with DR's split). -/
  kept_filt : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      filt T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass (recSt F γ L ω j i τ))
  /-- CP2-T (6.3) -/
  flow_ops : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ((compile τ.flow).length : ℝ) ≤ c.cO * grade F γ ω L j i
  /-- CP2-T §5, (6.1)–(6.2) -/
  flow_bits : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      (((compile τ.flow).map fbits).sum : ℝ) ≤ c.cB * grade F γ ω L j i
  /-- CP2-T (7.1)–(7.3) -/
  flow_win : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      (((compile τ.flow).map wlen).sum : ℝ) ≤ c.cW * grade F γ ω L j i

/-- **BX Theorem B for the actual run, filter level**: `QPBX.BXTheorem` with `Spec` replaced by
`SpecF`, i.e. DR's `KeptRowsDR` of each record replaced by the Y filter `filt`. Deliberately weaker
than `BXTheorem` in exactly that field (`bxTheoremF_of_bxTheorem`); the top-level conclusion
`QAStatement` is unchanged (`QPBXFTop.qaStatement_of_remainingNowQF`). -/
def BXTheoremF (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : Prop :=
  ∃ E : Exp F γ, SpecF T E c

variable {T : T2Par}

/-- `Spec` gives `SpecF` (the filter from DR's certificate, `QPDR.filt_of_kept`, at `V ≥ 0`). -/
theorem specF_of_spec {E : Exp F γ} {c : Consts} (hV : 0 ≤ T.K.V) (h : Spec T E c) :
    SpecF T E c where
  count := h.count
  weight := h.weight
  wstop_le := h.wstop_le
  erased_sum := h.erased_sum
  erased_len := h.erased_len
  rows_ok := h.rows_ok
  piv_ok := h.piv_ok
  kept_filt := fun L ω j i t hf τ hτ => QPDR.filt_of_kept hV (h.kept_dr L ω j i t hf τ hτ)
  flow_ops := h.flow_ops
  flow_bits := h.flow_bits
  flow_win := h.flow_win

/-- **`BXTheorem` implies `BXTheoremF`** (at `0 ≤ T.K.V`): the new interface is no stronger. -/
theorem bxTheoremF_of_bxTheorem {c : Consts} (hV : 0 ≤ T.K.V) (h : BXTheorem T F γ c) :
    BXTheoremF T F γ c :=
  let ⟨E, hE⟩ := h
  ⟨E, specF_of_spec hV hE⟩

/-! ## 2. The actual expansion, filter level -/

/-- The actual expansion with weight data: an expansion meeting `SpecF`, if one exists. -/
def actualExpF (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : Exp F γ :=
  if h : BXTheoremF T F γ c then Classical.choose h else trivExp F γ

/-- **The actual block expansion, filter level**: the terms and operators of `actualExpF`. -/
def actualBXF (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : ActualBX F γ :=
  (actualExpF T F γ c).toActualBX

theorem specF_actual {c : Consts} (h : BXTheoremF T F γ c) : SpecF T (actualExpF T F γ c) c := by
  have e : actualExpF T F γ c = Classical.choose h := by
    unfold actualExpF; simp only [h, ↓reduceDIte]
  rw [e]
  exact Classical.choose_spec h

/-! ## 3. The budget from `SpecF` (copy of `QPBX`'s, which reads no `kept_dr`) -/

section Budget
variable {E : Exp F γ} {c : Consts} {L : ℕ} {ω : Disorder} {j : ℕ}
  {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}

theorem tM_nonnegF (hS : SpecF T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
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

theorem norm_op_leF (hS : SpecF T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1) (hκ : 0 ≤ (F.P γ).κ)
    {τ : Term} (hτ : τ ∈ E.terms L ω j i t) :
    ‖E.op L ω j i t τ‖ ≤ Bu F γ c L ω j i t * keptFac F γ L ω j i τ := by
  refine (hS.weight L ω j i t hf τ hτ).trans ?_
  rw [termBound_eq τ hε0]
  have htM := tM_nonnegF hS hf hε0 hτ0 hτ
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

theorem norm_A_leF (hS : SpecF T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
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
    have hle := (norm_nonneg _).trans (norm_op_leF hS hf hε0 hε1 hτ0 hτ1 hκ hτs)
    exact nonneg_of_mul_nonneg_left hle (keptFac_pos L ω j i τs)
  refine ⟨τs, hτs, hB0, ?_⟩
  rw [X.expand L ω j i t hf]
  refine (norm_list_sum_le' _).trans ?_
  have h1 : ((terms.map (X.op L ω j i t)).map norm).sum ≤
      (terms.map fun _ => Bu F γ c L ω j i t * keptFac F γ L ω j i τs).sum := by
    rw [List.map_map]
    refine List.sum_le_sum fun τ hτ => ?_
    exact (norm_op_leF hS hf hε0 hε1 hτ0 hτ1 hκ hτ).trans (mul_le_mul_of_nonneg_left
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

/-- **The actual budget from `SpecF`** (`QPBX.budget_of_spec`, same proof). -/
theorem budget_of_specF {E : Exp F γ} {c : Consts} (hS : SpecF T E c)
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
  obtain ⟨τs, hτs, hB0, hA⟩ := norm_A_leF hS hf hε0 hε1 hτ0 hτ1 hκ
  have htM := tM_nonnegF hS hf hε0 hτ0 hτs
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

/-! ## 4. The fields of `RestHyp` and `CountHyp` for `actualBXF` -/

section Fields
variable {c : Consts}

theorem budget_actualF (hB : BXTheoremF T F γ c)
    (hC : 2 * c.Cbx ≤ T.K.C) (hρ : c.ρ ≤ T.K.ρ) (hCE : c.CE ≤ T.K.CE) (hV : c.V ≤ T.K.V)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
          ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
              Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
            ((recs (actualBXF T F γ c) L ω j i t).map
              fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr max 0 :=
  budget_of_specF (specF_actual hB) hC hρ hCE hV hε0 hε1 hτ0 hτ1 hκ

theorem rowsOK_actualF (hB : BXTheoremF T F γ c) : QPRLT2.RowsOK (actualBXF T F γ c) := by
  intro L ω j i t hf p hp r hr
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2] at hr
  exact (specF_actual hB).rows_ok L ω j i t hf τ hτ r hr

theorem pivOK_actualF (hB : BXTheoremF T F γ c) : QPRLT2.PivOK T (actualBXF T F γ c) := by
  intro L ω j i t hf p hp
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2]
  exact (specF_actual hB).piv_ok L ω j i t hf τ hτ

/-- **The field `cert` for `actualBXF`**: directly the field `kept_filt` (`QPBX.cert_actual` needs
`QPDR.cert_of_kept` to forget the split; here there is none to forget). -/
theorem cert_actualF (hB : BXTheoremF T F γ c) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ p ∈ recs (actualBXF T F γ c) L ω j i t,
          filt T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2) := by
  intro L ω j i t hf p hp
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2]
  exact (specF_actual hB).kept_filt L ω j i t hf τ hτ

/-- **`RestHyp T (actualBXF T F γ c)`** from `BXTheoremF` (as `QPBX.restHyp_actual`; the hypothesis
`0 ≤ T.K.V` of the original is not needed). -/
theorem restHyp_actualF {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (R : QPRLT2.RLT2Hyp T F γ)
    (hB : BXTheoremF T F γ c)
    (hC : 2 * c.Cbx ≤ T.K.C) (hρ : c.ρ ≤ T.K.ρ) (hCE : c.CE ≤ T.K.CE) (hV : c.V ≤ T.K.V)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) : RestHyp T (actualBXF T F γ c) :=
  QPRLT2.restHyp h hϑ hτ _ R (rowsOK_actualF hB) (pivOK_actualF hB) (cert_actualF hB)
    (budget_actualF hB hC hρ hCE hV hε0 hε1 hτ0 hτ1 hκ)

theorem flow_actualF (hB : BXTheoremF T F γ c) :
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBXF T F γ c).terms L ω j i t,
          ((compile τ.flow).length : ℝ) ≤ c.cO * grade F γ ω L j i) ∧
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBXF T F γ c).terms L ω j i t,
          (((compile τ.flow).map fbits).sum : ℝ) ≤ c.cB * grade F γ ω L j i) ∧
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBXF T F γ c).terms L ω j i t,
          (((compile τ.flow).map wlen).sum : ℝ) ≤ c.cW * grade F γ ω L j i) :=
  ⟨(specF_actual hB).flow_ops, (specF_actual hB).flow_bits, (specF_actual hB).flow_win⟩

/-- **`CountHyp` for `actualBXF`** (as `QPBX.countHyp_actual`). -/
theorem countHyp_actualF {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed) (M : ℕ) (hB : BXTheoremF T F γ c) :
    CountHyp (actualBXF T F γ c) Cseed (hOf F.par Cseed) (hBOf F.par Cseed M) c.cO c.cB c.cW :=
  ⟨box_actual h hR1 hS, hist_card_actual h hR1 hS, hist_bits_actual h hR1 hS M,
    (flow_actualF hB).1, (flow_actualF hB).2.1, (flow_actualF hB).2.2⟩

end Fields

end QPBXF
