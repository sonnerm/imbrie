import imbrie.QAGaugeSafe
import imbrie.QPBX
import imbrie.QPBXHist
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCStopRule
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover

/-! # Selected expansions on the unit domain -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code QPBX QPBXTC CLEx
open QPBXTCLink QPBXTCStop

namespace QAGauge.BoxSafe

variable {F : RuleFam} {γ : ℝ}

structure SpecGF (T : T2Par) (E : Exp F γ) (c : Consts) : Prop where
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

  kept_filtF : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      QPGhE.filtS (sem T F γ) T F γ L (key F γ ω L j i) (grade F γ ω L j i)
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

def BXTheoremGF (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : Prop :=
  ∃ E : Exp F γ, SpecGF T E c

variable {T : T2Par}

def actualExpGF (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : Exp F γ :=
  if h : BXTheoremGF T F γ c then Classical.choose h else trivExp F γ

def actualBXGF (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : ActualBX F γ :=
  (actualExpGF T F γ c).toActualBX

theorem specGF_actual {c : Consts} (h : BXTheoremGF T F γ c) : SpecGF T (actualExpGF T F γ c) c := by
  have e : actualExpGF T F γ c = Classical.choose h := by
    unfold actualExpGF; simp only [h, ↓reduceDIte]
  rw [e]
  exact Classical.choose_spec h

section Budget
variable {E : Exp F γ} {c : Consts} {L : ℕ} {ω : Disorder} {j : ℕ}
  {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}

theorem tM_nonnegGF (hS : SpecGF T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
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

theorem norm_op_leGF (hS : SpecGF T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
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

theorem norm_A_leGF (hS : SpecGF T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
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
    exact absurd this (Nat.not_lt_zero _)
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

theorem budget_of_specGF {E : Exp F γ} {c : Consts} (hS : SpecGF T E c)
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

section Fields
variable {c : Consts}

theorem budget_actualGF (hB : BXTheoremGF T F γ c)
    (hC : 2 * c.Cbx ≤ T.K.C) (hρ : c.ρ ≤ T.K.ρ) (hCE : c.CE ≤ T.K.CE) (hV : c.V ≤ T.K.V)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
          ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
              Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
            ((recs (actualBXGF T F γ c) L ω j i t).map
              fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr max 0 :=
  budget_of_specGF (specGF_actual hB) hC hρ hCE hV hε0 hε1 hτ0 hτ1 hκ

theorem rowsOK_actualGF (hB : BXTheoremGF T F γ c) : QPRLT2.RowsOK (actualBXGF T F γ c) := by
  intro L ω j i t hf p hp r hr
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2] at hr
  exact (specGF_actual hB).rows_ok L ω j i t hf τ hτ r hr

theorem pivOK_actualGF (hB : BXTheoremGF T F γ c) : QPRLT2.PivOK T (actualBXGF T F γ c) := by
  intro L ω j i t hf p hp
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2]
  exact (specGF_actual hB).piv_ok L ω j i t hf τ hτ

theorem cert_actualGF (hB : BXTheoremGF T F γ c) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ p ∈ recs (actualBXGF T F γ c) L ω j i t,
          QPGhE.filtS (sem T F γ) T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2) := by
  intro L ω j i t hf p hp
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2]
  exact (specGF_actual hB).kept_filtF L ω j i t hf τ hτ

theorem flow_actualGF (hB : BXTheoremGF T F γ c) :
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBXGF T F γ c).terms L ω j i t,
          ((compile τ.flow).length : ℝ) ≤ c.cO * grade F γ ω L j i) ∧
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBXGF T F γ c).terms L ω j i t,
          (((compile τ.flow).map fbits).sum : ℝ) ≤ c.cB * grade F γ ω L j i) ∧
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBXGF T F γ c).terms L ω j i t,
          (((compile τ.flow).map wlen).sum : ℝ) ≤ c.cW * grade F γ ω L j i) :=
  ⟨(specGF_actual hB).flow_ops, (specGF_actual hB).flow_bits, (specGF_actual hB).flow_win⟩

theorem countHyp_actualGF {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed) (M : ℕ) (hB : BXTheoremGF T F γ c) :
    CountHyp (actualBXGF T F γ c) Cseed (QPBX.hOf F.par Cseed) (QPBX.hBOf F.par Cseed M) c.cO c.cB c.cW :=
  ⟨QPBX.box_actual h hR1 hS, QPBX.hist_card_actual h hR1 hS, QPBX.hist_bits_actual h hR1 hS M,
    (flow_actualGF hB).1, (flow_actualGF hB).2.1, (flow_actualGF hB).2.2⟩

end Fields

end QAGauge.BoxSafe

namespace QAGauge.BoxSafe

section Pieces
variable {F : RuleFam} {γ : ℝ}

def DRBCGF (T2 : T2Par) (X : LExpC F γ) : Prop :=
  PerTermC X fun L ω j i _ T =>
    QPGhE.filtS (sem T2 F γ) T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
      (toClass (QPBX.recSt F γ L ω j i T))

variable {X : LExpC F γ} {c : QPBX.Consts}

theorem spec_of_piecesCGF {T2 : T2Par} (hS : SumBC X) (hW : FiberBC X c) (hC : CountBC X c)
    (hR : RowsBC X) (hP : PivBC T2 X) (hD : DRBCGF T2 X) (hF : FlowBC X c) (hCE : 0 ≤ c.CE)
    (hV : 0 ≤ c.V) : SpecGF T2 (toExpC X hS c) c where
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
    (hR : RowsBC X) (hP : PivBC T2 X) (hD : DRBCGF T2 X) (hF : FlowBC X c) (hCE : 0 ≤ c.CE)
    (hV : 0 ≤ c.V) : BXTheoremGF T2 F γ c :=
  ⟨toExpC X hS c, spec_of_piecesCGF hS hW hC hR hP hD hF hCE hV⟩

def DRStmtCGF (T2 : T2Par) (Y : YRuleC F γ) : Prop := DRBCGF T2 (toLExpC Y)

theorem toCertS_perm (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (c c' : T2Class) (n : ℕ) (d : CertData (QuC e) c.rows.length) (hm : c.mask = c'.mask)
    (hh : c.hist = c'.hist) (hp : c.piv = c'.piv) (σ : Fin c'.rows.length ≃ Fin c.rows.length)
    (hσ : ∀ i, c'.rows.get i = c.rows.get (σ i)) :
    QPGhE.toCertS (sem T F γ) T L e c' n (QPBXLabDR.reData σ d) =
      QPBXLabDR.reindex (QPGhE.toCertS (sem T F γ) T L e c n d) σ := by
  have hd := dom_perm T F γ L e c c' hm hh hp σ hσ
  obtain ⟨m, h, r, p⟩ := c
  obtain ⟨m', h', r', p'⟩ := c'
  simp only at hm hh hp
  subst hm hh hp
  simp only at hσ
  unfold QPGhE.toCertS QPBXLabDR.reindex
  congr 1
  funext i x
  simp only [sem,QPGhE.semG,hσ]
  rfl

theorem drPermGF (T2 : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (n : ℕ) (c c' : T2Class)
    (hm : c.mask = c'.mask) (hh : c.hist = c'.hist) (hp : c.piv = c'.piv) (hperm : c.rows.Perm c'.rows)
    (hf : QPGhE.filtS (sem T2 F γ) T2 F γ L e n c) :
    QPGhE.filtS (sem T2 F γ) T2 F γ L e n c' := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨σ, hσ⟩ := QPBXLabDR.exists_equiv_of_perm hperm.symm
  have hT := toCertS_perm T2 F γ L e c c' n d hm hh hp σ hσ
  refine ⟨QPBXLabDR.reData σ d, ?_⟩
  rw [hT]
  exact QPBXF.cert_reindex (c := QPGhE.toCertS (sem T2 F γ) T2 L e c n d) σ hd

end Pieces

section Sel
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (c : QPBX.Consts)

structure SelOKCGF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (pv : PX.FH.BirthRec → Bool) (τ : CLEx L) (keep : QPBXT.SInfo L → Bool) : Prop where
  sum_le : (((ersOfC F γ L ω keep τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i
  len_le : ((ersOfC F γ L ω keep τ).length : ℝ) ≤ c.V * grade F γ ω L j i
  rows : ∀ r ∈ QPBX.keptRows F γ L ω j i (codeOfC F γ L ω j i pv keep τ),
    QPRLT2.RowOK F γ L ω j i r
  cert : QPGhE.filtS (sem T2 F γ) T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
    (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

def PivGoodCxGF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (pv : PX.FH.BirthRec → Bool) : Prop :=
  CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
    ∃ keep, SelOKCGF F γ T2 c L ω j i pv τ keep

def pivYCxGF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : PX.FH.BirthRec → Bool :=
  if h : ∃ pv, PivGoodCxGF F γ cut T2 c L ω j i t pv then Classical.choose h else fun _ => true

def keepYCxGF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : QPBXT.SInfo L → Bool :=
  if h : ∃ keep, SelOKCGF F γ T2 c L ω j i (pivYCxGF F γ cut T2 c L ω j i t) τ keep then
    Classical.choose h
  else fun _ => true

def YRuleYCxGF : YRuleC F γ where
  cut := cut
  keep := keepYCxGF F γ cut T2 c
  piv := pivYCxGF F γ cut T2 c

def SelStmtCxGF : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv, PivGoodCxGF F γ cut T2 c L ω j i t pv

theorem selOK_of_selCxGF (h : SelStmtCxGF F γ cut T2 c) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC (YRuleYCxGF F γ cut T2 c)) L ω j i t) :
    SelOKCGF F γ T2 c L ω j i (pivYCxGF F γ cut T2 c L ω j i t) τ
      (keepYCxGF F γ cut T2 c L ω j i t τ) := by
  have hm := List.mem_filter.mp hτ
  have hne : lEvalC τ ≠ 0 := of_decide_eq_true hm.2
  have hex : ∃ pv, PivGoodCxGF F γ cut T2 c L ω j i t pv := h L ω j i t
  have hp : PivGoodCxGF F γ cut T2 c L ω j i t (pivYCxGF F γ cut T2 c L ω j i t) := by
    unfold pivYCxGF
    split_ifs
    exact Classical.choose_spec hex
  have hk : ∃ keep, SelOKCGF F γ T2 c L ω j i (pivYCxGF F γ cut T2 c L ω j i t) τ keep :=
    hp hf τ hm.1 hne
  unfold keepYCxGF
  split_ifs
  exact Classical.choose_spec hk

theorem rows_dr_of_selCxGF (h : SelStmtCxGF F γ cut T2 c) :
    RowsStmtC (YRuleYCxGF F γ cut T2 c) ∧ DRStmtCGF T2 (YRuleYCxGF F γ cut T2 c) :=
  ⟨fun _ _ _ _ _ hf _ hτ => (selOK_of_selCxGF F γ cut T2 c h hf hτ).rows,
    fun _ _ _ _ _ hf _ hτ => (selOK_of_selCxGF F γ cut T2 c h hf hτ).cert⟩

theorem ers_budgetCxGF (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) :
    (((ersOfC F γ L ω (keepYCxGF F γ cut T2 c L ω j i t τ) τ).sum : ℕ) : ℝ) ≤
        c.CE * grade F γ ω L j i ∧
      ((ersOfC F γ L ω (keepYCxGF F γ cut T2 c L ω j i t τ) τ).length : ℝ) ≤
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
    BudgetStmtC (YRuleYCxGF F γ cut T2 c) c :=
  fun L ω j i t τ => ers_budgetCxGF F γ cut T2 c hCE hV L ω j i t τ

def DRSelStmtCxGF : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : QPBXT.SInfo L → Bool,
          (((ersOfC F γ L ω keep τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i ∧
          ((ersOfC F γ L ω keep τ).length : ℝ) ≤ c.V * grade F γ ω L j i ∧
          QPGhE.filtS (sem T2 F γ) T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

theorem sel_of_splitCxGF (hA : RowsAllStmtCx F γ cut) (hD : DRSelStmtCxGF F γ cut T2 c) :
    SelStmtCxGF F γ cut T2 c := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hD L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, h1, h2, h3⟩ := hpv hf τ hτ hne
  exact ⟨keep, ⟨h1, h2, rowOK_of_allCx F γ cut hA hf hτ pv keep, h3⟩⟩

end Sel

section Select
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (k : QUY2Erase.YConsts)
def Selection : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : QPBXT.SInfo L → Bool,
          Nonempty (QUY2Erase.YCert (QPBXTCSel.copiesOf (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))
            (grade F γ ω L j i) k) ∧
          QPGhE.filtS (sem T2 F γ) T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

end Select

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : QXFinal3.Par}

def YRuleF3COGgF (γ : ℝ) : YRuleC (QXFinal3.F3g Crec P q) γ :=
  YRuleYCxGF (QXFinal3.F3g Crec P q) γ (cutYO (QXFinal3.F3g Crec P q) γ (2 / 3)) (QXFinal3.T3g Crec P q)
    (QXFinal3.cBXg Crec q)

theorem yRuleF3COGgF_cut (γ : ℝ) :
    (YRuleF3COGgF (Crec := Crec) (P := P) (q := q) γ).cut = (YRuleF3COg Crec (P := P) (q := q) γ).cut := rfl

theorem kept_F3OGgF {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    KeptStmtC (YRuleF3COGgF (Crec := Crec) (P := P) (q := q) γ) :=
  QPBXTCKept.kept (fun ω L t g => QUWt.window_F3g hγ ω L t g) (QXFinal.eps_X hγ).1
    (QPConstEx.τT_pos _) _

theorem drSel_of_piecesxGgF {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    {cut : CutFam (QXFinal3.F3g Crec P q) γ}
    (hTL : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx), CapFail (QXFinal3.F3g Crec P q) γ L ω j i t →
        TL (QPBXY.rootT (QXFinal3.F3g Crec P q) γ L ω j i) (cut L ω j i t)
          (QPBXY.StopAt (QXFinal3.F3g Crec P q) γ (2 / 3) L ω j i) []
          ((QPBXTC.texCAt (QXFinal3.F3g Crec P q) γ ω L j).ord i))
    (hS : Selection (QXFinal3.F3g Crec P q) γ cut (QXFinal3.T3g Crec P q) (QPBXY.kTg Crec)) :
    DRSelStmtCxGF (QXFinal3.F3g Crec P q) γ cut (QXFinal3.T3g Crec P q) (QXFinal3.cBXg Crec q) := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hS L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, ⟨Y⟩, hdr⟩ := hpv hf τ hτ hne
  obtain ⟨h1, h2⟩ := QUFinO.budget_of_ycertxg hγ hf (hTL L ω j i t hf) hτ keep Y
  exact ⟨keep, h1, h2, hdr⟩

theorem drSel_F3OGgF {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hSp : SpineStmt (QXFinal3.F3g Crec P q) γ) (hC : CoincStmt (QXFinal3.F3g Crec P q) γ (2 / 3))
    (hS : Selection (QXFinal3.F3g Crec P q) γ (cutYO (QXFinal3.F3g Crec P q) γ (2 / 3))
      (QXFinal3.T3g Crec P q) (QPBXY.kTg Crec)) :
    DRSelStmtCxGF (QXFinal3.F3g Crec P q) γ (cutYO (QXFinal3.F3g Crec P q) γ (2 / 3)) (QXFinal3.T3g Crec P q)
      (QXFinal3.cBXg Crec q) :=
  drSel_of_piecesxGgF hγ (treeLink_F3O_ofg γ hγ hSp hC) hS

end F3g

end QAGauge.BoxSafe
