import imbrie.QUJetOcc
import imbrie.QUPreAe
import imbrie.QPM1Flat

/-! # QUJetPref · `PrefDer` at a hard pivot from the anchor-form jet inventory

Round QA (against upstream), goal 12 (`dr`), prefix `QUJet`. Log: `QU_JET_log.md`.

* `setup P nm o`: the symbolic setup of the prefix run of the canonical start (`FC.outYm`), with
  symbolic inverse weight `1` (`C := τ₀`); `prefixBase_eq`: its constant is `(144 e^{24})^k`.
* `posTerm_eq`: the prefix atoms of the canonical start at any sample are the evaluations of the
  diagonal occurrences of `Producer.run` (upstream's `run_eval`).
* **`abs_deriv_prefE_le`**: along a pivot line, at a point where the standing hypotheses
  `QUJetOcc.Hyp` hold, `|∂_t prefE| ≤ λ⁻¹ (k + 1) |γ| (144 e^{24})^k` (`k = K P`, the number of
  prefix stages), provided `|γ| K (144 e^{24})^k ≤ 1`.
* `pivot_ofBox`, `hyp_ofBox`: the pivot line `u ↦ ofBox e (update z k₀ u)` of `QUPreAe.PrefDer` at a
  hard site `d ∈ Q`, `z ∈ Prod Ar`, satisfies the standing hypotheses with `λ = τ₀ ε^κ`,
  `K = 3(C + C₁)/ε^κ` (`|χ| ≤ C`, `|χ'| ≤ C₁`): only `|Γ| ≤ 1` everywhere and `|Γ_d| ≥ τ₀` at the
  pivot are used (no condition at the collar site).
* **`prefDer_hard`**: `QUPreAe.PrefDer F γ L e r d hd` at every hard pivot `d ∈ Q ∩ μ_Q`, for every
  family `F`, from two explicit numerical conditions on `|γ|`, `ε^κ`, `τ₀`, `C`, `C₁`, `k`
  (`(a)`: `|γ| · 3(C + C₁)/ε^κ · (144e^{24})^k ≤ 1`, `(b)`: `(k + 1)|γ|(144e^{24})^k ≤ τ₀ε^κ/5`);
  the derivative bound holds at EVERY point of the line, not only almost everywhere.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MeasureTheory Set MBL ImbrieModel PX QPRun QPT1Def QPT1Price QPRLT1 ImbrieModel.CrowdedRun

namespace QUJetPref
open QUT1Zero QUJetOcc
open ImbrieModel.Birth.Stage (Numerics Cutoff)

/-! ## 1. The symbolic setup of the canonical start -/

/-- The symbolic setup of the prefix run of `P` (numerics `nm`, origin `o`), inverse weight `1`. -/
def setup (P : PX.Params) (nm : Numerics) (o : ℤ) : Setup := ⟨P.χ, nm, P.γ, o, nm.τ0⟩

theorem setup_ratio (P : PX.Params) (nm : Numerics) (o : ℤ) (hτ : 0 < nm.τ0) :
    (setup P nm o).C / (setup P nm o).n.τ0 = 1 := div_self hτ.ne'

/-- **Upstream's symbolic constant at inverse weight `1`**: `prefixBase d k = (144 e^{24})^k`. -/
theorem prefixBase_eq (d : Setup) (hr : d.C / d.n.τ0 = 1) (k : ℕ) :
    AFCountInduct.prefixBase d k = (144 * Real.exp 24) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show AFCountInduct.stepBase d (AFCountInduct.prefixBase d k) = _
    unfold AFCountInduct.stepBase AFCountInduct.passBase
    rw [ih, hr, abs_one, mul_one, pow_succ]
    ring

section Pref
variable (P : PX.Params) (nm : Numerics) (μ : ℤ → Bool) (o : ℤ) (L : ℕ)

/-- The diagonal occurrences of the symbolic prefix run of the canonical start. -/
abbrev Pd (uref : Disorder) : List (Occ (setup P nm o) L false) :=
  (Producer.run (setup P nm o) μ uref L (PX.SB.K P) (PX.SB.K P)).diagonal

theorem outYm_diag (uref w : Disorder) :
    (FC.outYm P nm μ w o L).diagonal = (Pd P nm μ o L uref).map (fun x => x.term w) := by
  obtain ⟨h, -⟩ := Producer.run_eval (setup P nm o) μ uref w L (PX.SB.K P) (PX.SB.K P)
  exact h.symm

theorem lt_Pd (uref : Disorder) (i : I1ZDefs.PosIdxR (FC.sOutYm P μ o L)) :
    i.1.val < (Pd P nm μ o L uref).length := by
  have h1 := (FC.outRelYm P nm μ uref o L).diag.length
  have h2 : (FC.outYm P nm μ uref o L).diagonal.length = (Pd P nm μ o L uref).length := by
    rw [outYm_diag P nm μ o L uref uref, List.length_map]
  have := i.1.isLt
  omega

/-- **The prefix atoms of the canonical start are evaluations of the diagonal occurrences.** -/
theorem posTerm_eq (uref w : Disorder) (i : I1ZDefs.PosIdxR (FC.sOutYm P μ o L)) :
    FC.posTermYm P nm μ w o L i = ((Pd P nm μ o L uref)[i.1.val]'(lt_Pd P nm μ o L uref i)).term w := by
  unfold FC.posTermYm
  rw [List.get_eq_getElem]
  simp only [Fin.val_cast, outYm_diag P nm μ o L uref w, List.getElem_map]

theorem sum_posIdx_le (uref : Disorder) (g : Occ (setup P nm o) L false → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ p : I1YDefs.PosIdxY (FC.sOutYm P μ o L),
        g ((Pd P nm μ o L uref)[p.1.1.val]'(lt_Pd P nm μ o L uref p.1)) ≤
      ((Pd P nm μ o L uref).map g).sum := by
  rw [← Fin.sum_univ_fun_getElem]
  set n := (Pd P nm μ o L uref).length
  let e : I1YDefs.PosIdxY (FC.sOutYm P μ o L) → Fin n := fun p => ⟨p.1.1.val, lt_Pd P nm μ o L uref p.1⟩
  have he : Function.Injective e := by
    intro p q hpq
    have h1 : (e p).val = (e q).val := congrArg Fin.val hpq
    exact Subtype.ext (Subtype.ext (Fin.ext h1))
  have himg : ∑ i ∈ Finset.univ.image e, g ((Pd P nm μ o L uref)[i.1]) =
      ∑ p : I1YDefs.PosIdxY (FC.sOutYm P μ o L), g ((Pd P nm μ o L uref)[(e p).1]) :=
    Finset.sum_image (fun p _ q _ h => he h)
  calc ∑ p : I1YDefs.PosIdxY (FC.sOutYm P μ o L),
        g ((Pd P nm μ o L uref)[p.1.1.val]'(lt_Pd P nm μ o L uref p.1))
      = ∑ p : I1YDefs.PosIdxY (FC.sOutYm P μ o L), g ((Pd P nm μ o L uref)[(e p).1]) := rfl
    _ = ∑ i ∈ Finset.univ.image e, g ((Pd P nm μ o L uref)[i.1]) := himg.symm
    _ ≤ ∑ i : Fin n, g ((Pd P nm μ o L uref)[i.1]) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hg _)

/-- **The derivative of the prefix part of the reference energy along a pivot line.** -/
theorem abs_deriv_prefE_le (ω : ℝ → Disorder) (uref : Disorder) {y₀ : ℤ} {u₀ lam K C C₁ : ℝ}
    (h : Hyp (setup P nm o) ω u₀ lam K y₀ C C₁) (hlam : 0 < lam)
    (hBP : |P.γ| * K * AFCountInduct.prefixBase (setup P nm o) (PX.SB.K P) ≤ 1) (w : Config L) :
    |deriv (fun t => prefE P nm μ (ω t) o L w) u₀| ≤
      lam⁻¹ * ((PX.SB.K P + 1) * (|P.γ| * AFCountInduct.prefixBase (setup P nm o) (PX.SB.K P))) := by
  set xs := Pd P nm μ o L uref with hxs
  have hrj := (rj_run (L := L) (μ := μ) h uref (PX.SB.K P) (PX.SB.K P)).2
  set X : I1YDefs.PosIdxY (FC.sOutYm P μ o L) → Occ (setup P nm o) L false :=
    fun p => xs[p.1.1.val]'(lt_Pd P nm μ o L uref p.1) with hX
  have hXmem : ∀ p, X p ∈ xs := fun p => List.getElem_mem _
  have hdiff : ∀ p, Differentiable ℝ (fun t => ((X p).term (ω t)).row w) := fun p =>
    ((hrj (X p) (hXmem p)).1.smooth w).differentiable one_ne_zero
  have hpref : (fun t => prefE P nm μ (ω t) o L w) = fun t =>
      ∑ p : I1YDefs.PosIdxY (FC.sOutYm P μ o L), (((X p).term (ω t)).value w w).re := by
    funext t
    unfold prefE
    refine Finset.sum_congr rfl fun p _ => ?_
    exact congrArg (fun y => (y.value w w).re) (posTerm_eq P nm μ o L uref (ω t) p.1)
  have hsummand : ∀ p, ((fun t => (((X p).term (ω t)).value w w).re) =
      fun t => ((X p).term (ω t)).row w) ∨
        (fun t => (((X p).term (ω t)).value w w).re) = fun _ => 0 := by
    intro p
    by_cases hc : w = w + ((X p).term (ω 0)).flip
    · left; funext t; rw [QUPreLine.re_value_diag, flip_const (X p) t, ite_eq_left hc]
    · right; funext t; rw [QUPreLine.re_value_diag, flip_const (X p) t, ite_eq_right hc]
  have hdp : ∀ p ∈ (Finset.univ : Finset (I1YDefs.PosIdxY (FC.sOutYm P μ o L))),
      DifferentiableAt ℝ (fun t => (((X p).term (ω t)).value w w).re) u₀ := by
    intro p _
    rcases hsummand p with hs | hs
    · rw [hs]; exact hdiff p u₀
    · rw [hs]; exact differentiableAt_const _
  rw [hpref, deriv_fun_sum hdp]
  have hterm : ∀ p ∈ (Finset.univ : Finset (I1YDefs.PosIdxY (FC.sOutYm P μ o L))),
      |deriv (fun t => (((X p).term (ω t)).value w w).re) u₀| ≤
        |deriv (fun t => ((X p).term (ω t)).row w) u₀| := by
    intro p _
    rcases hsummand p with hs | hs
    · rw [hs]
    · rw [hs, deriv_const, abs_zero]; exact abs_nonneg _
  calc |∑ p, deriv (fun t => (((X p).term (ω t)).value w w).re) u₀|
      ≤ ∑ p, |deriv (fun t => (((X p).term (ω t)).value w w).re) u₀| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, |deriv (fun t => ((X p).term (ω t)).row w) u₀| := Finset.sum_le_sum hterm
    _ ≤ (xs.map fun x => |deriv (fun t => (x.term (ω t)).row w) u₀|).sum :=
        sum_posIdx_le P nm μ o L uref (fun x => |deriv (fun t => (x.term (ω t)).row w) u₀|)
          (fun _ => abs_nonneg _)
    _ ≤ _ := sum_run_le (L := L) (μ := μ) h hlam uref (PX.SB.K P) (PX.SB.K P) hBP w

end Pref

/-! ## 2. The pivot line of a row -/

section Row
variable {L : ℕ}

theorem abs_le_one_of_prod {τ : ℝ} {e : CD.Key} {r : RowKey} {z : coords e → ℝ}
    (hz : z ∈ QPDR.Prod (QPDRA.Ar τ e r)) (k : coords e) : |z k| ≤ 1 := by
  have h := hz k
  unfold QPDRA.Ar at h
  split_ifs at h with h1 h2
  · exact h.2
  · exact h.2
  · exact h

theorem hard_of_prod {τ : ℝ} {e : CD.Key} {r : RowKey} {z : coords e → ℝ}
    (hz : z ∈ QPDR.Prod (QPDRA.Ar τ e r)) {y : ℤ} (hy : y ∈ CD.box e) (hyQ : y ∈ resBox e)
    (hyr : y ∈ r.2.1) : τ ≤ |z ⟨(y, 1), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩| := by
  have h := hz ⟨(y, 1), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩
  unfold QPDRA.Ar at h
  simp only [hyQ, hyr, and_self, ite_true, Set.mem_ofPred_eq] at h
  exact h.1

/-- The pivot line of a row is a pivot line at its site. -/
theorem pivot_ofBox (e : CD.Key) (z : coords e → ℝ) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) :
    Pivot (fun u => ofBox e (Function.update z (kOf e d hd) u)) ((d : ℕ) : ℤ) where
  line := QUPreLine.line_pivot e z d hd
  only := QUPreLine.onlyField_pivot e z d hd
  at_pivot t := QPM1.field_ofBox_update e z (kOf e d hd) rfl t

theorem transverse_pivot_le (e : CD.Key) (r : RowKey) {τ : ℝ} {z : coords e → ℝ}
    (hz : z ∈ QPDR.Prod (QPDRA.Ar τ e r)) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (y : ℤ) :
    |transverse (ofBox e (Function.update z (kOf e d hd) 0)) y| ≤ 1 := by
  by_cases hy : y ∈ CD.box e
  · rw [QUPreLine.transverse_ofBox_mem e _ hy]
    have hne : (⟨(y, 1), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩ : coords e) ≠
        kOf e d hd := fun heq => by
      have := congrArg (fun k : coords e => k.1.2) heq
      simp [kOf] at this
    rw [Function.update_of_ne hne]
    exact abs_le_one_of_prod hz _
  · rw [QUPreLine.transverse_ofBox_not_mem e _ hy, abs_one]

theorem transverse_pivot_hard (e : CD.Key) (r : RowKey) {τ : ℝ} {z : coords e → ℝ}
    (hz : z ∈ QPDR.Prod (QPDRA.Ar τ e r)) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (hdQ : ((d : ℕ) : ℤ) ∈ resBox e) (hhard : ((d : ℕ) : ℤ) ∈ r.2.1) :
    τ ≤ |transverse (ofBox e (Function.update z (kOf e d hd) 0)) ((d : ℕ) : ℤ)| := by
  rw [QUPreLine.transverse_ofBox_mem e _ hd]
  have hne : (⟨(((d : ℕ) : ℤ), 1), Finset.mem_product.2 ⟨hd, Finset.mem_univ _⟩⟩ : coords e) ≠
      kOf e d hd := fun heq => by
    have := congrArg (fun k : coords e => k.1.2) heq
    simp [kOf] at this
  rw [Function.update_of_ne hne]
  exact hard_of_prod hz hd hdQ hhard

/-- A cutoff bound `|χ| ≤ C` forces `C ≥ 1` (`χ = 1` off `(-2, 2)`). -/
theorem one_le_of_bound (χ : Cutoff) {C : ℝ} (hC : ∀ t, |χ.χ t| ≤ C) : 1 ≤ C := by
  have h := hC 3
  rw [χ.one 3 (by norm_num), abs_one] at h
  exact h

/-- **The standing hypotheses on the pivot line of a row at a hard site.** -/
theorem hyp_ofBox (F : RuleFam) (γ : ℝ) (e : CD.Key) (r : RowKey) {z : coords e → ℝ}
    (hz : z ∈ QPDR.Prod (QPDRA.Ar (F.n γ).τ0 e r)) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (hdQ : ((d : ℕ) : ℤ) ∈ resBox e) (hhard : ((d : ℕ) : ℤ) ∈ r.2.1)
    {C C₁ : ℝ} (hC : ∀ t, |(F.P γ).χ.χ t| ≤ C) (hC1 : ∀ t, |deriv (F.P γ).χ.χ t| ≤ C₁)
    (hτ : 0 < (F.n γ).τ0) (hε : 0 < (F.n γ).ε) (he1 : (F.n γ).ε ^ (F.n γ).κpre ≤ 1) (u₀ : ℝ) :
    Hyp (setup (F.P γ) (F.n γ) 0) (fun u => ofBox e (Function.update z (kOf e d hd) u)) u₀
      ((F.n γ).τ0 * (F.n γ).ε ^ (F.n γ).κpre)
      (3 * (C + C₁) / (F.n γ).ε ^ (F.n γ).κpre) ((d : ℕ) : ℤ) C C₁ where
  piv := pivot_ofBox e z d hd
  Γle := transverse_pivot_le e r hz d hd
  τpos := hτ
  hard := transverse_pivot_hard e r hz d hd hdQ hhard
  εpos := hε
  e_le := he1
  χC := hC
  χC1 := hC1
  lam0 := (mul_pos hτ (Real.rpow_pos_of_pos hε _)).le
  K0 := by
    have h1 := one_le_of_bound _ hC
    have h2 : 0 ≤ C₁ := (abs_nonneg _).trans (hC1 0)
    exact div_pos (by linarith) (Real.rpow_pos_of_pos hε _)
  hK := by
    have he := Real.rpow_pos_of_pos hε (F.n γ).κpre
    apply le_of_eq
    show C / (F.n γ).ε ^ (F.n γ).κpre + (F.n γ).τ0 * (F.n γ).ε ^ (F.n γ).κpre * (3 * C₁ + 2 * C) /
      ((F.n γ).τ0 * ((F.n γ).ε ^ (F.n γ).κpre) ^ 2) = 3 * (C + C₁) / (F.n γ).ε ^ (F.n γ).κpre
    field_simp
    ring
  ratio := setup_ratio _ _ _ hτ

/-- **`PrefDer` at a hard pivot**, for any family, from two explicit numerical conditions
(`k = K (F.P γ)` prefix stages, `e = ε^{κ_pre}`, `Π = (144 e^{24})^k`):
`(a)` `|γ| · 3(C + C₁)/e · Π ≤ 1`; `(b)` `(k + 1) |γ| Π ≤ τ₀ e/5`. -/
theorem prefDer_hard (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (hdQ : ((d : ℕ) : ℤ) ∈ resBox e)
    (hhard : ((d : ℕ) : ℤ) ∈ r.2.1)
    {C C₁ : ℝ} (hC : ∀ t, |(F.P γ).χ.χ t| ≤ C) (hC1 : ∀ t, |deriv (F.P γ).χ.χ t| ≤ C₁)
    (hτ : 0 < (F.n γ).τ0) (hε : 0 < (F.n γ).ε) (he1 : (F.n γ).ε ^ (F.n γ).κpre ≤ 1)
    (ha : |(F.P γ).γ| * (3 * (C + C₁) / (F.n γ).ε ^ (F.n γ).κpre) *
      (144 * Real.exp 24) ^ PX.SB.K (F.P γ) ≤ 1)
    (hb : ((PX.SB.K (F.P γ) : ℝ) + 1) * (|(F.P γ).γ| * (144 * Real.exp 24) ^ PX.SB.K (F.P γ)) ≤
      (F.n γ).τ0 * (F.n γ).ε ^ (F.n γ).κpre / 5) :
    QUPreAe.PrefDer F γ L e r d hd := by
  intro z hz
  refine Filter.Eventually.of_forall fun s _ => ?_
  set ω : ℝ → Disorder := fun u => ofBox e (Function.update z (kOf e d hd) u) with hω
  set ee := (F.n γ).ε ^ (F.n γ).κpre with hee
  have he0 : 0 < ee := Real.rpow_pos_of_pos hε _
  have h := hyp_ofBox F γ e r hz d hd hdQ hhard hC hC1 hτ hε he1 s
  have hlam : 0 < (F.n γ).τ0 * ee := mul_pos hτ he0
  have hP := prefixBase_eq (setup (F.P γ) (F.n γ) 0) (setup_ratio _ _ _ hτ) (PX.SB.K (F.P γ))
  have hBP : |(F.P γ).γ| * (3 * (C + C₁) / ee) *
      AFCountInduct.prefixBase (setup (F.P γ) (F.n γ) 0) (PX.SB.K (F.P γ)) ≤ 1 := by
    rw [hP]; exact ha
  have h1 := abs_deriv_prefE_le (F.P γ) (F.n γ) (maskL e r) 0 L ω (ω 0) h hlam hBP (labL r.2.2.1)
  have h2 := abs_deriv_prefE_le (F.P γ) (F.n γ) (maskL e r) 0 L ω (ω 0) h hlam hBP (labL r.2.2.2)
  rw [hP] at h1 h2
  have hω_line := QUPreLine.line_pivot e z d hd
  have hd1 : DifferentiableAt ℝ
      (fun t => prefE (F.P γ) (F.n γ) (maskL e r) (ω t) 0 L (labL r.2.2.1)) s :=
    ((QUPreLine.contDiff_prefE hω_line _ _ _ _ _ _).differentiable one_ne_zero) s
  have hd2 : DifferentiableAt ℝ
      (fun t => prefE (F.P γ) (F.n γ) (maskL e r) (ω t) 0 L (labL r.2.2.2)) s :=
    ((QUPreLine.contDiff_prefE hω_line _ _ _ _ _ _).differentiable one_ne_zero) s
  have hfun : (fun u => prefD F γ L e r (Function.update z (kOf e d hd) u)) = fun t =>
      prefE (F.P γ) (F.n γ) (maskL e r) (ω t) 0 L (labL r.2.2.1) -
        prefE (F.P γ) (F.n γ) (maskL e r) (ω t) 0 L (labL r.2.2.2) := rfl
  rw [hfun, deriv_fun_sub hd1 hd2]
  have hbd : (((F.n γ).τ0 * ee)⁻¹ * (((PX.SB.K (F.P γ) : ℝ) + 1) *
      (|(F.P γ).γ| * (144 * Real.exp 24) ^ PX.SB.K (F.P γ)))) ≤ 1 / 5 := by
    rw [inv_mul_le_iff₀ hlam]
    linarith
  calc |deriv (fun t => prefE (F.P γ) (F.n γ) (maskL e r) (ω t) 0 L (labL r.2.2.1)) s -
        deriv (fun t => prefE (F.P γ) (F.n γ) (maskL e r) (ω t) 0 L (labL r.2.2.2)) s|
      ≤ |deriv (fun t => prefE (F.P γ) (F.n γ) (maskL e r) (ω t) 0 L (labL r.2.2.1)) s| +
        |deriv (fun t => prefE (F.P γ) (F.n γ) (maskL e r) (ω t) 0 L (labL r.2.2.2)) s| :=
        abs_sub _ _
    _ ≤ 1 / 5 + 1 / 5 := add_le_add (h1.trans hbd) (h2.trans hbd)
    _ = 2 / 5 := by norm_num

end Row

end QUJetPref
