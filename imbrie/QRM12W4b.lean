import imbrie.QRM12
import imbrie.QRM11W
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPFRow
import imbrie.QPFRowGenEnd
import imbrie.QPRun
import imbrie.QPDRA2Ext
import imbrie.QUO2bAlign

/-! # QRM12W4b · scale-free P6: `rotAc ref (u • K) = rotAc ref K`, and P6 without the homogeneous part

Round of 2026-12-09, work order `QRM12_workorder.md`, row W4b. New file; no existing file edited.

**The scaling identity holds as stated** (no extra hypothesis, every reference `ref`, every `K`, every
`u > 0`): `rotA R (u • A) = rotA R A` on every matrix, because the aligned columns `P_a w_a` use only the
cluster projector `projF` (scale invariant, `QRM11W.projF_smul`), the fallback is `UFm`
(`QRM11W.UFm_smul`), and `Good` is a statement about the (Hermitian-ness of the) matrix and the columns.
`rotAc` acts slice by slice, and `slice (u • K) e = u • slice K e`. The scalar is the complex scalar `(u : ℂ)`
(the one `QRM11W` uses); `rotAc_rsmul_pos` restates it with the real scalar action `u • K`.
(The identity would fail for `u < 0`, which reverses the eigenvalue order: `rotA` then permutes columns.)

**P6 variant** (`endGR_P6_hom`): `endGR_P6_ACD` with the moduli `M b = 0` on a set `Hom` of births, those
whose birth matrix at the pair `(x, y)` is a positive multiple of the one at the base point `x`
(`KgCG ρ x y b = u • KbG ρ x b`, the hypothesis `hhom`), the gap test and the relative modulus (`hrel`) being
asked only at the births outside `Hom`. For `Hom = ⊤` this is `endGR_P6_hom_all`: `EndGR routeAC Pr S 0`.
The bound is exact (`dist = 0`) at the births of `Hom`.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QRM12W4b
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1WRun QUO2aRun QUO2a QPFRow QPFRowGen QPRun QPDRA2

/-! ## 1. The matrix lemma and the scale-free `rotAc` -/

section Mat
open QUO2b
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem acol_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {u : ℝ} (hu : 0 < u) (R : Matrix ι ι ℂ)
    (a : ι) : acol R ((u : ℂ) • A) a = acol R A a := by
  unfold acol acolRaw
  rw [QRM11W.projF_smul hA hu]

theorem Wa_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {u : ℝ} (hu : 0 < u) (R : Matrix ι ι ℂ) :
    Wa R ((u : ℂ) • A) = Wa R A := by
  unfold Wa
  simp only [acol_smul hA hu]

/-- **The aligned provider is scale invariant** (every matrix, every reference, `u > 0`). -/
theorem rotA_smul (A R : Matrix ι ι ℂ) {u : ℝ} (hu : 0 < u) : rotA R ((u : ℂ) • A) = rotA R A := by
  by_cases hA : A.IsHermitian
  · have hA' : ((u : ℂ) • A).IsHermitian := (QRM11W.isHermitian_smul_iff hu).2 hA
    unfold rotA Good
    rw [Wa_smul hA hu, QRM11W.UFm_smul A hu]
    simp only [hA, hA']
  · have hA' : ¬ ((u : ℂ) • A).IsHermitian := fun h => hA ((QRM11W.isHermitian_smul_iff hu).1 h)
    have h1 : ¬ Good R A := fun h => hA h.1
    have h2 : ¬ Good R ((u : ℂ) • A) := fun h => hA' h.1
    rw [rotA_of_not_good h1, rotA_of_not_good h2, QRM11W.UFm_smul A hu]

end Mat

section Ctrl
variable {L : ℕ}

/-- **Scale-free P6 for the aligned provider**: `rotAc Q ref (u • K) = rotAc Q ref K`, `u > 0`. -/
theorem rotAc_smul_pos (Q : Finset (Fin L)) (ref : unitaryGroup (MBL.Config L) ℂ) (K : MBL.Op L)
    {u : ℝ} (hu : 0 < u) : QUO2b.rotAc Q ref ((u : ℂ) • K) = QUO2b.rotAc Q ref K := by
  refine QUO2b.controlled_congr Q fun e => ?_
  show QUO2b.rotA (BHFibers.slice Q ref.val e) (BHFibers.slice Q ((u : ℂ) • K) e) =
    QUO2b.rotA (BHFibers.slice Q ref.val e) (BHFibers.slice Q K e)
  rw [QRM11W.slice_smul]
  exact rotA_smul _ _ hu

/-- The same with the real scalar action `u • K`. -/
theorem rotAc_rsmul_pos (Q : Finset (Fin L)) (ref : unitaryGroup (MBL.Config L) ℂ) (K : MBL.Op L)
    {u : ℝ} (hu : 0 < u) : QUO2b.rotAc Q ref (u • K) = QUO2b.rotAc Q ref K := by
  have : u • K = (u : ℂ) • K := by
    rw [Complex.coe_smul]
  rw [this]
  exact rotAc_smul_pos Q ref K hu

end Ctrl

/-! ## 2. P6 with the homogeneous part removed -/

section End
variable (ρ : FormalRow)

/-- **P6 on `routeAC`, homogeneous births removed.** For a set `Hom` of births such that, at every pair,
the birth matrix at `(x, y)` is a positive multiple of the one at `x`, the endpoint modulus is `0`;
off `Hom` it is that of `endGR_P6_ACD` (`Mθ`, with the gap test and the relative modulus asked there only). -/
theorem endGR_P6_hom {c : ℝ} (hc : 0 < c) (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)}
    (Hom : Bix → Prop)
    (hgap : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → ¬ Hom b →
      GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 c)
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} (θ : Bix → ρ.κ → ℝ)
    (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D)
    (hctx : ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b)
    (htc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (hhom : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), Hom b →
      ∃ u : ℝ, 0 < u ∧ QRRA.KgCG ρ x y b = (u : ℂ) • KbG ρ x b)
    (hrel : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), ¬ Hom b →
      ‖QRRA.KgCG ρ x y b - KbG ρ x b‖ ≤ gLG ρ x b * QPDRA2.rho S (θ b) x y) :
    QPFRowRad.EndGR (QRRA.routeAC ρ) Pr S
      (fun b y c' => if Hom b then 0 else QRM12.Mθ ρ c θ b y c') := by
  intro x y hxy b hb
  obtain ⟨hx, -⟩ := hPd x y hxy
  have hbx := Finset.mem_filter.1 hb
  have hT : ρ.tst b := hbx.2
  have hbc : b.1 < ρ.clock := ((mem_bixG ρ).1 hbx.1).1
  have hx0 := QPS3.herm_start ρ x
  have hπx : ((piR (QRRA.routeAC ρ) x x b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ) = refG ρ x b := by
    rw [QRRA.piR_routeAC ρ x x hT]
    have hK : QRRA.KgCG ρ x x b = KbG ρ x b := by
      show birthOp (W ρ x).P (QRRA.ZgCG ρ x x b.1) b.2.1 b.2.2.1 = _
      rw [QRRA.zgCG_base ρ hD (fun j' hj' => htc x hx j' (lt_trans hj' hbc))]
    rw [hK]
    exact QUO2b.rotAc_rule hD _ _ (slicesG_herm ρ hx0 b)
  have e2 : dist (piR (QRRA.routeAC ρ) x y b) (piR (QRRA.routeAC ρ) x x b) =
      ‖(QUO2b.rotAc (clip ρ.L b.2.2.1) (refG ρ x b) (QRRA.KgCG ρ x y b)).val - (refG ρ x b).val‖ := by
    show dist ((piR (QRRA.routeAC ρ) x y b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ)
      ((piR (QRRA.routeAC ρ) x x b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ) = _
    rw [QRRA.piR_routeAC ρ x y hT, hπx]
    exact QUO2b.dist_unitary _ _
  by_cases hH : Hom b
  · obtain ⟨u, hu, hK⟩ := hhom x y hxy b hb hH
    have hr : QUO2b.rotAc (clip ρ.L b.2.2.1) (refG ρ x b) (QRRA.KgCG ρ x y b) = refG ρ x b := by
      have h1 : QUO2b.rotAc (clip ρ.L b.2.2.1) (refG ρ x b) (QRRA.KgCG ρ x x b) = refG ρ x b := by
        have hK0 : QRRA.KgCG ρ x x b = KbG ρ x b := by
          show birthOp (W ρ x).P (QRRA.ZgCG ρ x x b.1) b.2.1 b.2.2.1 = _
          rw [QRRA.zgCG_base ρ hD (fun j' hj' => htc x hx j' (lt_trans hj' hbc))]
        rw [hK0]
        exact QUO2b.rotAc_rule hD _ _ (slicesG_herm ρ hx0 b)
      rw [hK, rotAc_smul_pos _ _ _ hu]
      have hK0 : QRRA.KgCG ρ x x b = KbG ρ x b := by
        show birthOp (W ρ x).P (QRRA.ZgCG ρ x x b.1) b.2.1 b.2.2.1 = _
        rw [QRRA.zgCG_base ρ hD (fun j' hj' => htc x hx j' (lt_trans hj' hbc))]
      rw [hK0] at h1
      exact h1
    show dist (piR (QRRA.routeAC ρ) x y b) (piR (QRRA.routeAC ρ) x x b) ≤
      QPDRA2.rho S (fun c' => if Hom b then 0 else QRM12.Mθ ρ c θ b y c') x y
    rw [e2, hr, sub_self, norm_zero]
    simp only [hH, ite_true]
    unfold QPDRA2.rho
    simp
  · have hg : 0 < gLG ρ x b := (hgap x hx b hbx.1 hT hH).1
    have hmain := endpoint_testedG ρ hc hD (hgap x hx b hbx.1 hT hH) (hctx x hx b hb) hx0
      (QRRA.KgCG ρ x y b) (QRRA.kgCG_herm ρ x y b)
    show dist (piR (QRRA.routeAC ρ) x y b) (piR (QRRA.routeAC ρ) x x b) ≤
      QPDRA2.rho S (fun c' => if Hom b then 0 else
        4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) * θ b c') x y
    simp only [hH, ite_false]
    rw [e2, QUO2b.rho_smul]
    refine hmain.trans ?_
    rw [div_le_iff₀ hg]
    calc 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) *
          ‖QRRA.KgCG ρ x y b - KbG ρ x b‖
        ≤ 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) *
            (gLG ρ x b * QPDRA2.rho S (θ b) x y) := by
          gcongr
          exact hrel x y hxy b hb hH
      _ = _ := by ring

/-- **All births homogeneous**: `P6` with the modulus `0` (every birth matrix at a pair is a positive
multiple of the one at the base point). No gap test and no relative modulus. -/
theorem endGR_P6_hom_all (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}
    (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D)
    (hctx : ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b)
    (htc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (hhom : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ∃ u : ℝ, 0 < u ∧ QRRA.KgCG ρ x y b = (u : ℂ) • KbG ρ x b) :
    QPFRowRad.EndGR (QRRA.routeAC ρ) Pr S (fun _ _ _ => 0) := by
  have h := endGR_P6_hom ρ (c := 1) one_pos hD (D := D) (fun _ => True)
    (fun x hx b hb ht hn => absurd trivial hn) (Pr := Pr) (S := S) (fun _ _ => 0) hPd hctx htc
    (fun x y hxy b hb _ => hhom x y hxy b hb)
    (fun x y hxy b hb hn => absurd trivial hn)
  simpa using h

end End

end QRM12W4b
