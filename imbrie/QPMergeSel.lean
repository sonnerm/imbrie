import imbrie.QPGateCFin
import imbrie.QPBXTCCls
import imbrie.QPRun
import imbrie.QPFRow
import imbrie.QPFRowII
import imbrie.QPFRowRad
import imbrie.QPDRCert
import imbrie.QUBxRowsDR
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCertYH
import imbrie.QPBXTCLinkF3

/-! # QPMergeSel · route-(C) SEL-CERT with the paper's classes and the joint bundle on `D_c^{gap}`

Round 1 of `QA_ROADMAP.md`, item A0. Log: `QP_MERGE_log.md`. New file; no existing file edited.

* §1 `rowBoundGR_mono`: the per-row bundle `RowBoundGR` is antitone in the domain and the pair set (every
  clause is read at points of the domain or at pairs only).
* §2 **`FrozenRowsJG`**: the joint bundle `FrozenRowsJ` restated on `D_c^{gap}` (domain `domRGap`, joint
  pairs of `domRGap`): only `D_c^{gap}` is read by route (C). `frozenRowsJG_of_J` (the old bundle implies
  it), `linesJointG_of_rowsG`, `linesJointGP_of_rowsG` (the lines on `D_c^{gap}` from it).
* §3 at `F3 P qStar`: **`SelInputsCls P γ`** (the open SEL-CERT inputs of route (C) with `YSlotsR`
  discharged through `QPBXTCCls.ySlotsR_clsPaper` at `selY kT (clsPaper pr zs)`, and `FrozenRowsJG`), and
  **`selCertG_cls`** (SEL-CERT on `D_c^{gap}` from it).

The Y-TRI numerics (`YThrF3C`, `QPBXTCCertYH.yTri_F3C`, `QPBXTCCertY.drConsts_T3`) are stated at `qStar`
only (they read `qStar.CQ = 254873` and `condQ_qStar`), so §3 is a `qStar` statement. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QPMerge

open QPFRow QPFRowRad QPDR QUBxRowsDR QPBXTCCertP QPBXTCCert QPT2Cat QPBXTCStop QPGateC

/-! ## 1. Monotonicity of the per-row bundle -/

section Mono
variable {ρ : FormalRow}

/-- **`RowBoundGR` on a smaller domain and a smaller pair set.** -/
theorem rowBoundGR_mono {D D' : Set (ρ.κ → ℝ)} {Pr Pr' : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {rate : ρ.κ → ℝ} (hD : D' ⊆ D)
    (hP : ∀ x y, Pr' x y → Pr x y) (h : RowBoundGR ρ D Pr lead S rate) :
    RowBoundGR ρ D' Pr' lead S rate := by
  obtain ⟨rt, Lam, J, M, N, β, hg, hl, hs, he, hp, hf, hc⟩ := h
  exact ⟨rt, Lam, J, M, N, β,
    ⟨fun x hx => hg.1 x (hD hx), fun x y hxy => hg.2 x y (hP x y hxy)⟩,
    ⟨fun x hx => hl.1 x (hD hx), fun x y hxy => hl.2 x y (hP x y hxy)⟩,
    ⟨fun b hb y hy => hs.1 b hb y (hD hy), fun x y hxy => hs.2 x y (hP x y hxy)⟩,
    fun x y hxy => he x y (hP x y hxy),
    fun b hb y hy => hp b hb y (hD hy),
    fun x y hxy => hf x y (hP x y hxy), hc⟩

end Mono

/-! ## 2. The joint bundle on `D_c^{gap}` -/

section Gap
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ)

/-- **The joint bundle on `D_c^{gap}`** (FROZEN; `QPFRowRad.FrozenRowsJ` with `domR` replaced by
`domRGap`, both as the domain and in the joint pairs). -/
def FrozenRowsJG (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (o : OwnW), OwnAt G P v o →
    RowBoundGR (rowII T F γ L e c (c.rows.get v)) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (piv (P.d.pivot (P.d.group v)))
      (fun k => (P.kind v k).rate C dstar)

variable {T F γ G Λp C dstar}

/-- **The old bundle on `D_c` implies the bundle on `D_c^{gap}`.** -/
theorem frozenRowsJG_of_J {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (h : FrozenRowsJ T F γ G Λp C dstar L e n c) : FrozenRowsJG T F γ G Λp C dstar L e n c :=
  fun P hA v o ho => rowBoundGR_mono (QPGateL.domRGap_sub T F γ L e c)
    (fun _ _ hxy => ⟨QPGateL.domRGap_sub T F γ L e c hxy.1, QPGateL.domRGap_sub T F γ L e c hxy.2.1,
      hxy.2.2⟩) (h P hA v o ho)

/-- **The joint-form lines on `D_c^{gap}` of a record from `FrozenRowsJG`** (`QPGateC.linesJointG_of_rows`
with the bundle read on `D_c^{gap}` directly). -/
theorem linesJointG_of_rowsG (hϑ : T.ϑ = T.fp.ϑ) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (hF : FreeCoefR Λp L e n c) (hC : CoreLeadRG T F γ G C dstar Λp L e n c)
    (hR : FrozenRowsJG T F γ G Λp C dstar L e n c) (P : Plan T F γ L e n c C dstar) (hA : AdmP G P) :
    Nonempty (LinesJointG P) := by
  have hex : ∀ v : Fin c.rows.length, ∃ o, OwnAt G P v o := fun v => exists_ownAt (hA.1 v).1
  choose o ho using hex
  have hl := fun v => exists_leadG hF hC hA v (ho v)
  choose l hlg hlΛ using hl
  refine ⟨⟨l, hlg, fun v x y hxy => ?_⟩⟩
  have key := bound_of_rowBoundGR (fun x y h => ⟨h.1, h.2.1⟩) (hR P hA v (o v) (ho v)) x y hxy
  rw [val_rowII hϑ, val_rowII hϑ] at key
  show |((ccG T F γ L e n c P.d).row v y - (l v).Λ y) -
    ((ccG T F γ L e n c P.d).row v x - (l v).Λ x)| ≤ _
  rw [hlΛ v x, hlΛ v y]
  exact key

theorem linesJointGP_of_rowsG {cut : CutFam F γ} (hϑ : T.ϑ = T.fp.ϑ)
    (hF : AllRec F γ cut (FreeCoefR Λp)) (hC : AllRec F γ cut (CoreLeadRG T F γ G C dstar Λp))
    (hR : AllRec F γ cut (FrozenRowsJG T F γ G Λp C dstar)) :
    LinesJointGStmtP F γ cut T G C dstar := by
  intro L ω j i t hf pv τ hτ hne keep P hA
  exact linesJointG_of_rowsG hϑ (hF L ω j i t hf pv τ hτ hne keep) (hC L ω j i t hf pv τ hτ hne keep)
    (hR L ω j i t hf pv τ hτ hne keep) P hA

end Gap

/-! ## 3. Route-(C) SEL-CERT at `F3 P qStar` with the paper's classes -/

section F3
variable (P : DisorderLaw)
open QPBXTCCertYH QPBXTCCls QPBXTCLink

/-- **The open SEL-CERT inputs of the merged route at `F3 P qStar`, `γ`**: a geometry `G` with `G.cg ≤ 1`,
the Y-TRI thresholds `YThrF3C` at some `c₀ ≤ G.cg`, the paper's classification `clsPaper pr zs` (with
`K_A ≥ 0`) and its remainders (the six class budgets `ClsBudgets`, `GradePosR`, `PivBoxR`, `PivSafeR`,
`BoxGdR`, `HallSlotsR` with `DistLin`), `YInertR`, a leading-part provider `Λp` with FREE-COEF, the
homogeneity clause of CORE-LEAD on `D_c^{gap}`, `LamGapLink`, and the joint bundle ON `D_c^{gap}`
(`FrozenRowsJG`) for every record. -/
def SelInputsCls (γ : ℝ) : Prop :=
  ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB c0 u v' K δ0 : ℝ) (pr : ClsPar)
    (zs : ZsO (QXFinal3.F3 P QUConst.qStar) γ) (Λp : LeadProv),
    G.cg ≤ 1 ∧
    YThrF3C P γ G C dstar βB c0 u v' K δ0 ∧
    0 ≤ pr.KA ∧
    ClsBudgets (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT
      (clsPaper (QXFinal3.F3 P QUConst.qStar) γ pr zs) ∧
    GradePosR (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) ∧
    PivBoxR (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      QPBXY.kT pr zs ∧
    PivSafeR (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G
      QPBXY.kT pr zs ∧
    BoxGdR (QXFinal3.F3 P QUConst.qStar) γ pr ∧
    HallSlotsR (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (QXFinal3.T3 P QUConst.qStar) G QPBXY.kT pr zs u v' K δ0 ∧
    YInertR (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G ∧
    AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (FreeCoefR Λp) ∧
    AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (HomRG (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ G C dstar Λp) ∧
    AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (fun L e _ c => LamGapLink Λp (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ L e c) ∧
    AllRec (QXFinal3.F3 P QUConst.qStar) γ (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
      (FrozenRowsJG (QXFinal3.T3 P QUConst.qStar) (QXFinal3.F3 P QUConst.qStar) γ G Λp C dstar)

/-- **SEL-CERT on `D_c^{gap}` at `F3 P qStar` from the paper-class inputs** (Y-TRI through
`yTri_F3C_selY` with `YSlotsR` from `ySlotsR_clsPaper`; lines from `FrozenRowsJG`; CORE-LEAD's gap at
`G.cg ≤ 1` on `D_c^{gap}`; MEAS on `D_c^{gap}` proved). -/
theorem selCertG_cls {γ : ℝ} (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ) (h : SelInputsCls P γ) :
    SelCertGStmt (QXFinal3.F3 P QUConst.qStar) γ
      (cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar) QPBXY.kT := by
  obtain ⟨G, C, dstar, βB, c0, u, v', K, δ0, pr, zs, Λp, hcg, hT, hKA, hBud, hGP, hB, hS, hG, hH, hI,
    hF, hHom, hLG, hR⟩ := h
  refine selCertG_F3J P hγ
    (yTri_F3C_selY P hγ hT (clsPaper _ γ pr zs) (ySlotsR_clsPaper hKA hBud hGP hB hS hG hH) hI) ?_
  refine linesJointGP_of_rowsG rfl hF (fun L ω j i t hf pv τ hτ hne keep => ?_) hR
  exact coreLeadRG_of hcg rfl (κB_T3_eq_bp P QUConst.qStar γ) (QXFinal.eps_X hγ).1.le
    (hHom L ω j i t hf pv τ hτ hne keep) (hLG L ω j i t hf pv τ hτ hne keep)

end F3

end QPMerge
