import imbrie.QFGeoFrz
import imbrie.QRLEFactsInter
import imbrie.QRGLSclAll
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatDef
import imbrie.QRM11L

/-! # QFGeoConsLink · the two `GapQ` links (geo, QA workflow round 1, worker `geo-r1-cons`)

Log: `imbrie/QF_GEO_CONS_log.md`. New file; no existing file edited. Imports the lead's frozen `QFGeoFrz`.

* `gapQDom_of` (any `T F γ` with `T.fp.ϑ = T.ϑ`): `QFGeoFrz.GapQDomStmt`, from the second conjunct of
  `QPGateL.GapClause` and `QRLE.WT_eq_wpar` (the class run `zD` is `wPassC` of `frun`).
* `gapQDom_F3g`: at `T3g`/`F3g` (`hfp` by `rfl`).
* `gapQScl_of` (from `RunScl`): `QFGeoFrz.GapQSclStmt`. The radius `rad` is a Euclidean norm (`radius_smulD`), the
  box `boxS`, `ε` and `a` do not read the disorder (`rfl`), the birth matrix scales by `QRM11L.birthOp_scl` and the
  slice eigenvalues by `QRM11W.lam_smul`.
* `gapQScl_F3g`: at `T3g`/`F3g`, from `QRGLScl.runScl_F3g'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS QPRun QPT1Def

namespace QFGeoConsLink
open QPT2Cat QPBXTC QRM11L

/-! ## 1. Link 1: domain points are gap-tested -/

/-- **(link 1)** domain points of `D_c^{gap}` are gap-tested, for every `T F γ` with `T.fp.ϑ = T.ϑ`. -/
theorem gapQDom_of {T : T2Par} {F : RuleFam} {γ : ℝ} (hfp : T.fp.ϑ = T.ϑ) :
    QFGeoFrz.GapQDomStmt T F γ := by
  intro L e c x hx
  unfold QFGeoFrz.GapQ
  intro k q hq hbb
  have h := hx.2.2 k q hq hbb
  have hW := QRLE.WT_eq_wpar T F γ (ofSample (QuC e) x) hfp
  have hz : QRM11L.zD T F γ L e c (ofSample (QuC e) x) k =
      FC.wPassC T.fp (QPT2Cat.wpar T F γ (ofSample (QuC e) x))
        (QPT2Cat.frun T F γ L (Qu e) c (ofSample (QuC e) x) k) := by
    unfold QRM11L.zD QRM11L.runD QRM11L.startD QPT2Cat.frun FC.wRunPC
    rw [hW]
  rw [hz, hW]
  exact h

/-- **(link 1) at `T3g`/`F3g`**: `T3g = T2ofg ⟨fp, fp.ϑ, …⟩`, so `hfp` is `rfl`. -/
theorem gapQDom_F3g {Crec : QRPC.ConstRec} (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    QFGeoFrz.GapQDomStmt (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ :=
  gapQDom_of rfl

/-! ## 2. Link 2: `GapQ` is invariant under a positive dilation -/

/-- The radius of a box is homogeneous of degree one (it is a Euclidean norm of coordinates). -/
theorem radius_smulD {t : ℝ} (ht : 0 < t) (Q : ImbrieModel.Birth.Geometry.Ival) (ω : Disorder) :
    ImbrieModel.Birth.Records.radius Q (smulD t ω) = t * ImbrieModel.Birth.Records.radius Q ω := by
  have key : ∀ A B : ℝ, A = t ^ 2 * B → Real.sqrt A = t * Real.sqrt B := by
    intro A B h
    rw [h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  unfold ImbrieModel.Birth.Records.radius
  refine key _ _ ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [smulD, ImbrieModel.field, ImbrieModel.transverse]
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [smulD, ImbrieModel.bond]
    ring

/-- **`g_B` is homogeneous of degree one in the disorder**, when the two parameter sets have the same box
constants, `ε`, `κ_B` and `a` (the box `boxS` reads the parameters only through `a`). -/
theorem gB_smul {W W' : I1WRun.WPar} (ω : Disorder) {t : ℝ} (ht : 0 < t) (L k : ℕ) (S : PP.Iv)
    (hbp : W'.bp = W.bp) (hε : W'.P.ε = W.P.ε) (ha : W'.P.a = W.P.a) :
    I1WRun.gB W' (smulD t ω) 0 L k S = t * I1WRun.gB W ω 0 L k S := by
  have hbox : I1WRun.boxS W'.bp W'.P 0 L k S = I1WRun.boxS W.bp W.P 0 L k S := by
    unfold I1WRun.boxS PX.RP.reach
    rw [hbp, ha]
  unfold I1WRun.gB
  rw [hbox, hε, hbp, ha]
  unfold PX.RP.rad
  rw [radius_smulD ht]
  ring

/-- **(link 2)** `GapQ` is invariant under a positive dilation, from the run homogeneity `RunScl`. -/
theorem gapQScl_of {T : T2Par} {F : RuleFam} {γ : ℝ} (hR : ∀ L e c, QRM11L.RunScl T F γ L e c) :
    QFGeoFrz.GapQSclStmt T F γ := by
  intro L e c ω t ht hG
  unfold QFGeoFrz.GapQ at hG ⊢
  intro k q hq hbb
  have h0 := hG k q hq hbb
  unfold I1WAgree.GapOK at h0 ⊢
  obtain ⟨⟨el, hv⟩, hI, hI'⟩ := hR L e c ω t ht k
  have hb : (WT F T.fp γ (smulD t ω)).P.b (QRM11L.zD T F γ L e c (smulD t ω) k).st.k =
      (WT F T.fp γ ω).P.b (QRM11L.zD T F γ L e c ω k).st.k :=
    QPGLoc.b_eq_of rfl el.k_eq
  have hK : birthOp (WT F T.fp γ (smulD t ω)).P (QRM11L.zD T F γ L e c (smulD t ω) k) q.1 q.2.1 =
      (t : ℂ) • birthOp (WT F T.fp γ ω).P (QRM11L.zD T F γ L e c ω k) q.1 q.2.1 :=
    QRM11L.birthOp_scl el hv ht.ne' hb q.1 q.2.1 hI hI'
  have hg : I1WRun.gB (WT F T.fp γ (smulD t ω)) (smulD t ω) 0 L
        (QRM11L.zD T F γ L e c (smulD t ω) k).st.k q.2.2 =
      t * I1WRun.gB (WT F T.fp γ ω) ω 0 L (QRM11L.zD T F γ L e c ω k).st.k q.2.2 := by
    rw [el.k_eq]
    exact gB_smul (W := WT F T.fp γ ω) (W' := WT F T.fp γ (smulD t ω)) ω ht L _ q.2.2 rfl rfl rfl
  refine ⟨?_, fun y a a' hne => ?_⟩
  · rw [hg]
    exact mul_pos ht h0.1
  · rw [hg, hK, QRM11W.lam_smul _ _ _ _ ht a, QRM11W.lam_smul _ _ _ _ ht a', ← mul_sub, abs_mul,
      abs_of_pos ht]
    have := mul_le_mul_of_nonneg_left (h0.2 y a a' hne) ht.le
    linarith

/-- **(link 2) at `T3g`/`F3g`**, from `QRGLScl.runScl_F3g'`. -/
theorem gapQScl_F3g {Crec : QRPC.ConstRec} (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    QFGeoFrz.GapQSclStmt (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ :=
  gapQScl_of (QRGLScl.runScl_F3g' P q γ)

end QFGeoConsLink
