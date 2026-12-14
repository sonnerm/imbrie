import imbrie.QAGaugeDomainEarlier
import imbrie.QAGaugeDomainKept
import imbrie.QAGaugeSafeBX
import imbrie.QAGaugeSafeMeas

/-! # Selection from joint bounds on the whole sample box -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAGauge.BoxSafe

def Frozen (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) (G : QPBXTCCertP.DRGeoP)
    (Λp : QPBXTCCertP.LeadProv) (C : I1BRun.Consts) (dstar : ℝ) (Ld : QPGeoFz.Ledg)
    (L : ℕ) (e : CD.Key) (n : ℕ) (c : QPT2Cat.T2Class) : Prop :=
  ∀ P : QPBXTCCert.Plan T F γ L e n c C dstar, QPBXTCCertP.AdmP G P →
    ∀ (v : Fin c.rows.length) (o : QPBXTCCertP.OwnW), QPBXTCCertP.OwnAt G P v o →
      QPGeoFz.RowBoundD (QPFRow.rowII T F γ L e c (c.rows.get v)) (dom T F γ L e c)
        (QPFRowRad.JointP (dom T F γ L e c) (P.d.pivot (P.d.group v)))
        (QPBXTCCertP.OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v)))
        (P.kind v) C dstar Ld

section Cert
variable {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {G : QPBXTCCertP.DRGeoP}
  {Λp : QPBXTCCertP.LeadProv} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
  {c : QPT2Cat.T2Class} {Ld : QPGeoFz.Ledg}

theorem certificate (hϑ : T.ϑ = T.fp.ϑ)
    (hF : QPBXTCCertP.FreeCoefR Λp L e n c) (hC : QPGateC.CoreLeadRG T F γ G C dstar Λp L e n c)
    (hL : QPGeoFz.LedgOK Ld C) (hR : Frozen T F γ G Λp C dstar Ld L e n c)
    (P : QPBXTCCert.Plan T F γ L e n c C dstar) (hA : QPBXTCCertP.AdmP G P)
    (hmd : MeasurableSet (dom T F γ L e c))
    (hmr : ∀ i, Measurable ((QPBXTCCert.cc T F γ L e n c (QPT2Cat.bareData (QPT2Cat.QuC e) c.rows.length)).row i))
    (hrows : (c.rows.length : ℝ) ≤ (QPT2Cat.kOf T F γ).V * n)
    (hco : ((QPT2Cat.crd (QPT2Cat.QuC e)).card : ℝ) ≤ (QPT2Cat.kOf T F γ).Cκ * n) (hV : 0 ≤ T.K.V) :
    QPGhE.filtS (sem T F γ) T F γ L e n c := by
  have hex : ∀ v : Fin c.rows.length, ∃ o, QPBXTCCertP.OwnAt G P v o :=
    fun v => QPBXTCCertP.exists_ownAt (hA.1 v).1
  choose o ho using hex
  have hl := fun v => QPGateC.exists_leadG hF hC hA v (ho v)
  choose l hlg hlΛ using hl
  let X := QPGhE.toCertS (sem T F γ) T L e c n P.d
  have hj : QPFRowRad.ClassJoint X (QPT2Cat.kOf T F γ) := by
    refine ⟨fun v => (l v).Λ,fun v => (l v).g',fun v k => (P.kind v k).rate C dstar,P.w,P.hblk,
      fun v x hx u hu hux => (l v).hom x hx.1.1 u hu hux.1.1,fun v x hx => (l v).gap x hx.1.1,
      fun _ _ => QUBxRowsDR.PK.rate_nonneg C dstar _,?_,fun v => (P.slope_le v).trans (sub_le_sub_right (hlg v) _),
      P.w_pos,P.weights⟩
    intro v x y hxy
    have hd : QPFRowRad.JointP (dom T F γ L e c) (P.d.pivot (P.d.group v)) x y :=
      ⟨hxy.1,hxy.2.1,hxy.2.2⟩
    have key := QPFRowRad.bound_of_rowBoundGR (fun x y h => ⟨h.1, h.2.1⟩)
      (QPGeoFz.rowBoundGR_of_D hL (hR P hA v (o v) (ho v))) x y hd
    have hvy : X.row v y = QPFRow.val (QPFRow.rowII T F γ L e c (c.rows.get v)) y :=
      (QPFRow.val_rowII hϑ (c.rows.get v) y).symm
    have hvx : X.row v x = QPFRow.val (QPFRow.rowII T F γ L e c (c.rows.get v)) x :=
      (QPFRow.val_rowII hϑ (c.rows.get v) x).symm
    change |(X.row v y - (l v).Λ y) - (X.row v x - (l v).Λ x)| ≤ _
    rw [hvy, hvx, hlΛ v y, hlΛ v x]
    exact key
  exact ⟨P.d,QPFRowRad.cert_of_joint hj hmd hmr hrows (QPDR.q_le T F γ L (QPT2Cat.QuC e) (QPT2Cat.Qu e) c n P.d hV)
    P.groups_pos P.groups_le hco P.pivot_ne P.tags_le P.dim_le P.slope_ge⟩

end Cert

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "cut₀" => QPBXTCLink.cutYO F₀ γ (2/3)

theorem select (hγ : (F₀).InRange γ)
    (ι : QPT2Cat.T2Class → QPT2Cat.KRow → PX.FH.BirthRec → Prop) {Ld : QPGeoFz.Ledg}
    (hL : QPGeoFz.LedgOK Ld (QUFin.Csg Crec hγ))
    (hY : Box.Tri F₀ γ cut₀ T₀ (QPBXY.kTg Crec) (QAWide.geo F₀ γ ι) (QUFin.Csg Crec hγ) 2)
    (hl : QULt.ClsStepB T₀ F₀ γ 0 4000)
    (hR : Box.Kept F₀ γ cut₀ (Frozen T₀ F₀ γ (QAWide.geo F₀ γ ι)
      (QRM11.prov T₀ F₀ γ) (QUFin.Csg Crec hγ) 2 Ld)) :
    Selection F₀ γ cut₀ T₀ (QPBXY.kTg Crec) := by
  have hTL := QPBXTCCresFin.treeLink_F3Og (Pd := P) (q := QUConst.qStar) hγ
  let G := QAWide.geo F₀ γ ι
  have hSl : QPBXTCCertP.AllRec F₀ γ cut₀ (QRM11.SliceHomR T₀ F₀ γ G (QUFin.Csg Crec hγ) 2) :=
    QFGeoConsSlice.allRec_sliceHomR_of_runQ
      (QFGeoAuditR1.allRec_birthLocOwnRQ_F3g_of_t2s G (QUFin.Csg Crec hγ) 2 P QUConst.qStar hγ _ hl)
      (QRGLScl.runScl_F3g' P QUConst.qStar γ)
      (QFGeoConsLink.gapQDom_F3g P QUConst.qStar γ) (QFGeoConsLink.gapQScl_F3g P QUConst.qStar γ)
  intro L ω j i t
  let pv := fun _ : PX.FH.BirthRec => true
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, he, hYc, p, hA⟩ := hY L ω j i t hf τ hτ hne
  have hH := QRM11.homRG_of_sliceHom (hSl L ω j i t hf pv τ hτ hne keep)
  have hcore := QPGeoFz.coreLeadRG_of_gap2 (le_of_eq (rfl : G.cg = 1))
    (QPBXTCCertYH.κB_T3_eq_bpg (Crec := Crec) P QUConst.qStar γ) (QXFinal.eps_X hγ).1.le hH
    (QRM11.lamGap2 rfl L _ _)
  exact ⟨keep,hYc,certificate rfl (QRM11.freeCoefR _ _ _ L _ _ _) hcore hL
    (hR L ω j i t hf τ hτ hne keep he) p.toPlan hA
    (meas_F3g (Crec := Crec) P γ L _ _)
    (fun r => (QPMR2.keptRowsDR_measg (Crec := Crec) P γ L _ _ _ _).2 r)
    (QPBXTCCert.recRows_lexg hγ hf (hTL L ω j i t hf) hτ pv keep)
    (QPBXTCCert.coords_F3g P QUConst.qStar (QUConst.condQ_qStarg (Crec := Crec) P).S_pos hγ L ω j i t hf)
    (QPConstEx.K2g_legal Crec P.densityBound).V_nonneg⟩

end QAGauge.BoxSafe
