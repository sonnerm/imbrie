import imbrie.QAEncoderDirectAssign
import imbrie.QAEncoderDirectLow
import imbrie.QAAlignedSample
import imbrie.QAGaugeDomainKept
import imbrie.QAGaugeGateAll
import imbrie.QAGaugeSafe

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
namespace QAAligned

structure Setup (ρ : QPFRow.FormalRow) (e : CD.Key) (P : DisorderLaw) (ε : ℝ) (x y : ρ.κ → ℝ) : Prop where
  diag : ρ.F.D ρ.L = QPDFull.Dfull ρ.L
  gamma : (QPFRow.W ρ x).P.Γ = (QPConstEx.PT ε).Γ
  lx : QRD7.LocRunHypG ρ x
  ly : QRD7.LocRunHypG ρ y
  rx : QFInrRegDef.RowRegII ρ x ρ.clock
  ry : QFInrRegDef.RowRegII ρ y ρ.clock
  bound : ∀ j < ρ.clock, ∀ q ∈ I1OpRun.birthsAt ρ.hist j, q.2.2.len ≤ 216 * QPConstEx.aT (j+1)
  test : Covered ρ e
  marked : guarded ρ e x
  low : ∀ b, ρ.tst b → QAGauge.Triangle.lower P.densityBound ε b ≤ QPFRowGen.gLG ρ x b
  gap : ∀ b, ρ.tst b → QPFRow.GapC (QPFRow.W ρ x) (ρ.emb x) 0 (QPFRow.zG ρ x b.1) b.2 2
  ctx : ∀ b ∈ QPFRow.IxG (QRRA.routeAC ρ), QPFRowGen.SlicesOnGuardG ρ x b
  simple : ∀ i < ρ.clock, QRD7.SimpleG ρ ρ.tst y i
  asg : ∀ j < ρ.clock, QULh.AsgMR (QPFRow.W ρ x).P (QRD7.ZAG ρ x j) (I1OpRun.birthsAt ρ.hist j) (QAGauge.afterZone ρ.L e j)
  samples : Sample (pair ρ x y) ρ.clock e
  s : (QPFRow.W ρ x).P.s = 3
  a : (QPFRow.W ρ x).P.a = QPConstEx.aT
  pass : ∀ j < ρ.clock, AtPass (QPFRow.W ρ x).P (QRD7.ZAG ρ x j) (QRD7.runAG ρ x j).F j

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

theorem all_setup (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam F₀ γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T₀).fp γ)
    (hl : QULt.ClsStepB T₀ F₀ γ 0 4000) :
    QAGauge.Box.Kept F₀ γ cut fun L e _ c => ∀ r ∈ c.rows,
      let ρ := QPFRow.rowII T₀ F₀ γ L e c r
      let D := QAGauge.BoxSafe.dom T₀ F₀ γ L e c
      ∀ x ∈ D, ∀ y ∈ D, Setup ρ e P ε₀ x y := by
  intro L ω N i t hf u hu hn keep ht r hr ρ D x hx y hy
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key F₀ γ ω L N i
  let c := QPBXTCCert.recC F₀ γ L ω N i pv keep u
  have hc := QRM12ZL.locData_recC F₀ γ L ω N i pv keep u
  have hR : ∀ z, QFInrRegDef.RowRegII ρ z ρ.clock :=
    fun _ => registered hγ (QULn.pos_L i) hf.1 hc
  have hloc : ∀ z ∈ D, QRD7.LocRunHypG ρ z := fun z hz =>
    QFT2sKeyCGeo.locRunHypG_recC_F3gS P QUConst.qStar hγ hs hf.1 i pv keep u r
      (ht r hr).le hz.1.1 (QRGC.clsTestsIn_recC_F3g P QUConst.qStar hγ hf.1 i pv keep u hz.1.1)
  have hz := QRGL.zoneRec_F3g P QUConst.qStar hγ cut L ω N i t hf pv u hu keep r hr
  have hctx := QRM12Z.ctx_of_zoneOn hz
  refine ⟨rfl,rfl,hloc x hx,hloc y hy,hR x,hR y,fun j _ _ hq => widths hγ hf.1 hc hq,
    covered hγ hf.1 i keep u r,hx.2 r hr,?_,QPGeoFz.testGap2_domRGap rfl r x hx.1.1,hctx x hx.1.1,?_,
    all_asg P QUConst.qStar hγ cut hl L ω N i t hf pv u hu hn keep r hr x,
    all_sample P QUConst.qStar hγ cut hl L ω N i t hf pv u hu hn keep r hr x y,
    rfl,rfl,fun _ hj => at_pass hγ hf.1 hc (hR x) hj⟩
  · intro b hb
    rw [← QAGauge.Triangle.lower_eq (Crec := Crec)]
    exact QFEgTh.gLG_lower (fun _ => 0) r (QPConstEx.epsOf_pos hγ.1).le (QPConstEx.τT_pos _).le hx.1.1.1
      (QFEgTh.boxHard_recC P QUConst.qStar hγ hf.1 i pv keep u hb)
  · exact QRM12Z.simpleG_on ρ two_pos (fun z h b _ hb => QPGeoFz.testGap2_domRGap rfl r z h b hb)
      hctx y hy.1.1

end QAAligned
