import imbrie.QAGaugeAlignedCore
import imbrie.QAGaugeAlignedRun
import imbrie.QAGaugeGuardRun
import imbrie.QAGaugeMarkCost
import imbrie.QAWide

/-! # Exact terminal term for every admitted row in the wider geometry -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX
namespace QAAligned

section
variable {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : QPT2Cat.T2Class}
  {C : I1BRun.Consts} {dstar : ℝ} {G : QPBXTCCertP.DRGeoP} {sp : ℕ → ℝ}
  {Pl : QPBXTCCert.Plan T F γ L e n c C dstar} {v : Fin c.rows.length} {b : FH.BirthRec}

theorem core_read_own (hr : QAGauge.CoreReads T F γ sp G C dstar L e n c)
    (hD : F.D L = QPDFull.Dfull L) (hDs : QRM11L.DScale (F.D L))
    (hP : QPBXTCCertP.AdmP G Pl)
    (hl : ∀ z ∈ QPGateL.domRGap T F γ L e c, QRD7.LocRunHypG (QFGeoHA.rowv T F γ sp L e c v) z)
    (ho : QPBXTCCertP.CoreOwnAtP G Pl v b) (hsafe : QPGeoFz.safeK F γ 2 c (c.rows.get v) b)
    (x : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ) (hx : x ∈ QPGateL.domRGap T F γ L e c) :
    let ρ := QPFRow.rowII T F γ L e c (c.rows.get v)
    TableRead ρ (QRD7.runAG ρ x ρ.clock).Y b.B (QPBXTCCertP.OwnW.lead (QRM11.prov T F γ) L e c (c.rows.get v) (.core b) x) := by
  let ρ := QFGeoHA.rowv T F γ sp L e c v
  have hCan : QPGauge.Canon (F.D L) := by rw [hD]; exact QPDFull.Dfull_canon _
  have h := hr hCan hDs Pl hP v
    (fun z hz j hj => QRRA.tabCanonG_of_loc ρ hD _ z (hl z hz) hj) b ho hsafe
  have hxx : QPFRowRad.JointP (QPGateL.domRGap T F γ L e c) (Pl.d.pivot (Pl.d.group v)) x x := by
    refine ⟨hx,hx,fun _ => 1,fun _ => zero_lt_one,?_⟩
    funext k
    unfold SLRows.dilB
    split <;> simp
  exact tableRead_base (ρ := ρ) hD (hl x hx) (h x x hxx)

end

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar

theorem tail_info (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam (F₀) γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T₀).fp γ)
    (hl : QULt.ClsStepB (T₀) (F₀) γ 0 4000)
    (ι : QPT2Cat.T2Class → QPT2Cat.KRow → FH.BirthRec → Prop) (C : I1BRun.Consts) (dstar : ℝ) :
    QAGauge.Box.Kept (F₀) γ cut fun L e n c =>
      let G := QAWide.geo (F₀) γ ι
      let D := QAGauge.Box.dom (T₀) (F₀) γ L e c
      ∀ Pl : QPBXTCCert.Plan (T₀) (F₀) γ L e n c C dstar, QPBXTCCertP.AdmP G Pl →
      ∀ v o, QPBXTCCertP.OwnAt G Pl v o → ∀ x ∈ D, ∀ y ∈ D,
        QAGauge.Track.CoreOK (F₀) γ c (c.rows.get v) o ∧ QAGauge.Track.Scope c.hist (c.rows.get v).t o ∧
          Tail (T₀) (F₀) γ L e c (c.rows.get v) x y o := by
  intro L ω j i t hcap u hu hne keep hlt G D Pl hP v o ho x hx y hy
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key (F₀) γ ω L j i
  let c := QPBXTCCert.recC (F₀) γ L ω j i pv keep u
  let h := c.rows.get v
  have hh : h ∈ c.rows := List.get_mem _ _
  cases o with
  | free s =>
    obtain ⟨_,_,hm,hf,_⟩ := (show QPBXTCCertP.FreeOwnAt Pl v s from ho)
    obtain ⟨h0,hL⟩ := QRM11A.allRec_actInLam (F₀) γ cut L ω j i t hcap pv u hu hne keep h hh s hm
    exact ⟨trivial,hf,h0,by omega⟩
  | core b =>
    have hb := (QFEgSep.recC_piv_boxOK (F₀) γ L ω j i pv keep u ho.1).1
    have hhi := QRLE.allRec_hlfGuardLeft (T₀) G C dstar cut L ω j i t hcap pv u hu hne keep
      Pl hP v b ho b hb ho.2.1 (Finset.Subset.refl _)
    have hsafe : QPGeoFz.safeK (F₀) γ 2 c h b := safe_small ho.2.2.2.1.1
    refine ⟨⟨hsafe,hhi⟩,⟨hb,ho.2.1⟩,?_⟩
    let ρ := QPFRow.rowII (T₀) (F₀) γ L e c h
    let sp := fun _ : ℕ => (0 : ℝ)
    have hr := QAGauge.allRec_coreReads sp (fun _ => le_rfl) G C dstar P QUConst.qStar hγ cut hl
      L ω j i t hcap pv u hu hne keep
    have hloc : ∀ z ∈ QPGateL.domRGap (T₀) (F₀) γ L e c,
        QRD7.LocRunHypG (QFGeoHA.rowv (T₀) (F₀) γ sp L e c v) z := fun z hz =>
      (QRM12W3.locRunHypG_withTst ρ (QRM12.inCone sp h) z).2
        (QFT2sKeyCGeo.locRunHypG_recC_F3gS P QUConst.qStar hγ hs hcap.1 i pv keep u h
          (hlt h hh).le hz (QRGC.clsTestsIn_recC_F3g P QUConst.qStar hγ hcap.1 i pv keep u hz))
    have read := core_read_own hr rfl (QRM11L.dScale_FX _ _ L) hP hloc ho hsafe
    have hg := (kept_rel hγ cut hs L ω j i t hcap u hu hne keep hlt h hh x hx y hy).1 ρ.clock le_rfl
    exact core_delta (ρ := ρ) (lead := QPBXTCCertP.OwnW.lead (QRM11.prov (T₀) (F₀) γ) L e c h (.core b))
      (read x hx.1) (read y hy.1) hg

end QAAligned
