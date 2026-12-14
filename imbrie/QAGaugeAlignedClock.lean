import imbrie.QAGaugeAlignedCost
import imbrie.QAAlignedPlan
import imbrie.QAGaugeDomain
import imbrie.QAGaugeDomainKept
import imbrie.QAWideClock

/-! # Pricing all contacts in the direct comparison -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX
namespace QAAligned

theorem cost_eq_test {κ : Type} {ρ : QPFRow.FormalRow} (a : QUO2aRun.Bix → Prop)
    {x : ρ.κ → ℝ} (y : ρ.κ → ℝ)
    (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (hx : QRD7.LocRunHypG ρ x)
    (V : ℕ → Finset (Fin ρ.L)) (G : Finset (Fin ρ.L)) (o : QPBXTCCertP.OwnW)
    (Wc ε us : ℝ) (S : Finset κ) (φ : κ → Fin ρ.L → ℝ) (dv : κ → ℝ) {j : ℕ} (hj : j < ρ.clock) :
    let t := QRM12.withTst ρ a
    QAGauge.Track.contactCost (pair ρ x y) (roster ρ x y V G o) G Wc ε us S φ dv j =
      QAGauge.Track.contactCost (QAGauge.Track.pair t x y) (QAGauge.Track.roster t x y V G o)
        G Wc ε us S φ dv j := by
  intro t
  have he : (pair ρ x y).rA j = (QAGauge.Track.pair t x y).rA j :=
    (QPFRow.runG_own ρ x j).trans (QAGauge.base_eq_own (ρ := t) hD hx hj.le).symm
  rw [cost_eq_raw,cost_eq_raw,he]
  rfl

section
variable {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : QPT2Cat.T2Class} {C : I1BRun.Consts} {dstar : ℝ}

def ClockInput (Pl : QPBXTCCert.Plan T F γ L e n c C dstar) (v : Fin c.rows.length)
    (o : QPBXTCCertP.OwnW) (W ε us : ℝ) (φ : QPT2Cat.crd (QPT2Cat.QuC e) → Fin L → ℝ)
    (βT : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ) : Prop :=
  let ρ := QPFRow.rowII T F γ L e c (c.rows.get v)
  let Pr := QPFRowRad.JointP (QAGauge.Box.dom T F γ L e c) (Pl.d.pivot (Pl.d.group v))
  let S := QPDR.piv (Pl.d.pivot (Pl.d.group v))
  let G := QAGauge.insideS0 L c (c.rows.get v)
  ∀ x y, Pr x y →
    let t := pair ρ x y
    let B := roster ρ x y (QAGauge.afterZone L e) G o
    2 * (∑ j ∈ Finset.range ρ.clock,
        QAGauge.Track.contactCost t B G W ε us S φ (fun k => |x k - y k|) j) ≤
      QPDRA2.rho S βT x y

theorem clock_of_test (Pl : QPBXTCCert.Plan T F γ L e n c C dstar) (v : Fin c.rows.length)
    (o : QPBXTCCertP.OwnW) (sp : ℕ → ℝ)
    (hD : F.D L = QPDFull.Dfull L)
    (hx : ∀ x ∈ QAGauge.Box.dom T F γ L e c,
      QRD7.LocRunHypG (QPFRow.rowII T F γ L e c (c.rows.get v)) x)
    {Wc ε us : ℝ} {φ : QPT2Cat.crd (QPT2Cat.QuC e) → Fin L → ℝ}
    {βT : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}
    (h : QAGauge.ClockInput sp Pl v o Wc ε us φ βT) : ClockInput Pl v o Wc ε us φ βT := by
  unfold ClockInput
  intro ρ Pr S A x y hxy t B
  refine le_trans ?_ (h x y ⟨hxy.1.1,hxy.2.1.1,hxy.2.2⟩)
  refine le_of_eq (congrArg (fun z : ℝ => 2*z) (Finset.sum_congr rfl ?_))
  intro j hj
  exact cost_eq_test (ρ := ρ) (QRM12.inCone sp (c.rows.get v)) y hD (hx x hxy.1)
    (QAGauge.afterZone L e) A o Wc ε us S φ (fun k => |x k - y k|) (Finset.mem_range.1 hj)

def ClockPrice (Ld : QPGeoFz.Ledg) (Pl : QPBXTCCert.Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) (o : QPBXTCCertP.OwnW) : Prop :=
  let ε := (F.P γ).ε
  ∀ W us Cφ : ℝ, 0 ≤ W → 0 < Cφ →
    (∃ (a : ℝ) (m : ℕ), 0 ≤ a ∧ W ≤ ε ^ (-a) ∧ 1024 + Cφ ≤ m ∧ m ≤ 200000 ∧
      a + 2 ≤ us - Ld.r / 512 * m / 2) →
    ClockInput Pl v o W ε us (QFEgNeed.phiDist (fun k => k.1.1) Cφ)
      (fun k => QPGeoFz.frameFz C dstar (Pl.kind v k) * (1 / 100))
end

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar

theorem clock_input (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam (F₀) γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T₀).fp γ)
    (hl : QULt.ClsStepB (T₀) (F₀) γ 0 4000)
    (ι : QPT2Cat.T2Class → QPT2Cat.KRow → FH.BirthRec → Prop) (C : I1BRun.Consts) (hbox : 2 ≤ C.Cbox)
    (dstar : ℝ) (Ld : QPGeoFz.Ledg) (hLd : QAGauge.Ranges Ld C dstar ((F₀).P γ).ε) :
    QAGauge.Box.Kept (F₀) γ cut fun L e n c =>
      let G := QAWide.geo (F₀) γ ι
      ∀ Pl : QPBXTCCert.Plan (T₀) (F₀) γ L e n c C dstar, QPBXTCCertP.AdmP G Pl →
        ∀ v o, QPBXTCCertP.OwnAt G Pl v o → ClockPrice Ld Pl v o := by
  intro L ω j i t hcap u hu hne keep hlt G Pl hP v o ho
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key (F₀) γ ω L j i
  let c := QPBXTCCert.recC (F₀) γ L ω j i pv keep u
  let h := c.rows.get v
  let sp := fun _ : ℕ => (0 : ℝ)
  let ρ := QPFRow.rowII (T₀) (F₀) γ L e c h
  have hh : h ∈ c.rows := List.get_mem _ _
  have ht := QAWide.allRec_clockPrice sp ι C hbox dstar P QUConst.qStar hγ cut hs hl Ld hLd
    L ω j i t hcap pv u hu hne keep Pl hP v o ho
  unfold ClockPrice
  intro ε Wc us Cφ hW hC hroom
  refine clock_of_test Pl v o sp rfl ?_ (ht Wc us Cφ hW hC hroom)
  intro x hx
  exact QFT2sKeyCGeo.locRunHypG_recC_F3gS P QUConst.qStar hγ hs hcap.1 i pv keep u h
      (hlt h hh).le hx.1 (QRGC.clsTestsIn_recC_F3g P QUConst.qStar hγ hcap.1 i pv keep u hx.1)

end QAAligned
