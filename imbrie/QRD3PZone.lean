import imbrie.QRD3PCls
import imbrie.I1JPass
import imbrie.QPRun
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QUZfDefs
import imbrie.QUZp1Out
import imbrie.QULtIv
import imbrie.QRD3Zone
import imbrie.QRD3Gen

/-! # QRD3PZone · the collar-independent components of `ClsZone`; `clsZone_of_rest`

Log `imbrie/QR_D3P_log.md`. `QRD3.ClsClockZF` / `QRD3.ClsClockF` (QRD3Zone) are split into the components proved
here (`ClockZF.pm`, `.bare`, `.pass`, `.next`; `ClockF.fm`, `.pass`, `.next`) and the named residual Props
`ClsGate`, `ClsStepC` (`ClockZF.gate`, `.step`), `ClsStepFm` (`ClockF.step`); with `ClsGSC`, `ClsGSF` (`gs`) these
are `ClsRest`. **`clsZone_of_rest`**: `ClsZone` from `ClsRest` alone (and the pass zone at `c_p < 833`, see
`ClsPassRes`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRD3P

open MBL ImbrieModel PX PX.RS PX.FC I1JPass QPRun I1OpRun
  I1WRun QPConstEx QXFinal3 QPT2Cat QPT2Cover QPT2Code QUZ
open QULt (Z2)
open QRD3 (ClsAt ClsGSC ClsGSF ClsClockZF ClsClockF ClsZone)

/-! ## 1. The residual Props -/

/-- **Residual `ClockZF.gate`**: gate one at the records booked in `Km k` on the filtered class run. -/
def ClsGate (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ClsAt T F γ r0 cp fun L ω' μ' H' fl _ Km k =>
    GateOne (Km k) (QPS6eIv.runF T.fp (wpar T F γ ω') (F.D L) ω' 0
      (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' fl k)

/-- **Residual `ClockZF.step`**: `StepZ` at the filtered pass state `zS k`. -/
def ClsStepC (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ClsAt T F γ r0 cp fun L ω' μ' H' fl _ Km k =>
    StepZ (wpar T F γ ω').P (cfg (wpar T F γ ω').par
      (QPS6eIv.runF T.fp (wpar T F γ ω') (F.D L) ω' 0
        (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' fl k).Y.st.k) (Km k)
      (QPS6eIv.zS T.fp (wpar T F γ ω') (F.D L) ω' 0
        (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' fl k)
      (QPS6eIv.runF T.fp (wpar T F γ ω') (F.D L) ω' 0
        (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' fl k).F (birthsAt H' k)

/-- **Residual `ClockF.step`**: `StepZ` at the class formal pass state. -/
def ClsStepFm (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ClsAt T F γ r0 cp fun L ω' μ' H' _ _ Km k =>
    StepZ (wpar T F γ ω').P (cfg (wpar T F γ ω').par
      (wRunC T.fp (wpar T F γ ω') (F.D L) ω' 0
        (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' k).Y.st.k) (Km k)
      (gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))
      (wRunC T.fp (wpar T F γ ω') (F.D L) ω' 0
        (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' k).F (birthsAt H' k)

/-- **The residuals of `ClsZone`, collar-dependent**: gate, the two steps, the two `GuardSepZ`. -/
def ClsRest (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ClsGate T F γ r0 cp ∧ ClsStepC T F γ r0 cp ∧ ClsStepFm T F γ r0 cp ∧ ClsGSC T F γ r0 cp ∧
    ClsGSF T F γ r0 cp

/-- **The pass zones of both class runs** (`ClockZF.pass`, `ClockF.pass`): proved at `833 ≤ c_p`
(`clsPass_of_cp`); at `762 ≤ c_p < 833` the overhang `833 a_{k+1}` of the families exceeds the margin
`c_p a_{k+1}` and this Prop is the missing fact. -/
def ClsPassRes (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ClsAt T F γ r0 cp fun L ω' μ' H' fl K Km k =>
    Km k ⊆ zonePassR (wpar T F γ ω').P
      (cellInt (K k) (QPS6eIv.runF T.fp (wpar T F γ ω') (F.D L) ω' 0
        (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' fl k).Y.st)
      (QPS6eIv.runF T.fp (wpar T F γ ω') (F.D L) ω' 0
        (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' fl k).Y ∧
    Km k ⊆ zonePassR (wpar T F γ ω').P (cellInt (K k) (Z2 T F γ L ω' μ' H' k).st) (Z2 T F γ L ω' μ' H' k)

variable {L : ℕ}

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **The pass zones of both class runs at `833 ≤ c_p`** (any `r0`). -/
theorem clsPass_of_cp (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) :
    ClsPassRes (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  have hfl : QPS6eRun.ZeroFilter (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) :=
    QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)
  have hf' := QUZi.famZ_F3 P q QULq.gdB hcp L (key (F3 P q) γ ω L j i) j (r0 := r0)
    (Dr := fun k => 348 * aT (k + 1)) (fun _ => le_rfl)
  rw [he]
  exact ⟨passZ_cls P q hL hA _ _ _ hfl hf' k, passF_cls P q hL hA _ _ _ hf' k⟩

/-- **`ClockZF` of the filtered class run from the residuals** `ClsGate`, `ClsStepC` and the pass zone. -/
theorem clsClockZF_of (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hpass : ClsPassRes (T3 P q) (F3 P q) γ r0 cp)
    (hgate : ClsGate (T3 P q) (F3 P q) γ r0 cp) (hstep : ClsStepC (T3 P q) (F3 P q) γ r0 cp) :
    ClsClockZF (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  have hfl : QPS6eRun.ZeroFilter (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) :=
    QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)
  have hL0 : 0 < L := ((St (F3 P q) γ ω L j).ord.entry i).anchor.pos
  have hp := hpass L ω j i t hj hf c hc k hk
  have hg := hgate L ω j i t hj hf c hc k hk
  have hs := hstep L ω j i t hj hf c hc k hk
  have hn := QRD3.next_cls P q hγ (cp := cp) (r0 := r0) hf hc k
  rw [he] at hp hg hs hn ⊢
  exact ⟨passMeta_cls P q hL hA _ _ _ hfl hL0 k _, (bareF_cls _ _ _ _ _ _ hfl k).1, hp.1, hg, hs, hn⟩

/-- **`ClockF` of the class formal run from the residual `ClsStepFm` and the pass zone.** -/
theorem clsClockF_of (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hpass : ClsPassRes (T3 P q) (F3 P q) γ r0 cp)
    (hstep : ClsStepFm (T3 P q) (F3 P q) γ r0 cp) : ClsClockF (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  have hL0 : 0 < L := ((St (F3 P q) γ ω L j).ord.entry i).anchor.pos
  have hp := hpass L ω j i t hj hf c hc k hk
  have hs := hstep L ω j i t hj hf c hc k hk
  have hn := QRD3.next_cls P q hγ (cp := cp) (r0 := r0) hf hc k
  rw [he] at hp hs hn ⊢
  exact ⟨formalMeta_Z2 P q hL hA _ _ _ hL0 k _, hp.2, hs, hn⟩

/-- **`ClsZone` at `F3` from the collar-dependent residuals `ClsRest` alone** (`762 ≤ c_p ≤ 4000`,
`r0 ≤ 481` are not used here; `c_p ≥ 833` or the pass-zone residual `ClsPassRes`). -/
theorem clsZone_of_rest (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hpass : cp < 833 → ClsPassRes (T3 P q) (F3 P q) γ r0 cp)
    (hr : ClsRest (T3 P q) (F3 P q) γ r0 cp) : ClsZone (T3 P q) (F3 P q) γ r0 cp := by
  have hp : ClsPassRes (T3 P q) (F3 P q) γ r0 cp := by
    by_cases h : cp < 833
    · exact hpass h
    · exact clsPass_of_cp P q hγ (by omega)
  exact QRD3.clsZone_of_clocks P q hγ (clsClockZF_of P q hγ hp hr.1 hr.2.1)
    (clsClockF_of P q hγ hp hr.2.2.1) hr.2.2.2.1 hr.2.2.2.2

end F3

end QRD3P

/-! ## Generic siblings at F3g Crec -/

open scoped Classical
namespace QRD3P
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX QXFinal3 QPT2Cover QPT2Code QPConstEx
variable {L : ℕ}
section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}
/-- Generic sibling at `F3g Crec` of `clsPass_of_cp`. -/
theorem clsPass_of_cpg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) :
    ClsPassRes (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have hfl : QPS6eRun.ZeroFilter (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) :=
    QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)
  have hf' := QUZi.famZ_F3g (Crec := Crec) P q QULq.gdB hcp L (key (F3g Crec P q) γ ω L j i) j (r0 := r0)
    (Dr := fun k => 348 * aT (k + 1)) (fun _ => le_rfl)
  rw [he]
  exact ⟨passZ_clsg P q hL hA _ _ _ hfl hf' k, passF_clsg P q hL hA _ _ _ hf' k⟩

end F3

end QRD3P

