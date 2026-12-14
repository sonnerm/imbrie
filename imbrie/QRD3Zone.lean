import imbrie.QRD3Gen
import imbrie.QUZiFilter
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QXFinal3
import imbrie.I1JPass
import imbrie.QUZfDefs
import imbrie.QULtBox

/-! # QRD3Zone · `ClsZone` from the per-clock zone hypotheses of the filtered class run

Log `imbrie/QR_D3_log.md` (round 2).

* `zone_of_clocks`: generic in the run (history, sample, mask, zero-filter, families): from the per-clock
  hypotheses `ClockZF` of the filtered completed run, `ClockF` of the formal run, and `GuardSepZ` of the two
  pass states, the zone bundle `ZInv` + `GuardSepZ` at `Km k` of `wPassC (runF k)` and of `gpassF (fZ k)` at
  every clock `k < N` (QUZi's `zc_runF`, `zc_pass`, `zf_run`; the starts are exact);
* the named per-clock Props `ClsClockZF`, `ClsClockF`, `ClsGSC`, `ClsGSF` (class instances) and
  **`clsZone_of_clocks`**: `ClsZone` from them. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset

namespace QRD3

open MBL ImbrieModel PX PX.PW PX.RS PX.FH I1OpStep I1OpRun I1WRun PX.FC
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QXFinal3
open I1JPass QUZ
open QULt (Z2 KT2 KmT2)

variable {L : ℕ}

section Gen
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (Y0 : GState L) (H : I1Hist.Hist)
  (fl : ℕ → GState L → GState L)

/-- **The zone bundle on the filtered completed run and the formal run, from the per-clock hypotheses.** -/
theorem zone_of_clocks (hϑ : par.ϑ = W.ϑ) (hfl : QPS6eRun.ZeroFilter fl)
    (h0 : PX.GF.StartS Y0) (hcell : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hk1 : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k))
    (K Km : ℕ → Finset (Fin L)) (N : ℕ)
    (hcZ : ∀ k < N, QUZi.ClockZF par W D ω 0 Y0 I1Geom.reg0 H fl K Km k)
    (hcF : ∀ k < N, QUZi.ClockF par W D ω 0 Y0 I1Geom.reg0 H K Km k)
    (hgC : ∀ k < N, QUSv.GuardSepZ W.P
      (wPassC par W (QPS6eIv.runF par W D ω 0 Y0 I1Geom.reg0 H fl k)) (birthsAt H k) (Km k))
    (hgF : ∀ k < N, QUSv.GuardSepZ W.P (gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k))
      (birthsAt H k) (Km k)) :
    ∀ k < N,
      (QUSv.ZInv (Km k) (wPassC par W (QPS6eIv.runF par W D ω 0 Y0 I1Geom.reg0 H fl k)).st ∧
        QUSv.GuardSepZ W.P (wPassC par W (QPS6eIv.runF par W D ω 0 Y0 I1Geom.reg0 H fl k)) (birthsAt H k)
          (Km k)) ∧
      (QUSv.ZInv (Km k) (gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)).st ∧
        QUSv.GuardSepZ W.P (gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)) (birthsAt H k) (Km k)) := by
  have hz0 : ZC (K 0) (QPS6eIv.runF par W D ω 0 Y0 I1Geom.reg0 H fl 0) :=
    QUZ.F.zc_wRunC_zero par W D ω 0 Y0 I1Geom.reg0 H h0 hcell rfl (K 0)
  have hZ := QUZi.zc_runF par W D ω 0 Y0 I1Geom.reg0 H fl hϑ hfl K Km N hz0 hcZ
  have hzf0 : QUZi.ZF (K 0) (QPLR.fZ W D Y0 I1Geom.reg0 H 0).st := by
    have hz := QUZ.F.zc_wRunC_zero par W D ω 0 Y0 I1Geom.reg0 H h0 hcell rfl (K 0)
    exact ⟨hz.s, hz.dg, hz.j5⟩
  have hF := QUZi.zf_run par W D ω 0 Y0 I1Geom.reg0 H hk1 hs K Km N hzf0 hcF
  intro k hk
  have hp := QUZ.zc_pass par W (hZ.1 k hk.le).cellInt (hcZ k hk).pm (hcZ k hk).bare (hcZ k hk).pass
    (hcZ k hk).gate
  exact ⟨⟨hp.s, hgC k hk⟩, ⟨(hF.2 k hk).s, hgF k hk⟩⟩

end Gen

/-! ## The named per-clock Props on the class runs -/

/-- **A per-clock property of the class run, asked at every capped shell, class and clock `k ≤ j`.** `Φ`
receives the sample, mask, history, the filter `flC` and the families `KT2`, `KmT2` at gate depth `gdB`. -/
def ClsAt (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ)
    (Φ : ∀ (L : ℕ), Disorder → (ℤ → Bool) → FH.Hist → (ℕ → GState L → GState L) →
      (ℕ → Finset (Fin L)) → (ℕ → Finset (Fin L)) → ℕ → Prop) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1,
      Φ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k

/-- **Named: `ClockZF` of the filtered class run at every clock** (component list: `pm`, `bare`, `pass`,
`gate`, `step`, `next`). -/
def ClsClockZF (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ClsAt T F γ r0 cp fun L ω' μ' H' fl K Km k =>
    QUZi.ClockZF T.fp (wpar T F γ ω') (F.D L) ω' 0
      (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' fl K Km k

/-- **Named: `ClockF` of the class formal run at every clock.** -/
def ClsClockF (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ClsAt T F γ r0 cp fun L ω' μ' H' _ K Km k =>
    QUZi.ClockF T.fp (wpar T F γ ω') (F.D L) ω' 0
      (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' K Km k

/-- **Named: `GuardSepZ` at `Km k` of the completed filtered pass state.** -/
def ClsGSC (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ClsAt T F γ r0 cp fun L ω' μ' H' fl _ Km k =>
    QUSv.GuardSepZ (wpar T F γ ω').P
      (wPassC T.fp (wpar T F γ ω') (QPS6eIv.R2F T F γ L ω' μ' H' fl k)) (birthsAt H' k) (Km k)

/-- **Named: `GuardSepZ` at `Km k` of the class formal pass state.** -/
def ClsGSF (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ClsAt T F γ r0 cp fun L ω' μ' H' _ _ Km k =>
    QUSv.GuardSepZ (wpar T F γ ω').P (gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)) (birthsAt H' k)
      (Km k)

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **Guards of the class history at clock `k` have at most `gk k` sites** (the full run's (A5) through
`QURLGate.mem_full_of_loc`). -/
theorem glen_cls (hγ : (F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) (k : ℕ)
    (τ : TIx L (birthsAt c.hist k)) : (I1VCompose.tS τ).len ≤ QUGSep.gk (F3 P q).par k := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hm : (birthsAt c.hist k).get τ.1 ∈ birthsAt c.hist k := List.get_mem _ _
  obtain ⟨β, hβ, hβk, he⟩ := QURLGate.mem_full_of_loc hc hm
  have hadm := (QULg.admC_full (T := T3 P q) hL hϑ hτ hf.1 L j).recs β hβ
  have hS : I1VCompose.tS τ = β.S := by
    unfold I1VCompose.tS
    rw [he]
  rw [hS, ← hβk]
  exact hadm.glen

/-- **`next` of `ClockZF` and `ClockF` on the class run**, at QULk's families (`gdB`): `K (k+1)` lies in the
zone after the step. -/
theorem next_cls (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) (k : ℕ) :
    KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c (k + 1) ⊆
      QUSv.zoneStep (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k) (birthsAt c.hist k) :=
  QUSv.box_sub_zoneStep (QULk.KT_succ_sub_KmT r0 _ _ _ L _ j k) (QULk.margin r0 _ _ _ L _ j k)
    (glen_cls P q hγ hf hc k)

/-- **`ClsZone` at `F3` from the four named per-clock Props.** -/
theorem clsZone_of_clocks (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hZ : ClsClockZF (T3 P q) (F3 P q) γ r0 cp) (hF : ClsClockF (T3 P q) (F3 P q) γ r0 cp)
    (hC : ClsGSC (T3 P q) (F3 P q) γ r0 cp) (hG : ClsGSF (T3 P q) (F3 P q) γ r0 cp) :
    ClsZone (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  have hs : c.hist.Pairwise (fun β β' => β.k ≤ β'.k) := by
    rw [he]
    exact QULt.restrict_sorted hA _
  have hS0 := QUSup.startS_fstartY_any (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
    ((F3 P q).n γ) (maskFn (Qu (key (F3 P q) γ ω L j i)) c) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 L
    ((F3 P q).plus L)
  exact zone_of_clocks (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
    ((F3 P q).D L) (ext (QuC (key (F3 P q) γ ω L j i)) ω)
    (FC.fstartY (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P ((F3 P q).n γ)
      (maskFn (Qu (key (F3 P q) γ ω L j i)) c) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 L ((F3 P q).plus L))
    c.hist (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) rfl
    (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) hS0 (fun c => ⟨_, Partition.single_cell c⟩) rfl hs _ _ (j + 1)
    (fun k' hk' => hZ L ω j i t hj hf c hc k' hk') (fun k' hk' => hF L ω j i t hj hf c hc k' hk')
    (fun k' hk' => hC L ω j i t hj hf c hc k' hk') (fun k' hk' => hG L ω j i t hj hf c hc k' hk') k hk

end F3

end QRD3

/-! ## Generic siblings at F3g Crec -/

namespace QRD3

open MBL ImbrieModel PX PX.PW PX.RS PX.FH I1OpStep I1OpRun I1WRun PX.FC
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QXFinal3
open I1JPass QUZ
open QULt (Z2 KT2 KmT2)

section QRD3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {L : ℕ} (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **Guards of the class history at clock `k` have at most `gk k` sites** (the full run's (A5) through
`QURLGate.mem_full_of_loc`). -/
theorem glen_clsg (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ)
    (τ : TIx L (birthsAt c.hist k)) : (I1VCompose.tS τ).len ≤ QUGSep.gk (F3g Crec P q).par k := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := (QPConstEx.T2ofg_ϑ_one Crec) P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hm : (birthsAt c.hist k).get τ.1 ∈ birthsAt c.hist k := List.get_mem _ _
  obtain ⟨β, hβ, hβk, he⟩ := QURLGate.mem_full_of_loc hc hm
  have hadm := (QULg.admC_full (T := T3 P q) hL hϑ hτ hf.1 L j).recs β hβ
  have hS : I1VCompose.tS τ = β.S := by
    unfold I1VCompose.tS
    rw [he]
  rw [hS, ← hβk]
  exact hadm.glen

/-- **`next` of `ClockZF` and `ClockF` on the class run**, at QULk's families (`gdB`): `K (k+1)` lies in the
zone after the step. -/
theorem next_clsg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ) :
    KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c (k + 1) ⊆
      QUSv.zoneStep (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k) (birthsAt c.hist k) :=
  QUSv.box_sub_zoneStep (QULk.KT_succ_sub_KmT r0 _ _ _ L _ j k) (QULk.margin r0 _ _ _ L _ j k)
    (glen_clsg P q hγ hf hc k)

/-- **`ClsZone` at `F3g Crec` from the four named per-clock Props.** -/
theorem clsZone_of_clocksg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    (hZ : ClsClockZF (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hF : ClsClockF (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hC : ClsGSC (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hG : ClsGSF (T3g Crec P q) (F3g Crec P q) γ r0 cp) :
    ClsZone (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have hs : c.hist.Pairwise (fun β β' => β.k ≤ β'.k) := by
    rw [he]
    exact QULt.restrict_sorted hA _
  have hS0 := QUSup.startS_fstartY_any (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
    ((F3g Crec P q).n γ) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L
    ((F3g Crec P q).plus L)
  exact zone_of_clocks (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
    ((F3g Crec P q).D L) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
    c.hist (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) rfl
    (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) hS0 (fun c => ⟨_, Partition.single_cell c⟩) rfl hs _ _ (j + 1)
    (fun k' hk' => hZ L ω j i t hj hf c hc k' hk') (fun k' hk' => hF L ω j i t hj hf c hc k' hk')
    (fun k' hk' => hC L ω j i t hj hf c hc k' hk') (fun k' hk' => hG L ω j i t hj hf c hc k' hk') k hk

end QRD3g

end QRD3
