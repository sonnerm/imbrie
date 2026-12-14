import imbrie.QULbHist
import imbrie.PPDefs
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QUGSepHist
import imbrie.QUGSepT1
import imbrie.QUGSepF3
import imbrie.QUGSepT2
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QXFinal3

/-! # QULbF3 · the repaired residuals at `F3` with the witness's completed fields discharged (worker QULb)

Round of 2026-12-07 19:00, item 3, row `QULb`; log `QU_LB_log.md`.

Twins of `QUGSepF3` (witness's run: the completed state's fields from `QUGSep.stepRestC_runT`, only the
formal state's `AsgStR` left) and `QUGSepT2` (Type II at upstream's `QuC` sample, history fields from
`QPBX.adm_rHY`), with `GuardSepR` in place of `GuardSep`:

* `CClockFR`, `CRunCFR`, `cRunCGR_wit`; `T1RunsWR`, `T1RunsWR.toT1RunsGR`, `T1LocWR`;
* `TwoRunsGR`, `TwoRunsGR.toTwoRunsR`, `T2RunsGR`, `T2RunsGR.toT2RunsR`, `T2LocGR`;
* `Remaining3LSR` (both reductions), `Remaining3LSR.toRemaining3LR`,
  **`qaStatement_of_remaining3LSR`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULb

open ImbrieModel PP PX PX.PW PX.FH PX.RS QPRun QLRun
open QUGSep

variable {L : ℕ}

/-! ## 1. The witness's run: only the formal state's `AsgStR` left -/

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (H : Hist)

/-- **`CClockR` with `step` replaced by the formal state's `AsgStR` at `Km k`** (`QUGSep.CClockF`). -/
structure CClockFR (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pass : QPLR.PassC par W (K k) (Km k) (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k)
    (QPLR.fZ W D Y0 I1Geom.reg0 H k)
  interC : I1RLRun.InterOK (FC.wPassC par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k))
  interF : I1RLRun.InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k))
  st' : AsgStR W.P (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)) (H.trips k) (Km k)

/-- **`CRunCR` with `CClockFR`.** -/
structure CRunCFR (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  mK : ∀ k, Km k ⊆ K k
  Km1 : ∀ k, K (k + 1) ⊆ Km k
  clock : ∀ k < N, CClockFR par W D ω o Y0 H K Km k

end Run

theorem CRunCFR.of {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {H : Hist} {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : CRunCF par W D ω o Y0 H K Km N) : CRunCFR par W D ω o Y0 H K Km N :=
  ⟨h.mK, h.Km1, fun k hk => ⟨(h.clock k hk).pass, (h.clock k hk).interC, (h.clock k hk).interF,
    AsgStR.of (h.clock k hk).st' (Km k)⟩⟩

section Wit
open QPT1Def QPT1Price QPRLT1

/-- **The witness's run: `CRunCGR` from `CRunCFR`** (the completed state's fields from
`QUGSep.stepRestC_runT`, which proves `GuardSep`'s, hence `GuardSepR`'s, at every `Km k`). -/
theorem cRunCGR_wit {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : CRunCFR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km N) :
    CRunCGR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km N :=
  ⟨h.mK, h.Km1, fun k hk => ⟨(h.clock k hk).pass, (h.clock k hk).interC, (h.clock k hk).interF,
    StepRestR.ofC (stepRestC_runT hL hW k (h.clock k hk).interC.2) (h.clock k hk).st'⟩⟩

/-- **`T1RunsGR` with the witness's run as `CRunCFR`** (`QUGSep.T1RunsW` with `GuardSepR`). -/
structure T1RunsWR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCFR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (K L e j) (Km L e j) (j + 1)
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) (j + 1)
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
    LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  margin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    Margin (K L e j (k + 1)) (Km L e j k) (gk F.par k)

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}

theorem T1RunsWR.toT1RunsGR {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (h : T1RunsWR F par' γ K Km) :
    T1RunsGR F par' γ K Km :=
  ⟨fun L e r ω H μ j hW => cRunCGR_wit hL hW (h.w L e r ω H μ j hW), h.l, h.iv, h.mid, h.margin⟩

/-- **`T1LocR` with `T1RunsWR`** (what remains of the repaired Type I residual at a witness after
everything `QUGSep` proved). -/
def T1LocWR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsWR F par' γ K Km ∧ QPLR.PrinRest F par' γ (fun L e j => K L e j j) ∧ QPLR.GateRest F par' γ Km

end Wit

/-! ## 2. Type II (upstream's `QuC` sample) -/

/-- **`TwoRunsR` with both runs as `CRunCGR`** (`QUGSep.TwoRunsG` with `GuardSepR`). -/
structure TwoRunsGR (par : I1FRun.Params) (W W' : I1WRun.WPar) (D : Diag L) (ω ω' : Disorder) (o : ℤ)
    (Y0 Y0' : GState L) (H H' : Hist) (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  c : CRunCGR par W D ω o Y0 H K Km N
  c' : CRunCGR par W' D ω' o Y0' H' K Km N
  iv : ∀ k ≤ N, LocEq (K k) (QPLR.fZ W D Y0 I1Geom.reg0 H k) (QPLR.fZ W' D Y0' I1Geom.reg0 H' k)
  mid : ∀ k < N, LocEq (Km k) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k))
    (I1JPass.gpassF W'.P (QPLR.fZ W' D Y0' I1Geom.reg0 H' k))

/-- **`TwoRunsR` from `TwoRunsGR`** (`QUGSep.TwoRunsG.toTwoRuns`): the first history admissible, the
second an upward-closed sublist of it, both starts at PX clock `1`, the margin. -/
theorem TwoRunsGR.toTwoRunsR {par : I1FRun.Params} {W W' : I1WRun.WPar} {D : Diag L}
    {ω ω' : Disorder} {o : ℤ} {Y0 Y0' : GState L} {H H' : Hist} {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : TwoRunsGR par W W' D ω ω' o Y0 Y0' H H' K Km N) (hk : Y0.st.k = 1) (hk' : Y0'.st.k = 1)
    (hpar : W'.par = W.par) {g : ℕ → Iv → Iv} {hard : ℕ → Iv → Bool}
    (hA : FH.Adm (FPar.ofReg W.par) g hard CC.empty H)
    (hs' : H'.Pairwise (fun β β' => β.k ≤ β'.k)) (hn' : H'.Nodup) (hsub : ∀ β ∈ H', β ∈ H)
    (hup : ∀ r ∈ H', ∀ r' ∈ H, ∀ (t : ℕ), r'.k < t → r.S.Sub r'.S → r' ∈ H')
    (hm : ∀ k < N, Margin (K (k + 1)) (Km k) (gk W.par k)) :
    TwoRunsR par W W' D ω ω' o Y0 Y0' H H' K Km N := by
  have hG := (I1HistAdm.adm_of_FH hA).1
  have hl := sepList_of_adm hG
  have hl' : SepList H' := hl.sub hn' hsub
  have hAB : ∀ x ∈ H, x.C.Sub x.B ∧ x.B.Sub x.S := fun x hx => ⟨(hA.recs x hx).CB, (hA.recs x hx).BS⟩
  have hAB' : ∀ x ∈ H', x.C.Sub x.B ∧ x.B.Sub x.S := fun x hx => hAB x (hsub x hx)
  have hlen : ∀ β ∈ H, β.S.len ≤ gk W.par β.k := fun β hβ => (hA.recs β hβ).glen
  refine ⟨CRunR.ofC hk hG.1 hAB ?_, CRunR.ofC hk' hs' hAB' ?_, h.iv, h.mid⟩
  · exact h.c.toCRunCR hl hG.1 (fun β hβ => (hAB β hβ).2) (fun k _ => cells_disjoint_adm hG (k + 1))
      (fun β hβ _ => hlen β hβ) hm
  · have hd' : ∀ k < N, (fRegFrom (FPar.ofReg W'.par).a CC.empty H' (k + 1)).cells.Pairwise
        (fun c c' => ¬ c.Meets c') := by
      intro k _
      rw [hpar]
      exact cells_pairwise_up hG hs' hl' hsub (fun r hr r' hr' => hup r hr r' hr' (k + 1))
    have hlen' : ∀ β ∈ H', β.k < N → β.S.len ≤ gk W'.par β.k := by
      intro β hβ _
      rw [hpar]
      exact hlen β (hsub β hβ)
    have hm' : ∀ k < N, Margin (K (k + 1)) (Km k) (gk W'.par k) := by
      rw [hpar]
      exact hm
    exact h.c'.toCRunCR hl' hs' (fun β hβ => (hAB' β hβ).2) hd' hlen' hm'

section T2
open QPT2Cat QPT2Cover QPRLT2

/-- **`T2RunsR` with `TwoRunsGR`** and the margin (`QUGSep.T2RunsG` with `GuardSepR`). -/
structure T2RunsGR (T : T2Par) (F : RuleFam) (γ : ℝ)
    (K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  two : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c →
        TwoRunsGR T.fp (wpar T F γ ω) (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L) ω
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L))
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) c.hist
          (K L ω j (key F γ ω L j i) c) (Km L ω j (key F γ ω L j i) c) (j + 1)
  margin : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        Margin (K L ω j (key F γ ω L j i) c (k + 1)) (Km L ω j (key F γ ω L j i) c k) (gk F.par k)

variable {T : T2Par} {F : RuleFam} {γ : ℝ}
  {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}

theorem T2RunsGR.toT2RunsR {C θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) (h : T2RunsGR T F γ K Km) :
    T2RunsR T F γ K Km := by
  refine ⟨fun L ω j i t hf c hc => ?_⟩
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hG := (I1HistAdm.adm_of_FH hA).1
  have he : c.hist = (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j).restrict
      (QPT2Code.QIv (key F γ ω L j i)) := hc.1
  refine (h.two L ω j i t hf c hc).toTwoRunsR rfl rfl rfl hA ?_ ?_ ?_ ?_
    (h.margin L ω j i t hf c hc)
  · rw [he]
    exact hG.1.filter _
  · rw [he]
    exact hG.2.1.filter _
  · intro β hβ
    rw [he] at hβ
    exact List.mem_of_mem_filter hβ
  · rw [he]
    exact restrict_up _ _

/-- **`T2LocR` with `T2RunsGR`.** -/
def T2LocGR (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L),
    T2RunsGR T F γ K Km ∧ QPLR.RowRest T F γ K ∧ QPLR.TestRest T F γ Km

end T2

/-! ## 3. The remaining hypotheses with both reductions and the repair -/

section Fin
open QXFinal3

/-- **`QUGSep.Remaining3LS` with `GuardSepR`**: `t1locW : T1LocWR`, `t2locG : T2LocGR`. -/
structure Remaining3LSR (P : DisorderLaw) (q : Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  t2locG : ∀ γ, (F3 P q).InRange γ → T2LocGR (T3 P q) (F3 P q) γ
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  t1locW : ∀ γ, (F3 P q).InRange γ → T1LocWR (F3 P q) q.par1 γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LSR.toRemaining3LR {P : DisorderLaw} {q : Par} (h : Remaining3LSR P q) :
    Remaining3LR P q := by
  refine ⟨h.S_pos, h.bx, fun γ hγ => ?_, h.iso, fun γ hγ => ?_, h.meas, h.dr⟩
  · obtain ⟨K, Km, hr, hw, ht⟩ := h.t2locG γ hγ
    exact ⟨K, Km, hr.toT2RunsR (QXFinal.legal_X P.densityBound hγ), hw, ht⟩
  · obtain ⟨K, Km, hr, hp, hg⟩ := h.t1locW γ hγ
    exact ⟨K, Km, (hr.toT1RunsGR (QXFinal.legal_X P.densityBound hγ)).toT1RunsR, hp, hg⟩

/-- **`QAStatement P` from `Remaining3LSR`.** -/
theorem qaStatement_of_remaining3LSR (P : DisorderLaw) {q : Par} (h : Remaining3LSR P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3LR P h.toRemaining3LR

end Fin

end QULb
