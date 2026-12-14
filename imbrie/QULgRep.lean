import imbrie.QULgLoc
import imbrie.QULbF3
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2RL
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QLRun
import imbrie.QXFinal3

/-! # QULgRep · the Type II residual for QULb's REPAIRED guard separation (`GuardSepR`)

Round of 2026-12-07 19:00, worker QULg (item 3, `T2Loc`); log `QU_LG_log.md`.

`QULgF0.not_t2Loc_F0`: F0 refutes upstream's `QPLR.T2Loc` (conditionally on one actual capped shell),
and with it QULg's `T2LocL` (its class-run field `cls` is the same `CRunCG`). Worker QULb's repair
replaces `GuardSep` by `GuardSepR` relative to the value box `Km k` (`QULb.StepRestR`, `CClockGR`,
`TwoRunsGR`, `T2RunsGR`, `T2LocGR`, `T2LocR`, `t2_rl_F3R`, `Remaining3LSR`). F0 does not violate
`GuardSepR` (the failing birth's guard starts at `lo e ∉ Q`, so `asg` is not asked there, and the class
atom's booking `{lo e − 1, lo e, lo e + 1}` lies in `clip S ∪ (Km k)ᶜ` when `Km k ⊆ Q`).

Here the full-run reduction of `QULgFull` is carried to the repaired statements:

* `cRunCGR_full`: the full side of `QULb.TwoRunsGR` from the box conditions and ONE margin per clock;
* `T2RunsLR` (= `QULb.T2RunsGR` with the full side replaced by that margin), `T2RunsLR.toT2RunsGR`;
* `T2LocLR` (with QULg's `RowRestR`, `TestRestR`), `t2LocGR_of_LR`, `t2LocR_of_LR`, `T2LocLR.of`
  (the unrepaired `T2LocL` gives it), **`t2_rl_F3LR`** (`Remaining3.t2_rl`'s type);
* `Remaining3LgR` (with QULb's `T1LocWR` on the Type I side), **`qaStatement_of_remaining3LgR`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat QPT2RL QPT2Cover QPRLT2 QLRun

namespace QULg

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- **The full side of `QULb.TwoRunsGR`** from the box conditions and one margin per clock. -/
theorem cRunCGR_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {ω : Disorder}
    (hu : AJGood.UnitBox ω) (L j : ℕ) {Kf Kmf : ℕ → Finset (Fin L)} (hmK : ∀ k, Kmf k ⊆ Kf k)
    (hKm1 : ∀ k, Kf (k + 1) ⊆ Kmf k)
    (hcl : ∀ k < j + 1, QLShell.AllClos (Kmf k) (Kf k) (RF T F γ L ω j k).Y) :
    QULb.CRunCGR T.fp (wpar T F γ ω) (F.D L) ω 0 (Y0F T F γ L ω) (HF F γ L ω j) Kf Kmf (j + 1) :=
  QULb.CRunCGR.of (cRunCG_full h hϑ hτ hfp hu L j hmK hKm1 hcl)

/-- **`QULb.T2RunsGR` with the full run's clock conditions replaced by one margin per clock.** -/
structure T2RunsLR (T : T2Par) (F : RuleFam) (γ : ℝ)
    (K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c →
        QULb.CRunCGR T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          c.hist (K L ω j (key F γ ω L j i) c) (Km L ω j (key F γ ω L j i) c) (j + 1)
  closF : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QLShell.AllClos (Km L ω j (key F γ ω L j i) c k) (K L ω j (key F γ ω L j i) c k)
          (fullRun T F γ L ω j k).Y
  iv : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k ≤ j + 1,
        LocEq (K L ω j (key F γ ω L j i) c k)
          (QPLR.fZ (wpar T F γ ω) (F.D L) (Y0F T F γ L ω) I1Geom.reg0 (HF F γ L ω j) k)
          (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
            (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
              (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
            I1Geom.reg0 c.hist k)
  mid : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        LocEq (Km L ω j (key F γ ω L j i) c k)
          (I1JPass.gpassF (wpar T F γ ω).P
            (QPLR.fZ (wpar T F γ ω) (F.D L) (Y0F T F γ L ω) I1Geom.reg0 (HF F γ L ω j) k))
          (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
              (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
              I1Geom.reg0 c.hist k))
  margin : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QUGSep.Margin (K L ω j (key F γ ω L j i) c (k + 1)) (Km L ω j (key F γ ω L j i) c k)
          (QUGSep.gk F.par k)

/-- **`QULb.T2RunsGR` from `T2RunsLR`** (full side by `cRunCGR_full`). -/
theorem T2RunsLR.toT2RunsGR (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ)
    {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (H : T2RunsLR T F γ K Km) : QULb.T2RunsGR T F γ K Km := by
  refine ⟨fun L ω j i t hf c hc => ?_, H.margin⟩
  have hcl := H.cls L ω j i t hf c hc
  exact ⟨cRunCGR_full h hϑ hτ hfp hf.1 L j hcl.mK hcl.Km1 (H.closF L ω j i t hf c hc), hcl,
    H.iv L ω j i t hf c hc, H.mid L ω j i t hf c hc⟩

/-- `T2RunsL` (unrepaired) gives `T2RunsLR`. -/
theorem T2RunsLR.of {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (H : T2RunsL T F γ K Km) : T2RunsLR T F γ K Km :=
  ⟨fun L ω j i t hf c hc => QULb.CRunCGR.of (H.cls L ω j i t hf c hc), H.closF, H.iv, H.mid,
    H.margin⟩

/-- **The repaired Type II residual with the full side reduced** (`QULb.T2LocGR` with `T2RunsLR`,
`RowRestR`, `TestRestR`). -/
def T2LocLR (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L),
    T2RunsLR T F γ K Km ∧ RowRestR T F γ K ∧ TestRestR T F γ Km

theorem T2LocLR.of (h : T2LocL T F γ) : T2LocLR T F γ := by
  obtain ⟨K, Km, hr, hw, ht⟩ := h
  exact ⟨K, Km, T2RunsLR.of hr, hw, ht⟩

theorem t2LocGR_of_LR (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) (hL : T2LocLR T F γ) :
    QULb.T2LocGR T F γ := by
  obtain ⟨K, Km, hr, hw, ht⟩ := hL
  exact ⟨K, Km, hr.toT2RunsGR h hϑ hτ hfp, rowRest_of h hϑ hτ hw, testRest_of ht⟩

theorem t2LocR_of_LR (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) (hL : T2LocLR T F γ) :
    QULb.T2LocR T F γ := by
  obtain ⟨K, Km, hr, hw, ht⟩ := hL
  exact ⟨K, Km, (hr.toT2RunsGR h hϑ hτ hfp).toT2RunsR h, rowRest_of h hϑ hτ hw, testRest_of ht⟩

open QXFinal3 in
/-- **`Remaining3.t2_rl` at `F3` from the repaired, reduced residual.** -/
theorem t2_rl_F3LR (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T2LocLR (T3 P q) (F3 P q) γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ :=
  QULb.t2_rl_F3R P q fun γ hγ =>
    t2LocR_of_LR (QXFinal.legal_X _ hγ) (QPConstEx.T2of_ϑ_one _ _ _) (QPConstEx.τT_pos _) rfl (h γ hγ)

/-- **`QULb.Remaining3LSR` with `t2locG` replaced by `T2LocLR`.** -/
structure Remaining3LgR (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (QXFinal3.F3 P q).InRange γ →
    QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q)
  t2locLR : ∀ γ, (QXFinal3.F3 P q).InRange γ → T2LocLR (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ
  iso : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPCI.Reg.IsoHyp (QXFinal3.F3 P q) γ
  t1locW : ∀ γ, (QXFinal3.F3 P q).InRange γ → QULb.T1LocWR (QXFinal3.F3 P q) q.par1 γ
  meas : ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ
  dr : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LgR.toRemaining3LSR {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3LgR P q) :
    QULb.Remaining3LSR P q :=
  ⟨h.S_pos, h.bx, fun γ hγ => t2LocGR_of_LR (QXFinal.legal_X _ hγ) (QPConstEx.T2of_ϑ_one _ _ _)
    (QPConstEx.τT_pos _) rfl (h.t2locLR γ hγ), h.iso, h.t1locW, h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LgR`.** -/
theorem qaStatement_of_remaining3LgR (P : DisorderLaw) {q : QXFinal3.Par} (h : Remaining3LgR P q) :
    ImbrieModel.QAStatement P :=
  QULb.qaStatement_of_remaining3LSR P h.toRemaining3LSR

end QULg
