import imbrie.QULeRep
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULeBB · `CClock.interC` on the witness's run; the witness's clock reduced to `pass` (worker QULe)

Round of 2026-12-07 19:00, item 3 (root locality), row `QULe`; log `QU_LE_log.md`.

`I1RLRun.InterOK` on the completed state after the pass is (P2) and `book ⊆ base` of the pending records.
(P2) is GF's roster invariant (`GF.runM_wRunC`, field `rosterZ.p2`). `book ⊆ base` is carried along every
completed run (and every formal run) by a short induction:

* at the canonical start every pending record has `book = base` (`pendBB_fstartY`: `I1ZDefs.precR`);
* the pass `FC.cpassC` (any primitives, any refusal) keeps it: old records unchanged, a residual has
  `book ⊆ base` (`I1MSupp.book_sub_base'`), every word record has `book = base` (`pendBB_cpassC`, through
  `QULocNF`'s normal form);
* the strong step rebooks book and base onto the new partition, and rebooking is monotone
  (`pendBB_out`, `PX.Partition.rebook_mono`).

Hence `interC_runT` (every clock of the witness's run, from `LegalRunHyp` and `RowWit`), and with
`QULe.interF_runT`, `QULe.st'_runT`: **`st'_wit`**, **`interF_wit`** (the witness's formal-state fields of
`CClockF` at every clock, no further hypothesis), and the witness's clock reduced to its field `pass` (`CClockF4`, `CRunCF4`,
`T1RunsW4`, `T1LocW4`, `Remaining3LW4`, **`qaStatement_of_remaining3LW4`**; on QULb's repaired route
`T1RunsWR4`, `T1LocWR4`, `Remaining3LSR4`, **`qaStatement_of_remaining3LSR4`**). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULe

open MBL ImbrieModel PX PX.PW PX.FH QPRun QLRun
open QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. `book ⊆ base` along the runs -/

/-- **Every pending record's booking lies in its base.** -/
def PendBB (X : State L) : Prop := ∀ q, (X.pend.entry q).book ⊆ (X.pend.entry q).base

/-- The canonical start: `book = base` for every pending record. -/
theorem pendBB_fstartY (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (L : ℕ) (plus : Config L) : PendBB (FC.fstartY P n μ ω o L plus).st :=
  fun _ => Finset.Subset.refl _

/-- **The completed pass keeps `PendBB`** (any primitives, any refusal predicate). -/
theorem pendBB_cpassC (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (h : PendBB Y.st) : PendBB (FC.cpassC P Y π lng).st := by
  intro x
  rw [QULocInv.bookC_pendE, QULocInv.baseC_pendE]
  generalize QULocNF.pendE P Y lng π x = n
  rcases n with ((q | i | w) | v)
  · exact h q
  · exact I1MSupp.book_sub_base' Y.st i.1
  · exact Finset.Subset.refl _
  · exact Finset.Subset.refl _

/-- **The strong step keeps `PendBB`**: book and base are rebooked onto the new partition. -/
theorem pendBB_out {Z : GState L} (g : GData Z) (h : PendBB Z.st) : PendBB g.outSt :=
  fun q => Z.st.part.rebook_mono g.part (h q.1)

/-- **`PendBB` at every clock of `wRunC`** from `PendBB` at the start. -/
theorem pendBB_wRunC {par : I1FRun.Params} {W : I1WRun.WPar} {D : RS.Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} (h0 : PendBB Y0.st) :
    ∀ j, PendBB (FC.wRunC par W D ω o Y0 F0 H j).Y.st
  | 0 => h0
  | j + 1 => pendBB_out _ (pendBB_cpassC W.P _ _ _ (pendBB_wRunC h0 j))

/-- **`CClock.interC` at a row witness, at every clock**: (P2) from GF's roster invariant, `book ⊆ base`
from `pendBB_wRunC`. -/
theorem interC_runT {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    I1RLRun.InterOK (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)) := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, -, hP, -⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  have hH := (GF.adm_of_admC hA).1
  have hs := GF.startM_fstartY hY 0 L (F.plus L)
  have hM := GF.runM_wRunC (par := par') (W := WT F par' γ ω) (D := F.D L) (ω := ω) (o := 0) hP hH hs k
  exact ⟨hM.rosterZ.p2, pendBB_cpassC _ _ _ _ (pendBB_wRunC (pendBB_fstartY _ _ _ _ _ _ _) k)⟩

/-- **`CClockF.st'` at a row witness, at every clock, with no further hypothesis.** -/
theorem st'_wit {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    QUGSep.AsgSt (WT F par' γ ω).P
      (I1JPass.gpassF (WT F par' γ ω).P (QPLR.fZ (WT F par' γ ω) (F.D L)
        (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)) (H.trips k) :=
  st'_runT hL hW k (interC_runT hL hW k).2

/-- **`CClockF.interF` at a row witness, at every clock, with no further hypothesis.** -/
theorem interF_wit {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    I1RLRun.InterOK (I1JPass.gpassF (WT F par' γ ω).P (QPLR.fZ (WT F par' γ ω) (F.D L)
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)) :=
  interF_runT hL hW k (interC_runT hL hW k)

/-! ## 2. The witness's clock reduced to `pass` -/

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : RS.Diag L) (ω : Disorder) (o : ℤ)
  (Y0 : GState L) (H : Hist)

/-- **`QUGSepF3.CClockF` with only `pass` left** (`interC`, `interF`, `st'` discharged at the row
witnesses). -/
structure CClockF4 (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pass : QPLR.PassC par W (K k) (Km k) (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k)
    (QPLR.fZ W D Y0 I1Geom.reg0 H k)

structure CRunCF4 (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  mK : ∀ k, Km k ⊆ K k
  Km1 : ∀ k, K (k + 1) ⊆ Km k
  clock : ∀ k < N, CClockF4 par W D ω o Y0 H K Km k

end Run

theorem cRunCF3_wit {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : CRunCF4 par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km N) :
    CRunCF3 par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km N :=
  ⟨h.mK, h.Km1, fun k hk => ⟨(h.clock k hk).pass, interC_runT hL hW k⟩⟩

/-- **`T1RunsW3` with the witness's run as `CRunCF4`.** -/
structure T1RunsW4 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCF4 par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (K L e j) (Km L e j) (j + 1)
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    QUGSep.CRunCG par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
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
    QUGSep.Margin (K L e j (k + 1)) (Km L e j k) (QUGSep.gk F.par k)

theorem T1RunsW4.toT1RunsW3 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (h : T1RunsW4 F par' γ K Km) :
    T1RunsW3 F par' γ K Km :=
  ⟨fun L e r ω H μ j hW => cRunCF3_wit hL hW (h.w L e r ω H μ j hW), h.l, h.iv, h.mid, h.margin⟩

def T1LocW4 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsW4 F par' γ K Km ∧ QPLR.PrinRest F par' γ (fun L e j => K L e j j) ∧ QPLR.GateRest F par' γ Km

/-- **`Remaining3LW3` with `t1locW3` replaced by `T1LocW4`.** -/
structure Remaining3LW4 (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (QXFinal3.F3 P q).InRange γ →
    QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q)
  t2loc : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPLR.T2Loc (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ
  iso : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPCI.Reg.IsoHyp (QXFinal3.F3 P q) γ
  t1locW4 : ∀ γ, (QXFinal3.F3 P q).InRange γ → T1LocW4 (QXFinal3.F3 P q) q.par1 γ
  meas : ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ
  dr : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LW4.toRemaining3LW3 {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3LW4 P q) :
    Remaining3LW3 P q := by
  refine ⟨h.S_pos, h.bx, h.t2loc, h.iso, fun γ hγ => ?_, h.meas, h.dr⟩
  obtain ⟨K, Km, hr, hp, hg⟩ := h.t1locW4 γ hγ
  exact ⟨K, Km, hr.toT1RunsW3 (QXFinal.legal_X P.densityBound hγ), hp, hg⟩

/-- **`QAStatement P` from `Remaining3LW4`** (the witness's clock reduced to `pass`). -/
theorem qaStatement_of_remaining3LW4 (P : DisorderLaw) {q : QXFinal3.Par} (h : Remaining3LW4 P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3LW3 P h.toRemaining3LW3

/-! ## 3. On QULb's repaired route -/

/-- **`QULb.T1RunsWR` with the witness's run as `CRunCF4`.** -/
structure T1RunsWR4 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCF4 par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (K L e j) (Km L e j) (j + 1)
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    QULb.CRunCGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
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
    QUGSep.Margin (K L e j (k + 1)) (Km L e j k) (QUGSep.gk F.par k)

theorem T1RunsWR4.toT1RunsWR3 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (h : T1RunsWR4 F par' γ K Km) :
    T1RunsWR3 F par' γ K Km :=
  ⟨fun L e r ω H μ j hW => cRunCF3_wit hL hW (h.w L e r ω H μ j hW), h.l, h.iv, h.mid, h.margin⟩

def T1LocWR4 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsWR4 F par' γ K Km ∧ QPLR.PrinRest F par' γ (fun L e j => K L e j j) ∧ QPLR.GateRest F par' γ Km

/-- **`QULb.Remaining3LSR` with the witness's clock reduced to `pass`.** -/
structure Remaining3LSR4 (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (QXFinal3.F3 P q).InRange γ →
    QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q)
  t2locG : ∀ γ, (QXFinal3.F3 P q).InRange γ → QULb.T2LocGR (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ
  iso : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPCI.Reg.IsoHyp (QXFinal3.F3 P q) γ
  t1locW4 : ∀ γ, (QXFinal3.F3 P q).InRange γ → T1LocWR4 (QXFinal3.F3 P q) q.par1 γ
  meas : ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ
  dr : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LSR4.toRemaining3LSR3 {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3LSR4 P q) :
    Remaining3LSR3 P q := by
  refine ⟨h.S_pos, h.bx, h.t2locG, h.iso, fun γ hγ => ?_, h.meas, h.dr⟩
  obtain ⟨K, Km, hr, hp, hg⟩ := h.t1locW4 γ hγ
  exact ⟨K, Km, hr.toT1RunsWR3 (QXFinal.legal_X P.densityBound hγ), hp, hg⟩

/-- **`QAStatement P` from `Remaining3LSR4`** (QULb's repaired route, the witness's clock reduced to
`pass`). -/
theorem qaStatement_of_remaining3LSR4 (P : DisorderLaw) {q : QXFinal3.Par} (h : Remaining3LSR4 P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3LSR3 P h.toRemaining3LSR3

end QULe
