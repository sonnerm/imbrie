import imbrie.QUGSepCore
import imbrie.QPLRFin
import imbrie.PPDefs
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUGSepT1 · `GuardSep`/`BoxOK` discharged in `QPLR.T1Runs` up to the state fields (worker QUGSep)

Round QA against upstream; log `QU_GSEP_log.md`. Item 4 of `QP_LOCRUN_log.md` §6.

`QPLR.T1Runs` asks at every row witness, for the witness's completed run (history `H`) and for the local
run (history `decH r.1`), at every clock `k ≤ j`, RLV's `StepSt2` (record supports, `GuardSep` on the
completed and on the formal intermediate state, `∃ W, BoxOK`), and separately (A0) of the local history
(`hAL`). Here:

* the history fields of both `GuardSep`s (`disj`, `cellInj`) and `BoxOK` are **proved** at both runs from
  the witness's `AdmC` alone (`QUGSepHist`); the local history is not assumed admissible;
* `BoxOK` needs only a **margin** of the box families: every site within `2⌊G a_k⌋` of `K (k+1)` lies in
  `Km k` (`Margin`, field `margin`; the box families are existential in `T1Loc`, so this is a constraint
  on their choice, not a statement on the run);
* `hAL` is **proved** (the local records are records of `H`);
* what remains per clock is `StepRest`: `osup`, `psup` of the completed state, and the three state fields
  `asg`, `aop`, `pop` of `GuardSep` on the completed and on the formal intermediate state (`AsgSt`).

`T1RunsG` is `T1Runs` with `CClock.step` replaced by `StepRest`, `hAL` dropped and `margin` added;
`T1RunsG.toT1Runs`, `T1LocG`, `t1Loc_of_G`, `Remaining3LG`, `qaStatement_of_remaining3LG`.
Also: `coreUnits_runT` (the input `hd` of `QULocShell.lg_wf` at every clock of the witness's run,
from `QUGSepCore`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGSep

open ImbrieModel PP PX PX.PW PX.FH PX.RS QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. The state part of `GuardSep` and of `StepSt2` -/

/-- **The state fields of `QPRLV2.GuardSep`** at one intermediate state: the items assigned to each birth
`(C, B, S)` of the clock (with `B` meeting `Λ`) lie in `clip S`; atoms and pending records are supported
on their supports. Not vacuous (an atom booked across the guard of the birth it is assigned to violates
`asg`; a generic operator violates `aop`). -/
structure AsgSt (P : Params) (Z : GState L) (bs : List (Iv × Iv × Iv)) : Prop where
  asg : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QPGLoc.AsgIn P (clip L c.2.2) Z c.1 c.2.1
  aop : ∀ j, MFI.SupportedOn (I1RLDefs.aSupp Z j) (Z.st.atom j).op
  pop : ∀ q, MFI.SupportedOn (I1RLDefs.pSupp Z q) (Z.st.pend.entry q).op

/-- **What remains of `QPRLV2.StepSt2`** once the history fields and `BoxOK` are proved: the record
supports of the first state and the state fields of `GuardSep` on both states. -/
structure StepRest (P : Params) (Z Z' : GState L) (bs : List (Iv × Iv × Iv)) : Prop where
  osup : ∀ i, MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op
  psup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op
  st : AsgSt P Z bs
  st' : AsgSt P Z' bs

/-- **`StepSt2` from `StepRest`** at the births of clock `k` of a `SepList` with `B ⊆ S`, a register
whose stored cells are pairwise disjoint and contain the guards of clock `k`, guards of at most `g`
sites, and boxes with margin `2g`. -/
theorem stepSt2_of {P : Params} {Z Z' : GState L} {l : Hist} {k : ℕ} {x : CC} {K Kv : Finset (Fin L)}
    {g : ℕ} (hl : SepList l) (hBS : ∀ β ∈ l, β.B.Sub β.S)
    (hd : x.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hS : ∀ β ∈ l, β.k = k → β.S ∈ x.cells)
    (hlen : ∀ β ∈ l, β.k = k → β.S.len ≤ g) (hm : Margin K Kv g) (h : StepRest P Z Z' (l.trips k)) :
    QPRLV2.StepSt2 P P Z Z' (l.trips k) (l.trips k) x x K Kv := by
  refine ⟨h.osup, h.psup, guardSep_of hl hBS hd hS h.st.asg h.st.aop h.st.pop,
    guardSep_of hl hBS hd hS h.st'.asg h.st'.aop h.st'.pop, ⟨nbhd K g, boxOK_of_margin ?_ hm⟩⟩
  intro c hc
  obtain ⟨β, hβ, hk, rfl⟩ := mem_trips hc
  exact hlen β hβ hk

/-! ## 2. The clock hypotheses of one completed run, without the history fields -/

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (H : Hist)

/-- **`QPLR.CClock` with `step` replaced by `StepRest`** (register start `I1Geom.reg0`). -/
structure CClockG (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pass : QPLR.PassC par W (K k) (Km k) (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k)
    (QPLR.fZ W D Y0 I1Geom.reg0 H k)
  interC : I1RLRun.InterOK (FC.wPassC par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k))
  interF : I1RLRun.InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k))
  rest : StepRest W.P (FC.wPassC par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k))
    (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)) (H.trips k)

/-- **`QPLR.CRunC` with `CClockG`.** -/
structure CRunCG (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  mK : ∀ k, Km k ⊆ K k
  Km1 : ∀ k, K (k + 1) ⊆ Km k
  clock : ∀ k < N, CClockG par W D ω o Y0 H K Km k

end Run

/-- The guard length bound (A5) of clock `k`, `⌊G a_k⌋`. -/
def gk (par : RegParams) (k : ℕ) : ℕ := (FPar.ofReg par).gl ((FPar.ofReg par).a k)

/-- **`CRunC` from `CRunCG`**, given the history facts of the run's history `l` and the margin. -/
theorem CRunCG.toCRunC {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {l : Hist} {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : CRunCG par W D ω o Y0 l K Km N) (hl : SepList l)
    (hs : l.Pairwise (fun β β' => β.k ≤ β'.k)) (hBS : ∀ β ∈ l, β.B.Sub β.S)
    (hd : ∀ k < N,
      (fRegFrom (FPar.ofReg W.par).a CC.empty l (k + 1)).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hlen : ∀ β ∈ l, β.k < N → β.S.len ≤ gk W.par β.k)
    (hm : ∀ k < N, Margin (K (k + 1)) (Km k) (gk W.par k)) :
    QPLR.CRunC par W D ω o Y0 I1Geom.reg0 l K Km N := by
  refine ⟨h.mK, h.Km1, fun k hk => ⟨(h.clock k hk).pass, (h.clock k hk).interC,
    (h.clock k hk).interF, ?_⟩⟩
  exact stepSt2_of (g := gk W.par k) hl hBS (hd k hk)
    (fun β hβ hβk => guard_mem_cells _ hs hl hβ (by omega))
    (fun β hβ hβk => hβk ▸ hlen β hβ (by omega)) (hm k hk) (h.clock k hk).rest

/-! ## 3. The two runs of a Type I row witness -/

section Wit
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

theorem admG_wit (hW : RowWit F par' γ L e r ω H μ j) : I1Geom.Adm F.par H :=
  (GF.adm_of_admC hW.2.1).1

theorem glen_wit (hW : RowWit F par' γ L e r ω H μ j) {β : BirthRec} (hβ : β ∈ H) :
    β.S.len ≤ gk F.par β.k :=
  (hW.2.1.recs β hβ).glen

theorem mem_loc (hW : RowWit F par' γ L e r ω H μ j) {β : BirthRec} :
    β ∈ decH r.1 ↔ β ∈ H ∧ β.S.Meets (Qiv e) ∧ β.k < j + 1 := by
  rw [← hW.2.2.2.2.2.1]
  exact mem_decH_locKey

theorem sep_loc (hW : RowWit F par' γ L e r ω H μ j) : SepList (decH r.1) := by
  refine (sepList_of_adm (admG_wit hW)).sub ?_ fun β hβ => ((mem_loc hW).1 hβ).1
  rw [← hW.2.2.2.2.2.1]
  exact nodup_decH_locKey _ _ _

/-- **`T1Runs.hAL` is proved**: the local records are records of the witness's admissible history. -/
theorem hAL_wit (hW : RowWit F par' γ L e r ω H μ j) :
    ∀ x ∈ decH r.1, x.C.Sub x.B ∧ x.B.Sub x.S := by
  intro x hx
  have hxH := ((mem_loc hW).1 hx).1
  exact ⟨(hW.2.1.recs x hxH).CB, (hW.2.1.recs x hxH).BS⟩

/-- The witness's run: `CRunC` from `CRunCG` and the margin. -/
theorem crunC_wit {K Km : ℕ → Finset (Fin L)} (hW : RowWit F par' γ L e r ω H μ j)
    (h : CRunCG par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km (j + 1))
    (hm : ∀ k < j + 1, Margin (K (k + 1)) (Km k) (gk F.par k)) :
    QPLR.CRunC par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H K Km (j + 1) := by
  have hA := admG_wit hW
  exact h.toCRunC (sepList_of_adm hA) hA.1 (fun β hβ => (hA.2.2 β hβ).BS)
    (fun k _ => cells_disjoint_adm hA (k + 1)) (fun β hβ _ => glen_wit hW hβ) hm

/-- The local run: `CRunC` from `CRunCG` and the margin (no admissibility of the local history). -/
theorem crunC_loc {K Km : ℕ → Finset (Fin L)} (hW : RowWit F par' γ L e r ω H μ j)
    (h : CRunCG par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km (j + 1))
    (hm : ∀ k < j + 1, Margin (K (k + 1)) (Km k) (gk F.par k)) :
    QPLR.CRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
      I1Geom.reg0 (decH r.1) K Km (j + 1) := by
  have hA := admG_wit hW
  have hl := sep_loc hW
  have hs := decH_sorted r.1
  exact h.toCRunC hl hs (fun β hβ => (hA.2.2 β ((mem_loc hW).1 hβ).1).BS)
    (fun k hk => cells_pairwise_restrict (Q := Qiv e) (T := j + 1) (by omega) hA
      (sepList_of_adm hA) hs hl (fun β => mem_loc hW))
    (fun β hβ _ => glen_wit hW ((mem_loc hW).1 hβ).1) hm

/-- **The input `hd` of `QULocShell.lg_wf` along the witness's run** (every clock). -/
theorem coreUnits_runT (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    (I1WPrim.coreUnits (L := L) (runT F par' γ L ω μ H k).F (runT F par' γ L ω μ H k).gt).Pairwise
      (fun c c' => Disjoint c.1 c'.1) := by
  have hA := admG_wit hW
  exact coreUnits_disjoint (W := WT F par' γ ω) rfl hA hA.1 (sepList_of_adm hA)
    (fun β hβ => (hA.2.2 β hβ).BS) (fun _ h => h) k

end Wit

/-! ## 4. `T1Runs` without the history fields -/

/-- **`QPLR.T1Runs` with the history fields discharged**: `w`, `l` as `CRunCG` (the step's `GuardSep`
reduced to `StepRest`), `hAL` dropped (proved: `hAL_wit`), `iv`, `mid` as in `T1Runs`, and the margin
of the box families (`margin`; it replaces `∃ W, BoxOK`). Non-vacuity: every `StepRest` field is a
statement on actual states (supports, assignment inside the guards) that can fail; `margin` fails for
`Km = K` with nonempty `K ≠ Λ`. -/
structure T1RunsG (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCG par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (K L e j) (Km L e j) (j + 1)
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCG par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) (j + 1)
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
    QLRun.LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    QLRun.LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  margin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    Margin (K L e j (k + 1)) (Km L e j k) (gk F.par k)

theorem T1RunsG.toT1Runs {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (h : T1RunsG F par' γ K Km) :
    QPLR.T1Runs F par' γ K Km :=
  { w := fun L e r ω H μ j hW => crunC_wit hW (h.w L e r ω H μ j hW) (h.margin L e r ω H μ j hW)
    hAL := fun _ _ _ _ _ _ _ hW => hAL_wit hW
    l := fun L e r ω H μ j hW => crunC_loc hW (h.l L e r ω H μ j hW) (h.margin L e r ω H μ j hW)
    iv := h.iv
    mid := h.mid }

/-- **`QPLR.T1Loc` with `T1RunsG`.** -/
def T1LocG (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsG F par' γ K Km ∧ QPLR.PrinRest F par' γ (fun L e j => K L e j j) ∧ QPLR.GateRest F par' γ Km

theorem t1Loc_of_G {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} (h : T1LocG F par' γ) :
    QPLR.T1Loc F par' γ := by
  obtain ⟨K, Km, hr, hp, hg⟩ := h
  exact ⟨K, Km, hr.toT1Runs, hp, hg⟩

/-- **`QPLR.Remaining3L` with `t1loc` replaced by `T1LocG`.** -/
structure Remaining3LG (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q)
  t2loc : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPLR.T2Loc (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ
  iso : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPCI.Reg.IsoHyp (QXFinal3.F3 P q) γ
  t1locG : ∀ γ, (QXFinal3.F3 P q).InRange γ → T1LocG (QXFinal3.F3 P q) q.par1 γ
  meas : ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ
  dr : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LG.toRemaining3L {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3LG P q) :
    QPLR.Remaining3L P q :=
  ⟨h.S_pos, h.bx, h.t2loc, h.iso, fun γ hγ => t1Loc_of_G (h.t1locG γ hγ), h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LG`.** -/
theorem qaStatement_of_remaining3LG (P : DisorderLaw) {q : QXFinal3.Par} (h : Remaining3LG P q) :
    ImbrieModel.QAStatement P :=
  QPLR.qaStatement_of_remaining3L P h.toRemaining3L

end QUGSep
