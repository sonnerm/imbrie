import imbrie.QULbFin
import imbrie.QUGSepT2
import imbrie.PPDefs
import imbrie.QPRun
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QUGSepHist
import imbrie.QUGSepT1
import imbrie.QUGSepWit
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULbHist · `GuardSepR`/`BoxOK` reduced to the state fields, along both Type I runs (worker QULb)

Round of 2026-12-07 19:00, item 3, row `QULb`; log `QU_LB_log.md`.

The history fields of `GuardSepR` (`disj`, `cellInj`) and `BoxOK` are those of `QPRLV2.GuardSep`, and
`QUGSep` proved them on both runs from the witness's admissibility alone; they are reused here verbatim
(`QUGSep.disj_of_sep`, `QUGSep.cellInj_of`, `QUGSep.boxOK_of_margin`, the register lemmas). What remains
per clock is the state part of `GuardSepR`:

* `AsgStR P Z bs V`: `asg` at births whose guard lies in `V`, `out` at every birth, `aop`, `pop`
  (`AsgStR.of : QUGSep.AsgSt → AsgStR`);
* `StepRestR`: `osup`, `psup` and `AsgStR` on both states (`StepRestR.of`, `StepRestR.ofC`).

Contents: `guardSepR_of`, `stepSt2R_of`; `CClockGR`, `CRunCGR`, `CRunCGR.of`, `CRunCGR.toCRunCR`;
`crunCR_wit`, `crunCR_loc`; `T1RunsGR`, `T1RunsGR.toT1RunsR`;
RLV's step between the two formal runs: `stepSt2R_two`, `stepSt2R_rlvT1`, `stepSt2R_rlvAdm`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULb

open ImbrieModel PP PX PX.PW PX.FH PX.RS QPRun I1RLDefs QLRun
open QUGSep

variable {L : ℕ}

/-! ## 1. The state part of `GuardSepR` and of `StepSt2R` -/

/-- **The state fields of `GuardSepR`** at one intermediate state, relative to the value box `V`. Not
vacuous for `V ≠ ∅` (an assigned atom booked on a site of `V` outside the guard violates `out`). -/
structure AsgStR (P : Params) (Z : GState L) (bs : List (Iv × Iv × Iv)) (V : Finset (Fin L)) : Prop where
  asg : ∀ c ∈ bs, (clip L c.2.1).Nonempty → clip L c.2.2 ⊆ V →
    QPGLoc.AsgIn P (clip L c.2.2) Z c.1 c.2.1
  out : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QPGLoc.AsgIn P (clip L c.2.2 ∪ Vᶜ) Z c.1 c.2.1
  aop : ∀ j, MFI.SupportedOn (aSupp Z j) (Z.st.atom j).op
  pop : ∀ q, MFI.SupportedOn (pSupp Z q) (Z.st.pend.entry q).op

theorem AsgStR.of {P : Params} {Z : GState L} {bs : List (Iv × Iv × Iv)} (h : AsgSt P Z bs)
    (V : Finset (Fin L)) : AsgStR P Z bs V :=
  ⟨fun c hc hB _ => h.asg c hc hB,
    fun c hc hB => QPRLV2.AsgIn.mono (h.asg c hc hB) Finset.subset_union_left, h.aop, h.pop⟩

/-- **What remains of `StepSt2R`** once the history fields and `BoxOK` are proved. -/
structure StepRestR (P : Params) (Z Z' : GState L) (bs : List (Iv × Iv × Iv)) (V : Finset (Fin L)) :
    Prop where
  osup : ∀ i, MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op
  psup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op
  st : AsgStR P Z bs V
  st' : AsgStR P Z' bs V

theorem StepRestR.of {P : Params} {Z Z' : GState L} {bs : List (Iv × Iv × Iv)} (h : StepRest P Z Z' bs)
    (V : Finset (Fin L)) : StepRestR P Z Z' bs V :=
  ⟨h.osup, h.psup, AsgStR.of h.st V, AsgStR.of h.st' V⟩

theorem StepRestR.ofC {P : Params} {Z Z' : GState L} {bs : List (Iv × Iv × Iv)} {V : Finset (Fin L)}
    (h : StepRestC P Z bs) (h' : AsgStR P Z' bs V) : StepRestR P Z Z' bs V :=
  ⟨h.osup, h.psup, AsgStR.of h.st V, h'⟩

/-- **`GuardSepR` from its state fields** at the births of clock `k` of a `SepList` with `B ⊆ S`, given a
register after the step whose stored cells are pairwise disjoint and contain the guards of clock `k`
(`QUGSep.guardSep_of`). -/
theorem guardSepR_of {P : Params} {Z : GState L} {l : Hist} {k : ℕ} {x : CC} {V : Finset (Fin L)}
    (hl : SepList l) (hBS : ∀ β ∈ l, β.B.Sub β.S)
    (hd : x.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hS : ∀ β ∈ l, β.k = k → β.S ∈ x.cells) (st : AsgStR P Z (l.trips k) V) :
    GuardSepR P Z (l.trips k) x V := by
  have hq : ∀ τ : OTIdx (L := L) (l.trips k), ∃ β ∈ l, β.k = k ∧ (l.trips k).get τ.1 = β.trip :=
    fun τ => mem_trips (List.get_mem _ _)
  refine ⟨st.asg, st.out, st.aop, st.pop, disj_of_sep hl k,
    cellInj_of hd (fun τ => ?_) (fun τ => ?_) (disj_of_sep hl k)⟩
  · obtain ⟨β, hβ, hk, he⟩ := hq τ
    rw [he]
    exact hS β hβ hk
  · obtain ⟨β, hβ, -, he⟩ := hq τ
    rw [he]
    exact hBS β hβ

/-- **`StepSt2R` from `StepRestR`**, guards of at most `g` sites and boxes with margin `2g`
(`QUGSep.stepSt2_of`). -/
theorem stepSt2R_of {P : Params} {Z Z' : GState L} {l : Hist} {k : ℕ} {x : CC} {K Kv : Finset (Fin L)}
    {g : ℕ} (hl : SepList l) (hBS : ∀ β ∈ l, β.B.Sub β.S)
    (hd : x.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hS : ∀ β ∈ l, β.k = k → β.S ∈ x.cells)
    (hlen : ∀ β ∈ l, β.k = k → β.S.len ≤ g) (hm : Margin K Kv g) (h : StepRestR P Z Z' (l.trips k) Kv) :
    StepSt2R P P Z Z' (l.trips k) (l.trips k) x x K Kv := by
  refine ⟨h.osup, h.psup, guardSepR_of hl hBS hd hS h.st, guardSepR_of hl hBS hd hS h.st',
    ⟨nbhd K g, boxOK_of_margin ?_ hm⟩⟩
  intro c hc
  obtain ⟨β, hβ, hk, rfl⟩ := mem_trips hc
  exact hlen β hβ hk

/-! ## 2. The clock hypotheses of one completed run, without the history fields -/

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (H : Hist)

/-- **`CClockR` with `step` replaced by `StepRestR` at `Km k`** (register start `I1Geom.reg0`). -/
structure CClockGR (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pass : QPLR.PassC par W (K k) (Km k) (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k)
    (QPLR.fZ W D Y0 I1Geom.reg0 H k)
  interC : I1RLRun.InterOK (FC.wPassC par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k))
  interF : I1RLRun.InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k))
  rest : StepRestR W.P (FC.wPassC par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k))
    (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)) (H.trips k) (Km k)

/-- **`CRunCR` with `CClockGR`.** -/
structure CRunCGR (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  mK : ∀ k, Km k ⊆ K k
  Km1 : ∀ k, K (k + 1) ⊆ Km k
  clock : ∀ k < N, CClockGR par W D ω o Y0 H K Km k

end Run

/-- `QUGSep.CRunCG` gives `CRunCGR`. -/
theorem CRunCGR.of {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {l : Hist} {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : CRunCG par W D ω o Y0 l K Km N) : CRunCGR par W D ω o Y0 l K Km N :=
  ⟨h.mK, h.Km1, fun k hk => ⟨(h.clock k hk).pass, (h.clock k hk).interC, (h.clock k hk).interF,
    StepRestR.of (h.clock k hk).rest (Km k)⟩⟩

/-- **`CRunCR` from `CRunCGR`**, given the history facts of the run's history `l` and the margin
(`QUGSep.CRunCG.toCRunC`). -/
theorem CRunCGR.toCRunCR {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {l : Hist} {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : CRunCGR par W D ω o Y0 l K Km N) (hl : SepList l)
    (hs : l.Pairwise (fun β β' => β.k ≤ β'.k)) (hBS : ∀ β ∈ l, β.B.Sub β.S)
    (hd : ∀ k < N,
      (fRegFrom (FPar.ofReg W.par).a CC.empty l (k + 1)).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hlen : ∀ β ∈ l, β.k < N → β.S.len ≤ gk W.par β.k)
    (hm : ∀ k < N, Margin (K (k + 1)) (Km k) (gk W.par k)) :
    CRunCR par W D ω o Y0 I1Geom.reg0 l K Km N := by
  refine ⟨h.mK, h.Km1, fun k hk => ⟨(h.clock k hk).pass, (h.clock k hk).interC,
    (h.clock k hk).interF, ?_⟩⟩
  exact stepSt2R_of (g := gk W.par k) hl hBS (hd k hk)
    (fun β hβ hβk => guard_mem_cells _ hs hl hβ (by omega))
    (fun β hβ hβk => hβk ▸ hlen β hβ (by omega)) (hm k hk) (h.clock k hk).rest

/-! ## 3. The two runs of a Type I row witness -/

section Wit
open QPT1Def QPT1Price QPRLT1
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- The witness's run: `CRunCR` from `CRunCGR` and the margin (`QUGSep.crunC_wit`). -/
theorem crunCR_wit {K Km : ℕ → Finset (Fin L)} (hW : RowWit F par' γ L e r ω H μ j)
    (h : CRunCGR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km (j + 1))
    (hm : ∀ k < j + 1, Margin (K (k + 1)) (Km k) (gk F.par k)) :
    CRunCR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H K Km (j + 1) := by
  have hA := admG_wit hW
  exact h.toCRunCR (sepList_of_adm hA) hA.1 (fun β hβ => (hA.2.2 β hβ).BS)
    (fun k _ => cells_disjoint_adm hA (k + 1)) (fun β hβ _ => glen_wit hW hβ) hm

/-- The local run: `CRunCR` from `CRunCGR` and the margin, no admissibility of the local history
(`QUGSep.crunC_loc`). -/
theorem crunCR_loc {K Km : ℕ → Finset (Fin L)} (hW : RowWit F par' γ L e r ω H μ j)
    (h : CRunCGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km (j + 1))
    (hm : ∀ k < j + 1, Margin (K (k + 1)) (Km k) (gk F.par k)) :
    CRunCR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
      I1Geom.reg0 (decH r.1) K Km (j + 1) := by
  have hA := admG_wit hW
  have hl := sep_loc hW
  have hs := decH_sorted r.1
  exact h.toCRunCR hl hs (fun β hβ => (hA.2.2 β ((mem_loc hW).1 hβ).1).BS)
    (fun k hk => cells_pairwise_restrict (Q := Qiv e) (T := j + 1) (by omega) hA
      (sepList_of_adm hA) hs hl (fun β => mem_loc hW))
    (fun β hβ _ => glen_wit hW ((mem_loc hW).1 hβ).1) hm

end Wit

section T1
open QPT1Def QPRLT1

/-- **`T1RunsR` with the history fields discharged** (`QUGSep.T1RunsG` with `GuardSepR`): `w`, `l` as
`CRunCGR`, `hAL` dropped (proved: `QUGSep.hAL_wit`), `iv`, `mid`, and the `margin` of the box families. -/
structure T1RunsGR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunCGR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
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

theorem T1RunsGR.toT1RunsR (h : T1RunsGR F par' γ K Km) : T1RunsR F par' γ K Km :=
  { w := fun L e r ω H μ j hW => crunCR_wit hW (h.w L e r ω H μ j hW) (h.margin L e r ω H μ j hW)
    hAL := fun _ _ _ _ _ _ _ hW => hAL_wit hW
    l := fun L e r ω H μ j hW => crunCR_loc hW (h.l L e r ω H μ j hW) (h.margin L e r ω H μ j hW)
    iv := h.iv
    mid := h.mid }

end T1

/-! ## 4. RLV's step between the two formal runs, with `StepSt2R` -/

/-- **`StepSt2R` between two histories** from the history facts of both sides, the margin, the record
supports of the first state and `AsgStR` of both states (`QUGSep.stepSt2_two`). -/
theorem stepSt2R_two {P P' : Params} {Z Z' : GState L} {l l' : Hist} {k : ℕ} {x x' : CC}
    {K Kv : Finset (Fin L)} {g : ℕ}
    (hl : SepList l) (hBS : ∀ β ∈ l, β.B.Sub β.S) (hd : x.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hS : ∀ β ∈ l, β.k = k → β.S ∈ x.cells)
    (hl' : SepList l') (hBS' : ∀ β ∈ l', β.B.Sub β.S)
    (hd' : x'.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hS' : ∀ β ∈ l', β.k = k → β.S ∈ x'.cells)
    (hlen : ∀ β ∈ l, β.k = k → β.S.len ≤ g) (hm : Margin K Kv g)
    (osup : ∀ i, MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op)
    (psup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op)
    (st : AsgStR P Z (l.trips k) Kv) (st' : AsgStR P' Z' (l'.trips k) Kv) :
    StepSt2R P P' Z Z' (l.trips k) (l'.trips k) x x' K Kv := by
  refine ⟨osup, psup, guardSepR_of hl hBS hd hS st, guardSepR_of hl' hBS' hd' hS' st',
    ⟨nbhd K g, boxOK_of_margin ?_ hm⟩⟩
  intro c hc
  obtain ⟨β, hβ, hk, rfl⟩ := mem_trips hc
  exact hlen β hβ hk

section RLV
open QPT1Price QPRLT1

/-- **RLV's `StepSt2R` at a Type I row witness** (witness's history against the local history, clock
`k ≤ j`, the registers of `rl_values2`; `QUGSep.stepSt2_rlvT1`). -/
theorem stepSt2R_rlvT1 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {k : ℕ} (hk : k < j + 1) {P P' : Params} {Z Z' : GState L} {K Kv : Finset (Fin L)}
    (hm : Margin K Kv (gk F.par k))
    (osup : ∀ i, MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op)
    (psup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op)
    (st : AsgStR P Z (H.trips k) Kv) (st' : AsgStR P' Z' ((decH r.1).trips k) Kv) :
    StepSt2R P P' Z Z' (H.trips k) ((decH r.1).trips k)
      (fRegFrom (FPar.ofReg F.par).a CC.empty H (k + 1))
      (fRegFrom (FPar.ofReg F.par).a CC.empty (decH r.1) (k + 1)) K Kv := by
  have hA := admG_wit hW
  have hl := sepList_of_adm hA
  have hl' := sep_loc hW
  have hs' := decH_sorted r.1
  exact stepSt2R_two hl (fun β hβ => (hA.2.2 β hβ).BS) (cells_disjoint_adm hA (k + 1))
    (fun β hβ hβk => guard_mem_cells _ hA.1 hl hβ (by omega)) hl'
    (fun β hβ => (hA.2.2 β ((mem_loc hW).1 hβ).1).BS)
    (cells_pairwise_restrict (Q := Qiv e) (T := j + 1) (by omega) hA hl hs' hl' (fun β => mem_loc hW))
    (fun β hβ hβk => guard_mem_cells _ hs' hl' hβ (by omega))
    (fun β hβ hβk => hβk ▸ glen_wit hW hβ) hm osup psup st st'

end RLV

/-- **RLV's `StepSt2R` for an admissible history and an upward-closed sublist** (the Type II pair),
every clock (`QUGSep.stepSt2_rlvAdm`). -/
theorem stepSt2R_rlvAdm {par : RegParams} {g0 : ℕ → Iv → Iv} {hard : ℕ → Iv → Bool} {H H' : Hist}
    (hA : FH.Adm (FPar.ofReg par) g0 hard CC.empty H)
    (hs' : H'.Pairwise (fun β β' => β.k ≤ β'.k)) (hn' : H'.Nodup) (hsub : ∀ β ∈ H', β ∈ H)
    (hup : ∀ r ∈ H', ∀ r' ∈ H, ∀ (t : ℕ), r'.k < t → r.S.Sub r'.S → r' ∈ H') (k : ℕ)
    {P P' : Params} {Z Z' : GState L} {K Kv : Finset (Fin L)} (hm : Margin K Kv (gk par k))
    (osup : ∀ i, MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op)
    (psup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op)
    (st : AsgStR P Z (H.trips k) Kv) (st' : AsgStR P' Z' (H'.trips k) Kv) :
    StepSt2R P P' Z Z' (H.trips k) (H'.trips k)
      (fRegFrom (FPar.ofReg par).a CC.empty H (k + 1))
      (fRegFrom (FPar.ofReg par).a CC.empty H' (k + 1)) K Kv := by
  have hG := (I1HistAdm.adm_of_FH hA).1
  have hl := sepList_of_adm hG
  have hl' : SepList H' := hl.sub hn' hsub
  exact stepSt2R_two hl (fun β hβ => (hG.2.2 β hβ).BS) (cells_disjoint_adm hG (k + 1))
    (fun β hβ hβk => guard_mem_cells _ hG.1 hl hβ (by omega)) hl'
    (fun β hβ => (hG.2.2 β (hsub β hβ)).BS)
    (cells_pairwise_up hG hs' hl' hsub (fun r hr r' hr' => hup r hr r' hr' (k + 1)))
    (fun β hβ hβk => guard_mem_cells _ hs' hl' hβ (by omega))
    (fun β hβ hβk => hβk ▸ (hA.recs β hβ).glen) hm osup psup st st'

end QULb
