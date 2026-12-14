import imbrie.QULpDiam
import imbrie.QULrClock
import imbrie.QUSvAsg
import imbrie.LRStart
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.I1OpRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QUZxRost · E3: the booking clauses at EVERY point, by a roster correspondence between inputs

Block `QUZx` of D2 (`QU_PLAN_COLLAR.md` §4 E3); log `imbrie/QU_ZX_log.md`.

The local run of a row (`QUGCbStmt.runLD`, mask `maskL e r`, history `decH r.1`) at two inputs `x, x'` and
two rules `D, D'`: the FORMAL runs (`QPLR.fZ`) are renamings of each other at every clock, before and after
the pass (upstream's Lemma R (i) with (f3), `I1JRun.lemmaR_i_runF`, from LR1's sample-free start
`PX.LR.sameRoster_fstartY`; the parameters `F.Pr γ ω` differ only in `rq`, so `SameMeta` is `rfl`); each
completed run is a renaming of its formal run (`QULe.sameRoster_run`). Hence:

* `sameRoster_fZ`, `sameRoster_formD`, **`sameRoster_passD`** (after the pass), **`sameRoster_runLD`**
  (before the pass): any inputs, any rules, every clock; no admissibility;
* `asgInM_rIsoP`, `asgMR_rIsoP`: the metadata assignment clauses `QULe.AsgInM`, `QULh.AsgMR` carried by a
  renaming between two parameter sets with the same `b`. The pending clause of `AsgInM` reads no value (no
  `op ≠ 0` guard), so it IS carried: `pSupp`, `AsgPend` (grade, liveness, `I_o`) are roster fields.
  `QUSur.g4_loc` is used only on the witness side (through `QULr.g4F_loc`);
* **`asgMR_any`**, **`gs_any`**: `AsgMR` / QUSv's `GuardSepZ` at `V` of `passD D x k` at every input and
  rule from `AsgMR` at one input and rule;
* **`asgMR_witA`**: `AsgMR` at the witness sample from the two-run input of E2 item 5 with the reach of
  ATOMS only (`QULr.asgMR_of_agreeA`; QUZi's `gs_loc` asks QULh's full `Reach`, whose pending half is false
  in general, `QULrMech.not_reach_of_chain`); **`gs_dom`**: E3 as asked: `GuardSepZ` at `V` at every input
  and rule from that witness input at one sample of the row;
* `allDiam_any`, **`allDiam_F3_any`**: the atom diameter of the pre-pass state is roster data; at `F3`
  QULp's `617 aT (k+1)` holds at every input and rule (`ClockOpen.diam` discharged);
* `sel_rIso`, `recD_any`: the selected-record diameter (`ClockOpen.recD`) at every input and rule from one;
* `interOK_any`: `InterOK` after the pass at every input and rule (QUGCe's `inter`, `inter'`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUZx

open MBL ImbrieModel PX PX.PW PX.FH PX.RS PX.RP I1RLDefs QLRun I1OpRun
open QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. Carrying the metadata assignment between two parameter sets -/

/-- **`QULe.AsgInM` carried by a renaming of rosters, between two parameter sets with the same `b`.** -/
theorem asgInM_rIsoP {P P' : Params} (hb : P'.b = P.b) {K : Finset (Fin L)} {Z Z' : GState L}
    (e : I1QRel.RIso Z Z') {C B : PP.Iv} (h : QULe.AsgInM P K Z C B) : QULe.AsgInM P' K Z' C B := by
  refine ⟨fun j' hj' => ?_, fun q' hq' => ?_⟩
  · obtain ⟨j, rfl⟩ := e.ea.surjective j'
    rw [rASupp e j]
    exact h.atom j ((QULe.asgAtom_rIso e B j).1 hj')
  · obtain ⟨q, rfl⟩ := e.ep.surjective q'
    rw [rPSupp e q, rOri e q]
    exact h.pend q ((QULe.asgPend_rIso e hb C q).1 hq')

/-- **`QULh.AsgMR` carried by a renaming of rosters, between two parameter sets with the same `b`.** -/
theorem asgMR_rIsoP {P P' : Params} (hb : P'.b = P.b) {Z Z' : GState L}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} {V : Finset (Fin L)} (e : I1QRel.RIso Z Z')
    (h : QULh.AsgMR P Z bs V) : QULh.AsgMR P' Z' bs V :=
  ⟨fun c hc hB hS => asgInM_rIsoP hb e (h.asg c hc hB hS),
    fun c hc hB => asgInM_rIsoP hb e (h.out c hc hB)⟩

/-! ## 2. The local runs at two inputs and two rules are renamings of each other -/

section Run
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}

/-- The parameters of two samples have the same roster numbers (`withRq` changes `rq` only). -/
theorem sameMeta_Pr (F : RuleFam) (γ : ℝ) (ω ω' : Disorder) :
    I1QNat.SameMeta (F.Pr γ ω) (F.Pr γ ω') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b_Pr (F : RuleFam) (γ : ℝ) (ω ω' : Disorder) : (F.Pr γ ω').b = (F.Pr γ ω).b := rfl

/-- **The local FORMAL runs at two inputs and two rules have the same roster** at every clock
(Lemma R (i) with (f3) from LR1's start). -/
theorem sameRoster_fZ {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (D D' : Diag L) (x x' : coords e → ℝ)
    (t : ℕ) :
    I1QRel.SameRoster
      (QPLR.fZ (WT F par' γ (ofBox e x)) D
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) t)
      (QPLR.fZ (WT F par' γ (ofBox e x')) D'
        (FC.fstartY (F.Pr γ (ofBox e x')) (F.n γ) (maskL e r) (ofBox e x') 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) t) := by
  have hP := PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x) 0 hL.valid
  have h0 : I1QRel.SameRoster
      (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
      (FC.fstartY (F.Pr γ (ofBox e x')) (F.n γ) (maskL e r) (ofBox e x') 0 L (F.plus L)) :=
    PX.LR.sameRoster_fstartY (P := F.Pr γ (ofBox e x)) (P' := F.Pr γ (ofBox e x'))
      (show SB.K (F.Pr γ (ofBox e x)) = SB.K (F.Pr γ (ofBox e x')) from rfl) fun _ => rfl
  have hgf := (QULh.minv_start hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L)).pendGF
  exact I1JRun.lemmaR_i_runF hP (sameMeta_Pr F γ (ofBox e x) (ofBox e x')) D D' _ _ (decH r.1) h0 hgf t

/-- **The local formal states after the pass at two inputs and two rules have the same roster.** -/
theorem sameRoster_formD {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (D D' : Diag L) (x x' : coords e → ℝ)
    (t : ℕ) :
    I1QRel.SameRoster (QUSur.formD F par' γ L e r D x t) (QUSur.formD F par' γ L e r D' x' t) := by
  have hP := PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x) 0 hL.valid
  have hgf := (QULh.minv_start hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L)).pendGF
  obtain ⟨e1⟩ := sameRoster_fZ (par' := par') (r := r) hL D D' x x' t
  exact I1JIso.gpassF_sameRoster e1 (sameMeta_Pr F γ (ofBox e x) (ofBox e x')) hP
    (I1JRun.pendGF_runF hP D _ _ _ _ hgf t)

/-- **E3, roster half: the local completed states after the pass at two inputs and two rules have the
same roster** (every clock; through the formal runs, `QUSur.rIso_loc` on each side). -/
theorem sameRoster_passD {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (D D' : Diag L) (x x' : coords e → ℝ)
    (t : ℕ) :
    I1QRel.SameRoster (QUGCdStmt.passD F par' γ L e r D x t) (QUGCdStmt.passD F par' γ L e r D' x' t) := by
  obtain ⟨a⟩ := QUSur.rIso_loc (par' := par') (r := r) hL D x t
  obtain ⟨b⟩ := QUSur.rIso_loc (par' := par') (r := r) hL D' x' t
  obtain ⟨c⟩ := sameRoster_formD (par' := par') (r := r) hL D D' x x' t
  exact ⟨(a.trans c).trans b.symm⟩

/-- **The local completed states BEFORE the pass at two inputs and two rules have the same roster.** -/
theorem sameRoster_runLD {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (D D' : Diag L) (x x' : coords e → ℝ)
    (t : ℕ) :
    I1QRel.SameRoster (QUGCbStmt.runLD F par' γ L e r D x t).Y
      (QUGCbStmt.runLD F par' γ L e r D' x' t).Y := by
  have hs := decH_sorted r.1
  obtain ⟨a⟩ := (QULe.sameRoster_run (par := par') (W := WT F par' γ (ofBox e x)) (D := D) (ω := ofBox e x)
    (o := 0) (Y0 := FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := decH r.1) rfl hs (PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x) 0 hL.valid)
    (QULh.minv_start hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L)).pendGF t).1
  obtain ⟨b⟩ := (QULe.sameRoster_run (par := par') (W := WT F par' γ (ofBox e x')) (D := D')
    (ω := ofBox e x') (o := 0)
    (Y0 := FC.fstartY (F.Pr γ (ofBox e x')) (F.n γ) (maskL e r) (ofBox e x') 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := decH r.1) rfl hs (PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x') 0 hL.valid)
    (QULh.minv_start hL (ofBox e x') (maskL e r) (ofBox e x') 0 (F.plus L)).pendGF t).1
  obtain ⟨c⟩ := sameRoster_fZ (par' := par') (r := r) hL D D' x x' t
  exact ⟨(a.trans c).trans b.symm⟩

/-! ## 3. The booking clauses at every input -/

/-- **E3: the metadata assignment clauses `AsgMR` at `V` of the local completed state after the pass,
carried from one input and rule to every input and rule.** -/
theorem asgMR_any {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {V : Finset (Fin L)} {t : ℕ}
    {D0 : Diag L} {x0 : coords e → ℝ}
    (h : QULh.AsgMR (F.Pr γ (ofBox e x0)) (QUGCdStmt.passD F par' γ L e r D0 x0 t) (birthsAt (decH r.1) t)
      V) (D : Diag L) (x : coords e → ℝ) :
    QULh.AsgMR (F.Pr γ (ofBox e x)) (QUGCdStmt.passD F par' γ L e r D x t) (birthsAt (decH r.1) t) V := by
  obtain ⟨e1⟩ := sameRoster_passD (par' := par') (r := r) hL D0 D x0 x t
  exact asgMR_rIsoP (b_Pr F γ (ofBox e x0) (ofBox e x)) e1 h

section Wit
variable {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`GuardSepZ` at `V` at every input and rule from `AsgMR` at one input and rule** (the register clause
`ClockH` of the local history, `QUGCdReg.reg_runLD`, holds at every input). -/
theorem gs_any {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {V : Finset (Fin L)} {t : ℕ} (ht : t ≤ j + 1) {D0 : Diag L} {x0 : coords e → ℝ}
    (h : QULh.AsgMR (F.Pr γ (ofBox e x0)) (QUGCdStmt.passD F par' γ L e r D0 x0 t) (birthsAt (decH r.1) t)
      V) (D : Diag L) (x : coords e → ℝ) :
    QUSv.GuardSepZ (F.Pr γ (ofBox e x)) (QUGCdStmt.passD F par' γ L e r D x t) (birthsAt (decH r.1) t) V :=
  QUSv.GuardSepZ.of_asgMR (asgMR_any hL h D x) (QUGCdReg.reg_runLD hW D x ht)

/-- **`AsgMR` at `V` at the witness sample from E2 item 5 with the reach of ATOMS only**: the agreement
of the two formal runs after the pass on `A` and the reach of the atoms of `V` in `A` in the local formal
state (`QULr.asgMR_of_agreeA`; pending records through the local (G4), `QULr.g4F_loc`). -/
theorem asgMR_witA {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {V A : Finset (Fin L)} {k : ℕ} (hk : k < j + 1)
    (hagree : LocEq A
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)))
    (hreach : QULr.ReachAtom V A
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))) :
    QULh.AsgMR (F.Pr γ (QPLR.wL e ω))
      (QUGCdStmt.passD F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) k)
      (birthsAt (decH r.1) k) V := by
  have iF := QULh.interF_loc (par' := par') hL hW hk
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).2
  have hMF := QULr.asgMR_of_agreeA hagree iF hreach (QULh.a0_loc hW k) (QULr.g4F_loc hL hW hk)
    (fun c hc hB => QULh.asgM_formal_runT hL hW k c (QULh.trips_loc hW hc) hB)
  exact hMF.rIso e'.symm

/-- **E3 (`QUZx.gs_dom`)**: QUSv's `GuardSepZ` at `V` of the local completed state after the pass of clock
`k ≤ j`, at EVERY input `x` and EVERY rule `D`, from the two-run input of E2 item 5 at the witness sample
only (agreement after the pass on `A`, reach of the atoms of `V` in `A`). -/
theorem gs_dom {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {V A : Finset (Fin L)} {k : ℕ} (hk : k < j + 1)
    (hagree : LocEq A
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)))
    (hreach : QULr.ReachAtom V A
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)))
    (D : Diag L) (x : coords e → ℝ) :
    QUSv.GuardSepZ (F.Pr γ (ofBox e x)) (QUGCdStmt.passD F par' γ L e r D x k) (birthsAt (decH r.1) k) V :=
  gs_any hL hW (by omega) (asgMR_witA hL hW hk hagree hreach) D x

/-- **`InterOK` of the local completed state after the pass at every input and rule** (QULh's `interC_loc`
at the witness sample, carried by `sameRoster_passD`): the fields `inter`, `inter'` of QUGCe's clocks. -/
theorem interOK_any {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {k : ℕ} (hk : k < j + 1) (D : Diag L) (x : coords e → ℝ) :
    I1RLRun.InterOK (QUGCdStmt.passD F par' γ L e r D x k) := by
  obtain ⟨e1⟩ := sameRoster_passD (par' := par') (r := r) hL (F.D L) D (QPT2Moment.sample (coords e) ω) x k
  exact QULe.interOK_rIso e1 (QULh.interC_loc hL hW hk)

end Wit

/-! ## 4. The two diameters of `ClockOpen` are roster data -/

/-- **The atom diameter of the pre-pass state at every input and rule from one input and rule.** -/
theorem allDiam_any {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {t d : ℕ} {D0 : Diag L} {x0 : coords e → ℝ}
    (h : QLPass.AllDiam d (QUGCbStmt.runLD F par' γ L e r D0 x0 t).Y) (D : Diag L) (x : coords e → ℝ) :
    QLPass.AllDiam d (QUGCbStmt.runLD F par' γ L e r D x t).Y := by
  obtain ⟨e1⟩ := sameRoster_runLD (par' := par') (r := r) hL D D0 x x0 t
  exact QULk.allDiam_of_rIso e1 h

/-- Selection (W1) is carried by a renaming between parameter sets with the same roster numbers. -/
theorem sel_rIso {P P' : Params} {Y Y' : GState L} (e : I1QRel.RIso Y Y') (hm : I1QNat.SameMeta P P')
    (i : Y.st.ord.idx) : e.eo i ∈ Weak.sel P' Y'.st ↔ i ∈ Weak.sel P Y.st := by
  obtain ⟨W', rfl, x, hx⟩ := I1QOver.RIso.exists_over e
  have hx' : x.eo = e.eo := eq_of_heq hx
  rw [← hx']
  exact I1QNat.sel_iff x hm i

/-- **The selected-record diameter (`ClockOpen.recD`) at every input and rule from one input and rule**
(selection reads grades and the clock; the bookings are roster fields). -/
theorem recD_any {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {t d : ℕ} {D0 : Diag L} {x0 : coords e → ℝ}
    (h : ∀ i ∈ Weak.sel (F.Pr γ (ofBox e x0)) (QUGCbStmt.runLD F par' γ L e r D0 x0 t).Y.st,
      ∀ a ∈ (QUGCbStmt.runLD F par' γ L e r D0 x0 t).Y.st.part.phys
        ((QUGCbStmt.runLD F par' γ L e r D0 x0 t).Y.st.ord.entry i).book,
      ∀ b ∈ (QUGCbStmt.runLD F par' γ L e r D0 x0 t).Y.st.part.phys
        ((QUGCbStmt.runLD F par' γ L e r D0 x0 t).Y.st.ord.entry i).book, b.val ≤ a.val + d)
    (D : Diag L) (x : coords e → ℝ) :
    ∀ i ∈ Weak.sel (F.Pr γ (ofBox e x)) (QUGCbStmt.runLD F par' γ L e r D x t).Y.st,
      ∀ a ∈ (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.phys
        ((QUGCbStmt.runLD F par' γ L e r D x t).Y.st.ord.entry i).book,
      ∀ b ∈ (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.phys
        ((QUGCbStmt.runLD F par' γ L e r D x t).Y.st.ord.entry i).book, b.val ≤ a.val + d := by
  obtain ⟨e1⟩ := sameRoster_runLD (par' := par') (r := r) hL D0 D x0 x t
  intro i' hi' a ha b hb
  obtain ⟨i, rfl⟩ := e1.eo.surjective i'
  have hi : i ∈ Weak.sel (F.Pr γ (ofBox e x0)) (QUGCbStmt.runLD F par' γ L e r D0 x0 t).Y.st :=
    (sel_rIso e1 (sameMeta_Pr F γ (ofBox e x0) (ofBox e x)) i).1 hi'
  rw [rOrdBook e1 i] at ha hb
  exact h i hi a ha b hb

end Run

/-! ## 5. The atom diameter at `F3`, every input and rule -/

section F3
open QPConstEx QXFinal3

/-- **`ClockOpen.diam` at `F3` at every input and every rule** (QULp's `617 aT (k+1)` of the local run at
the witness sample, `QULp.allDiam_complL`, carried by `allDiam_any`). -/
theorem allDiam_F3_any (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {j : ℕ} (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {k : ℕ} (hk : k ≤ j + 1) (D : Diag L)
    (x : coords e → ℝ) :
    QLPass.AllDiam (617 * aT (k + 1)) (QUGCbStmt.runLD (F3 P q) par' γ L e r D x k).Y :=
  allDiam_any (D0 := (F3 P q).D L) (x0 := QPT2Moment.sample (coords e) ω) hL
    (QULp.allDiam_complL P q hL hW hk) D x

end F3

end QUZx
