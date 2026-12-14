import imbrie.QULfGate
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QUDRSupp
import imbrie.QULfLG

/-! # QULfRun · `QPLR.PassC.lg` at every clock of the witness's completed run (worker QULf; log §3)

At a row witness (`RowWit`) of a family with `FC.LegalRunHyp (F.P γ)` (true on the range of `F3`,
`QXFinal.legal_X`), every state of the witness's completed run `runT … ω μ H k` satisfies the state
invariants that the local Lemma G without global split agreement (`QULfLG.lg_dt`) reads
(`StInv`, **`stInv_runT`**), all from upstream's invariants along `wRunC` at an `AdmC` history from
the canonical start at the rule's mask:

* DT's frame resolution `FrameRes` (`DT.frameRes_of` with `DT.DTInvC` at every clock: `dtInv_zeroC`,
  `dtInv_succC` with `OpH` from `GF.opH_diag_fstartY`; `regDisj_C`, `wRunC_FBf`, `w12_wRunC'`), (F-a),
  `TabLoc`;
* every core's guard inside one cell (`I1Geom.guard_in_cell` and `StoredOK`), `B ⊆ S` ((K3), `fwf`);
* pairwise disjoint cores (`QUGSep.coreUnits_runT`);
* `Book` (GF's roster, `GF.runM_wRunC`), records supported on their bookings (`GF.RunS.s`,
  `GF.runS_wRunC` with `GF.gd_diag_fstartY`).

Then **`lg_runT`**: `PassC.lg` (`LocEq (Km k) (wPassC (runT k)) (gpassF (runT k).Y)`) at every clock
`k`, for a decreasing family `Kg ⊇ Km` with the gate margin `QULfGate.GateMarginF`, given the reach
`AllClos (Km k) (Kg k)` of the state. No split agreement, no hypothesis on the gates. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULfRun

open MBL ImbrieModel PX PX.FC QPRun QPT1Def

variable {L : ℕ}

/-! ## 1. The state invariants that the local Lemma G reads -/

/-- **The state invariants of a completed-run state read by `QULfLG.lg_dt`.** -/
structure StInv (x : I1WRun.WSt L) : Prop where
  res : DT.FrameRes (x.Y.st.S : Op L) (I1TCover.coreList x.Y.st x.F x.gt) (DT.eT x.Y.st x.F)
  FA : I1VFrame.FA x.Y.st
  tabLoc : DT.TabLoc x.Y.st x.F
  gcell : ∀ Pc ∈ x.F.cores, (RS.clip L Pc.iv).Nonempty → ∃ c, RS.clip L Pc.guard ⊆ x.Y.st.part.cell c
  k3 : ∀ Pc ∈ x.F.cores, Pc.iv.Sub Pc.guard
  disj : (I1WPrim.coreUnits (L := L) x.F x.gt).Pairwise (fun c c' => Disjoint c.1 c'.1)
  book : I1RPShell.Book x.Y
  osup : ∀ i, MFI.SupportedOn (x.Y.st.part.phys (x.Y.st.ord.entry i).book) (x.Y.st.ord.entry i).op

/-- **`PassC.lg` from the state invariants**, the cores of gate below one off `K`, and
`AllClos Km K` (every atom whose booking meets `Km ⊆ K` lies in `K`). -/
theorem lg_of_stInv (par : I1FRun.Params) (W : I1WRun.WPar) {x : I1WRun.WSt L} (h : StInv x)
    {Km K : Finset (Fin L)} (hKm : Km ⊆ K)
    (hmiss : ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, c.2 ≠ 1 → Disjoint c.1 K)
    (hcl : QLShell.AllClos Km K x.Y) :
    QLRun.LocEq Km (PX.FC.wPassC par W x) (I1JPass.gpassF W.P x.Y) :=
  QULfLG.lg_dt par W x Km h.res h.FA h.tabLoc h.gcell h.k3 h.disj h.book (fun i _ => h.osup i)
    (QULfGate.hg_of_miss hmiss hcl h.book hKm)

/-! ## 2. Along the witness's completed run -/

section Wit
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {e : CD.Key} {r : QPT1Price.RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The state invariants at every clock of the witness's completed run.** -/
theorem stInv_runT (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : QPRLT1.RowWit F par' γ L e r ω H μ j) (k : ℕ) : StInv (runT F par' γ L ω μ H k) := by
  have hd := QUGSep.coreUnits_runT hW k
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, hS, hP, hε⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  have hH : I1Geom.Adm (WT F par' γ ω).par H := (GF.adm_of_admC hA).1
  have hs := GF.startM_fstartY hY 0 L (F.plus L)
  have h0 := GF.startS_fstartY hY 0 L (F.plus L)
  have hsH := GF.startH_fstartY hY 0 L (F.plus L)
  have hO := GF.opH_diag_fstartY (F.plus L) hY hA hS hP rfl hε
  have hB0 := I1VAlong.FBf_of_gates_one
    (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)).st (I1OpStep.cc I1Geom.reg0)
    fun _ => rfl
  have hInv : ∀ k, DT.DTInvC par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)) I1Geom.reg0 H k := by
    intro k
    induction k with
    | zero => exact DT.dtInv_zeroC hsH
    | succ k ih => exact (DT.dtInv_succC rfl hε hH hsH hB0 ih (hO k).1).2
  have hM := GF.runM_wRunC (par := par') (D := F.D L) (ω := ω) (o := 0) hP hH hs k
  have hD := GF.gd_diag_fstartY (F.plus L) hY hA hS hP rfl hε
  have hR := GF.runS_wRunC hA hS hP hs h0 k (fun i _ => hD i) k le_rfl
  refine ⟨DT.frameRes_of (hInv k).frame (DT.regDisj_C hH hsH k) (hInv k).ord
      (DT.wRunC_FBf par' (WT F par' γ ω) (F.D L) ω 0 _ I1Geom.reg0 H hB0 k) (hInv k).FC
      (DT.w12_wRunC' par' (WT F par' γ ω) (F.D L) ω 0 _ I1Geom.reg0 H hsH.herm k)
      (hInv k).tabLoc (hInv k).gap,
    (hInv k).FA, (hInv k).tabLoc, ?_, ?_, hd, ?_, fun i => (hR.s.ord i).1⟩
  · intro Pc hPc hne
    have hPc' : Pc ∈ (I1Geom.fReg (WT F par' γ ω).par H k).cores := by
      rw [← hM.F]
      exact hPc
    obtain ⟨d, hd', hgd⟩ := I1Geom.guard_in_cell hH k Pc hPc'
    have hk3 := ((I1Geom.fwf hH k).k3 Pc hPc').1
    obtain ⟨i, hi⟩ := hne
    have hid : i ∈ RS.clip L d := RS.clip_mono hgd (RS.clip_mono hk3 hi)
    have hdF : d ∈ (runT F par' γ L ω (SB.mask (F.n γ) ω) H k).F.cells := by
      show d ∈ (wRunC par' (WT F par' γ ω) (F.D L) ω 0
        (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)) I1Geom.reg0 H k).F.cells
      rw [hM.F]
      exact hd'
    refine ⟨(runT F par' γ L ω (SB.mask (F.n γ) ω) H k).Y.st.part.cellOf i, ?_⟩
    have hst := (hInv k).stored d hdF i hid
    intro y hy
    have hy' : y ∈ RS.clip L d := RS.clip_mono hgd hy
    rw [← hst] at hy'
    exact hy'
  · intro Pc hPc
    have hPc' : Pc ∈ (I1Geom.fReg (WT F par' γ ω).par H k).cores := by
      rw [← hM.F]
      exact hPc
    exact ((I1Geom.fwf hH k).k3 Pc hPc').1
  · refine ⟨hM.roster.st.ordBk, hM.roster.st.ordAnc, fun j hj => ?_⟩
    obtain ⟨p, x, α, I0, hk⟩ := hj
    exact hM.roster.st.posBk j p x α I0 hk

/-- **`QPLR.PassC.lg` at every clock of the witness's completed run**, without split agreement and
without any hypothesis on the gates. The gate margin is put on an intermediate decreasing family
`Kg` (`Km k ⊆ Kg k`), NOT on the outer boxes `K`: the outer box `K j` must contain the principal
(`QPLR.PrinRest`), which may sit only `3 a_j − 2` sites deeper than the box edge of a birth of the
previous clock, while such a birth's guard may reach `⌊G a_j⌋` sites inward (log §2). The one
per-clock input is the reach `AllClos (Km k) (Kg k)` of the state. -/
theorem lg_runT (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : QPRLT1.RowWit F par' γ L e r ω H μ j) {Kg Km : ℕ → Finset (Fin L)} (hmg : ∀ k, Km k ⊆ Kg k)
    (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hm : QULfGate.GateMarginF F γ L e Kg) (k : ℕ)
    (hcl : QLShell.AllClos (Km k) (Kg k) (runT F par' γ L ω μ H k).Y) :
    QLRun.LocEq (Km k) (PX.FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k))
      (I1JPass.gpassF (WT F par' γ ω).P (runT F par' γ L ω μ H k).Y) :=
  lg_of_stInv par' (WT F par' γ ω) (stInv_runT hL hW k) (hmg k) (QULfGate.gated_miss hW hg1 hm k) hcl

end Wit

end QULfRun
