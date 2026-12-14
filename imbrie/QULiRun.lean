import imbrie.QULeSupp
import imbrie.QULbF3
import imbrie.I1JPass
import imbrie.QLRun
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULiRun · RLV between the two formal runs of a Type I row, jointly with the local clocks (worker QULi)

Round of 2026-12-07 20:00, item 3, row `QULi`. Log: `QU_LI_log.md`.

The fields `iv`, `mid` of `QULdR.T1RunsDR` compare the two FORMAL runs of a Type I row: the witness's
`LR.fRun` (sample `ω`, mask `μ`, history `H`) and the local one (`wL e ω`, `maskL e r`, `decH r.1`). RLV
(`QPRLV2.runVal2`, QULb's `runVal2R`) proves such a comparison clock by clock from the start values, the
pass data (`NearOK`, `InterOK`, `ValSt`) and the step data (`StepSt2R`) of BOTH formal runs. Here:

* §1 the history fact in the form a row gives it: the two histories have the same restriction to `Q`
  only BELOW the horizon `j + 1` (`H` may hold births of later clocks); `trips_nearN`, `cellsN`;
* §2 one clock of RLV (`midStep`: the pass; `ivStep`: pass and strong step), any families;
* §3 at a row witness: every input of `ivStep`/`midStep` is read off the witness's clock (`QULb.CClockFR`,
  field `w`), the local clock (`QULb.CClockGR`, field `l`), QULe's support invariant along the witness's
  formal run (`supp_wit`, from `LegalRunHyp`), the row's history (`hist_wit`, `QPRLT1.decH_of_rowWit`), QULb's
  `stepSt2R_rlvT1` and the margin, EXCEPT the window clause `rq` of `ValSt` (`RqAt`: the two runs read the
  window `rq = r_{Q_g}` of a record at two different samples, `ω` and `wL e ω`), which stays a hypothesis;
* §4 the joint strong induction (QULf's F3: the local clock at `k` needs `iv`/`mid` below `k`): from the
  witness's clocks, the conditional local step `LocStepR`, the windows `RqT1` and the start values,
  `iv` at every clock `≤ j + 1`, `mid` and the local clock at every clock `< j + 1` (`ivmid_row`,
  `ivmid_fam`), for ANY box families with the nesting, `Km ⊆ clip Q` and the guard margin. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULi

open ImbrieModel PX PX.PW PX.RS PX.FH QLRun

variable {L : ℕ}

/-! ## 1. Two histories with the same restriction to `Q` below a clock `N` -/

theorem clock_restrict_eq {H H' : Hist} {Q : PP.Iv} {N : ℕ}
    (hH : (H.restrict Q).before N = (H'.restrict Q).before N) {j : ℕ} (hj : j < N) :
    (H.restrict Q).clock j = (H'.restrict Q).clock j := by
  rw [← Hist.clock_before (H.restrict Q) j, ← Hist.clock_before (H'.restrict Q) j,
    ← Hist.before_before (H.restrict Q) (show j + 1 ≤ N by omega),
    ← Hist.before_before (H'.restrict Q) (show j + 1 ≤ N by omega), hH]

/-- **The commits of a clock `j < N` near `K ⊆ clip L Q` are the same** (`I1RLRun.trips_near` below `N`). -/
theorem trips_nearN {H H' : Hist} {Q : PP.Iv} {N : ℕ}
    (hH : (H.restrict Q).before N = (H'.restrict Q).before N) {j : ℕ} (hj : j < N)
    {K : Finset (Fin L)} (hK : K ⊆ clip L Q) :
    (H.trips j).filter (fun c => decide (I1RLStepAux.NearK K c)) =
      (H'.trips j).filter (fun c => decide (I1RLStepAux.NearK K c)) := by
  unfold Hist.trips
  rw [List.filter_map, List.filter_map]
  congr 1
  have e1 := I1RLRun.clock_near hK H j
  have e2 := I1RLRun.clock_near hK H' j
  simp only [Function.comp_def] at e1 e2 ⊢
  rw [e1, e2, clock_restrict_eq hH hj]

/-- **The stored cells meeting `Q` of the registers at a clock `t ≤ N` are the same**
(`I1RLReg.cells_of_restrict_eq` below `N`). -/
theorem cellsN {H H' : Hist} {Q : PP.Iv} {N : ℕ}
    (hH : (H.restrict Q).before N = (H'.restrict Q).before N) (a : ℕ → ℕ) (x0 : CC) {t : ℕ}
    (ht : t ≤ N) : I1RLReg.CellsMeet Q (fRegFrom a x0 H t) (fRegFrom a x0 H' t) := by
  have e : fRegFrom a x0 (H.restrict Q) t = fRegFrom a x0 (H'.restrict Q) t := by
    unfold fRegFrom
    rw [← Hist.before_before (H.restrict Q) ht, ← Hist.before_before (H'.restrict Q) ht, hH]
  intro d hd
  exact (I1RLReg.cells_restrict a x0 H Q t d hd).trans
    (by rw [e]; exact (I1RLReg.cells_restrict a x0 H' Q t d hd).symm)

/-! ## 2. One clock of RLV, any families -/

section Gen
variable {P P' : Params} {D : RS.Diag L} {a : ℕ → ℕ} {Z0 Z0' : GState L} {x0 : CC} {H H' : Hist}
  {Q : PP.Iv}

/-- **The pass of one clock**: `LocEq K` between two states gives `LocEq Km` between their formal
passes (the last step of `QPRLV2.midVal2`). -/
theorem midStep {K Km : Finset (Fin L)} {Z Z' : GState L} (hm : I1QNat.SameMeta P P') (hmK : Km ⊆ K)
    (hn : I1RPPass.NearOK P Km K Z) (hn' : I1RPPass.NearOK P' Km K Z') (hval : ValSt P P' Km K Z Z')
    (h : LocEq K Z Z') : LocEq Km (I1JPass.gpassF P Z) (I1JPass.gpassF P' Z') := by
  obtain ⟨e, hv⟩ := h
  exact ⟨_, QLWords.passVal_near hm hmK hn hn' e (hval.valIn e hv)⟩

open I1JPass in
/-- **One clock of RLV** (`QULb.runVal2R`'s step, with the history facts of the clock only):
`LocEq (K k)` at clock `k` gives `LocEq (K (k+1))` at clock `k + 1`, from the pass data of clock `k`
on both formal runs (`NearOK`, `ValSt`), `InterOK` after both passes, `StepSt2R` of the strong step,
the commits of clock `k` near the boxes and the cells of the registers of clock `k + 1` meeting `Q`. -/
theorem ivStep (K Km : ℕ → Finset (Fin L)) (k : ℕ) (hKQ : Km k ⊆ clip L Q) (hmK : Km k ⊆ K k)
    (hKm : K (k + 1) ⊆ Km k)
    (hnr : ∀ K' : Finset (Fin L), K' ⊆ clip L Q →
      (H.trips k).filter (fun c => decide (I1RLStepAux.NearK K' c)) =
        (H'.trips k).filter (fun c => decide (I1RLStepAux.NearK K' c)))
    (hcl : I1RLReg.CellsMeet Q (fRegFrom a x0 H (k + 1)) (fRegFrom a x0 H' (k + 1)))
    (hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S) (hA' : ∀ r ∈ H', r.C.Sub r.B ∧ r.B.Sub r.S)
    (hm : I1QNat.SameMeta P P')
    (hinv : I1RLRun.InterOK (gpassF P (opRunF P D a Z0 x0 H k)) ∧
      I1RLRun.InterOK (gpassF P' (opRunF P' D a Z0' x0 H' k)))
    (hnear : I1RPPass.NearOK P (Km k) (K k) (opRunF P D a Z0 x0 H k) ∧
      I1RPPass.NearOK P' (Km k) (K k) (opRunF P' D a Z0' x0 H' k))
    (hval : ValSt P P' (Km k) (K k) (opRunF P D a Z0 x0 H k) (opRunF P' D a Z0' x0 H' k))
    (hst : QULb.StepSt2R P P' (gpassF P (opRunF P D a Z0 x0 H k)) (gpassF P' (opRunF P' D a Z0' x0 H' k))
      (H.trips k) (H'.trips k) (fRegFrom a x0 H (k + 1)) (fRegFrom a x0 H' (k + 1)) (K (k + 1)) (Km k))
    (h : LocEq (K k) (opRunF P D a Z0 x0 H k) (opRunF P' D a Z0' x0 H' k)) :
    LocEq (K (k + 1)) (opRunF P D a Z0 x0 H (k + 1)) (opRunF P' D a Z0' x0 H' (k + 1)) := by
  obtain ⟨e, hv⟩ := h
  have hvp := QLWords.passVal_near hm hmK hnear.1 hnear.2 e (hval.valIn e hv)
  have hKQ1 : K (k + 1) ⊆ clip L Q := hKm.trans hKQ
  have hy : I1RLStep.Hyp P P' (gpassF P (opRunF P D a Z0 x0 H k)) (gpassF P' (opRunF P' D a Z0' x0 H' k))
      (H.trips k) (H'.trips k) (fRegFrom a x0 H (k + 1)) (fRegFrom a x0 H' (k + 1)) (K (k + 1)) :=
    { ha := hm.a
      p2 := hinv.1.1
      p2' := hinv.2.1
      bb := hinv.1.2
      bb' := hinv.2.2
      near := hnr _ hKQ1
      a0 := I1RLRun.trips_a0 hA k
      a0' := I1RLRun.trips_a0 hA' k
      cells := I1RLReg.cellsAgree_mono (I1RLReg.partOf_cellsAgree hcl) hKQ1 }
  obtain ⟨W, hW⟩ := hst.box
  have hc := QULb.stepConj_ofR (D := D) (fRegFrom a x0 H (k + 1)).toReg (fRegFrom a x0 H' (k + 1)).toReg hy
    (hnr _ hKQ) _ hvp hst.gs hst.gs' hW
  exact ⟨I1RLStepIso.stepIso (fRegFrom a x0 H (k + 1)).toReg (fRegFrom a x0 H' (k + 1)).toReg hy
      ((I1RPPass.passIso_near hm hmK hnear.1 hnear.2 e).mono hKm),
    QLStep.stepVal_of _ _ hy _ (QPRLV2.valAgree_mono hvp hKm) hst.osup hst.psup hc⟩

end Gen

/-! ## 3. At a row witness -/

section Row
open QPRun QPT1Price QPRLT1

/-- The witness's formal run (the left run of `QULdR.T1RunsDR.iv`). -/
abbrev fW (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) (k : ℕ) :
    GState L :=
  LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k

/-- The local formal run (the right run of `QULdR.T1RunsDR.iv`). -/
abbrev fL (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (k : ℕ) : GState L :=
  LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k

/-- The witness's clock (the type of `QULdR.T1RunsDR.w` at `k`, any families). -/
abbrev WClock (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool)
    (H : I1Hist.Hist) (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop :=
  QULb.CClockFR par' (QPT1Def.WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H K Km k

/-- The local clock (the type of `QULdR.T1RunsDR.l` at `k`, any families). -/
abbrev LClock (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop :=
  QULb.CClockGR par' (QPT1Def.WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
    (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1) K Km k

/-- **The window clause of RLV at one clock** (`QLRun.ValSt.rq` with value box `Km`, outer box `K`): a
record booked inside `Km` reads the same window factor `rq` on both sides. -/
def RqAt (P P' : Params) (Km K : Finset (Fin L)) (Y Y' : GState L) : Prop :=
  ∀ (e : I1RLDefs.LocIso K Y Y') (g : I1RLDefs.OSub K Y), Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ Km →
    P'.rq L Y'.st.part (Y'.st.ord.entry (e.eo g).1).book Y'.st.k =
      P.rq L Y.st.part (Y.st.ord.entry g.1).book Y.st.k

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- `withRq` changes `rq` only: the two parameter records of a row have the same metadata. -/
theorem sameMeta_Pr (F : RuleFam) (γ : ℝ) (ω ω' : Disorder) : I1QNat.SameMeta (F.Pr γ ω) (F.Pr γ ω') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `withRq` changes `rq` only: the two parameter records of a row have the same values `χ, ε, κ, B`. -/
theorem sameVal_Pr (F : RuleFam) (γ : ℝ) (ω ω' : Disorder) : QLShell.SameVal (F.Pr γ ω) (F.Pr γ ω') :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The row's two histories have the same restriction to `Qiv e` below the horizon `j + 1`**
(`decH r.1` is the witness's restricted history before `j + 1`, `QPRLT1.decH_of_rowWit`). -/
theorem hist_wit {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) :
    (Hist.restrict (Qiv e) H).before (j + 1) = (Hist.restrict (Qiv e) (decH r.1)).before (j + 1) := by
  rw [decH_of_rowWit hW]
  simp only [I1Hist.Hist.restrict, Hist.restrict, Hist.before, List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases h1 : x.S.Meets (Qiv e) <;> by_cases h2 : x.k < j + 1 <;> simp [h1, h2]

/-- (A0) on the witness's history. -/
theorem a0_wit {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) : ∀ x ∈ H, x.C.Sub x.B ∧ x.B.Sub x.S :=
  fun x hx => ⟨((QUGSep.admG_wit hW).2.2 x hx).CB, ((QUGSep.admG_wit hW).2.2 x hx).BS⟩

/-- (A0) on the local history (its records are records of the witness's history). -/
theorem a0_loc {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) : ∀ x ∈ decH r.1, x.C.Sub x.B ∧ x.B.Sub x.S :=
  fun x hx => a0_wit hW x ((QUGSep.mem_loc hW).1 hx).1

/-- Ordinary records supported on their bookings. -/
def OSupp (Y : GState L) : Prop :=
  ∀ i, MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (Y.st.ord.entry i).op

/-- Pending records supported on their bases. -/
def PSupp (Y : GState L) : Prop :=
  ∀ q, MFI.SupportedOn (Y.st.part.phys (Y.st.pend.entry q).base) (Y.st.pend.entry q).op

/-- **The record supports of the witness's formal states, before and after the pass of every clock**
(QULe's support invariant along `opRunF`: `QULe.suppF_run`, `suppF_gpassF`; at a row witness from
`LegalRunHyp`). These are the `osup` of RLV's `ValSt` and the `osup`, `psup` of its `StepSt2R` on the
witness's side; no field of `w` or `l` carries them for the FORMAL states. -/
theorem supp_wit {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    OSupp (fW F γ L ω μ H k) ∧ OSupp (I1JPass.gpassF (F.Pr γ ω) (fW F γ L ω μ H k)) ∧
      PSupp (I1JPass.gpassF (F.Pr γ ω) (fW F γ L ω μ H k)) := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, hS, hP, -⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  have h1 := (QULe.suppF_run hA hS hP (GF.startM_fstartY hY 0 L (F.plus L))
    (GF.startS_fstartY hY 0 L (F.plus L)) k).1
  have h2 := QULe.suppF_gpassF (QPT1Def.WT F par' γ ω).P h1
  exact ⟨fun i => (h1.s.ord i).1, fun i => (h2.s.ord i).1, fun q => (h2.s.pend q).1⟩

/-- **RLV's `ValSt` between the two formal runs at clock `k`** of a row witness: `sv` (`withRq` changes
`rq` only), `osup` (QULe, `supp_wit`), `asup`, `asup'`, `clos`, `clos'` (the formal-side clauses of the
passes of the two clocks `w k`, `l k`), and the window clause `rq` (hypothesis). -/
theorem valSt_row {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {K Km : ℕ → Finset (Fin L)} {k : ℕ} (hw : WClock F par' γ L ω μ H K Km k)
    (hl : LClock F par' γ L e r ω K Km k)
    (hrq : RqAt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (Km k) (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k)) :
    ValSt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (Km k) (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k) :=
  ⟨sameVal_Pr F γ ω (QPLR.wL e ω), (supp_wit hL hW k).1, hw.pass.val.asup', hl.pass.val.asup',
    hw.pass.val.clos', hl.pass.val.clos', hrq⟩

/-- **`mid` at clock `k` of a row witness**: `iv` at `k`, the passes of `w k`, `l k`, the window. -/
theorem mid_row {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {K Km : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) {k : ℕ} (hw : WClock F par' γ L ω μ H K Km k)
    (hl : LClock F par' γ L e r ω K Km k)
    (hrq : RqAt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (Km k) (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k))
    (hiv : LocEq (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k)) :
    LocEq (Km k) (I1JPass.gpassF (F.Pr γ ω) (fW F γ L ω μ H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fL F γ L e r ω k)) :=
  midStep (sameMeta_Pr F γ ω (QPLR.wL e ω)) (hmK k) hw.pass.nearF hl.pass.nearF
    (valSt_row hL hW hw hl hrq) hiv

/-- **`iv` at clock `k + 1` of a row witness** (`k < j + 1`): `iv` at `k`, the pass and the step of `w k`,
`l k`, the guard margin of the families at `k`, the window; `Km ⊆ clip L (Qiv e)`, nesting. -/
theorem iv_row {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {K Km : ℕ → Finset (Fin L)} (hKQ : ∀ k, Km k ⊆ clip L (Qiv e)) (hmK : ∀ k, Km k ⊆ K k)
    (hKm : ∀ k, K (k + 1) ⊆ Km k) {k : ℕ} (hk : k < j + 1)
    (hmg : QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hw : WClock F par' γ L ω μ H K Km k) (hl : LClock F par' γ L e r ω K Km k)
    (hrq : RqAt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (Km k) (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k))
    (hiv : LocEq (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k)) :
    LocEq (K (k + 1)) (fW F γ L ω μ H (k + 1)) (fL F γ L e r ω (k + 1)) :=
  ivStep (P := F.Pr γ ω) (P' := F.Pr γ (QPLR.wL e ω)) (D := F.D L) (a := (FPar.ofReg F.par).a)
    (Z0 := FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
    (Z0' := FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
    (x0 := CC.empty) (H := H) (H' := decH r.1) (Q := Qiv e) K Km k (hKQ k) (hmK k) (hKm k)
    (fun _ hK' => trips_nearN (hist_wit hW) hk hK')
    (cellsN (hist_wit hW) _ _ (by omega)) (a0_wit hW) (a0_loc hW) (sameMeta_Pr F γ ω (QPLR.wL e ω))
    ⟨hw.interF, hl.interF⟩ ⟨hw.pass.nearF, hl.pass.nearF⟩ (valSt_row hL hW hw hl hrq)
    (QULb.stepSt2R_rlvT1 hW hk hmg (supp_wit hL hW k).2.1 (supp_wit hL hW k).2.2 hw.st' hl.rest.st') hiv

/-! ## 4. The joint strong induction -/

/-- **`iv`, `mid` and the local clocks at a row witness, by one strong induction over the clocks.**
Inputs: the witness's clocks `hw` (field `w`), the LOCAL STEP `hl` (the local clock at `k` from the
local clocks below `k`, `iv` at the clocks `≤ k` and `mid` below `k`: QULf's F3), the windows `hrq`,
the start values `h0` (`iv` at clock `0`, QULc's `iv0_T1`), `LegalRunHyp` (QULe's supports), and the
families: `Km k ⊆ clip L (Qiv e)`, `Km k ⊆ K k`, `K (k+1) ⊆ Km k`, the guard margin at the clocks
`< j + 1`. -/
theorem ivmid_row {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {K Km : ℕ → Finset (Fin L)} (hKQ : ∀ k, Km k ⊆ clip L (Qiv e)) (hmK : ∀ k, Km k ⊆ K k)
    (hKm : ∀ k, K (k + 1) ⊆ Km k)
    (hmg : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hw : ∀ k < j + 1, WClock F par' γ L ω μ H K Km k)
    (hl : ∀ k < j + 1, (∀ k' < k, LClock F par' γ L e r ω K Km k') →
      (∀ k' ≤ k, LocEq (K k') (fW F γ L ω μ H k') (fL F γ L e r ω k')) →
      (∀ k' < k, LocEq (Km k') (I1JPass.gpassF (F.Pr γ ω) (fW F γ L ω μ H k'))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fL F γ L e r ω k'))) →
      LClock F par' γ L e r ω K Km k)
    (hrq : ∀ k < j + 1,
      RqAt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (Km k) (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k))
    (h0 : LocEq (K 0) (fW F γ L ω μ H 0) (fL F γ L e r ω 0)) :
    (∀ k ≤ j + 1, LocEq (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k)) ∧
      (∀ k < j + 1, LocEq (Km k) (I1JPass.gpassF (F.Pr γ ω) (fW F γ L ω μ H k))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fL F γ L e r ω k))) ∧
      (∀ k < j + 1, LClock F par' γ L e r ω K Km k) := by
  have key : ∀ n, n ≤ j + 1 →
      (∀ k ≤ n, LocEq (K k) (fW F γ L ω μ H k) (fL F γ L e r ω k)) ∧
      (∀ k < n, LocEq (Km k) (I1JPass.gpassF (F.Pr γ ω) (fW F γ L ω μ H k))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fL F γ L e r ω k))) ∧
      (∀ k < n, LClock F par' γ L e r ω K Km k) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun k hk => ?_, fun k hk => absurd hk (Nat.not_lt_zero _),
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      obtain rfl : k = 0 := by omega
      exact h0
    | succ n ih =>
      intro hn
      obtain ⟨hiv, hmid, hlc⟩ := ih (by omega)
      have hn' : n < j + 1 := by omega
      have lcn : LClock F par' γ L e r ω K Km n := hl n hn' hlc hiv hmid
      have midn := mid_row hL hW hmK (hw n hn') lcn (hrq n hn') (hiv n le_rfl)
      have ivn := iv_row hL hW hKQ hmK hKm hn' (hmg n hn') (hw n hn') lcn (hrq n hn') (hiv n le_rfl)
      refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rcases Nat.lt_or_ge k (n + 1) with h | h
        · exact hiv k (by omega)
        · obtain rfl : k = n + 1 := by omega
          exact ivn
      · rcases Nat.lt_or_ge k n with h | h
        · exact hmid k h
        · obtain rfl : k = n := by omega
          exact midn
      · rcases Nat.lt_or_ge k n with h | h
        · exact hlc k h
        · obtain rfl : k = n := by omega
          exact lcn
  exact key (j + 1) le_rfl

end Row

end QULi
