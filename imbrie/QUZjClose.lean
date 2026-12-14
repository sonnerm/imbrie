import imbrie.QUZjJoint
import imbrie.QULrDiam
import imbrie.QULrClock
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QUZfDefs
import imbrie.QXFinal3

/-! # QUZjClose · `ClockFIn` discharged; the joint induction with two residuals (block `QUZj`, items 3, 5)

Log `imbrie/QU_ZJ_log.md` §§3, 5. The three facts of `ClockFIn` hold on the local formal run:

* `herm_fZL`: Hermiticity along the local formal run, before and after each pass (start, `herm_cpassC`
  with the pinch of a Hermitian operator, `herm_out` through `QULe.fZ_succ_st`);
* `table_fZL`: tables of the local formal state lie in one cell (the completed state's `PassMeta.table`,
  from `RegF`, through QULh's roster identity: same partition, same kinds up to `ρ`, same bookings);
* `g4_fZL`: (G4) at the local formal intermediate state (QUSur's `g4_loc` on the completed state, through
  the roster identity after the pass: `QULe.asgPend_rIso`, `rPendBook`);
* **`clockFIn_F3`**, **`ivmidZ_F3'`**: the joint induction at `F3` with only `hrq` (windows) and `hasg`
  (metadata assignment of the local formal state after each pass) left. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1OpStep I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 I1RLDefs QLRun QUZ

variable {L : ℕ}

/-- Hermiticity through the formal pass. -/
theorem herm_gpassF (P : Params) {Y : GState L} (h : I1WHerm.HermSt Y.st) :
    I1WHerm.HermSt (I1JPass.gpassF P Y).st := by
  have e : I1JPass.gpassF P Y = PX.FC.cpassC P Y (I1WPass.rulePrim P Y.st) (I1JPass.IsLongF P Y.st) :=
    (PX.FC.cpassC_rulePrim P Y _).symm
  rw [e]
  exact PX.DT.herm_cpassC P Y _ _ h (fun i => PX.WeakA.pinch_herm (h.ord i))

section Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **Hermiticity along the local formal run**, before and after each pass. -/
theorem herm_fZL (k : ℕ) : I1WHerm.HermSt (fZL F par' γ L e r ω k).st ∧
    I1WHerm.HermSt (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fZL F par' γ L e r ω k)).st := by
  induction k with
  | zero =>
    have h0 := QUSup.startS_fstartY_any (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L
      (F.plus L)
    exact ⟨h0.herm, herm_gpassF _ h0.herm⟩
  | succ k ih =>
    have h1 : I1WHerm.HermSt (fZL F par' γ L e r ω (k + 1)).st := by
      rw [QULe.fZ_succ_st (par := par') (ω := QPLR.wL e ω) (o := 0) rfl (decH_sorted r.1) k]
      exact I1WHerm.herm_out _ ih.2
    exact ⟨h1, herm_gpassF _ h1⟩

/-- An atom kind whose `ρ`-erasure is that of a table is a table. -/
theorem isTable_of_eraseρ {k k' : AtomKind L} (h : I1ZDefs.eraseρ k' = I1ZDefs.eraseρ k) (hk : ∃ K ρ, k' = .table K ρ) :
    ∃ K ρ, k = .table K ρ := by
  obtain ⟨K, ρ, rfl⟩ := hk
  cases k with
  | bare b => simp [I1ZDefs.eraseρ] at h
  | pos p x α I0 => simp [I1ZDefs.eraseρ] at h
  | table K' ρ' => exact ⟨K', ρ', rfl⟩

/-- **Tables of the local formal state at clock `k ≤ j` lie in one cell.** -/
theorem table_fZL {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    (hL0 : 0 < L) {k : ℕ} (hk : k < j + 1) :
    ∀ j', ((fZL F par' γ L e r ω k).st.atom j').IsTable →
      ∃ c, (fZL F par' γ L e r ω k).st.part.phys ((fZL F par' γ L e r ω k).st.atom j').book ⊆
        (fZL F par' γ L e r ω k).st.part.cell c := by
  intro j' hj'
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (L := L) (par' := par') (e := e) (r := r) (ω := ω) hL k).1
  obtain ⟨j0, rfl⟩ := e'.ea.surjective j'
  have hm := rAtomMeta e' j0
  have hb : BareF (QUGCbStmt.runLD F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) k).Y.st := by
    have h0 : PX.GF.StartS (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L
        (F.plus L)) := QUSup.startS_fstartY_any _ (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)
    exact (bareF_wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0 _ I1Geom.reg0 (decH r.1)
      (fun j src hk => ⟨h0.s.diag j, h0.s.bare j src hk⟩) k).1
  have hpm := passMeta_of (regF_loc hW (F.D L) (QPT2Moment.sample (coords e) ω) hk)
    (QUSur.runM_loc hL hW (F.D L) (QPT2Moment.sample (coords e) ω) k (by omega)).roster.st hb hL0 univ
  have ht0 := isTable_of_eraseρ hm.1 hj'
  obtain ⟨c, hc⟩ := hpm.table j0 ht0
  rw [hm.2]
  exact cell_congr (I1QRel.RIso.part_eq e').symm ⟨c, hc⟩

/-- **(G4) at the local formal intermediate state of clock `k ≤ j`** (QUSur's `g4_loc` through the roster
identity after the pass). -/
theorem g4_fZL {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {k : ℕ} (hk : k < j + 1) :
    ∀ (τ : TIx L (birthsAt (decH r.1) k))
      (q' : (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fZL F par' γ L e r ω k)).st.pend.idx),
      AsgPend (F.Pr γ (QPLR.wL e ω)) (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fZL F par' γ L e r ω k))
        (tC τ) q' →
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fZL F par' γ L e r ω k)).st.part.phys
        ((I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (fZL F par' γ L e r ω k)).st.pend.entry q').base ⊆
        clip L (tB τ) := by
  intro τ q' hq'
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (L := L) (par' := par') (e := e) (r := r) (ω := ω) hL k).2
  obtain ⟨q0, rfl⟩ := e'.ep.surjective q'
  have hq0 := (QULe.asgPend_rIso e' rfl (tC τ) q0).1 hq'
  exact (Eq.subset (rPendBook e' q0).2).trans
    (QUSur.g4_loc hL hW (F.D L) (QPT2Moment.sample (coords e) ω) (by omega) τ q0 hq0)

end Loc

section F3
open QXFinal3

variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j : ℕ}

/-- **`ClockFIn` holds** at every clock `k ≤ j` of a row witness of `F3` on positive volume. -/
theorem clockFIn_F3 (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L) (cp r0 : ℕ) {k : ℕ} (hk : k < j + 1) :
    ClockFIn P q (par' := par') (γ := γ) cp r0 L e r ω j k :=
  ⟨(herm_fZL k).2, fun τ _ q' hq' => g4_fZL hL hW hk τ q' hq', table_fZL hL hW hL0 hk⟩

/-- **Item 5 at `F3` with two named residuals**: `ivmidZ_F3` with `ClockFIn` discharged. Residuals per
clock `k < j + 1`: the window clause `hrq` (QULi's `RqT1`) and the metadata assignment clauses `hasg` of the
local formal state after the pass at `Km k` (QULh's `AsgMR`). -/
theorem ivmidZ_F3' (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hrq : ∀ k < j + 1, QULi.RqAt ((F3 P q).Pr γ ω) ((F3 P q).Pr γ (QPLR.wL e ω)) (KmA P q cp r0 L e j k)
      (KA P q cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k) (QULi.fL (F3 P q) γ L e r ω k))
    (hasg : ∀ k < j + 1, QULh.AsgMR ((F3 P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) (KmA P q cp r0 L e j k)) :
    (∀ k ≤ j + 1, LocEq (KA P q cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k)
      (QULi.fL (F3 P q) γ L e r ω k)) ∧
    (∀ k < j + 1, LocEq (KmA P q cp r0 L e j k)
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (QULi.fW (F3 P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3 P q) γ L e r ω k))) ∧
    (∀ k < j + 1, LClockZ (F3 P q) par' γ L e r ω (KA P q cp r0 L e j) (KmA P q cp r0 L e j)
      (KA P q cp r0 L e j) (KA P q cp r0 L e j) (KmA P q cp r0 L e j) (KmA P q cp r0 L e j) k) ∧
    (∀ k ≤ j + 1, ZC (KA P q cp r0 L e j k)
      (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k)) :=
  ivmidZ_F3 P q hL hW hL0 hcp hcp' hr0 hrq hasg (fun _ hk => clockFIn_F3 P q hL hW hL0 cp r0 hk)

/-- **The atoms of the local formal state after the pass reach from `KmA k` into `KgA k`** (QULr's
`reachAtom_B` at the gate depth `gdA`: the same proof, `762 ≤ c_p`). -/
theorem reachAtom_A (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    {cp r0 : ℕ} (hcp : 762 ≤ cp) (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {k : ℕ} (hk : k < j + 1) :
    QULr.ReachAtom (KmA P q cp r0 L e j k) (KgA P q cp r0 L e j k)
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)) :=
  QULr.ReachAtom.of_diam (QULk.reachMargin r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA L e j k)
    (QULk.allDiam_mono (QULr.allDiam_postL P q hL hW (by omega)) (Nat.mul_le_mul_right _ hcp))

/-- **`hasg` from E2 item 5**: QULh's `AsgMR` of the local formal state after the pass at `KmA k`, from the
agreement of the two formal runs after the pass on `KgA k` (QULr's atom-only reach; QUZx's route, not
QUZi's `gs_loc` whose full `Reach` is false in general). -/
theorem asgMR_fZL_of_agree (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    {cp r0 : ℕ} (hcp : 762 ≤ cp) (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {k : ℕ} (hk : k < j + 1)
    (hagree : LocEq (KgA P q cp r0 L e j k)
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
        ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k))) :
    QULh.AsgMR ((F3 P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) (KmA P q cp r0 L e j k) :=
  QULr.asgMR_of_agreeA hagree (QULh.interF_loc (par' := par') hL hW hk) (reachAtom_A P q hL hcp hW hk)
    (QULh.a0_loc hW k) (QULr.g4F_loc hL hW hk)
    (fun c hc hB => QULh.asgM_formal_runT hL hW k c (QULh.trips_loc hW hc) hB)

/-- **Item 5 at `F3`, final form**: the joint induction with the zone bundle, QULk's final families
(`gdA`, `833 ≤ c_p ≤ 4000`, `r0 ≤ 481`), at a row witness on positive volume, from two named residuals
per clock `k < j + 1`: the window clause `hrq` (QULi's `RqT1`) and the agreement `hagree` of the two formal
runs after the pass of clock `k` on `Kg k` (E2 item 5 on the box `KgA`; QUZx's `RowIn.agree` is the same
clause on `KgB`). -/
theorem ivmidZ_F3A (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hrq : ∀ k < j + 1, QULi.RqAt ((F3 P q).Pr γ ω) ((F3 P q).Pr γ (QPLR.wL e ω)) (KmA P q cp r0 L e j k)
      (KA P q cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k) (QULi.fL (F3 P q) γ L e r ω k))
    (hagree : ∀ k < j + 1, LocEq (KgA P q cp r0 L e j k)
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
        ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k))) :
    (∀ k ≤ j + 1, LocEq (KA P q cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k)
      (QULi.fL (F3 P q) γ L e r ω k)) ∧
    (∀ k < j + 1, LocEq (KmA P q cp r0 L e j k)
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (QULi.fW (F3 P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3 P q) γ L e r ω k))) ∧
    (∀ k < j + 1, LClockZ (F3 P q) par' γ L e r ω (KA P q cp r0 L e j) (KmA P q cp r0 L e j)
      (KA P q cp r0 L e j) (KA P q cp r0 L e j) (KmA P q cp r0 L e j) (KmA P q cp r0 L e j) k) ∧
    (∀ k ≤ j + 1, ZC (KA P q cp r0 L e j k)
      (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k)) :=
  ivmidZ_F3' P q hL hW hL0 hcp hcp' hr0 hrq
    (fun k hk => asgMR_fZL_of_agree P q hL (by omega) hW hk (hagree k hk))

end F3

end QUZi
