import imbrie.QUGCdReg2
import imbrie.QULpGate
import imbrie.QULpDT
import imbrie.QULpDiam
import imbrie.QULjSel
import imbrie.QULiSplit
import imbrie.QUGCdOut
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QLRun
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QULpPass · the PASS of the local run at QULk's families: `QULi.LocPassR` (worker QULp)

Round of 2026-12-07 21:00, item 3, row `QULp`; log `QU_LP_log.md` §4.

The local run of a row witness (`QULfLoc.runLoc`: sample `QPLR.wL e ω`, mask `maskL e r`, history
`decH r.1`) is not admissible (`QUExt.not_admC_local`). Its pass at clock `k`
(`QPLR.PassC`: `lg`, `nearC`, `nearF`, `val`) is assembled here from:

* the state invariants `QULfRun.StInv` of the local completed state (**`stInv_loc`**): DT's frame
  resolution and `TabLoc` (`QULpDT`, from the per-clock clauses of QUGCd's `LocRunHyp`), (F-a), the record
  supports, `Book` (roster identity with the local formal state, where LR's `MInv` holds: QULh), and the
  register clauses `gcell`, (K3), disjoint cores (QUGCd's `QUGCdReg*`, QUGSep: from the row witness alone);
* the cores of gate below one off `Kg k` (`QULpGate.miss_loc`: from the premises of the joint induction
  below `k`);
* the diameters of the atoms of both local states (`QULpDiam`) and the families' margins;
* the atom supports of both local states: completed from `LocRunHyp`, formal from QUGCd's formal twin
  `FormalLoc` (`QUGCdOut.suppF_run_o`);
* the window clause `rq` (`QULfVal.rq_of_part`: same partition), graded finiteness (`QULj.gf_wRunC`),
  LR's `MInv` of the local formal state (`QULh.minv_runL`).

Named support hypotheses: `LocSupp` (QUGCd's `LocRunHyp` at the rule `F.D L` and the local sample, and
`FormalLoc` at the clocks `< j`). Results: **`passL`** (the pass at clock `k ≤ j`, any families with the
stated margins), **`locPassR_of`** (`QULi.LocPassR` at any families with the margins), **`locPassR_F3`**
(`QULi.LocPassR` at QULk's final families at `F3`, `617 ≤ c_p ≤ 4000`, `r0 ≤ 481`, from `LocSupp` at every
row witness of positive volume). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QULp

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1WRun PX.FC QPRun QPT1Def QPT1Price QPRLT1 QLRun

variable {L : ℕ}

/-- **The named support hypotheses of the local run of a row witness**: QUGCd's `LocRunHyp` (support start
of the local start and the per-clock clauses `ClockLoc` of the local completed run, rule `F.D L`, local
sample) and its formal twin `FormalLoc` (the assignment clauses on the local FORMAL state after the
formal pass) at the clocks `< j`. -/
structure LocSupp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (j : ℕ) : Prop where
  run : QUGCdRun.LocRunHyp F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω)
  formal : ∀ k < j, QUGCdOut.FormalLoc par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
    (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
    (decH r.1) k

section Pass
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`QULfRun.StInv` of the local completed state at clock `k ≤ jOf`** from the row witness and QUGCd's
`LocRunHyp` only. The geometric clauses (`gcell`, `k3`, `disj`) and `Book` hold with no support
hypothesis; `res`, `FA`, `tabLoc`, `osup` read `LocRunHyp`. -/
theorem stInv_loc {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    (hS : QUGCdRun.LocRunHyp F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω))
    {k : ℕ} (hk : k ≤ jOf F.par e) (hkj : k ≤ j + 1) :
    QULfRun.StInv (QULfLoc.runLoc F par' γ L e r ω k) := by
  have hrun := QUGCdRun.h1_wRunC hS.start rfl (jOf F.par e) hS.clock k hk
  have hreg := QUGCdReg.reg_runLD hW (F.D L) (QPT2Moment.sample (coords e) ω) hkj
  have hres := frameRes_wRunC (par := par') (W := WT F par' γ (QPLR.wL e ω)) (D := F.D L)
    (ω := QPLR.wL e ω) (o := 0) (H := decH r.1) rfl hL.valid.ε_pos.le hS.start
    (fun c => ⟨c, Partition.single_cell c⟩) rfl (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl)
    (jOf F.par e) hS.clock hk hreg
  have hdtf := dtf_wRunC (par := par') (W := WT F par' γ (QPLR.wL e ω)) (D := F.D L)
    (ω := QPLR.wL e ω) (o := 0) (H := decH r.1) rfl hL.valid.ε_pos.le hS.start
    (fun c => ⟨c, Partition.single_cell c⟩) rfl (jOf F.par e) hS.clock k hk
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (L := L) (par' := par') (e := e) (r := r) (ω := ω) hL k).1
  have hM := (QULh.minv_runL hL hW k hkj).1
  have hA := QUGSep.admG_wit hW
  refine ⟨hres, hrun.1.1.FA, hdtf.tabLoc, QUGCdReg2.gcell_runLD hW (F.D L) _ hkj, hreg.K3, ?_,
    book_of_rIso e' hM.book, fun i => (hrun.1.1.s.ord i).1⟩
  exact QUGSep.coreUnits_disjoint rfl hA (decH_sorted r.1) (QUGSep.sep_loc hW)
    (fun β hβ => (hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).BS) (fun β hβ => ((QUGSep.mem_loc hW).1 hβ).1) k

/-- **The pass of the local run at clock `k ≤ j`** (`QPLR.PassC`, the field `pass` of `QULb.CClockGR`),
from: the premises of the joint induction below `k` (witness's clocks, local clocks, `mid`), the named
support hypotheses `LocSupp`, an atom-diameter bound `D` of both local states at clock `k` with the reach
margin `Km k → Kg k` at distance `D`, and the families' clauses (nesting, guard margin, gate margin on a
decreasing `Kg`, guards of births with box in `Q` inside `Km`). -/
theorem passL {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    (hjOf : jOf F.par e = j)
    {K Kg Km : ℕ → Finset (Fin L)} (hmg : ∀ k, Km k ⊆ Kg k) (hgK : ∀ k, Kg k ⊆ K k)
    (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hgm : QULfGate.GateMarginF F γ L e Kg)
    (hSm : ∀ k' (S : PP.Iv), (boxS F.bp (F.Pr γ (QPLR.wL e ω)) 0 L (k' + 1) S).sites ⊆ resBox e →
      clip L S ⊆ Km k')
    (hsupp : LocSupp F par' γ L e r ω j) {k : ℕ} (hk : k < j + 1) {D : ℕ}
    (hdF : QLPass.AllDiam D (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r)
      (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
    (hdC : QLPass.AllDiam D (QULfLoc.runLoc F par' γ L e r ω k).Y)
    (hreach : ∀ x ∈ Km k, ∀ y : Fin L, y.val ≤ x.val + D → x.val ≤ y.val + D → y ∈ Kg k)
    (hw : ∀ k' < k, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H K Km k')
    (hl : ∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k')
    (hmid : ∀ k' < k, LocEq (Km k')
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k'))) :
    QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K k) (Km k)
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)
      (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k) := by
  have hkJ : k ≤ jOf F.par e := by omega
  have hst := stInv_loc hL hW hsupp.run hkJ (by omega)
  have hrun := QUGCdRun.h1_wRunC hsupp.run.start rfl (jOf F.par e) hsupp.run.clock k hkJ
  -- the cores of gate below one
  have hmiss := miss_loc hL hW (fun k => (hmg k).trans (hgK k)) hKm1 hm hg1 hgm hSm hk hw hl hmid
  -- the reach of the completed state
  have hcl : QLShell.AllClos (Km k) (Kg k) (QULfLoc.runLoc F par' γ L e r ω k).Y :=
    QLPass.allClos_of_diam hdC hreach
  have hclK := QULfAsm.allClos_mono hcl (hgK k)
  have hreachK : ∀ x ∈ Km k, ∀ y : Fin L, y.val ≤ x.val + D → x.val ≤ y.val + D → y ∈ K k :=
    fun x hx y h1 h2 => hgK k (hreach x hx y h1 h2)
  -- the metadata of both local states
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (L := L) (par' := par') (e := e) (r := r) (ω := ω) hL k).1
  have hM := (QULh.minv_runL hL hW k (by omega)).1
  have h0 := QULh.minv_start hL (QPLR.wL e ω) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
  have hgf := QULj.gf_wRunC (par := par') (W := WT F par' γ (QPLR.wL e ω)) (D := F.D L)
    (ω := QPLR.wL e ω) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1) rfl (decH_sorted r.1)
    (PX.SJ.withRq_valid F.bp (F.P γ) (QPLR.wL e ω) 0 hL.valid) h0.pendGF h0.gf k
  -- the atom supports of both local states
  have hasup := QUDRSupp.atomSupp_of hrun.1.1.s hrun.1.2
  have hF := (QUGCdOut.suppF_run_o (par := par') (W := WT F par' γ (QPLR.wL e ω)) (D := F.D L)
    (ω := QPLR.wL e ω) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1) rfl (decH_sorted r.1)
    hsupp.run.start (QUGCdReg2.pcoh_start _ _ _ _ _ _) rfl k
    (fun i hi => ⟨QUGCdReg.reg_runLD hW (F.D L) (QPT2Moment.sample (coords e) ω) (by omega),
      QUGCdReg.cells_runLD hW (F.D L) (QPT2Moment.sample (coords e) ω) (by omega)⟩)
    (fun i hi => hsupp.formal i (by omega)) k le_rfl).1
  have hasupF := QUDRSupp.atomSupp_of hF.s hF.ts
  refine ⟨QULfRun.lg_of_stInv par' (WT F par' γ (QPLR.wL e ω)) hst (hmg k) hmiss hcl,
    QULfVal.nearOK_of hgf hst.book (bb_of_rIso e' hM.bb) hclK,
    I1RPRun.NearOK.of hM.nearInv
      (I1RPRun.posClos_of_diam (QULk.posDiam_of_allDiam hdF) hreachK),
    QULfVal.valSt_of ⟨hst.osup, hasup, hclK, QULfVal.rq_of_part _ (QULfVal.part_eq par'
      (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0 _ I1Geom.reg0 (decH r.1) rfl
      (decH_sorted r.1) k)⟩ hasupF (QLPass.allClos_of_diam hdF hreachK)⟩

end Pass

/-! ## `QULi.LocPassR` -/

section Fam
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **`QULi.LocPassR` at any families** with the margins of `passL` and a diameter bound `D k` of both
local states at every clock, from `LocSupp` at every row witness of positive volume. -/
theorem locPassR_of {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hsch : ∀ m, (F.P γ).a m = F.par.a m)
    {K Kg Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}
    (hmg : ∀ L e j k, Km L e j k ⊆ Kg L e j k) (hgK : ∀ L e j k, Kg L e j k ⊆ K L e j k)
    (hKm1 : ∀ L e j k, K L e j (k + 1) ⊆ Km L e j k)
    (hm : ∀ L e j k, QUGSep.Margin (K L e j (k + 1)) (Km L e j k) (QUGSep.gk F.par k))
    (hg1 : ∀ L e j k, Kg L e j (k + 1) ⊆ Kg L e j k)
    (hgm : ∀ L e j, QULfGate.GateMarginF F γ L e (Kg L e j))
    (hSm : ∀ L e j (ω' : Disorder) k' (S : PP.Iv),
      (boxS F.bp (F.Pr γ ω') 0 L (k' + 1) S).sites ⊆ resBox e → clip L S ⊆ Km L e j k')
    (D : ℕ → ℕ)
    (hdF : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
      QLPass.AllDiam (D k) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r)
        (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
    (hdC : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
      QLPass.AllDiam (D k) (QULfLoc.runLoc F par' γ L e r ω k).Y)
    (hreach : ∀ L e j k, ∀ x ∈ Km L e j k, ∀ y : Fin L, y.val ≤ x.val + D k → x.val ≤ y.val + D k →
      y ∈ Kg L e j k)
    (hsupp : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → LocSupp F par' γ L e r ω j) :
    QULi.LocPassR F par' γ K Km := by
  intro L e r ω H μ j hW hL0 k hk hw hl _ hmid
  have hjOf : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
  exact passL hL hW hjOf (hmg L e j) (hgK L e j) (hKm1 L e j) (fun k _ => hm L e j k) (hg1 L e j)
    (hgm L e j) (hSm L e j (QPLR.wL e ω)) (hsupp L e r ω H μ j hW hL0) hk
    (hdF L e r ω H μ j hW k (by omega)) (hdC L e r ω H μ j hW k (by omega)) (hreach L e j k)
    (fun k' hk' => hw k' (by omega)) hl hmid

end Fam

open QPConstEx QXFinal3 in
/-- **`QULi.LocPassR` at QULk's final families at `F3`** (`KT`, `KmT` with gate depth `gdA`, `Kg = KgT`;
`617 ≤ c_p ≤ 4000`, `r0 ≤ 481`), every coupling of the range, from the named support hypotheses
`LocSupp` at every row witness of positive volume: no other hypothesis. The diameters are `617 a_{k+1}`
(`QULpDiam`), within the reach margin `c_p a_{k+1}` of the families. -/
theorem locPassR_F3 (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hsupp : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L →
      LocSupp (F3 P q) q.par1 γ L e r ω j) :
    QULi.LocPassR (F3 P q) q.par1 γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  refine locPassR_of (Kg := QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA) hL
    (fun _ => rfl) (fun L e j k => QULk.KmT_sub_KgT r0 _ _ _ L e j k)
    (fun L e j k => QULk.KgT_sub_KT r0 _ _ _ L e j k) (fun L e j k => QULk.KT_succ_sub_KmT r0 _ _ _ L e j k)
    (fun L e j k => QULk.margin r0 _ _ _ L e j k) (fun L e j k => QULk.KgT_succ_sub r0 _ _ _ L e j k)
    (fun L e j => QULk.gateMargin_F3A P q γ r0 _ _ L e j)
    (fun L e j ω' => hSm_QULk P q γ hcp' hr0 L e j ω') (fun k => 617 * aT (k + 1))
    (fun L e r ω H μ j hW k hk => allDiam_formalL P q hL hW hk)
    (fun L e r ω H μ j hW k hk => allDiam_complL P q hL hW hk) ?_ hsupp
  intro L e j k x hx y h1 h2
  have hp : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
  exact QULk.reachMargin r0 _ _ _ L e j k x hx y (by omega) (by omega)

end QULp
