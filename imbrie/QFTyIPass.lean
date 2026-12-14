import imbrie.I1WRun
import imbrie.QFTyIPC
import imbrie.QLRun
import imbrie.QPConstExGeom
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QUFinPKB
import imbrie.QULrFin
import imbrie.QUSupWire

/-! # QFTyIPass · `LocPassR` and `OutR` from the operator clauses under the T1 premises (worker W-C, round 2)

Log: `imbrie/QF_TYI_Pass_log.md`. New file; nothing existing is edited.

Headline: **`QFTyIPass.passOut`** : `QFTyIPC.PassOutStmt Crec P` (the frozen statement of W-C, verbatim).

Route (as frozen in `QFTyIPC.PassOutStmt`):
* `OutR`: `QFTyIPC.underLocRest_of_prem` and `QUSup.outF_of_opIn`, `QUSup.outC_of_opIn` at clock `k`
  (`QRD4S.t1ResBA_of_opInWg`).
* `LocPassR`: `QULp.stInv_loc` and `QULp.passL` restated with `QULp.LocSupp` replaced by `LocSuppK` (the start,
  `ClockLoc` at the clocks `< k`, `FormalLoc` at the clocks `< k`), the induction lemmas `h1_wRunC`,
  `frameRes_wRunC`, `dtf_wRunC`, `suppF_run_o` called at the horizon `N := k`; then
  `QFTyIPC.locPassR_of_prem` and the family facts of `QUFinP.locPassR_F3Bg`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFTyIPass

open ImbrieModel PX PX.RS I1WRun PX.FC QPRun QPT1Def QPT1Price QPRLT1 QLRun

/-! ## 1. The support hypotheses cut at the clock `k` -/

/-- **`QULp.LocSupp` cut at the clock `k`**: the support start of the local start, the clauses `ClockLoc` of the
local completed run at the clocks `< k`, and `FormalLoc` of the local formal run at the clocks `< k`. -/
structure LocSuppK (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (k : ℕ) : Prop where
  start : GF.StartS (fstartY (F.Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))) (F.n γ) (maskL e r)
    (ofBox e (QPT2Moment.sample (coords e) ω)) 0 L (F.plus L))
  clock : ∀ s < k, QUGCdRun.ClockLoc par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω))) (F.D L)
    (ofBox e (QPT2Moment.sample (coords e) ω)) 0
    (fstartY (F.Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))) (F.n γ) (maskL e r)
      (ofBox e (QPT2Moment.sample (coords e) ω)) 0 L (F.plus L)) I1Geom.reg0 (decH r.1) s
  formal : ∀ i < k, QUGCdOut.FormalLoc par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
    (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
    (decH r.1) i

section Supp
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`LocSuppK` at clock `k ≤ j + 1` from the two operator clauses below the clock**: the completed `opIn` at
the clocks `t < k` (`QUSur.clockLoc_upto` with `M := k`) and the formal `opIn` at the clocks `t < k`
(`QUSur.formalLoc_of_opIn`). -/
theorem locSuppK_of_opIn {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j) {k : ℕ} (hk : k ≤ j + 1)
    (hop : ∀ t < k, QUSur.OpInLoc F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) t)
    (hopF : ∀ t < k, QUSur.OpInForm F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) t) :
    LocSuppK F par' γ L e r ω k :=
  ⟨QUSup.startS_fstartY_any _ _ _ _ _ L _,
    QUSur.clockLoc_upto hL hCA hW (F.D L) (QPT2Moment.sample (coords e) ω)
      (QUSup.startS_fstartY_any _ _ _ _ _ L _) hk hop,
    fun i hi => QUSur.formalLoc_of_opIn hL hCA hW (F.D L) (QPT2Moment.sample (coords e) ω) (by omega)
      (hopF i hi)⟩

/-! ## 2. `QULp.stInv_loc` and `QULp.passL` at the horizon `k` -/

/-- **`QULp.stInv_loc` with the support hypotheses cut at `k`** (the horizon of the induction lemmas is
`N := k`). -/
theorem stInv_locK {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {k : ℕ} (hS : LocSuppK F par' γ L e r ω k) (hkj : k ≤ j + 1) :
    QULfRun.StInv (QULfLoc.runLoc F par' γ L e r ω k) := by
  have hrun := QUGCdRun.h1_wRunC hS.start rfl k hS.clock k le_rfl
  have hreg := QUGCdReg.reg_runLD hW (F.D L) (QPT2Moment.sample (coords e) ω) hkj
  have hres := QULp.frameRes_wRunC (par := par') (W := WT F par' γ (QPLR.wL e ω)) (D := F.D L)
    (ω := QPLR.wL e ω) (o := 0) (H := decH r.1) rfl hL.valid.ε_pos.le hS.start
    (fun c => ⟨c, Partition.single_cell c⟩) rfl (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl)
    k hS.clock le_rfl hreg
  have hdtf := QULp.dtf_wRunC (par := par') (W := WT F par' γ (QPLR.wL e ω)) (D := F.D L)
    (ω := QPLR.wL e ω) (o := 0) (H := decH r.1) rfl hL.valid.ε_pos.le hS.start
    (fun c => ⟨c, Partition.single_cell c⟩) rfl k hS.clock k le_rfl
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (L := L) (par' := par') (e := e) (r := r) (ω := ω) hL k).1
  have hM := (QULh.minv_runL hL hW k hkj).1
  have hA := QUGSep.admG_wit hW
  refine ⟨hres, hrun.1.1.FA, hdtf.tabLoc, QUGCdReg2.gcell_runLD hW (F.D L) _ hkj, hreg.K3, ?_,
    QULp.book_of_rIso e' hM.book, fun i => (hrun.1.1.s.ord i).1⟩
  exact QUGSep.coreUnits_disjoint rfl hA (decH_sorted r.1) (QUGSep.sep_loc hW)
    (fun β hβ => (hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).BS) (fun β hβ => ((QUGSep.mem_loc hW).1 hβ).1) k

/-- **`QULp.passL` with the support hypotheses cut at `k`** (`LocSuppK`); the clock `k < j + 1`, no other
change (the hypothesis `jOf F.par e = j` of `passL` is not needed). -/
theorem passLK {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Kg Km : ℕ → Finset (Fin L)} (hmg : ∀ k, Km k ⊆ Kg k) (hgK : ∀ k, Kg k ⊆ K k)
    (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hgm : QULfGate.GateMarginF F γ L e Kg)
    (hSm : ∀ k' (S : PP.Iv), (boxS F.bp (F.Pr γ (QPLR.wL e ω)) 0 L (k' + 1) S).sites ⊆ resBox e →
      clip L S ⊆ Km k')
    {k : ℕ} (hsupp : LocSuppK F par' γ L e r ω k) (hk : k < j + 1) {D : ℕ}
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
  have hst := stInv_locK hL hW hsupp (by omega)
  have hrun := QUGCdRun.h1_wRunC hsupp.start rfl k hsupp.clock k le_rfl
  -- the cores of gate below one
  have hmiss := QULp.miss_loc hL hW (fun k => (hmg k).trans (hgK k)) hKm1 hm hg1 hgm hSm hk hw hl hmid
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
    hsupp.start (QUGCdReg2.pcoh_start _ _ _ _ _ _) rfl k
    (fun i hi => ⟨QUGCdReg.reg_runLD hW (F.D L) (QPT2Moment.sample (coords e) ω) (by omega),
      QUGCdReg.cells_runLD hW (F.D L) (QPT2Moment.sample (coords e) ω) (by omega)⟩)
    (fun i hi => hsupp.formal i hi) k le_rfl).1
  have hasupF := QUDRSupp.atomSupp_of hF.s hF.ts
  refine ⟨QULfRun.lg_of_stInv par' (WT F par' γ (QPLR.wL e ω)) hst (hmg k) hmiss hcl,
    QULfVal.nearOK_of hgf hst.book (QULp.bb_of_rIso e' hM.bb) hclK,
    I1RPRun.NearOK.of hM.nearInv
      (I1RPRun.posClos_of_diam (QULk.posDiam_of_allDiam hdF) hreachK),
    QULfVal.valSt_of ⟨hst.osup, hasup, hclK, QULfVal.rq_of_part _ (QULfVal.part_eq par'
      (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0 _ I1Geom.reg0 (decH r.1) rfl
      (decH_sorted r.1) k)⟩ hasupF (QLPass.allClos_of_diam hdF hreachK)⟩

end Supp

/-! ## 3. `LocPassR` and `OutR` from the operator clauses under the premises -/

open QPConstEx

theorem passOut {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) : QFTyIPC.PassOutStmt Crec P := by
  intro γ hγ hOU
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hCA := (QUSur.hCA_F3g (Crec := Crec)) P QUConst.qStar γ
  refine ⟨?_, ?_⟩
  · refine QFTyIPC.locPassR_of_prem fun L e r ω H μ j hW hL0 k hk hprem => ?_
    obtain ⟨hw, hl, -, hmid⟩ := id hprem
    obtain ⟨hopL, hopF⟩ := hOU L e r ω H μ j hW hL0 k hk hprem
    have hsupp := locSuppK_of_opIn hL hCA hW (k := k) (by omega) (fun t ht => hopL t ht.le) hopF
    refine passLK hL hW (Kg := (QUFinP.KgBg Crec) P QUConst.qStar 4000 0 L e j)
      (fun k => QULk.KmT_sub_KgT 0 _ _ _ L e j k) (fun k => QULk.KgT_sub_KT 0 _ _ _ L e j k)
      (fun k => QULk.KT_succ_sub_KmT 0 _ _ _ L e j k) (fun k _ => QULk.margin 0 _ _ _ L e j k)
      (fun k => QULk.KgT_succ_sub 0 _ _ _ L e j k)
      ((QULq.gateMargin_F3Bg (Crec := Crec)) P QUConst.qStar γ 0 _ _ L e j)
      ((QUFinP.hSm_Bg (Crec := Crec)) P QUConst.qStar γ (by norm_num) (by norm_num) L e j (QPLR.wL e ω))
      hsupp hk (D := 617 * aT (k + 1))
      (QULp.allDiam_formalLg P QUConst.qStar hL hW (k := k) (by omega))
      (QULp.allDiam_complLg P QUConst.qStar hL hW (k := k) (by omega)) ?_
      (fun k' hk' => hw k' (by omega)) hl hmid
    intro x hx y h1 h2
    have hp : 617 * aT (k + 1) ≤ QULd.pF 4000 k := Nat.mul_le_mul_right _ (by norm_num)
    exact QULk.reachMargin 0 _ _ _ L e j k x hx y (by omega) (by omega)
  · refine QFTyIPC.underLocRest_of_prem fun L e r ω H μ j hW hL0 k hk hprem => ?_
    obtain ⟨hopL, hopF⟩ := hOU L e r ω H μ j hW hL0 k hk hprem
    exact ⟨QUSup.outF_of_opIn hL hCA hW (k := k) (by omega) hopF _,
      QUSup.outC_of_opIn hL hCA hW (k := k) (by omega) hopL _⟩

end QFTyIPass
