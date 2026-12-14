import imbrie.QUZjForm
import imbrie.QUZjIv
import imbrie.I1OpRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QLRun
import imbrie.QUZfDefs
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QUZjJoint · the joint induction with the zone bundle at `F3`, QULk's final families (item 5)

Log `imbrie/QU_ZJ_log.md` §5. QULi's induction `pass k → mid k → clock k → iv (k+1)` (`QULi.ivmid_row2`)
with the local clocks in zone form (`ivmidZ_row`), at a row witness of `F3` on positive volume, families
`K = KT`, `Km = KmT`, `Kg = KgT` (gate depth `gdA`, `833 ≤ c_p ≤ 4000`, `r0 ≤ 481`), zones `K, K, Km, Km`.

Discharged inside the induction (no hypothesis left for them):
* the local pass `PassCZ` at `k` (`passZ_locZ`): gate by `miss_locZ` (witness's clocks `QULk.w_F3A`, local
  zone clocks and `mid` below `k`), the bundle `ZC (K k)` of the local completed state by `zc_run_F3`
  (`gs` below `k` from the metadata assignment, `recD` by item 1, `diam` by `QULp.allDiam_complL`),
  `RegF` by `regF_loc`, `ZInv (K k)` of the local formal state by `zf_run` with `clockF_F3` (item 3);
* `mid k`: `mid_passZ`; the local zone clock at `k`: `InterOK` (QULh's `interC_loc`, `interF_loc`), the
  zone invariants of both intermediate states (`zc_run_F3`, `zf_run`), `AsgStZ` of both from `AsgMR`;
* `iv (k+1)`: `iv_rowZ` (item 4); `iv 0`: `QULcH0.iv0_T1`.

**Named residuals** (per clock `k < j + 1`):
1. `hrq`: the window clause `QULi.RqAt` (QULi's `RqT1`, unchanged);
2. `hasg`: QULh's metadata assignment clauses `AsgMR` of the local FORMAL state after the pass at `Km k`
   (`gs_loc`'s input; from the agreement of the two formal runs after the pass on a box `A` and the reach
   of `Km k` in `A`: QULh's `asgMR_of_agree`, residual `QUFinPKB.ReachR`);
3. `hin`: `ClockFIn` (Hermiticity of the local formal state after the pass, (G4) there, tables inside one
   cell of the local formal state).

**`ivmidZ_F3`** returns `iv` at every clock `≤ j + 1`, `mid` and the local zone clocks below `j + 1`, and
the zone bundles of both local runs (`ZC` along the completed run, `ZF` along the formal run). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun QPRun QPT1Def QPT1Price
  QPRLT1 QLRun QUZ

variable {L : ℕ}

section F3
open QPConstEx QXFinal3

variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j : ℕ}

/-- **`GuardSepZ` at `Km k` of the local completed state after the pass**, from `AsgMR` of the local formal
state (QULh's roster identity; `gs_loc`'s last step). -/
theorem gsC_of_asg (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {V : Finset (Fin L)} {k : ℕ} (hk : k < j + 1)
    (hasg : QULh.AsgMR ((F3 P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) V) :
    QUSv.GuardSepZ ((F3 P q).Pr γ (QPLR.wL e ω))
      (QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k)
      (birthsAt (decH r.1) k) V := by
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).2
  exact QUSv.GuardSepZ.of_asgMR (hasg.rIso e'.symm)
    (QUGCdReg.reg_runLD hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (by omega))

/-- `AsgStZ` from `AsgMR`. -/
theorem asgStZ_of_asgMR {P' : Params} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {V : Finset (Fin L)} (h : QULh.AsgMR P' Z bs V) : QUZ.C.AsgStZ P' Z bs V :=
  ⟨fun c hc hB hS => (h.asg c hc hB hS).toAsgIn, fun c hc hB => (h.out c hc hB).toAsgIn⟩

/-- **`ZF (K 0)` at the start of the local formal run** (the start is exact: QUZf's `zc_wRunC_zero`). -/
theorem zf_start (Z : Finset (Fin L)) : ZF Z (fZL (F3 P q) par' γ L e r ω 0).st := by
  have h0 := QUSup.startS_fstartY_any ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).n γ) (maskL e r)
    (QPLR.wL e ω) 0 L ((F3 P q).plus L)
  have hz := F.zc_wRunC_zero par' (WT (F3 P q) par' γ (QPLR.wL e ω)) ((F3 P q).D L) (QPLR.wL e ω) 0 _
    I1Geom.reg0 (decH r.1) h0 (fun c => ⟨_, Partition.single_cell c⟩) rfl Z
  exact ⟨hz.s, hz.dg, hz.j5⟩

/-- **`ZF` along the local formal run at `F3`** (`zf_run` with `clockF_F3`), every clock `≤ j + 1` and
after every pass `< j + 1`, from the residuals `hasg`, `hin`. -/
theorem zf_loc_F3 (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hasg : ∀ k < j + 1, QULh.AsgMR ((F3 P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) (KmA P q cp r0 L e j k))
    (hin : ∀ k < j + 1, ClockFIn P q (par' := par') (γ := γ) cp r0 L e r ω j k) :
    (∀ k ≤ j + 1, ZF (KA P q cp r0 L e j k) (fZL (F3 P q) par' γ L e r ω k).st) ∧
      (∀ k < j + 1, ZF (KmA P q cp r0 L e j k)
        (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)).st) :=
  zf_run par' (WT (F3 P q) par' γ (QPLR.wL e ω)) ((F3 P q).D L) (QPLR.wL e ω) 0 _ I1Geom.reg0 (decH r.1)
    rfl (decH_sorted r.1) _ _ (j + 1) (zf_start P q _)
    (fun k hk => clockF_F3 P q hL hW hcp hk (hasg k hk) (hin k hk))

/-- **Item 5: the joint induction with the zone bundle at `F3`, QULk's final families.** At a row witness
on positive volume, from the three named residuals `hrq` (windows), `hasg` (metadata assignment of the local
formal state after each pass), `hin` (`ClockFIn`): `iv` at every clock `≤ j + 1`, `mid` and the local zone
clocks `LClockZ` (zones `K, K, Km, Km`) at every clock `< j + 1`, and the zone bundle `ZC (K k)` of the local
completed run at every clock `≤ j + 1`. -/
theorem ivmidZ_F3 (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hrq : ∀ k < j + 1, QULi.RqAt ((F3 P q).Pr γ ω) ((F3 P q).Pr γ (QPLR.wL e ω)) (KmA P q cp r0 L e j k)
      (KA P q cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k) (QULi.fL (F3 P q) γ L e r ω k))
    (hasg : ∀ k < j + 1, QULh.AsgMR ((F3 P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) (KmA P q cp r0 L e j k))
    (hin : ∀ k < j + 1, ClockFIn P q (par' := par') (γ := γ) cp r0 L e r ω j k) :
    (∀ k ≤ j + 1, LocEq (KA P q cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k)
      (QULi.fL (F3 P q) γ L e r ω k)) ∧
    (∀ k < j + 1, LocEq (KmA P q cp r0 L e j k)
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (QULi.fW (F3 P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3 P q) γ L e r ω k))) ∧
    (∀ k < j + 1, LClockZ (F3 P q) par' γ L e r ω (KA P q cp r0 L e j) (KmA P q cp r0 L e j)
      (KA P q cp r0 L e j) (KA P q cp r0 L e j) (KmA P q cp r0 L e j) (KmA P q cp r0 L e j) k) ∧
    (∀ k ≤ j + 1, ZC (KA P q cp r0 L e j k)
      (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k)) := by
  have hcp6 : 617 ≤ cp := by omega
  have hZF := zf_loc_F3 P q hL hW hcp hasg hin
  have hgs := fun k (hk : k < j + 1) => gsC_of_asg P q hL hW hk (hasg k hk)
  -- the bundle of the completed run up to `N`, from the induction state below `N - 1`
  have hzc := fun (N : ℕ) (hN : N ≤ j + 1)
      (hl : ∀ k', k' + 1 < N → LClockZ (F3 P q) par' γ L e r ω (KA P q cp r0 L e j) (KmA P q cp r0 L e j)
        (KA P q cp r0 L e j) (KA P q cp r0 L e j) (KmA P q cp r0 L e j) (KmA P q cp r0 L e j) k')
      (hmid : ∀ k', k' + 1 < N → LocEq (KmA P q cp r0 L e j k')
        (I1JPass.gpassF ((F3 P q).Pr γ ω) (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
          ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k'))
        (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L)
          (F3 P q).par ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k'))) =>
    zc_run_F3 P q hL hW hL0 hcp hcp' hr0 hN hl hmid (fun k hk => hgs k (by omega))
  have hiv := ivmidZ_row (K := KA P q cp r0 L e j) (Km := KmA P q cp r0 L e j)
    (Zy := KA P q cp r0 L e j) (Zf := KA P q cp r0 L e j) (Zq := KmA P q cp r0 L e j)
    (Zq' := KmA P q cp r0 L e j) hL hW (QULk.KmT_sub_clip r0 _ _ _ L e j) (QULk.KmT_sub_KT r0 _ _ _ L e j)
    (QULk.KT_succ_sub_KmT r0 _ _ _ L e j) (fun k _ => QULk.margin r0 _ _ _ L e j k)
    (fun k hk => QULk.w_F3A P q hcp6 hL r0 L e r ω H μ j hW k hk)
    (fun k hk hlc _ hmid => by
      have hmiss := miss_locZ (Kg := KgA P q cp r0 L e j) hL hW (QULk.KmT_sub_KT r0 _ _ _ L e j)
        (QULk.KT_succ_sub_KmT r0 _ _ _ L e j) (fun k' _ => QULk.margin r0 _ _ _ L e j k')
        (QULk.KgT_succ_sub r0 _ _ _ L e j) (QULk.gateMargin_F3A P q γ r0 _ _ L e j)
        (QULp.hSm_QULk P q γ hcp' hr0 L e j (QPLR.wL e ω)) hk
        (fun k' hk' => QULk.w_F3A P q hcp6 hL r0 L e r ω H μ j hW k' (by omega)) hlc hmid
      have hz := (hzc k (by omega) (fun k' hk' => hlc k' (by omega)) (fun k' hk' => hmid k' (by omega))).1
        k le_rfl
      exact passZ_locZ hL hW (Kg := KgA P q cp r0 L e j) (QULk.KmT_sub_KgT r0 _ _ _ L e j)
        (QULk.KgT_sub_KT r0 _ _ _ L e j) hk (QULp.allDiam_formalL P q hL hW (by omega))
        (QULp.allDiam_complL P q hL hW (by omega))
        (fun x hx y h1 h2 => by
          have hp : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp6
          exact QULk.reachMargin r0 _ _ _ L e j k x hx y (by omega) (by omega))
        hmiss hz (regF_loc hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) hk)
        (hZF.1 k (by omega)).s (QULk.KmT_sub_KT r0 _ _ _ L e j k))
    (fun k hk hlc hpass _ hmid => by
      have hz := (hzc (k + 1) (by omega) (fun k' hk' => hlc k' (by omega))
        (fun k' hk' => hmid k' (by omega))).2 k (Nat.lt_succ_self k)
      obtain ⟨e'⟩ := (QULh.sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).2
      exact ⟨hpass, QULh.interC_loc hL hW hk, QULh.interF_loc hL hW hk,
        ⟨hz.s, (hZF.2 k hk).s, subset_rfl, subset_rfl, asgStZ_of_asgMR ((hasg k hk).rIso e'.symm),
          asgStZ_of_asgMR (hasg k hk)⟩⟩)
    hrq (QULcH0.iv0_T1 hW hL0 (fun x hx => QULk.KT_mem r0 _ _ _ L e j hx))
  refine ⟨hiv.1, hiv.2.1, hiv.2.2, ?_⟩
  exact (hzc (j + 1) le_rfl (fun k' hk' => hiv.2.2 k' (by omega))
    (fun k' hk' => hiv.2.1 k' (by omega))).1

end F3

end QUZi

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QUZi
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun QPRun QPT1Def QPT1Price
  QPRLT1 QLRun QUZ
variable {L : ℕ}
open QXFinal3
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j : ℕ}

theorem gsC_of_asgg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {V : Finset (Fin L)} {k : ℕ} (hk : k < j + 1)
    (hasg : QULh.AsgMR ((F3g Crec P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (fZL (F3g Crec P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) V) :
    QUSv.GuardSepZ ((F3g Crec P q).Pr γ (QPLR.wL e ω))
      (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k)
      (birthsAt (decH r.1) k) V := by
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).2
  exact QUSv.GuardSepZ.of_asgMR (hasg.rIso e'.symm)
    (QUGCdReg.reg_runLD hW ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) (by omega))

theorem zf_startg (Z : Finset (Fin L)) : ZF Z (fZL (F3g Crec P q) par' γ L e r ω 0).st := by
  have h0 := QUSup.startS_fstartY_any ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).n γ) (maskL e r)
    (QPLR.wL e ω) 0 L ((F3g Crec P q).plus L)
  have hz := F.zc_wRunC_zero par' (WT (F3g Crec P q) par' γ (QPLR.wL e ω)) ((F3g Crec P q).D L) (QPLR.wL e ω) 0 _
    I1Geom.reg0 (decH r.1) h0 (fun c => ⟨_, Partition.single_cell c⟩) rfl Z
  exact ⟨hz.s, hz.dg, hz.j5⟩

end QUZi
