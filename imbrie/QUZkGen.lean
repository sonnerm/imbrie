import imbrie.QUZjClose
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QLRun
import imbrie.QUZfDefs
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QUZkGen · the joint induction at any gate depth, with the post-pass agreement derived INSIDE it

Log `imbrie/QU_ZK_log.md` §1. QUZj's `ivmidZ_F3A` asked, per clock `k`, the agreement `hagree` of the two
formal runs after the pass on `Kg k`, and fed it to QULr's atom-only `asgMR_of_agreeA`. Here that agreement
is DERIVED at clock `k` from `iv k` and the wide pass at a pair `(A k, K k)` (QULh's `agree_of_wide` in zone
form: `midStepZ` with `ValStZ`), for any agreement family `A` with

* `hwide`: every site within `617 a_{k+1}` of `A k` lies in `K k` (the pre-pass formal diameters,
  `QULk.allDiam_wit`, `QULp.allDiam_formalL`);
* `hreach`: every site within `762 a_{k+1}` of `Km k` lies in `A k` (the post-pass atom diameter
  `QULr.allDiam_postL`, for `QULr.ReachAtom`; no pending reach is needed);
* `hrqA`: QULi's windows `RqAt (A k) (K k)` (which give `RqAt (Km k) (K k)` by monotonicity).

The only zone input `ValStZ` reads of the local formal state is `ZInv (K k)`, which the local pass of
clock `k` (`LPassZ`, field `val.z'`) carries. So `hasg k` (QULh's `AsgMR` at `Km k`) is available once the
local pass and `iv` of clock `k` are, i.e. inside QUZi's induction order `pass k → mid k → clock k →
iv (k+1)` (`ivmidZ_row`): `hasg` below `k` is rebuilt from the local zone clocks below `k`.

Everything is stated for QULk's families at an ARBITRARY gate depth `gd` (`KG`, `KmG`, `KgG`) with the two
inputs that QUZj took from `gdA`: the gate depth bound `hgd` (`boxRad k + g_k ≤ gd (k+1)`, for the gate
margin and the witness's clocks `QULk.w_F3g`) and the guard inclusion `hSm`.

* `clockOpen_g`, `zc_run_g`, `clockF_g`, `zf_loc_g`: QUZj's `clockOpen_F3`, `zc_run_F3`, `clockF_F3` (with
  `ClockFIn` discharged inline), `zf_loc_F3` at `gd`;
* **`agreeZ_g`**: the agreement after the pass on `A k` from `iv k` and `ZInv (K k)` of the local formal state;
* **`asgMR_g`**: QULh's `AsgMR` at `Km k` from it;
* **`ivmidZ_g`**: the joint induction with NO agreement input; outputs `iv`, `mid`, `LClockZ`, `ZC` and the
  agreement on `A k` at every clock. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 QLRun QUZ QPConstEx QXFinal3

variable {L : ℕ}

/-- QULk's family `K` at `F3`, pass increment `pF cp`, any gate depth `gd`. -/
abbrev KG (P : DisorderLaw) (q : Par) (gd : ℕ → ℕ) (cp r0 : ℕ) (L : ℕ) (e : CD.Key) (j : ℕ) :
    ℕ → Finset (Fin L) :=
  QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j

/-- QULk's family `Km` at any gate depth. -/
abbrev KmG (P : DisorderLaw) (q : Par) (gd : ℕ → ℕ) (cp r0 : ℕ) (L : ℕ) (e : CD.Key) (j : ℕ) :
    ℕ → Finset (Fin L) :=
  QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j

/-- QULk's family `Kg` at any gate depth. -/
abbrev KgG (P : DisorderLaw) (q : Par) (gd : ℕ → ℕ) (cp r0 : ℕ) (L : ℕ) (e : CD.Key) (j : ℕ) :
    ℕ → Finset (Fin L) :=
  QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j

section G
variable (P : DisorderLaw) (q : Par) (gd : ℕ → ℕ) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j : ℕ}

/-- **`clockOpen_F3` at any gate depth** (`hgd`: the gate margin and the witness's clocks; `hSm`: the guards
of births with box in `Q` lie in `Km`). -/
theorem clockOpen_g (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {cp r0 : ℕ} (hcp : 617 ≤ cp)
    (hgd : ∀ k, QULfGate.boxRad (F3 P q) γ k + QUGSep.gk (F3 P q).par k ≤ gd (k + 1))
    (hSm : ∀ k' (S : PP.Iv), (boxS (F3 P q).bp ((F3 P q).Pr γ (QPLR.wL e ω)) 0 L (k' + 1) S).sites ⊆
      resBox e → clip L S ⊆ KmG P q gd cp r0 L e j k')
    {Zy Zf Zq Zq' : ℕ → Finset (Fin L)} {k : ℕ} (hk : k < j + 1)
    (hl : ∀ k' < k, LClockZ (F3 P q) par' γ L e r ω (KG P q gd cp r0 L e j) (KmG P q gd cp r0 L e j)
      Zy Zf Zq Zq' k')
    (hmid : ∀ k' < k, LocEq (KmG P q gd cp r0 L e j k')
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
        ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k'))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L)
        (F3 P q).par ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k')))
    (gs : QUSv.GuardSepZ ((F3 P q).Pr γ (QPLR.wL e ω))
      (QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k)
      (birthsAt (decH r.1) k) (KmG P q gd cp r0 L e j k)) :
    ClockOpen (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (KmG P q gd cp r0 L e j)
      (fun k => 617 * aT (k + 1)) (fun k => 348 * aT (k + 1)) k where
  gs := gs
  gate := gateOne_locZ hL hW (QULk.KmT_sub_KT r0 _ _ _ L e j) (QULk.KT_succ_sub_KmT r0 _ _ _ L e j)
    (fun k' _ => QULk.margin r0 _ _ _ L e j k') (QULk.KgT_succ_sub r0 _ _ _ L e j)
    (QULk.gateMargin r0 _ _ gd L e j hgd) hSm hk
    (fun k' hk' => QULk.w_F3g P q hcp hL r0 hgd L e r ω H μ j hW k' (by omega)) hl hmid
    (km_sub_kg r0 _ _ _ L e j k)
  diam := QULp.allDiam_complL P q hL hW (by omega)
  recD := recD_loc_F3_348 P q hL hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (by omega)

/-- **`zc_run_F3` at any gate depth.** -/
theorem zc_run_g (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hgd : ∀ k, QULfGate.boxRad (F3 P q) γ k + QUGSep.gk (F3 P q).par k ≤ gd (k + 1))
    (hSm : ∀ k' (S : PP.Iv), (boxS (F3 P q).bp ((F3 P q).Pr γ (QPLR.wL e ω)) 0 L (k' + 1) S).sites ⊆
      resBox e → clip L S ⊆ KmG P q gd cp r0 L e j k')
    {Zy Zf Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ} (hN : N ≤ j + 1)
    (hl : ∀ k', k' + 1 < N → LClockZ (F3 P q) par' γ L e r ω (KG P q gd cp r0 L e j)
      (KmG P q gd cp r0 L e j) Zy Zf Zq Zq' k')
    (hmid : ∀ k', k' + 1 < N → LocEq (KmG P q gd cp r0 L e j k')
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
        ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k'))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L)
        (F3 P q).par ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k')))
    (gs : ∀ k < N, QUSv.GuardSepZ ((F3 P q).Pr γ (QPLR.wL e ω))
      (QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k)
      (birthsAt (decH r.1) k) (KmG P q gd cp r0 L e j k)) :
    (∀ k ≤ N, ZC (KG P q gd cp r0 L e j k)
      (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k)) ∧
      (∀ k < N, ZC (KmG P q gd cp r0 L e j k)
        ⟨QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k,
          (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k).F,
          (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k).gt⟩) :=
  zc_run_loc hL hW (I1HistAdm.ofReg_mono _) hL0 ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) _ _ _ _ _
    (famZ_F3 P q gd hcp L e j (fun _ => le_rfl)) hN
    (fun k hk => clockOpen_g P q gd hL hW (by omega) hgd hSm (by omega)
      (fun k' hk' => hl k' (by omega)) (fun k' hk' => hmid k' (by omega)) (gs k hk))

/-- **`clockF_F3` at any gate depth, with `ClockFIn` discharged** (`herm_fZL`, `g4_fZL`, `table_fZL`): the
only input left is QULh's `AsgMR` of the formal intermediate state at `Km k`. -/
theorem clockF_g (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) {k : ℕ}
    (hk : k < j + 1)
    (hasg : QULh.AsgMR ((F3 P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) (KmG P q gd cp r0 L e j k)) :
    ClockF par' (WT (F3 P q) par' γ (QPLR.wL e ω)) ((F3 P q).D L) (QPLR.wL e ω) 0
      (FC.fstartY ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 L
        ((F3 P q).plus L)) I1Geom.reg0 (decH r.1) (KG P q gd cp r0 L e j) (KmG P q gd cp r0 L e j) k where
  fm := by
    have hM := (QULh.minv_runL hL hW k (by omega)).1
    exact ⟨cellInt_idem _ _, hM.book.ord, fun j' hj => (hM.book.pos j' hj).2, bareF_fZL k,
      table_fZL hL hW hL0 hk⟩
  pass := by
    have hf := famZ_F3 P q gd hcp L e j (Dr := fun k => 348 * aT (k + 1)) (r0 := r0)
      (fun _ => le_rfl)
    exact box_sub_zonePassR _ (QULp.allDiam_formalL P q hL hW (by omega))
      (cellD_fZL hW (I1HistAdm.ofReg_mono _) (by omega)) (recD_fZL_F3 P q hL hW (by omega))
      (hf.hR1 k) (hf.hR2 k) (hf.reach k)
  step := stepZ_of (QUGCdReg.reg_runLD hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (by omega))
    (QUGCdReg.cells_runLD hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (by omega))
    (QUSv.GuardSepZ.of_asgMR hasg
      (QUGCdReg.reg_runLD hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (by omega)))
    (herm_fZL k).2 (bareF_gpassF _ (bareF_fZL k)) (fun τ _ q' hq' => g4_fZL hL hW hk τ q' hq')
  next := QUSv.box_sub_zoneStep (QULk.KT_succ_sub_KmT r0 _ _ _ L e j k) (QULk.margin r0 _ _ _ L e j k)
    (glen_loc hW k)

/-- **`ZF` along the local formal run up to `N ≤ j + 1`** from `AsgMR` at the clocks below `N`. -/
theorem zf_loc_g (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) {N : ℕ}
    (hN : N ≤ j + 1)
    (hasg : ∀ k < N, QULh.AsgMR ((F3 P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) (KmG P q gd cp r0 L e j k)) :
    (∀ k ≤ N, ZF (KG P q gd cp r0 L e j k) (fZL (F3 P q) par' γ L e r ω k).st) ∧
      (∀ k < N, ZF (KmG P q gd cp r0 L e j k)
        (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k)).st) :=
  zf_run par' (WT (F3 P q) par' γ (QPLR.wL e ω)) ((F3 P q).D L) (QPLR.wL e ω) 0 _ I1Geom.reg0 (decH r.1)
    rfl (decH_sorted r.1) _ _ N (zf_start P q _)
    (fun k hk => clockF_g P q gd hL hW hL0 hcp (by omega) (hasg k hk))

/-- **The agreement of the two formal runs after the pass of clock `k` on `A k`** (QULh's `agree_of_wide`
in zone form): from `iv k` on `K k`, the zone invariant `ZInv (K k)` of the local formal state, the wide
margin `617 a_{k+1}` from `A k` to `K k` and the windows at `(A k, K k)`. -/
theorem agreeZ_g (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {cp r0 : ℕ} {A : Finset (Fin L)} {k : ℕ} (hk : k < j + 1)
    (hwide : ∀ x ∈ A, ∀ y : Fin L, y.val ≤ x.val + 617 * aT (k + 1) → x.val ≤ y.val + 617 * aT (k + 1) →
      y ∈ KG P q gd cp r0 L e j k)
    (hrqA : QULi.RqAt ((F3 P q).Pr γ ω) ((F3 P q).Pr γ (QPLR.wL e ω)) A (KG P q gd cp r0 L e j k)
      (QULi.fW (F3 P q) γ L ω μ H k) (QULi.fL (F3 P q) γ L e r ω k))
    (hz : QUSv.ZInv (KG P q gd cp r0 L e j k) (QULi.fL (F3 P q) γ L e r ω k).st)
    (hiv : LocEq (KG P q gd cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k) (QULi.fL (F3 P q) γ L e r ω k)) :
    LocEq A (I1JPass.gpassF ((F3 P q).Pr γ ω) (QULi.fW (F3 P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3 P q) γ L e r ω k)) := by
  have hAK : A ⊆ KG P q gd cp r0 L e j k := fun x hx => hwide x hx x (Nat.le_add_right _ _)
    (Nat.le_add_right _ _)
  have hdW := (QULk.allDiam_wit P q hL hW k).1
  have hd := QULp.allDiam_formalL P q hL hW (k := k) (by omega)
  have hA : PX.FH.Adm (PX.FH.FPar.ofReg (F3 P q).par) _ _ PX.FH.CC.empty H := hW.2.1
  have hM := (PX.LR.minv_run_core (QULk.lrParHyp_F3 P q γ hL ω) ((F3 P q).D L) μ ω 0 ((F3 P q).plus L)
    hA k).1
  exact midStepZ (QULi.sameMeta_Pr (F3 P q) γ ω (QPLR.wL e ω)) hAK
    (I1RPRun.NearOK.of hM.nearInv (I1RPRun.posClos_of_diam (QULk.posDiam_of_allDiam hdW) hwide))
    (I1RPRun.NearOK.of ((QULh.minv_runL hL hW k (by omega)).1.nearInv)
      (I1RPRun.posClos_of_diam (QULk.posDiam_of_allDiam hd) hwide))
    ⟨QULi.sameVal_Pr (F3 P q) γ ω (QPLR.wL e ω), zinv_fW hL hW k Finset.univ, hz, Finset.subset_univ _,
      hAK, QLPass.allClos_of_diam hdW hwide, QLPass.allClos_of_diam hd hwide, hrqA⟩ hiv

/-- **QULh's `AsgMR` at `Km k` from the agreement on `A k`** and the reach `762 a_{k+1}` of `Km k` in `A k`
(atoms only, QULr's `asgMR_of_agreeA`). -/
theorem asgMR_g (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {cp r0 : ℕ} {A : Finset (Fin L)} {k : ℕ} (hk : k < j + 1)
    (hreach : ∀ x ∈ KmG P q gd cp r0 L e j k, ∀ y : Fin L, y.val ≤ x.val + 762 * aT (k + 1) →
      x.val ≤ y.val + 762 * aT (k + 1) → y ∈ A)
    (hagree : LocEq A (I1JPass.gpassF ((F3 P q).Pr γ ω) (QULi.fW (F3 P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3 P q) γ L e r ω k))) :
    QULh.AsgMR ((F3 P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) (KmG P q gd cp r0 L e j k) :=
  QULr.asgMR_of_agreeA hagree (QULh.interF_loc (par' := par') hL hW hk)
    (QULr.ReachAtom.of_diam hreach (QULr.allDiam_postL P q hL hW (by omega)))
    (QULh.a0_loc hW k) (QULr.g4F_loc hL hW hk)
    (fun c hc hB => QULh.asgM_formal_runT hL hW k c (QULh.trips_loc hW hc) hB)

/-- **The joint induction at any gate depth with the agreement derived inside it.** At a row witness of
`F3` on positive volume, QULk's families at the gate depth `gd` (`833 ≤ c_p`), an agreement family `A`
with the wide margin `hwide`, the atom reach `hreach` and the windows `hrqA`: `iv` at every clock `≤ j + 1`;
`mid`, the local zone clocks and the agreement on `A k` at every clock `< j + 1`; `ZC (K k)` along the local
completed run at every clock `≤ j + 1`. No agreement and no `AsgMR` hypothesis. -/
theorem ivmidZ_g (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hgd : ∀ k, QULfGate.boxRad (F3 P q) γ k + QUGSep.gk (F3 P q).par k ≤ gd (k + 1))
    (hSm : ∀ k' (S : PP.Iv), (boxS (F3 P q).bp ((F3 P q).Pr γ (QPLR.wL e ω)) 0 L (k' + 1) S).sites ⊆
      resBox e → clip L S ⊆ KmG P q gd cp r0 L e j k')
    (A : ℕ → Finset (Fin L))
    (hwide : ∀ k, ∀ x ∈ A k, ∀ y : Fin L, y.val ≤ x.val + 617 * aT (k + 1) →
      x.val ≤ y.val + 617 * aT (k + 1) → y ∈ KG P q gd cp r0 L e j k)
    (hreach : ∀ k, ∀ x ∈ KmG P q gd cp r0 L e j k, ∀ y : Fin L, y.val ≤ x.val + 762 * aT (k + 1) →
      x.val ≤ y.val + 762 * aT (k + 1) → y ∈ A k)
    (hrqA : ∀ k < j + 1, QULi.RqAt ((F3 P q).Pr γ ω) ((F3 P q).Pr γ (QPLR.wL e ω)) (A k)
      (KG P q gd cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k) (QULi.fL (F3 P q) γ L e r ω k)) :
    (∀ k ≤ j + 1, LocEq (KG P q gd cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k)
      (QULi.fL (F3 P q) γ L e r ω k)) ∧
    (∀ k < j + 1, LocEq (KmG P q gd cp r0 L e j k)
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (QULi.fW (F3 P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3 P q) γ L e r ω k))) ∧
    (∀ k < j + 1, LClockZ (F3 P q) par' γ L e r ω (KG P q gd cp r0 L e j) (KmG P q gd cp r0 L e j)
      (KG P q gd cp r0 L e j) (KG P q gd cp r0 L e j) (KmG P q gd cp r0 L e j) (KmG P q gd cp r0 L e j) k) ∧
    (∀ k < j + 1, LocEq (A k)
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (QULi.fW (F3 P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3 P q) γ L e r ω k))) ∧
    (∀ k ≤ j + 1, ZC (KG P q gd cp r0 L e j k)
      (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k)) := by
  have hcp6 : 617 ≤ cp := by omega
  have hKmA : ∀ k, KmG P q gd cp r0 L e j k ⊆ A k := fun k x hx =>
    hreach k x hx x (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hrq : ∀ k < j + 1, QULi.RqAt ((F3 P q).Pr γ ω) ((F3 P q).Pr γ (QPLR.wL e ω))
      (KmG P q gd cp r0 L e j k) (KG P q gd cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k)
      (QULi.fL (F3 P q) γ L e r ω k) := fun k hk e' g hg => hrqA k hk e' g (hg.trans (hKmA k))
  -- the agreement and the assignment clauses at clock `k` from the local pass of `k` and `iv k`
  have hag : ∀ k < j + 1, LPassZ (F3 P q) par' γ L e r ω (KG P q gd cp r0 L e j) (KmG P q gd cp r0 L e j)
      (KG P q gd cp r0 L e j) (KG P q gd cp r0 L e j) k →
      LocEq (KG P q gd cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k) (QULi.fL (F3 P q) γ L e r ω k) →
      LocEq (A k) (I1JPass.gpassF ((F3 P q).Pr γ ω) (QULi.fW (F3 P q) γ L ω μ H k))
        (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3 P q) γ L e r ω k)) :=
    fun k hk hp hiv => agreeZ_g P q gd hL hW hk (hwide k) (hrqA k hk) hp.val.z' hiv
  have hasgOf : ∀ k < j + 1, LPassZ (F3 P q) par' γ L e r ω (KG P q gd cp r0 L e j) (KmG P q gd cp r0 L e j)
      (KG P q gd cp r0 L e j) (KG P q gd cp r0 L e j) k →
      LocEq (KG P q gd cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k) (QULi.fL (F3 P q) γ L e r ω k) →
      QULh.AsgMR ((F3 P q).Pr γ (QPLR.wL e ω))
        (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k))
        (birthsAt (decH r.1) k) (KmG P q gd cp r0 L e j k) :=
    fun k hk hp hiv => asgMR_g P q gd hL hW hk (hreach k) (hag k hk hp hiv)
  have hgs := fun k (hk : k < j + 1) hp hiv => gsC_of_asg P q hL hW hk (hasgOf k hk hp hiv)
  have hiv := ivmidZ_row (K := KG P q gd cp r0 L e j) (Km := KmG P q gd cp r0 L e j)
    (Zy := KG P q gd cp r0 L e j) (Zf := KG P q gd cp r0 L e j) (Zq := KmG P q gd cp r0 L e j)
    (Zq' := KmG P q gd cp r0 L e j) hL hW (QULk.KmT_sub_clip r0 _ _ _ L e j) (QULk.KmT_sub_KT r0 _ _ _ L e j)
    (QULk.KT_succ_sub_KmT r0 _ _ _ L e j) (fun k _ => QULk.margin r0 _ _ _ L e j k)
    (fun k hk => QULk.w_F3g P q hcp6 hL r0 hgd L e r ω H μ j hW k hk)
    (fun k hk hlc hivk hmid => by
      have hmiss := miss_locZ (Kg := KgG P q gd cp r0 L e j) hL hW (QULk.KmT_sub_KT r0 _ _ _ L e j)
        (QULk.KT_succ_sub_KmT r0 _ _ _ L e j) (fun k' _ => QULk.margin r0 _ _ _ L e j k')
        (QULk.KgT_succ_sub r0 _ _ _ L e j) (QULk.gateMargin r0 _ _ gd L e j hgd) hSm hk
        (fun k' hk' => QULk.w_F3g P q hcp6 hL r0 hgd L e r ω H μ j hW k' (by omega)) hlc hmid
      have hz := (zc_run_g P q gd hL hW hL0 hcp hgd hSm (N := k) (by omega)
        (fun k' hk' => hlc k' (by omega)) (fun k' hk' => hmid k' (by omega))
        (fun k' hk' => hgs k' (by omega) (hlc k' hk').pass (hivk k' hk'.le))).1 k le_rfl
      have hZF := (zf_loc_g P q gd hL hW hL0 hcp (N := k) (by omega)
        (fun k' hk' => hasgOf k' (by omega) (hlc k' hk').pass (hivk k' hk'.le))).1 k le_rfl
      exact passZ_locZ hL hW (Kg := KgG P q gd cp r0 L e j) (QULk.KmT_sub_KgT r0 _ _ _ L e j)
        (QULk.KgT_sub_KT r0 _ _ _ L e j) hk (QULp.allDiam_formalL P q hL hW (by omega))
        (QULp.allDiam_complL P q hL hW (by omega))
        (fun x hx y h1 h2 => by
          have hp : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp6
          exact QULk.reachMargin r0 _ _ _ L e j k x hx y (by omega) (by omega))
        hmiss hz (regF_loc hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) hk)
        hZF.s (QULk.KmT_sub_KT r0 _ _ _ L e j k))
    (fun k hk hlc hpass hivk hmid => by
      have hasgk : ∀ k' < k + 1, QULh.AsgMR ((F3 P q).Pr γ (QPLR.wL e ω))
          (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (fZL (F3 P q) par' γ L e r ω k'))
          (birthsAt (decH r.1) k') (KmG P q gd cp r0 L e j k') := by
        intro k' hk'
        rcases Nat.lt_or_ge k' k with h | h
        · exact hasgOf k' (by omega) (hlc k' h).pass (hivk k' (by omega))
        · obtain rfl : k' = k := by omega
          exact hasgOf k' hk hpass (hivk k' le_rfl)
      have hz := (zc_run_g P q gd hL hW hL0 hcp hgd hSm (N := k + 1) (by omega)
        (fun k' hk' => hlc k' (by omega)) (fun k' hk' => hmid k' (by omega))
        (fun k' hk' => gsC_of_asg P q hL hW (by omega) (hasgk k' hk'))).2 k (Nat.lt_succ_self k)
      have hZF := (zf_loc_g P q gd hL hW hL0 hcp (N := k + 1) (by omega) hasgk).2 k (Nat.lt_succ_self k)
      obtain ⟨e'⟩ := (QULh.sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).2
      exact ⟨hpass, QULh.interC_loc hL hW hk, QULh.interF_loc hL hW hk,
        ⟨hz.s, hZF.s, subset_rfl, subset_rfl,
          asgStZ_of_asgMR ((hasgk k (Nat.lt_succ_self k)).rIso e'.symm),
          asgStZ_of_asgMR (hasgk k (Nat.lt_succ_self k))⟩⟩)
    hrq (QULcH0.iv0_T1 hW hL0 (fun x hx => QULk.KT_mem r0 _ _ _ L e j hx))
  obtain ⟨hivA, hmidA, hlcA⟩ := hiv
  have hagA : ∀ k < j + 1, LocEq (A k)
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (QULi.fW (F3 P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3 P q) γ L e r ω k)) :=
    fun k hk => hag k hk (hlcA k hk).pass (hivA k (by omega))
  refine ⟨hivA, hmidA, hlcA, hagA, ?_⟩
  exact (zc_run_g P q gd hL hW hL0 hcp hgd hSm (N := j + 1) le_rfl (fun k' hk' => hlcA k' (by omega))
    (fun k' hk' => hmidA k' (by omega))
    (fun k' hk' => gsC_of_asg P q hL hW hk' (asgMR_g P q gd hL hW hk' (hreach k') (hagA k' hk')))).1

end G

end QUZi

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUZi
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 QLRun QUZ QPConstEx QXFinal3
variable {L : ℕ}

abbrev KGg (P : DisorderLaw) (q : Par) (gd : ℕ → ℕ) (cp r0 : ℕ) (L : ℕ) (e : CD.Key) (j : ℕ) :
    ℕ → Finset (Fin L) :=
  QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j

abbrev KmGg (P : DisorderLaw) (q : Par) (gd : ℕ → ℕ) (cp r0 : ℕ) (L : ℕ) (e : CD.Key) (j : ℕ) :
    ℕ → Finset (Fin L) :=
  QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j

abbrev KgGg (P : DisorderLaw) (q : Par) (gd : ℕ → ℕ) (cp r0 : ℕ) (L : ℕ) (e : CD.Key) (j : ℕ) :
    ℕ → Finset (Fin L) :=
  QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j

end QUZi
namespace QUZi
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 QLRun QUZ QPConstEx QXFinal3
variable {L : ℕ}
variable (P : DisorderLaw) (q : Par) (gd : ℕ → ℕ) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j : ℕ}

theorem clockOpen_gg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {cp r0 : ℕ} (hcp : 617 ≤ cp)
    (hgd : ∀ k, QULfGate.boxRad (F3g Crec P q) γ k + QUGSep.gk (F3g Crec P q).par k ≤ gd (k + 1))
    (hSm : ∀ k' (S : PP.Iv), (boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ (QPLR.wL e ω)) 0 L (k' + 1) S).sites ⊆
      resBox e → clip L S ⊆ (KmGg Crec) P q gd cp r0 L e j k')
    {Zy Zf Zq Zq' : ℕ → Finset (Fin L)} {k : ℕ} (hk : k < j + 1)
    (hl : ∀ k' < k, LClockZ (F3g Crec P q) par' γ L e r ω (KGg Crec P q gd cp r0 L e j) (KmGg Crec P q gd cp r0 L e j)
      Zy Zf Zq Zq' k')
    (hmid : ∀ k' < k, LocEq (KmGg Crec P q gd cp r0 L e j k')
      (I1JPass.gpassF ((F3g Crec P q).Pr γ ω) (LR.fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par
        ((F3g Crec P q).n γ) μ ω 0 ((F3g Crec P q).plus L) H k'))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).D L)
        (F3g Crec P q).par ((F3g Crec P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3g Crec P q).plus L) (decH r.1) k')))
    (gs : QUSv.GuardSepZ ((F3g Crec P q).Pr γ (QPLR.wL e ω))
      (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k)
      (birthsAt (decH r.1) k) (KmGg Crec P q gd cp r0 L e j k)) :
    ClockOpen (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) (KmGg Crec P q gd cp r0 L e j)
      (fun k => 617 * aT (k + 1)) (fun k => 348 * aT (k + 1)) k where
  gs := gs
  gate := gateOne_locZ hL hW (QULk.KmT_sub_KT r0 _ _ _ L e j) (QULk.KT_succ_sub_KmT r0 _ _ _ L e j)
    (fun k' _ => QULk.margin r0 _ _ _ L e j k') (QULk.KgT_succ_sub r0 _ _ _ L e j)
    (QULk.gateMargin r0 _ _ gd L e j hgd) hSm hk
    (fun k' hk' => QULk.w_F3gg P q hcp hL r0 hgd L e r ω H μ j hW k' (by omega)) hl hmid
    (km_sub_kg r0 _ _ _ L e j k)
  diam := QULp.allDiam_complLg P q hL hW (by omega)
  recD := recD_loc_F3_348g P q hL hW ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) (by omega)

theorem zc_run_gg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hgd : ∀ k, QULfGate.boxRad (F3g Crec P q) γ k + QUGSep.gk (F3g Crec P q).par k ≤ gd (k + 1))
    (hSm : ∀ k' (S : PP.Iv), (boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ (QPLR.wL e ω)) 0 L (k' + 1) S).sites ⊆
      resBox e → clip L S ⊆ (KmGg Crec) P q gd cp r0 L e j k')
    {Zy Zf Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ} (hN : N ≤ j + 1)
    (hl : ∀ k', k' + 1 < N → LClockZ (F3g Crec P q) par' γ L e r ω (KGg Crec P q gd cp r0 L e j)
      (KmGg Crec P q gd cp r0 L e j) Zy Zf Zq Zq' k')
    (hmid : ∀ k', k' + 1 < N → LocEq (KmGg Crec P q gd cp r0 L e j k')
      (I1JPass.gpassF ((F3g Crec P q).Pr γ ω) (LR.fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par
        ((F3g Crec P q).n γ) μ ω 0 ((F3g Crec P q).plus L) H k'))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).D L)
        (F3g Crec P q).par ((F3g Crec P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3g Crec P q).plus L) (decH r.1) k')))
    (gs : ∀ k < N, QUSv.GuardSepZ ((F3g Crec P q).Pr γ (QPLR.wL e ω))
      (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k)
      (birthsAt (decH r.1) k) (KmGg Crec P q gd cp r0 L e j k)) :
    (∀ k ≤ N, ZC (KGg Crec P q gd cp r0 L e j k)
      (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k)) ∧
      (∀ k < N, ZC (KmGg Crec P q gd cp r0 L e j k)
        ⟨QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k,
          (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k).F,
          (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k).gt⟩) :=
  zc_run_loc hL hW (I1HistAdm.ofReg_mono _) hL0 ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) _ _ _ _ _
    (famZ_F3g (Crec := Crec) P q gd hcp L e j (fun _ => le_rfl)) hN
    (fun k hk => clockOpen_gg P q gd hL hW (by omega) hgd hSm (by omega)
      (fun k' hk' => hl k' (by omega)) (fun k' hk' => hmid k' (by omega)) (gs k hk))

theorem clockF_gg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) {k : ℕ}
    (hk : k < j + 1)
    (hasg : QULh.AsgMR ((F3g Crec P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (fZL (F3g Crec P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) (KmGg Crec P q gd cp r0 L e j k)) :
    ClockF par' (WT (F3g Crec P q) par' γ (QPLR.wL e ω)) ((F3g Crec P q).D L) (QPLR.wL e ω) 0
      (FC.fstartY ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).n γ) (maskL e r) (QPLR.wL e ω) 0 L
        ((F3g Crec P q).plus L)) I1Geom.reg0 (decH r.1) (KGg Crec P q gd cp r0 L e j) (KmGg Crec P q gd cp r0 L e j) k where
  fm := by
    have hM := (QULh.minv_runL hL hW k (by omega)).1
    exact ⟨cellInt_idem _ _, hM.book.ord, fun j' hj => (hM.book.pos j' hj).2, bareF_fZL k,
      table_fZL hL hW hL0 hk⟩
  pass := by
    have hf := famZ_F3g (Crec := Crec) P q gd hcp L e j (Dr := fun k => 348 * aT (k + 1)) (r0 := r0)
      (fun _ => le_rfl)
    exact box_sub_zonePassR _ (QULp.allDiam_formalLg P q hL hW (by omega))
      (cellD_fZL hW (I1HistAdm.ofReg_mono _) (by omega)) (recD_fZL_F3g P q hL hW (by omega))
      (hf.hR1 k) (hf.hR2 k) (hf.reach k)
  step := stepZ_of (QUGCdReg.reg_runLD hW ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) (by omega))
    (QUGCdReg.cells_runLD hW ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) (by omega))
    (QUSv.GuardSepZ.of_asgMR hasg
      (QUGCdReg.reg_runLD hW ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) (by omega)))
    (herm_fZL k).2 (bareF_gpassF _ (bareF_fZL k)) (fun τ _ q' hq' => g4_fZL hL hW hk τ q' hq')
  next := QUSv.box_sub_zoneStep (QULk.KT_succ_sub_KmT r0 _ _ _ L e j k) (QULk.margin r0 _ _ _ L e j k)
    (glen_loc hW k)

theorem zf_loc_gg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp) {N : ℕ}
    (hN : N ≤ j + 1)
    (hasg : ∀ k < N, QULh.AsgMR ((F3g Crec P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (fZL (F3g Crec P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) (KmGg Crec P q gd cp r0 L e j k)) :
    (∀ k ≤ N, ZF (KGg Crec P q gd cp r0 L e j k) (fZL (F3g Crec P q) par' γ L e r ω k).st) ∧
      (∀ k < N, ZF (KmGg Crec P q gd cp r0 L e j k)
        (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (fZL (F3g Crec P q) par' γ L e r ω k)).st) :=
  zf_run par' (WT (F3g Crec P q) par' γ (QPLR.wL e ω)) ((F3g Crec P q).D L) (QPLR.wL e ω) 0 _ I1Geom.reg0 (decH r.1)
    rfl (decH_sorted r.1) _ _ N (zf_startg (Crec := Crec) P q _)
    (fun k hk => clockF_gg P q gd hL hW hL0 hcp (by omega) (hasg k hk))

theorem agreeZ_gg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {cp r0 : ℕ} {A : Finset (Fin L)} {k : ℕ} (hk : k < j + 1)
    (hwide : ∀ x ∈ A, ∀ y : Fin L, y.val ≤ x.val + 617 * aT (k + 1) → x.val ≤ y.val + 617 * aT (k + 1) →
      y ∈ (KGg Crec) P q gd cp r0 L e j k)
    (hrqA : QULi.RqAt ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).Pr γ (QPLR.wL e ω)) A (KGg Crec P q gd cp r0 L e j k)
      (QULi.fW (F3g Crec P q) γ L ω μ H k) (QULi.fL (F3g Crec P q) γ L e r ω k))
    (hz : QUSv.ZInv (KGg Crec P q gd cp r0 L e j k) (QULi.fL (F3g Crec P q) γ L e r ω k).st)
    (hiv : LocEq (KGg Crec P q gd cp r0 L e j k) (QULi.fW (F3g Crec P q) γ L ω μ H k) (QULi.fL (F3g Crec P q) γ L e r ω k)) :
    LocEq A (I1JPass.gpassF ((F3g Crec P q).Pr γ ω) (QULi.fW (F3g Crec P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3g Crec P q) γ L e r ω k)) := by
  have hAK : A ⊆ (KGg Crec) P q gd cp r0 L e j k := fun x hx => hwide x hx x (Nat.le_add_right _ _)
    (Nat.le_add_right _ _)
  have hdW := (QULk.allDiam_witg P q hL hW k).1
  have hd := QULp.allDiam_formalLg P q hL hW (k := k) (by omega)
  have hA : PX.FH.Adm (PX.FH.FPar.ofReg (F3g Crec P q).par) _ _ PX.FH.CC.empty H := hW.2.1
  have hM := (PX.LR.minv_run_core (QULk.lrParHyp_F3g P q γ hL ω) ((F3g Crec P q).D L) μ ω 0 ((F3g Crec P q).plus L)
    hA k).1
  exact midStepZ (QULi.sameMeta_Pr (F3g Crec P q) γ ω (QPLR.wL e ω)) hAK
    (I1RPRun.NearOK.of hM.nearInv (I1RPRun.posClos_of_diam (QULk.posDiam_of_allDiam hdW) hwide))
    (I1RPRun.NearOK.of ((QULh.minv_runL hL hW k (by omega)).1.nearInv)
      (I1RPRun.posClos_of_diam (QULk.posDiam_of_allDiam hd) hwide))
    ⟨QULi.sameVal_Pr (F3g Crec P q) γ ω (QPLR.wL e ω), zinv_fW hL hW k Finset.univ, hz, Finset.subset_univ _,
      hAK, QLPass.allClos_of_diam hdW hwide, QLPass.allClos_of_diam hd hwide, hrqA⟩ hiv

theorem asgMR_gg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {cp r0 : ℕ} {A : Finset (Fin L)} {k : ℕ} (hk : k < j + 1)
    (hreach : ∀ x ∈ (KmGg Crec) P q gd cp r0 L e j k, ∀ y : Fin L, y.val ≤ x.val + 762 * aT (k + 1) →
      x.val ≤ y.val + 762 * aT (k + 1) → y ∈ A)
    (hagree : LocEq A (I1JPass.gpassF ((F3g Crec P q).Pr γ ω) (QULi.fW (F3g Crec P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3g Crec P q) γ L e r ω k))) :
    QULh.AsgMR ((F3g Crec P q).Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (fZL (F3g Crec P q) par' γ L e r ω k))
      (birthsAt (decH r.1) k) (KmGg Crec P q gd cp r0 L e j k) :=
  QULr.asgMR_of_agreeA hagree (QULh.interF_loc (par' := par') hL hW hk)
    (QULr.ReachAtom.of_diam hreach (QULr.allDiam_postLg P q hL hW (by omega)))
    (QULh.a0_loc hW k) (QULr.g4F_loc hL hW hk)
    (fun c hc hB => QULh.asgM_formal_runT hL hW k c (QULh.trips_loc hW hc) hB)

theorem ivmidZ_gg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hgd : ∀ k, QULfGate.boxRad (F3g Crec P q) γ k + QUGSep.gk (F3g Crec P q).par k ≤ gd (k + 1))
    (hSm : ∀ k' (S : PP.Iv), (boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ (QPLR.wL e ω)) 0 L (k' + 1) S).sites ⊆
      resBox e → clip L S ⊆ (KmGg Crec) P q gd cp r0 L e j k')
    (A : ℕ → Finset (Fin L))
    (hwide : ∀ k, ∀ x ∈ A k, ∀ y : Fin L, y.val ≤ x.val + 617 * aT (k + 1) →
      x.val ≤ y.val + 617 * aT (k + 1) → y ∈ (KGg Crec) P q gd cp r0 L e j k)
    (hreach : ∀ k, ∀ x ∈ (KmGg Crec) P q gd cp r0 L e j k, ∀ y : Fin L, y.val ≤ x.val + 762 * aT (k + 1) →
      x.val ≤ y.val + 762 * aT (k + 1) → y ∈ A k)
    (hrqA : ∀ k < j + 1, QULi.RqAt ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (A k)
      (KGg Crec P q gd cp r0 L e j k) (QULi.fW (F3g Crec P q) γ L ω μ H k) (QULi.fL (F3g Crec P q) γ L e r ω k)) :
    (∀ k ≤ j + 1, LocEq (KGg Crec P q gd cp r0 L e j k) (QULi.fW (F3g Crec P q) γ L ω μ H k)
      (QULi.fL (F3g Crec P q) γ L e r ω k)) ∧
    (∀ k < j + 1, LocEq (KmGg Crec P q gd cp r0 L e j k)
      (I1JPass.gpassF ((F3g Crec P q).Pr γ ω) (QULi.fW (F3g Crec P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3g Crec P q) γ L e r ω k))) ∧
    (∀ k < j + 1, LClockZ (F3g Crec P q) par' γ L e r ω (KGg Crec P q gd cp r0 L e j) (KmGg Crec P q gd cp r0 L e j)
      (KGg Crec P q gd cp r0 L e j) (KGg Crec P q gd cp r0 L e j) (KmGg Crec P q gd cp r0 L e j) (KmGg Crec P q gd cp r0 L e j) k) ∧
    (∀ k < j + 1, LocEq (A k)
      (I1JPass.gpassF ((F3g Crec P q).Pr γ ω) (QULi.fW (F3g Crec P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3g Crec P q) γ L e r ω k))) ∧
    (∀ k ≤ j + 1, ZC (KGg Crec P q gd cp r0 L e j k)
      (QUGCbStmt.runLD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) k)) := by
  have hcp6 : 617 ≤ cp := by omega
  have hKmA : ∀ k, (KmGg Crec) P q gd cp r0 L e j k ⊆ A k := fun k x hx =>
    hreach k x hx x (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hrq : ∀ k < j + 1, QULi.RqAt ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).Pr γ (QPLR.wL e ω))
      (KmGg Crec P q gd cp r0 L e j k) (KGg Crec P q gd cp r0 L e j k) (QULi.fW (F3g Crec P q) γ L ω μ H k)
      (QULi.fL (F3g Crec P q) γ L e r ω k) := fun k hk e' g hg => hrqA k hk e' g (hg.trans (hKmA k))
  -- the agreement and the assignment clauses at clock `k` from the local pass of `k` and `iv k`
  have hag : ∀ k < j + 1, LPassZ (F3g Crec P q) par' γ L e r ω (KGg Crec P q gd cp r0 L e j) (KmGg Crec P q gd cp r0 L e j)
      (KGg Crec P q gd cp r0 L e j) (KGg Crec P q gd cp r0 L e j) k →
      LocEq (KGg Crec P q gd cp r0 L e j k) (QULi.fW (F3g Crec P q) γ L ω μ H k) (QULi.fL (F3g Crec P q) γ L e r ω k) →
      LocEq (A k) (I1JPass.gpassF ((F3g Crec P q).Pr γ ω) (QULi.fW (F3g Crec P q) γ L ω μ H k))
        (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3g Crec P q) γ L e r ω k)) :=
    fun k hk hp hiv => agreeZ_gg P q gd hL hW hk (hwide k) (hrqA k hk) hp.val.z' hiv
  have hasgOf : ∀ k < j + 1, LPassZ (F3g Crec P q) par' γ L e r ω (KGg Crec P q gd cp r0 L e j) (KmGg Crec P q gd cp r0 L e j)
      (KGg Crec P q gd cp r0 L e j) (KGg Crec P q gd cp r0 L e j) k →
      LocEq (KGg Crec P q gd cp r0 L e j k) (QULi.fW (F3g Crec P q) γ L ω μ H k) (QULi.fL (F3g Crec P q) γ L e r ω k) →
      QULh.AsgMR ((F3g Crec P q).Pr γ (QPLR.wL e ω))
        (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (fZL (F3g Crec P q) par' γ L e r ω k))
        (birthsAt (decH r.1) k) (KmGg Crec P q gd cp r0 L e j k) :=
    fun k hk hp hiv => asgMR_gg P q gd hL hW hk (hreach k) (hag k hk hp hiv)
  have hgs := fun k (hk : k < j + 1) hp hiv => gsC_of_asgg P q hL hW hk (hasgOf k hk hp hiv)
  have hiv := ivmidZ_row (K := (KGg Crec) P q gd cp r0 L e j) (Km := (KmGg Crec) P q gd cp r0 L e j)
    (Zy := (KGg Crec) P q gd cp r0 L e j) (Zf := (KGg Crec) P q gd cp r0 L e j) (Zq := (KmGg Crec) P q gd cp r0 L e j)
    (Zq' := (KmGg Crec) P q gd cp r0 L e j) hL hW (QULk.KmT_sub_clip r0 _ _ _ L e j) (QULk.KmT_sub_KT r0 _ _ _ L e j)
    (QULk.KT_succ_sub_KmT r0 _ _ _ L e j) (fun k _ => QULk.margin r0 _ _ _ L e j k)
    (fun k hk => QULk.w_F3gg P q hcp6 hL r0 hgd L e r ω H μ j hW k hk)
    (fun k hk hlc hivk hmid => by
      have hmiss := miss_locZ (Kg := (KgGg Crec) P q gd cp r0 L e j) hL hW (QULk.KmT_sub_KT r0 _ _ _ L e j)
        (QULk.KT_succ_sub_KmT r0 _ _ _ L e j) (fun k' _ => QULk.margin r0 _ _ _ L e j k')
        (QULk.KgT_succ_sub r0 _ _ _ L e j) (QULk.gateMargin r0 _ _ gd L e j hgd) hSm hk
        (fun k' hk' => QULk.w_F3gg P q hcp6 hL r0 hgd L e r ω H μ j hW k' (by omega)) hlc hmid
      have hz := (zc_run_gg P q gd hL hW hL0 hcp hgd hSm (N := k) (by omega)
        (fun k' hk' => hlc k' (by omega)) (fun k' hk' => hmid k' (by omega))
        (fun k' hk' => hgs k' (by omega) (hlc k' hk').pass (hivk k' hk'.le))).1 k le_rfl
      have hZF := (zf_loc_gg P q gd hL hW hL0 hcp (N := k) (by omega)
        (fun k' hk' => hasgOf k' (by omega) (hlc k' hk').pass (hivk k' hk'.le))).1 k le_rfl
      exact passZ_locZ hL hW (Kg := (KgGg Crec) P q gd cp r0 L e j) (QULk.KmT_sub_KgT r0 _ _ _ L e j)
        (QULk.KgT_sub_KT r0 _ _ _ L e j) hk (QULp.allDiam_formalLg P q hL hW (by omega))
        (QULp.allDiam_complLg P q hL hW (by omega))
        (fun x hx y h1 h2 => by
          have hp : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp6
          exact QULk.reachMargin r0 _ _ _ L e j k x hx y (by omega) (by omega))
        hmiss hz (regF_loc hW ((F3g Crec P q).D L) (QPT2Moment.sample (coords e) ω) hk)
        hZF.s (QULk.KmT_sub_KT r0 _ _ _ L e j k))
    (fun k hk hlc hpass hivk hmid => by
      have hasgk : ∀ k' < k + 1, QULh.AsgMR ((F3g Crec P q).Pr γ (QPLR.wL e ω))
          (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (fZL (F3g Crec P q) par' γ L e r ω k'))
          (birthsAt (decH r.1) k') (KmGg Crec P q gd cp r0 L e j k') := by
        intro k' hk'
        rcases Nat.lt_or_ge k' k with h | h
        · exact hasgOf k' (by omega) (hlc k' h).pass (hivk k' (by omega))
        · obtain rfl : k' = k := by omega
          exact hasgOf k' hk hpass (hivk k' le_rfl)
      have hz := (zc_run_gg P q gd hL hW hL0 hcp hgd hSm (N := k + 1) (by omega)
        (fun k' hk' => hlc k' (by omega)) (fun k' hk' => hmid k' (by omega))
        (fun k' hk' => gsC_of_asgg P q hL hW (by omega) (hasgk k' hk'))).2 k (Nat.lt_succ_self k)
      have hZF := (zf_loc_gg P q gd hL hW hL0 hcp (N := k + 1) (by omega) hasgk).2 k (Nat.lt_succ_self k)
      obtain ⟨e'⟩ := (QULh.sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).2
      exact ⟨hpass, QULh.interC_loc hL hW hk, QULh.interF_loc hL hW hk,
        ⟨hz.s, hZF.s, subset_rfl, subset_rfl,
          asgStZ_of_asgMR ((hasgk k (Nat.lt_succ_self k)).rIso e'.symm),
          asgStZ_of_asgMR (hasgk k (Nat.lt_succ_self k))⟩⟩)
    hrq (QULcH0.iv0_T1 hW hL0 (fun x hx => QULk.KT_mem r0 _ _ _ L e j hx))
  obtain ⟨hivA, hmidA, hlcA⟩ := hiv
  have hagA : ∀ k < j + 1, LocEq (A k)
      (I1JPass.gpassF ((F3g Crec P q).Pr γ ω) (QULi.fW (F3g Crec P q) γ L ω μ H k))
      (I1JPass.gpassF ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (QULi.fL (F3g Crec P q) γ L e r ω k)) :=
    fun k hk => hag k hk (hlcA k hk).pass (hivA k (by omega))
  refine ⟨hivA, hmidA, hlcA, hagA, ?_⟩
  exact (zc_run_gg P q gd hL hW hL0 hcp hgd hSm (N := j + 1) le_rfl (fun k' hk' => hlcA k' (by omega))
    (fun k' hk' => hmidA k' (by omega))
    (fun k' hk' => gsC_of_asgg P q hL hW hk' (asgMR_gg P q gd hL hW hk' (hreach k') (hagA k' hk')))).1

end QUZi
