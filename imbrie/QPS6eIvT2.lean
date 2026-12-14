import imbrie.QPS6eIv
import imbrie.QULtIv
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QLRun
import imbrie.QPFRowRing

/-! # QPS6eIvT2 · the filtered `ivmid2` of ghost route (e)(B) (Type II)

Log: `QP_S6EIV_log.md`. Generic part: `QPS6eIv`.

The second run of Dan's `QULt.ivmid2` is the class's FORMAL run `QULt.Z2` (unfiltered); the class's completed run
enters only through the cargo fields of `QULt.C2`. Under option (e) the class's completed run is the FILTERED
run (`QPS6eIv.runF` at the filter `fun k => zeroBad P' (tst k)`; at `F3` this is `QPGhE.frunF … zeroClsF`,
`frunF_eq_R2F`). So the port keeps the formal comparison and adds the class's own induction:

* `C2F` (the class clock of the filtered run, `QPS6eIv.CClockGF` at the class sample), `valSt2F`,
  `midStep2F`, `ivStep2F` (Dan's `valSt2`, `midStep2`, `ivStep2` with `C2F` for `C2`: they read only the formal
  fields, which `C2F` has word for word);
* **`ivmid2F`**: the joint induction. Hypotheses: Dan's (margins, windows, start values) with the class STEP
  for the filtered run (`hl`, conclusion `C2F`), plus `hflt`, the real-side filter invisibility (at `F3`
  `QPS6eBr.locEq_zeroBad_real_F3`, unconditional). Conclusions: Dan's `iv`, `mid` (unchanged, between the
  UNFILTERED formal runs), the filtered class clocks, and two new ones: `locF` (the filtered completed class run
  agrees with the class formal run on `K k`) and `midF` (the filtered class state `zS k` agrees with the real
  formal pass on `Km k`);
* at `F3`: **`ClsStepF`** (the class step for `frunF`, the twin of `QULt.ClsStepB`), **`t2RunsF_of`**
  (`ClsStepF` + `RqT2B` ⇒ all five conclusions at QULk's families with gate depth `gdB`), `frunF_eq_R2F`;
* non-vacuity: `clsStepF_of_fix` (at a class where `QPGhE.FixAt` holds at every clock, Dan's `ClsStepB` gives
  `ClsStepF`), `c2F_id_iff` (at the identity filter `C2F` is `C2`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.FH
open QPRun QPT2Cat QLRun QPFRowRing
open QULt (Z2 C2)

namespace QPS6eIv

/-! ## 1. The filtered class run and its clock -/

/-- **The filtered completed run at the sample `ω'`, mask `μ'`, history `H'`, filter `fl`.** -/
abbrev R2F (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : FH.Hist)
    (fl : ℕ → GState L → GState L) (k : ℕ) : I1WRun.WSt L :=
  runF T.fp (wpar T F γ ω') (F.D L) ω' 0 (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L))
    I1Geom.reg0 H' fl k

/-- The state on which the births of clock `k` act in the filtered class run. -/
abbrev Z2F (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : FH.Hist)
    (fl : ℕ → GState L → GState L) (k : ℕ) : GState L :=
  zS T.fp (wpar T F γ ω') (F.D L) ω' 0 (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L))
    I1Geom.reg0 H' fl k

/-- **The clock of the filtered class run** (`CClockGF` at the class sample; the twin of `QULt.C2`). -/
abbrev C2F (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : FH.Hist)
    (fl : ℕ → GState L → GState L) (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop :=
  CClockGF T.fp (wpar T F γ ω') (F.D L) ω' 0
    (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) H' fl K Km k

/-- At the identity filter `C2F` is Dan's `C2`. -/
theorem c2F_id_iff (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : FH.Hist)
    (K Km : ℕ → Finset (Fin L)) (k : ℕ) :
    C2F T F γ L ω' μ' H' (fun _ => id) K Km k ↔ C2 T F γ L ω' μ' H' K Km k :=
  cClockGF_id_iff _ _ _ _ _ _ _ K Km k

/-! ## 2. Dan's one-clock lemmas with `C2F` (they read only the formal fields) -/

section Step
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- `QULt.valSt2` with the filtered class clock. -/
theorem valSt2F (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {μ' : ℤ → Bool} {H' : FH.Hist} {fl : ℕ → GState L → GState L}
    {K Km : ℕ → Finset (Fin L)} {k : ℕ}
    (hkj : k ≤ j) (hclF : QLShell.AllClos (Km k) (K k) (QULg.RF T F γ L ω j k).Y)
    (hl : C2F T F γ L ω' μ' H' fl K Km k)
    (hrq : QULi.RqAt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k) (QULg.ZF T F γ L ω j k)
      (Z2 T F γ L ω' μ' H' k)) :
    ValSt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k) (QULg.ZF T F γ L ω j k)
      (Z2 T F γ L ω' μ' H' k) :=
  have hw := QULg.cClockG_full (T := T) hL hϑ hτ hfp hu L j k hkj (Kf := K) (Kmf := Km) hclF
  ⟨QULi.sameVal_Pr F γ ω ω', QULt.osupF hL hϑ hτ hu L j k hkj, hw.pass.val.asup', hl.pass.val.asup',
    hw.pass.val.clos', hl.pass.val.clos', hrq⟩

/-- `QULt.midStep2` with the filtered class clock. -/
theorem midStep2F (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {μ' : ℤ → Bool} {H' : FH.Hist} {fl : ℕ → GState L → GState L}
    {K Km : ℕ → Finset (Fin L)}
    (hmK : ∀ k, Km k ⊆ K k) {k : ℕ} (hkj : k ≤ j)
    (hclF : QLShell.AllClos (Km k) (K k) (QULg.RF T F γ L ω j k).Y)
    (hl : C2F T F γ L ω' μ' H' fl K Km k)
    (hrq : QULi.RqAt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k) (QULg.ZF T F γ L ω j k)
      (Z2 T F γ L ω' μ' H' k))
    (hiv : LocEq (K k) (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k)) :
    LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
      (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)) :=
  have hw := QULg.cClockG_full (T := T) hL hϑ hτ hfp hu L j k hkj (Kf := K) (Kmf := Km) hclF
  QULi.midStep (QULi.sameMeta_Pr F γ ω ω') (hmK k) hw.pass.nearF hl.pass.nearF
    (valSt2F hL hϑ hτ hfp hu hkj hclF hl hrq) hiv

/-- `QULt.ivStep2` with the filtered class clock. -/
theorem ivStep2F (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {Q : PP.Iv} {μ' : ℤ → Bool} {H' : FH.Hist}
    {fl : ℕ → GState L → GState L}
    (hH' : H' = FH.Hist.restrict Q (QULg.HF F γ L ω j)) {K Km : ℕ → Finset (Fin L)}
    (hKQ : ∀ k, Km k ⊆ clip L Q) (hmK : ∀ k, Km k ⊆ K k) (hKm : ∀ k, K (k + 1) ⊆ Km k) {k : ℕ}
    (hkj : k ≤ j) (hmg : QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hclF : QLShell.AllClos (Km k) (K k) (QULg.RF T F γ L ω j k).Y)
    (hl : C2F T F γ L ω' μ' H' fl K Km k)
    (hrq : QULi.RqAt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k) (QULg.ZF T F γ L ω j k)
      (Z2 T F γ L ω' μ' H' k))
    (hiv : LocEq (K k) (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k)) :
    LocEq (K (k + 1)) (QULg.ZF T F γ L ω j (k + 1)) (Z2 T F γ L ω' μ' H' (k + 1)) := by
  subst hH'
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  have hw := QULg.cClockG_full (T := T) hL hϑ hτ hfp hu L j k hkj (Kf := K) (Kmf := Km) hclF
  have hH : FH.Hist.before (FH.Hist.restrict Q (QULg.HF F γ L ω j)) (j + 1) =
      FH.Hist.before (FH.Hist.restrict Q (FH.Hist.restrict Q (QULg.HF F γ L ω j))) (j + 1) := by
    rw [QULt.restrict_restrict]
  have hk : k < j + 1 := Nat.lt_succ_of_le hkj
  have hsupp := QULt.suppMidF (T := T) hL hϑ hτ hfp hu L j k hkj
  exact QULi.ivStep (P := (wpar T F γ ω).P) (P' := (wpar T F γ ω').P) (D := F.D L)
    (a := (FPar.ofReg F.par).a) (Z0 := QULg.Y0F T F γ L ω)
    (Z0' := FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) (x0 := CC.empty)
    (H := QULg.HF F γ L ω j) (H' := FH.Hist.restrict Q (QULg.HF F γ L ω j)) (Q := Q)
    K Km k (hKQ k) (hmK k) (hKm k)
    (fun _ hK' => QULi.trips_nearN hH hk hK')
    (QULi.cellsN hH _ _ (by omega))
    (fun x hx => ⟨(hA.recs x hx).CB, (hA.recs x hx).BS⟩)
    (fun x hx => ⟨(hA.recs x (QULt.mem_of_restrict hx)).CB, (hA.recs x (QULt.mem_of_restrict hx)).BS⟩)
    (QULi.sameMeta_Pr F γ ω ω') ⟨hw.interF, hl.interF⟩ ⟨hw.pass.nearF, hl.pass.nearF⟩
    (valSt2F hL hϑ hτ hfp hu hkj hclF hl hrq)
    (QULb.stepSt2R_rlvAdm hA (QULt.restrict_sorted hA Q) (QULt.restrict_nodup hA Q)
      (fun _ h => QULt.mem_of_restrict h) (fun r hr r' hr' t => QUGSep.restrict_up Q _ r hr r' hr' t) k hmg
      hsupp.1 hsupp.2 (QULb.AsgStR.of hw.rest.st' (Km k)) hl.rest.st')
    hiv

/-! ## 3. The class's own step with the filter, and the joint induction -/

/-- **One clock of the class's own induction at the class sample**: `iv` (filtered completed vs formal class
run) at `k`, `mid` at `k`, the filtered class clock and the real-side filter invisibility give `midF` at `k`
and `iv` at `k + 1`. -/
theorem locStepF (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {Q : PP.Iv} {μ' : ℤ → Bool} {H' : FH.Hist}
    (hH' : H' = FH.Hist.restrict Q (QULg.HF F γ L ω j)) {tst : ℕ → List (PP.Iv × PP.Iv × PP.Iv)}
    {K Km : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) (hKm : ∀ k, K (k + 1) ⊆ Km k) {k : ℕ}
    (hmg : QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hflt : ∀ Z' : GState L, LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)) Z' →
      LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
        (zeroBad (wpar T F γ ω').P (tst k) Z'))
    (hl : C2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) K Km k)
    (hmid : LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
      (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)))
    (hloc : LocEq (K k) (R2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) k).Y
      (Z2 T F γ L ω' μ' H' k)) :
    LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
        (Z2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) k) ∧
      LocEq (K (k + 1)) (R2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) (k + 1)).Y
        (Z2 T F γ L ω' μ' H' (k + 1)) := by
  subst hH'
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  have hpass := QPLR.passLoc (hmK k) hl.pass hloc
  have h1 := QPLR.locEq_trans hmid (QLRun.LocEq.symm hpass)
  have h2 := hflt _ h1
  refine ⟨h2, ?_⟩
  have hfix := QPLR.locEq_trans (QLRun.LocEq.symm h2) h1
  have hstep := hl.toStepSt2R (QULt.restrict_sep hA Q) (QULt.restrict_sorted hA Q)
    (fun β hβ => (hA.recs β (QULt.mem_of_restrict hβ)).BS) (QULt.cells_cls hA Q (k + 1))
    (fun β hβ _ => (hA.recs β (QULt.mem_of_restrict hβ)).glen) hmg
  have hkf : ∀ (k : ℕ) (Z : GState L),
      ((fun k => zeroBad (wpar T F γ ω').P (tst k)) k Z).st.k = Z.st.k := fun _ _ => rfl
  have hk0 : (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)).st.k = 1 := rfl
  exact locF_succ T.fp (wpar T F γ ω') (F.D L) ω' 0
    (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0
    (FH.Hist.restrict Q (QULg.HF F γ L ω j)) hkf hk0 (QULt.restrict_sorted hA Q)
    (fun x hx => ⟨(hA.recs x (QULt.mem_of_restrict hx)).CB, (hA.recs x (QULt.mem_of_restrict hx)).BS⟩)
    (hmK k) (hKm k) hl.pass hl.interC hl.interF hstep hfix hloc

/-- **The filtered `ivmid2`** (`QULt.ivmid2` with the class's completed run the ghost-free copy). Hypotheses:
Dan's (families, margins, full run's closure, windows, start value), the class STEP for the filtered run `hl`
(its clock at `k` from its clocks below `k`, `iv` and `locF` at the clocks `≤ k`, `mid` and `midF` below `k`),
and the real-side filter invisibility `hflt` at every clock `≤ j`. Conclusions: Dan's `iv` and `mid` between the
two FORMAL runs (unchanged), the filtered class clocks, and `locF` (filtered completed class run ↔ class formal
run on `K k`, every clock `≤ j + 1`), `midF` (filtered class state ↔ real formal pass on `Km k`, `k ≤ j`). -/
theorem ivmid2F (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {Q : PP.Iv} {μ' : ℤ → Bool} {H' : FH.Hist}
    (hH' : H' = FH.Hist.restrict Q (QULg.HF F γ L ω j)) {tst : ℕ → List (PP.Iv × PP.Iv × PP.Iv)} {K Km : ℕ → Finset (Fin L)}
    (hKQ : ∀ k, Km k ⊆ clip L Q) (hmK : ∀ k, Km k ⊆ K k) (hKm : ∀ k, K (k + 1) ⊆ Km k)
    (hmg : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hclF : ∀ k < j + 1, QLShell.AllClos (Km k) (K k) (QULg.RF T F γ L ω j k).Y)
    (hflt : ∀ k < j + 1, ∀ Z' : GState L,
      LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)) Z' →
      LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
        (zeroBad (wpar T F γ ω').P (tst k) Z'))
    (hl : ∀ k < j + 1,
      (∀ k' < k, C2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) K Km k') →
      (∀ k' ≤ k, LocEq (K k') (QULg.ZF T F γ L ω j k') (Z2 T F γ L ω' μ' H' k')) →
      (∀ k' < k, LocEq (Km k') (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k'))) →
      (∀ k' ≤ k, LocEq (K k') (R2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) k').Y
        (Z2 T F γ L ω' μ' H' k')) →
      (∀ k' < k, LocEq (Km k') (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (Z2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) k')) →
      C2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) K Km k)
    (hrq : ∀ k < j + 1, QULi.RqAt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k)
      (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k))
    (h0 : LocEq (K 0) (QULg.ZF T F γ L ω j 0) (Z2 T F γ L ω' μ' H' 0)) :
    (∀ k ≤ j + 1, LocEq (K k) (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k)) ∧
      (∀ k < j + 1, LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
        (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))) ∧
      (∀ k < j + 1, C2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) K Km k) ∧
      (∀ k ≤ j + 1, LocEq (K k) (R2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) k).Y
        (Z2 T F γ L ω' μ' H' k)) ∧
      (∀ k < j + 1, LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
        (Z2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) k)) := by
  have key : ∀ n, n ≤ j + 1 →
      (∀ k ≤ n, LocEq (K k) (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k)) ∧
      (∀ k < n, LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
        (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))) ∧
      (∀ k < n, C2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) K Km k) ∧
      (∀ k ≤ n, LocEq (K k) (R2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) k).Y
        (Z2 T F γ L ω' μ' H' k)) ∧
      (∀ k < n, LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
        (Z2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P (tst k)) k)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun k hk => ?_, fun k hk => absurd hk (Nat.not_lt_zero _),
        fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => ?_,
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      · obtain rfl : k = 0 := by omega
        exact h0
      · obtain rfl : k = 0 := by omega
        exact (QPLR.locEq_strip (K 0) _).symm
    | succ n ih =>
      intro hn
      obtain ⟨hiv, hmid, hlc, hloc, hmF⟩ := ih (by omega)
      have hn' : n < j + 1 := by omega
      have hnj : n ≤ j := by omega
      have lcn := hl n hn' hlc hiv hmid hloc hmF
      have midn := midStep2F hL hϑ hτ hfp hu hmK hnj (hclF n hn') lcn (hrq n hn') (hiv n le_rfl)
      have ivn := ivStep2F hL hϑ hτ hfp hu hH' hKQ hmK hKm hnj (hmg n hn') (hclF n hn') lcn (hrq n hn')
        (hiv n le_rfl)
      obtain ⟨mFn, locn⟩ := locStepF hL hu hH' hmK hKm (hmg n hn') (hflt n hn') lcn midn (hloc n le_rfl)
      refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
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
      · rcases Nat.lt_or_ge k (n + 1) with h | h
        · exact hloc k (by omega)
        · obtain rfl : k = n + 1 := by omega
          exact locn
      · rcases Nat.lt_or_ge k n with h | h
        · exact hmF k h
        · obtain rfl : k = n := by omega
          exact mFn
  exact key (j + 1) le_rfl

/-! ## 4. Non-vacuity relative to route C: at the empty tested list `ivmid2F` is fed by `ivmid2`'s hypotheses -/

/-- The ghost filter at the empty tested list is the identity. -/
theorem zeroBad_nil (P : PX.Params) {L : ℕ} (Z : GState L) : zeroBad P [] Z = Z := by
  rw [QPGhE.zeroBad_eq_zeroSel]
  refine QPGhE.zeroSel_of_zero fun q hq => ?_
  obtain ⟨_, b, hb, _⟩ := hq
  simp at hb

theorem nilFl_eq (P : PX.Params) {L : ℕ} :
    (fun (_ : ℕ) => zeroBad (L := L) P ([] : List (PP.Iv × PP.Iv × PP.Iv))) = fun _ => id := by
  funext k Z
  exact zeroBad_nil P Z

/-- **Every instance of Dan's `ivmid2` hypotheses is an instance of `ivmid2F`'s** (empty tested list: the real
filter step `hflt` is trivial, the filtered class clock is `C2`, the extra inputs of the class step are
dropped). So `ivmid2F`'s hypotheses are met wherever route C's are; they are not met only by degenerate boxes
or histories. -/
theorem ivmid2F_nil (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {Q : PP.Iv} {μ' : ℤ → Bool} {H' : FH.Hist}
    (hH' : H' = FH.Hist.restrict Q (QULg.HF F γ L ω j)) {K Km : ℕ → Finset (Fin L)}
    (hKQ : ∀ k, Km k ⊆ clip L Q) (hmK : ∀ k, Km k ⊆ K k) (hKm : ∀ k, K (k + 1) ⊆ Km k)
    (hmg : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hclF : ∀ k < j + 1, QLShell.AllClos (Km k) (K k) (QULg.RF T F γ L ω j k).Y)
    (hl : ∀ k < j + 1, (∀ k' < k, C2 T F γ L ω' μ' H' K Km k') →
      (∀ k' ≤ k, LocEq (K k') (QULg.ZF T F γ L ω j k') (Z2 T F γ L ω' μ' H' k')) →
      (∀ k' < k, LocEq (Km k') (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k'))) →
      C2 T F γ L ω' μ' H' K Km k)
    (hrq : ∀ k < j + 1, QULi.RqAt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k)
      (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k))
    (h0 : LocEq (K 0) (QULg.ZF T F γ L ω j 0) (Z2 T F γ L ω' μ' H' 0)) :
    (∀ k ≤ j + 1, LocEq (K k) (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k)) ∧
      (∀ k < j + 1, LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
        (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))) ∧
      (∀ k < j + 1, C2 T F γ L ω' μ' H' K Km k) ∧
      (∀ k ≤ j + 1, LocEq (K k) (R2F T F γ L ω' μ' H' (fun _ => id) k).Y (Z2 T F γ L ω' μ' H' k)) ∧
      (∀ k < j + 1, LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
        (Z2F T F γ L ω' μ' H' (fun _ => id) k)) := by
  have e := nilFl_eq (wpar T F γ ω').P (L := L)
  have hc : ∀ k, C2F T F γ L ω' μ' H' (fun k => zeroBad (wpar T F γ ω').P
      ((fun _ => ([] : List (PP.Iv × PP.Iv × PP.Iv))) k)) K Km k ↔ C2 T F γ L ω' μ' H' K Km k := by
    intro k
    show C2F T F γ L ω' μ' H' (fun _ => zeroBad (wpar T F γ ω').P []) K Km k ↔ _
    rw [e]
    exact c2F_id_iff T F γ L ω' μ' H' K Km k
  have h := ivmid2F (tst := fun _ => []) hL hϑ hτ hfp hu hH' hKQ hmK hKm hmg hclF
    (fun k _ Z' hZ => by simpa only [zeroBad_nil] using hZ)
    (fun k hk hlc hiv hmid _ _ => (hc k).2 (hl k hk (fun k' hk' => (hc k').1 (hlc k' hk')) hiv hmid))
    hrq h0
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, fun k hk => (hc k).1 (h3 k hk), ?_, ?_⟩
  · simpa only [e] using h4
  · simpa only [e] using h5

end Step

end QPS6eIv
