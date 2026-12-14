import imbrie.QULtFin
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QLRun
import imbrie.QPConstExFam
import imbrie.QPConstExT2
import imbrie.QXFinal3
import imbrie.QUFinPKB
import imbrie.QUFinPB
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULtRest · the REST of the class clock from post-pass inputs (worker QULt)

Round of 2026-12-07 22:25 (extra worker); log `QU_LT_log.md`.

The Type II port of QULh's local clock (`QULh.cClockGR_loc`, `cClockGR_loc'`): given the PASS of the class
run at clock `k`, its clocks below `k`, and the post-pass inputs on an agreement box `A k` (`Km k ⊆ A k`):
the agreement of the two formal runs after the pass on `A k`, the reach of `Km k` in `A k` and the supports
of the items NOT inside the agreement boxes (QULh's `SuppOut`), the class clock `QULb.CClockGR` at `k` holds.
Everything else is proved: `interF`, `interC` (LR's `MInv` along the restriction, QULh's `interOK_run_of`),
the roster identity, the assignment clauses on both class states (QULh's `asgMR_of_agree` from the FULL
run's metadata assignment `asgM_fullF`, QULe's `asgM_wPassC` at `admC_full`), the supports inside the
agreement boxes (from the full formal state: `sinv_fullF`, `QULg.stepRest_full`), and the class run's own
clause (iv) after the pass (`midC_cls`: QULb's `CRunCGR.toCRunCR` along the restriction).

* `interF2`, `sameRoster2`, `interC2`, `trips_sub`, `a0_cls`, `asgM_fullF`, `sinv_fullF`, `midC_cls`;
* `ClsIn` (the post-pass inputs), **`cClockGR_cls`**;
* at `F3`, `A = Kg` (QULk's gate family at `gdB`, as for Type I): `ClsInB`, **`clsRestB_of_in`**,
  `RemainingNowPTi` (`t2p` the class pass, `t2i` the post-pass inputs), **`qaStatement_of_remainingNowPTi`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULt

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.FH
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QLRun

section Rest
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

/-- `InterOK` after the pass of the formal run along a restriction (any sample, mask). -/
theorem interF2 (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) {L : ℕ} (ω' : Disorder)
    (μ' : ℤ → Bool) (k : ℕ) :
    I1RLRun.InterOK (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' (FH.Hist.restrict Q H) k)) :=
  QULh.interOK_run_of (F.D L) F.par (F.n γ) μ' ω' 0 (F.plus L) (FH.Hist.restrict Q H)
    (PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid) (QULh.minv_start hL ω' μ' ω' 0 (F.plus L))
    (T := k) (fun t _ => refines_cls hA Q t) k le_rfl

/-- The roster identity of the completed and the formal run along a restriction. -/
theorem sameRoster2 (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) {L : ℕ} (ω' : Disorder)
    (μ' : ℤ → Bool) (k : ℕ) :
    I1QRel.SameRoster (FC.wRunC T.fp (wpar T F γ ω') (F.D L) ω' 0
        (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 (FH.Hist.restrict Q H) k).Y
        (Z2 T F γ L ω' μ' (FH.Hist.restrict Q H) k) ∧
      I1QRel.SameRoster (FC.wPassC T.fp (wpar T F γ ω') (FC.wRunC T.fp (wpar T F γ ω') (F.D L) ω' 0
          (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 (FH.Hist.restrict Q H) k))
        (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' (FH.Hist.restrict Q H) k)) :=
  QULe.sameRoster_run rfl (restrict_sorted hA Q) (PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid)
    (QULh.minv_start hL ω' μ' ω' 0 (F.plus L)).pendGF k

/-- `InterOK` after the completed pass (roster identity). -/
theorem interC2 (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) {L : ℕ} (ω' : Disorder)
    (μ' : ℤ → Bool) (k : ℕ) :
    I1RLRun.InterOK (FC.wPassC T.fp (wpar T F γ ω') (FC.wRunC T.fp (wpar T F γ ω') (F.D L) ω' 0
      (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 (FH.Hist.restrict Q H) k)) := by
  obtain ⟨e'⟩ := (sameRoster2 (T := T) hL hA Q (L := L) ω' μ' k).2
  exact QULe.interOK_rIso e'.symm (interF2 hL hA Q ω' μ' k)

/-- The births of a restriction at a clock are births of the history at that clock. -/
theorem trips_sub {Q : PP.Iv} {k : ℕ} {c : PP.Iv × PP.Iv × PP.Iv}
    (hc : c ∈ (FH.Hist.restrict Q H).trips k) : c ∈ H.trips k := by
  obtain ⟨β, hβ, hk, rfl⟩ := QUGSep.mem_trips hc
  unfold Hist.trips Hist.clock
  exact List.mem_map.2 ⟨β, List.mem_filter.2 ⟨mem_of_restrict hβ, by simp [hk]⟩, rfl⟩

/-- `C ⊆ B ⊆ S` at the births of a restriction. -/
theorem a0_cls (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) (k : ℕ) :
    ∀ c ∈ (FH.Hist.restrict Q H).trips k, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2 := by
  intro c hc
  obtain ⟨β, hβ, -, rfl⟩ := QUGSep.mem_trips hc
  exact ⟨(hA.recs β (mem_of_restrict hβ)).CB, (hA.recs β (mem_of_restrict hβ)).BS⟩

/-- **The full run's formal state after the pass: the metadata assignment at every birth** (QULe's
`asgM_wPassC` at the full run's admissibility, carried to the formal state by the roster identity). -/
theorem asgM_fullF (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {ω : Disorder}
    (hu : AJGood.UnitBox ω) (L j k : ℕ) (hk : k ≤ j) :
    ∀ c ∈ (QULg.HF F γ L ω j).trips k, (clip L c.2.1).Nonempty →
      QULe.AsgInM (wpar T F γ ω).P (clip L c.2.2)
        (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)) c.1 c.2.1 := by
  have hA := QULg.admC_full (T := T) hL hϑ hτ hu L j
  obtain ⟨hY, hS, hP, hε⟩ := QUDRSupp.hyp_pr hL hu
  have hC := QULe.asgM_wPassC hA hS hP (GF.startM_fstartY hY 0 L (F.plus L))
    (GF.startS_fstartY hY 0 L (F.plus L)) (QUGSep.posIn_fstartY _ _ _ _ _ _ _)
    (GF.gd_diag_fstartY (F.plus L) hY hA hS hP hfp hε) k (QULg.bbZ_full hL hϑ hτ hu L j k hk)
  obtain ⟨e'⟩ := (QULe.sameRoster_run (par := T.fp) (W := wpar T F γ ω) (D := F.D L) (ω := ω) (o := 0)
    (Y0 := QULg.Y0F T F γ L ω) (F0 := I1Geom.reg0) (H := QULg.HF F γ L ω j) rfl
    (QULg.sorted_full hL hϑ hτ hu L j) hP
    (QULh.minv_start hL ω (SB.mask (F.n γ) ω) ω 0 (F.plus L)).pendGF k).2
  intro c hc hB
  exact QULe.asgInM_rIso e' (hC c hc hB)

/-- **The full run's formal state after the pass satisfies T7's `SInv`.** -/
theorem sinv_fullF (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) : I1MPass.SInv (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)).st := by
  obtain ⟨hY, hS, hP, -⟩ := QUDRSupp.hyp_pr hL hu
  exact (QULe.suppF_gpassF _ (QULe.suppF_run (QULg.admC_full (T := T) hL hϑ hτ hu L j) hS hP
    (GF.startM_fstartY hY 0 L (F.plus L)) (GF.startS_fstartY hY 0 L (F.plus L)) k).1).s

/-- **The class run's own clause (iv) after the pass of clock `k`** (completed against formal on `Km k`), from
its clocks below `k`, its pass at `k`, the nesting and the guard margin (QULh's `midL_of`, along a
restriction). -/
theorem midC_cls (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) {L : ℕ} {ω' : Disorder}
    {μ' : ℤ → Bool} {j : ℕ} {K Km : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k)
    (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k)) {k : ℕ} (hk : k < j + 1)
    (hbelow : ∀ k' < k, C2 T F γ L ω' μ' (FH.Hist.restrict Q H) K Km k')
    (hpass : Pass2 T F γ L ω' μ' (FH.Hist.restrict Q H) K Km k) :
    LocEq (Km k)
      (FC.wPassC T.fp (wpar T F γ ω') (FC.wRunC T.fp (wpar T F γ ω') (F.D L) ω' 0
        (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 (FH.Hist.restrict Q H) k))
      (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' (FH.Hist.restrict Q H) k)) := by
  have hl := restrict_sep hA Q
  have hs := restrict_sorted hA Q
  have hBS : ∀ β ∈ FH.Hist.restrict Q H, β.B.Sub β.S := fun β hβ => (hA.recs β (mem_of_restrict hβ)).BS
  have hAB : ∀ β ∈ FH.Hist.restrict Q H, β.C.Sub β.B ∧ β.B.Sub β.S := fun β hβ =>
    ⟨(hA.recs β (mem_of_restrict hβ)).CB, (hA.recs β (mem_of_restrict hβ)).BS⟩
  have hG : QULb.CRunCGR T.fp (wpar T F γ ω') (F.D L) ω' 0
      (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) (FH.Hist.restrict Q H) K Km k :=
    ⟨hmK, hKm1, hbelow⟩
  have hC := hG.toCRunCR hl hs hBS (fun k' _ => cells_cls hA Q (k' + 1))
    (fun β hβ _ => (hA.recs β (mem_of_restrict hβ)).glen) (fun k' hk' => hm k' (by omega))
  have hR := QULb.CRunR.ofC rfl hs hAB hC
  exact QPLR.passLoc (hmK k) hpass (QULb.locCR _ _ _ _ _ _ _ _ hR k le_rfl)

/-- **The post-pass inputs of the class clock `k`** on an agreement box `A k` (QULh's `LocIn'` minus the
pass): the agreement of the two formal runs after the pass on `A k`, the reach of `Km k` in `A k` on the class
formal state, and the supports of the class items not inside `A k` (formal) or `Km k` (completed). -/
structure ClsIn (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (ω' : Disorder)
    (μ' : ℤ → Bool) (H' : FH.Hist) (Km A : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  agree : LocEq (A k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
    (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))
  reach : QULh.Reach (Km k) (A k) (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))
  outF : QULh.SuppOut (A k) (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))
  outC : QULh.SuppOut (Km k) (FC.wPassC T.fp (wpar T F γ ω') (FC.wRunC T.fp (wpar T F γ ω') (F.D L) ω' 0
    (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' k))

/-- **The class clock at `k`** from its clocks below `k`, its pass at `k` and the post-pass inputs
(`ClsIn`), the second history being the restriction `rHY … j |_Q` of the actual history. -/
theorem cClockGR_cls (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {Q : PP.Iv} {μ' : ℤ → Bool} {H' : FH.Hist}
    (hH' : H' = FH.Hist.restrict Q (QULg.HF F γ L ω j)) {K Km A : ℕ → Finset (Fin L)}
    (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k)) {k : ℕ} (hk : k < j + 1)
    (hbelow : ∀ k' < k, C2 T F γ L ω' μ' H' K Km k') (hpass : Pass2 T F γ L ω' μ' H' K Km k)
    (h : ClsIn T F γ L ω j ω' μ' H' Km A k) : C2 T F γ L ω' μ' H' K Km k := by
  subst hH'
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  have hkj : k ≤ j := Nat.lt_succ_iff.1 hk
  have iF := interF2 (T := T) hL hA Q (L := L) ω' μ' k
  have iC := interC2 (T := T) hL hA Q (L := L) ω' μ' k
  obtain ⟨e'⟩ := (sameRoster2 (T := T) hL hA Q (L := L) ω' μ' k).2
  have hkw : (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)).st.k = 1 + k :=
    QULh.fZ_clock (wpar T F γ ω) (F.D L) _ I1Geom.reg0 (QULg.HF F γ L ω j) k
  have hkl : (I1JPass.gpassF (wpar T F γ ω').P
      (Z2 T F γ L ω' μ' (FH.Hist.restrict Q (QULg.HF F γ L ω j)) k)).st.k = 1 + k :=
    QULh.fZ_clock (wpar T F γ ω') (F.D L) _ I1Geom.reg0 _ k
  have hb : (wpar T F γ ω').P.b (I1JPass.gpassF (wpar T F γ ω').P
      (Z2 T F γ L ω' μ' (FH.Hist.restrict Q (QULg.HF F γ L ω j)) k)).st.k =
      (wpar T F γ ω).P.b (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k)).st.k := by
    rw [hkw, hkl]
    rfl
  have hMF : QULh.AsgMR (wpar T F γ ω').P
      (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' (FH.Hist.restrict Q (QULg.HF F γ L ω j)) k))
      ((FH.Hist.restrict Q (QULg.HF F γ L ω j)).trips k) (Km k) :=
    QULh.asgMR_of_agree h.agree hb iF.1 h.reach (a0_cls hA Q k)
      (fun c hc hB => asgM_fullF hL hϑ hτ hfp hu L j k hkj c (trips_sub hc) hB)
  have hMC := hMF.rIso e'.symm
  have hsw := sinv_fullF (T := T) hL hϑ hτ hu L j k
  have hapw := (QULg.stepRest_full (T := T) hL hϑ hτ hfp hu L j k hkj).st'
  have aopF := QULh.aop_of_locEq h.agree hapw.aop h.outF.atom
  have psupF := QULh.psup_of_locEq h.agree iF.1 (fun q => (hsw.pend q).1) h.outF.base
  have osupF := QULh.osup_of_locEq h.agree (fun i => (hsw.ord i).1) h.outF.ord
  have hm' := LocEq.symm (midC_cls hA Q hmK hKm1 hm hk hbelow hpass)
  have aopC := QULh.aop_of_locEq hm' aopF h.outC.atom
  have psupC := QULh.psup_of_locEq hm' iC.1 psupF h.outC.base
  have osupC := QULh.osup_of_locEq hm' osupF h.outC.ord
  exact ⟨hpass, iC, iF, ⟨osupC, psupC, hMC.toAsgStR aopC (QULh.pop_of_psup psupC),
    hMF.toAsgStR aopF (QULh.pop_of_psup psupF)⟩⟩

end Rest

/-! ## At `F3`: the class rest from the post-pass inputs on `A = Kg` -/

section F3
open QPConstEx QXFinal3

/-- **The post-pass inputs of the class clocks at QULk's families, gate depth `gdB`, agreement box
`A = Kg`** (Type I's choice): at every capped shell of step `j ≥ 1`, every class with the actual local
data, every clock `k ≤ j`, under the premises of `ClsRestB`. -/
def ClsInB (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1,
      (∀ k' < j + 1, QUGSep.CClockG T.fp (wpar T F γ ω) (F.D L) ω 0 (QULg.Y0F T F γ L ω)
        (QULg.HF F γ L ω j)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') →
      (∀ k' < k, C2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') →
      Pass2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k →
      (∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (QULg.ZF T F γ L ω j k')
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) →
      (∀ k' ≤ k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
          (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k'))) →
      ClsIn T F γ L ω j (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KgT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k

/-- **`ClsRestB` from the post-pass inputs** (`cClockGR_cls` at QULk's families). -/
theorem clsRestB_of_in (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (h : ClsInB (T3 P q) (F3 P q) γ r0 cp) : ClsRestB (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hfull hlc hpass hiv hmid
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  exact cClockGR_cls hL hϑ hτ rfl hf.1 (Q := QIv (key (F3 P q) γ ω L j i)) hc.1
    (fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k) (fun k => QULk.KT_succ_sub_KmT _ _ _ _ L _ j k)
    (fun k _ => QULk.margin _ _ _ _ L _ j k) hk hlc hpass
    (h L ω j i t hj hf c hc k hk hfull hlc hpass hiv hmid)

end F3

section Fin
open QUFinP QXFinal3 QPT1Price QPRLT1

/-- **The final structure with Type II through the class PASS and the post-pass inputs** (`t2p`, `t2i`);
every other field is QUFinPB's, verbatim. -/
structure RemainingNowPTi (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  reach : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QUFinP.ReachR (F3 P QUConst.qStar) QUConst.qStar.par1 γ (KB P QUConst.qStar 4000 0)
      (KmB P QUConst.qStar 4000 0) (KgB P QUConst.qStar 4000 0)
  t2p : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    ClsPassB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  t2i : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    ClsInB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  dr_route : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ), ∃ (Rt : QUO2a.Route (F3 P QUConst.qStar)) (βf : ℝ)
    (Jf : QUO2a.WtFam) (Mf : QUO2a.EndFam) (Nf : QUO2a.SumFam), FrozenRoute P γ hγ Rt βf Jf Mf Nf
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBX.BXTheorem (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

theorem RemainingNowPTi.toPTs {P : DisorderLaw} (h : RemainingNowPTi P) : RemainingNowPTs P :=
  ⟨h.opIn, h.opInF, h.reach, h.t2p, fun γ hγ => clsRestB_of_in P QUConst.qStar hγ (h.t2i γ hγ),
    h.dr_route, h.bx⟩

theorem qaStatement_of_remainingNowPTi (P : DisorderLaw) (h : RemainingNowPTi P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remainingNowPTs P h.toPTs

end Fin

end QULt
