import imbrie.QFGeoGOneTop
import imbrie.QRLEFactsGuard
import imbrie.QRLEFactsNear
import imbrie.QRM12ZL
import imbrie.QLRun
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QRLE
import imbrie.QRLEFacts
import imbrie.QRLEFactsBox
import imbrie.QRLEFactsInter
import imbrie.QRLEFactsLeft

/-! # QFGeoAsgStmt · the missing agreement behind `QRLE.HLFGuardAsgStmt` at the record classes of `F3g`

QA workflow, task `geo-r1-asg` (lead tag GEO), log `imbrie/QF_GEO_geo-r1-asg.md`.  New file; nothing edited.

`QRLE.HLFGuardAsgStmt` (the leaf of `QRLEFactsGuard`): at a record class, `∃ ω0, ∀ j ≤ b.k, QULh.AsgMR …
(zS … ω0 j) (birthsAt c.hist j) (KmR b j)`, the metadata assignment of the RESTRICTED class run at the pass box.

The route of the lead (i)-(iv), with `ω0 := ω` the record's disorder (class sample = actual sample, mask `maskFn (Qu e) c`):
the assignment of the FULL formal run is proved (`QULt.asgM_fullF`); (G4) and the diameters of the class formal state
are proved (`QPD3.g4Z_res`, `QPD3.allDiam_postRg`); the transfer is `QULr.asgMR_of_agreeA`; the roster identity
carries it to the completed class pass (`QULt.sameRoster2`).  What the first route lacked was the agreement of the two
formal pass states

  `LocEq (A k) (gpassF (QULg.ZF T F γ L ω j k)) (gpassF (QULt.Z2 T F γ L ω (maskFn (Qu e) c) c.hist k))`

on a neighbourhood `A k` of `KmR b k` (the full formal run along the actual history vs the formal run along its
restriction to `Q = QIv e`, the class mask).  The route that took this agreement as a statement
(`GuardAgree`, `AllRecGuardAgree`, the `762 a_{k+1}` reach arithmetic and the target from the agreement) is in
`imbrie_attic/_removed_decls/QFGeoAsgStmt.lean`; it is replaced by the last item below, which proves the agreement.

* `asgMR_cls_of_agree`: one clock, any neighbourhood `A` with the reach of `V` in `A`, from the agreement of the
  two formal pass states;
* `dist_arith`, `reach_KmR_KmT2`: the neighbourhood of `KmR b k` lies in the Type II family `KmT2` (`r0 = 0`, `c_p = 4000`,
  gate depth `gdB`), by `1124 a_{k+1}` (`k ≥ 1`), given `bbox b ⊆ Qu e`;
* `allRec_hlfGuardAsg_F3g_of_t2s`: **the target from `QULt.ClsStepB … 0 4000` (the `t2s` input of the top theorem) alone**
  (extra hypotheses `hγ : InRange γ`, `hl`, `T = T3g Crec P q`): class sample `ω0 = ext (QuC e) ω`, agreement =
  `T2RunsNC.mid` on `KmT2 k` (`QULt.t2RunsNC_ofg`), no new leaf. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QPT1Def

namespace QFGeoAsgStmt
open QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTC QPBXTCStop QLRun

/-! ## 1. One clock: `AsgMR` of the completed class pass from the agreement -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **(i)-(iv) at one clock**: the agreement of the formal pass states (full run at `ω`, class run at the class
sample `ω'`, mask `μ`, history `Hist.restrict Q (rHY … j)`) on `A`, with the reach of `V` in `A`, gives
`QULh.AsgMR` of the COMPLETED class pass at `ω'`. -/
theorem asgMR_cls_of_agree (T : T2Par) (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} {C' θ0 β' : ℝ}
    {Kc : Count.Consts}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ) {ω : Disorder}
    (hu : AJGood.UnitBox ω) (ω' : Disorder) (L j k : ℕ) (hkj : k ≤ j) (μ : ℤ → Bool) (Q : PP.Iv)
    {A V : Finset (Fin L)}
    (hag : LocEq A
      (I1JPass.gpassF (wpar T (QXFinal3.F3g Crec P q) γ ω).P (QULg.ZF T (QXFinal3.F3g Crec P q) γ L ω j k))
      (I1JPass.gpassF (wpar T (QXFinal3.F3g Crec P q) γ ω').P
        (QULt.Z2 T (QXFinal3.F3g Crec P q) γ L ω' μ
          (FH.Hist.restrict Q (QULg.HF (QXFinal3.F3g Crec P q) γ L ω j)) k)))
    (hreach : ∀ x ∈ V, ∀ y : Fin L, y.val ≤ x.val + 762 * QPConstEx.aT (k + 1) →
      x.val ≤ y.val + 762 * QPConstEx.aT (k + 1) → y ∈ A) :
    QULh.AsgMR (wpar T (QXFinal3.F3g Crec P q) γ ω').P
      (FC.wPassC T.fp (wpar T (QXFinal3.F3g Crec P q) γ ω')
        (FC.wRunC T.fp (wpar T (QXFinal3.F3g Crec P q) γ ω') ((QXFinal3.F3g Crec P q).D L) ω' 0
          (FC.fstartY (wpar T (QXFinal3.F3g Crec P q) γ ω').P ((QXFinal3.F3g Crec P q).n γ) μ ω' 0 L
            ((QXFinal3.F3g Crec P q).plus L)) I1Geom.reg0
          (FH.Hist.restrict Q (QULg.HF (QXFinal3.F3g Crec P q) γ L ω j)) k))
      (I1OpRun.birthsAt (FH.Hist.restrict Q (QULg.HF (QXFinal3.F3g Crec P q) γ L ω j)) k) V := by
  have hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1 := fun s hs => by rw [← hfp]; exact T.fp.ϑ_one s hs
  have hτ := QPConstEx.τT_pos P.densityBound
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  have iF := QULt.interF2 (T := T) hL hA Q (L := L) ω' μ k
  obtain ⟨e'⟩ := (QULt.sameRoster2 (T := T) hL hA Q (L := L) ω' μ k).2
  have hMF : QULh.AsgMR (wpar T (QXFinal3.F3g Crec P q) γ ω').P
      (I1JPass.gpassF (wpar T (QXFinal3.F3g Crec P q) γ ω').P
        (QULt.Z2 T (QXFinal3.F3g Crec P q) γ L ω' μ
          (FH.Hist.restrict Q (QULg.HF (QXFinal3.F3g Crec P q) γ L ω j)) k))
      ((FH.Hist.restrict Q (QULg.HF (QXFinal3.F3g Crec P q) γ L ω j)).trips k) V :=
    QULr.asgMR_of_agreeA hag iF
      (QULr.ReachAtom.of_diam hreach (QPD3.allDiam_postRg P q hL hA Q ω' μ k))
      (QULt.a0_cls hA Q k) (QPD3.g4Z_res T (QXFinal3.F3g Crec P q) γ L ω' μ Q hL hA k)
      (fun c hc hB => QULt.asgM_fullF hL hϑ hτ hfp hu L j k hkj c (QULt.trips_sub hc) hB)
  exact hMF.rIso e'.symm

end F3g

/-! ## 2. The distance from `KmR b k` to the outside of `Q`, against the depth of `KmT2` -/

section Dist
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem atHyp_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) : AtHyp (QXFinal3.F3g Crec P q) γ :=
  ⟨rfl, rfl, rfl, rfl, fun k => QULd.gk_parT k⟩

/-- **The depth arithmetic.**  `rKm k + 762 a_{k+1} + dKm(k) ≤ padB (b.k + 1)` at `F3g`, `r0 = 0`, `c_p = 4000`, gate
depth `gdB`, every clock `k ≤ b.k`: the `762 a_{k+1}`-neighbourhood of the pass box, enlarged by the depth `dKm k` of
`KmT2`, still lies in the box `bbox b = ball(b.S, padB (b.k+1))`. -/
theorem dist_arith (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (b : PX.FH.BirthRec) {k : ℕ} (hk : k ≤ b.k) :
    rKm (QXFinal3.F3g Crec P q) γ b k + 762 * QPConstEx.aT (k + 1) +
      QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk (QXFinal3.F3g Crec P q).par) QULq.gdB k ≤
      padB (QXFinal3.F3g Crec P q) γ (b.k + 1) := by
  have h := atHyp_F3g (Crec := Crec) P q γ
  rcases k with _ | m
  · have e1 := padB_mono h (Nat.zero_le b.k)
    have e2 := padB_one h
    simp only [zero_add] at e1
    have e3 : QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk (QXFinal3.F3g Crec P q).par) QULq.gdB 0 = 185161 := by
      simp [QULk.dKm, QULk.dKg, QULk.dK, QULq.gdB, QULd.pF, QPConstEx.aT_one]
    have e4 : QPConstEx.aT (0 + 1) = 40 := QPConstEx.aT_one
    have e5 : QPConstEx.aT 1 = 40 := QPConstEx.aT_one
    rw [e3, rKm_def, rK_zero, h.hK, h.ha]
    omega
  · have hm1 : m + 1 ≤ b.k := hk
    have hr : reach (QXFinal3.F3g Crec P q).bp ((QXFinal3.F3g Crec P q).P γ) (m + 1) =
        12358 * QULk.ST m := QULk.reach_F3 P.densityBound (QPConstEx.epsOf γ) m
    have hpB : padB (QXFinal3.F3g Crec P q) γ (m + 1) =
        12355 * QPConstEx.aT (m + 1) + 12358 * QULk.ST m + 3 := by
      unfold padB
      rw [hr, h.ha, h.hK, h.hC]
      omega
    have hs : padB (QXFinal3.F3g Crec P q) γ (m + 1 + 1) = padB (QXFinal3.F3g Crec P q) γ (m + 1) +
        12355 * QPConstEx.aT (m + 1 + 1) + 3 * QPConstEx.aT (m + 1) := padB_succ h m
    have hp : padB (QXFinal3.F3g Crec P q) γ (m + 1 + 1) ≤ padB (QXFinal3.F3g Crec P q) γ (b.k + 1) :=
      padB_mono h hm1
    have e6a : QULk.dKg 0 (QULd.pF 4000) (QUGSep.gk (QXFinal3.F3g Crec P q).par) QULq.gdB (m + 1) =
        12358 * QULk.ST m + 12571 * QPConstEx.aT (m + 1) + 3 + 186 * QPConstEx.aT (m + 2) :=
      QULq.dKg_succ_B (by norm_num) (by norm_num) m
    have e6 : QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk (QXFinal3.F3g Crec P q).par) QULq.gdB (m + 1) =
        QULk.dKg 0 (QULd.pF 4000) (QUGSep.gk (QXFinal3.F3g Crec P q).par) QULq.gdB (m + 1) +
          QULd.pF 4000 (m + 1) := rfl
    have e7 : QULd.pF 4000 (m + 1) = 4000 * QPConstEx.aT (m + 1 + 1) := rfl
    have e8 : QPConstEx.aT (m + 2) = QPConstEx.aT (m + 1 + 1) := rfl
    have ham : QPConstEx.aT (m + 1) ≤ QPConstEx.aT (m + 1 + 1) := aT_mono' (by omega)
    rw [e6, e6a, e7, e8, rKm_def, rK_succ, h.hK, h.ha, h.hg]
    omega

/-- **`KmR b k` plus its `762 a_{k+1}`-neighbourhood lies in `KmT2`** (the Type II family at `r0 = 0`, `c_p = 4000`,
gate depth `gdB`), given `bbox b ⊆ Qu e`. -/
theorem reach_KmR_KmT2 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) {L : ℕ} (e : CD.Key) (c : T2Class)
    (ω : Disorder) (j : ℕ) (b : PX.FH.BirthRec) (hh : 0 ≤ b.S.hi)
    (hbb : QUBxRowsRef.bbox (QXFinal3.F3g Crec P q) γ L b.k b.S ⊆ Qu e) {k : ℕ} (hk : k ≤ b.k) :
    ∀ x ∈ KmR (QXFinal3.F3g Crec P q) γ L b k, ∀ y : Fin L, y.val ≤ x.val + 762 * QPConstEx.aT (k + 1) →
      x.val ≤ y.val + 762 * QPConstEx.aT (k + 1) →
      y ∈ QULt.KmT2 0 (QULd.pF 4000) (QUGSep.gk (QXFinal3.F3g Crec P q).par) QULq.gdB L ω j e c k := by
  intro x hx y h1 h2
  show y ∈ QULd.inner L (QPT1Def.resBox e)
    (QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk (QXFinal3.F3g Crec P q).par) QULq.gdB k)
  rw [QULd.mem_inner]
  intro w hw1 hw2
  simp only [KmR, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hxb := hx.2.2 k le_rfl
  have hyb : y ∈ ballS L b.S (rKm (QXFinal3.F3g Crec P q) γ b k + 762 * QPConstEx.aT (k + 1)) :=
    ballS_grow b.S hh hxb (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hwb := ballS_grow b.S hh hyb hw1 hw2
  have hwb' := ballS_mono b.S (dist_arith (Crec := Crec) P q γ b hk) hwb
  exact hbb (Finset.mem_filter.1 hwb').2

end Dist

/-! ## 3. The same, conditional on the class step `ClsStepB` (the `t2s` input), without a new leaf -/

section T2s
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`HLFGuardAsgStmt` at every record class of `F3g` from the class step `ClsStepB … 0 4000` (the `t2s` input of the top
theorem).**  Extra hypotheses against the target: `hγ : InRange γ` and `hl` (and `T = T3g Crec P q`).  The class sample
is `ω0 = ext (QuC e) ω` (the one `ClsStepB` is about), the agreement is `T2RunsNC.mid` on `KmT2 k`
(`QULt.t2RunsNC_ofg`), the reach is `reach_KmR_KmT2` (the depth arithmetic `dist_arith`): the `KmT2` family lies
deeper than `KmR b k` plus the diameter by `1124 a_{k+1}` (`k ≥ 1`). -/
theorem allRec_hlfGuardAsg_F3g_of_t2s (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (cut : CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFGuardAsgStmt (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ G C dstar L e n c := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hRt := QULt.t2RunsNC_ofg (Crec := Crec) P q hγ (cp := 4000) (r0 := 0) (by norm_num) hl
    (QULt.rqT2B_F3g (Crec := Crec) P q hγ (cp := 4000) (r0 := 0) (by norm_num) le_rfl (by norm_num))
  intro L ω j i t hcap pv τ hτ hne keep Pl hPl v bv hcore b hb hk hnest
  have hh := allRec_hlfGuardLeft (QXFinal3.T3g Crec P q) G C dstar cut L ω j i t hcap pv τ hτ hne keep Pl hPl v bv
    hcore b hb hk hnest
  have hpiv := QRM11P.pq_allRec_pivInQuC (QXFinal3.F3g Crec P q) γ cut L ω j i t hcap pv τ hτ hne keep
  have hbvp : bv ∈ (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ).piv := hcore.1
  have hbbQu : QUBxRowsRef.bbox (QXFinal3.F3g Crec P q) γ L b.k b.S ⊆ Qu (key (QXFinal3.F3g Crec P q) γ ω L j i) := by
    intro x hx
    have hx2 := hpiv bv hbvp (hnest hx)
    have hx0 : 0 ≤ x := by
      rw [QFGeoGOneTop.bbox_eq] at hx
      exact QFGeoGOneCore.sites_nonneg hx
    exact QFGeoGOneTop.mem_Qu_of_QuC hx2 hx0
  have eH : (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ).hist =
      locHist (QXFinal3.F3g Crec P q) γ L ω j (key (QXFinal3.F3g Crec P q) γ ω L j i) :=
    QUBxRowsRef.recSt_hist _ γ L ω j i _
  have hbj : b.k < j := by
    have hb' := hb
    rw [eH] at hb'
    exact I1OpRun.runHist_clock _ _ _ _ _ j b (List.mem_filter.1 hb').1
  have hc := QRM12ZL.locData_recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ
  refine ⟨ext (QuC (key (QXFinal3.F3g Crec P q) γ ω L j i)) ω, fun k hkb => ?_⟩
  have hmid := hRt.mid L ω j i t (by omega) hcap _ hc k (by omega)
  have hz : zS (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L (key (QXFinal3.F3g Crec P q) γ ω L j i)
      (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ)
      (ext (QuC (key (QXFinal3.F3g Crec P q) γ ω L j i)) ω) k =
      FC.wPassC (QXFinal3.T3g Crec P q).fp
        (WT (QXFinal3.F3g Crec P q) (QXFinal3.T3g Crec P q).fp γ
          (ext (QuC (key (QXFinal3.F3g Crec P q) γ ω L j i)) ω))
        (FC.wRunC (QXFinal3.T3g Crec P q).fp
          (WT (QXFinal3.F3g Crec P q) (QXFinal3.T3g Crec P q).fp γ
            (ext (QuC (key (QXFinal3.F3g Crec P q) γ ω L j i)) ω)) ((QXFinal3.F3g Crec P q).D L)
          (ext (QuC (key (QXFinal3.F3g Crec P q) γ ω L j i)) ω) 0
          (FC.fstartY (WT (QXFinal3.F3g Crec P q) (QXFinal3.T3g Crec P q).fp γ
            (ext (QuC (key (QXFinal3.F3g Crec P q) γ ω L j i)) ω)).P ((QXFinal3.F3g Crec P q).n γ)
            (maskFn (Qu (key (QXFinal3.F3g Crec P q) γ ω L j i))
              (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ))
            (ext (QuC (key (QXFinal3.F3g Crec P q) γ ω L j i)) ω) 0 L ((QXFinal3.F3g Crec P q).plus L))
          I1Geom.reg0 (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ).hist k) := by
    rw [zS, zst_mSide]
    rfl
  rw [hz, WT_eq_wpar (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ _ rfl, eH]
  rw [eH] at hmid
  exact asgMR_cls_of_agree (QXFinal3.T3g Crec P q) P q hL rfl hcap.1
    (ext (QuC (key (QXFinal3.F3g Crec P q) γ ω L j i)) ω) L j k (by omega) _
    (QIv (key (QXFinal3.F3g Crec P q) γ ω L j i)) hmid
    (reach_KmR_KmT2 (Crec := Crec) P q γ _ (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ) ω j b hh hbbQu hkb)

end T2s

end QFGeoAsgStmt
