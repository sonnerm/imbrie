import imbrie.QFGeoFrz
import imbrie.QFGeoGOneCore
import imbrie.QRLEFactsBox
import imbrie.QRLEFactsZoneArith
import imbrie.QRM11P
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover

/-! # QFGeoGOneTop · `HLFGateOneQStmt` at every record class of `F3g` (task `geo-r1-gone`; log `QF_GEO_GONE_log.md`)

Headline: `QFGeoGOneTop.allRec_hlfGateOneQ_F3g`. Paper proof: `QF_GEO_log.md` §2.1, items 1-4.

1. **Gate persistence** (`QFGeoGOneCore.wRunC_core_gate`, transferred to `rS` by `QRLE.run_mSide`): every register core
   of `rS ω j` was written by a birth `q` of a clock `m < j` of `c.hist` (`q.2.1 = Pc.iv`), and its gate is the
   `birthGate` of `q` read at `zD ω m`.
2. **Geometry.** `zoneM b j ⊆ ballS b.S (rKm j + gk j)`; the core meets the zone, `rKm j + gk j ≤ rK j ≤ rK (m+1)`
   (`QRLE.ZoneArith` clauses 1, 3; no natural truncation, since clause 1 at `m + 1 ≤ b.k` gives `rK (m+1) ≥ 4`),
   and `rK (m+1) + gk m + padB (m+1) = padB (b.k+1)`; so `bbox m q.2.2 ⊆ bbox b.k b.S ⊆ bbox bv ⊆ QuC e`, and a box
   is a set of nonnegative sites, so `⊆ Qu e`.
   *Edge case* (not in the paper proof): `ballS` of a guard far to the left of `Λ` is the artifact point `{0}`
   (`Ival.ofEnds`). It is excluded by `0 ≤ b.S.hi`, i.e. every birth of `c.hist` has a guard meeting
   `QIv e = [lo e + 1, ..]` with `lo e ≥ -1` (`allRec_histNonneg`: the history is `locHist`, filtered by `Meets`).
3. `GapQ ω` gives `GapOK` at `(zD ω m, q)`; `I1WAgree.birthGate_one` with `T.fp.ϑ_one` gives gate one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QPRun QPT1Def

namespace QFGeoGOneTop
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTC QPBXTCStop

/-- `bbox` is the site set of `boxOf 0 L S (padB (k+1))`. -/
theorem bbox_eq (F : RuleFam) (γ : ℝ) (L k : ℕ) (S : PP.Iv) :
    QUBxRowsRef.bbox F γ L k S = (boxOf 0 L S (QRLE.padB F γ (k + 1))).sites := rfl

/-- A nonnegative point of `QuC e` is a point of `Qu e`. -/
theorem mem_Qu_of_QuC {e : CD.Key} {x : ℤ} (h : x ∈ QuC e) (h0 : 0 ≤ x) : x ∈ Qu e := by
  unfold QuC at h
  split_ifs at h with hc
  · simp only [CD.box, Finset.mem_Icc] at h
    simp only [Qu, Finset.mem_Icc]
    omega
  · exact h

/-- **Every guard of the local history has a nonnegative right end** (at every record class). -/
theorem allRec_histNonneg (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) :
    AllRec F γ cut fun _ _ _ c => ∀ r ∈ c.hist, 0 ≤ r.S.hi := by
  intro L ω j i t _ pv τ _ _ keep r hr
  have eH : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  rw [eH] at hr
  have hlo := QULeftMech.key_lo_ge F γ ω L j i
  simp only [locHist, PX.FH.Hist.restrict, List.mem_filter, decide_eq_true_eq] at hr
  obtain ⟨-, hm⟩ := hr
  have hq0 : (QIv (key F γ ω L j i)).lo = CD.lo (key F γ ω L j i) + 1 := rfl
  unfold PP.Iv.Meets at hm
  omega

/-- **The per-class gate half.** -/
theorem hlfGateOneQ_of {T : T2Par} {F : RuleFam} {γ : ℝ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} {Da Dr : ℕ → ℕ}
    (hz : QRLE.ZoneArith F γ Da (fun j => QUGSep.gk F.par j) Dr)
    (hA0 : QRLE.HLFA0Stmt T F γ G C dstar L e n c)
    (hlen : QRLE.HLFGuardLenAllStmt T F γ G C dstar L e n c)
    (hpiv : QRM11L.PivInQuC F γ L e c)
    (hS0 : ∀ r ∈ c.hist, 0 ≤ r.S.hi) :
    QFGeoFrz.HLFGateOneQStmt T F γ G C dstar L e n c := by
  intro P hP v bv hcore b hb hlt hsub ω hω j hj i hi Pu hPu hne
  have hrS : QRLE.rS T F γ L e c ω j = QRM11L.runD T F γ L e c ω j :=
    QRLE.run_mSide T F γ L e c ω j
  simp only [I1WPrim.coreUnits, List.mem_map] at hPu
  obtain ⟨Pc, hPc, rfl⟩ := hPu
  obtain ⟨p, hp⟩ := hne
  rw [Finset.mem_inter] at hp
  obtain ⟨hp1, hp2⟩ := hp
  have hp1' : p ∈ PX.RS.clip L Pc.iv := hp1
  have hzone : p ∈ QRLE.zoneM F γ L b j := hi hp2
  have hbv : bv ∈ c.piv := by
    obtain ⟨h, -⟩ := hcore
    exact h
  -- (1) gate persistence
  rw [hrS] at hPc
  obtain ⟨m, hm, q, hq, he1, he2⟩ := QFGeoGOneCore.wRunC_core_gate T.fp (WT F T.fp γ ω) (F.D L) ω 0
    (QRM11L.startD T F γ L e c ω) I1Geom.reg0 rfl c.hist j Pc hPc
  -- (2) geometry
  have hmk : m ≤ b.k := by omega
  have hm1 : m + 1 ≤ b.k := by omega
  obtain ⟨hz1, hz2, hz3, hz4⟩ := hz b
  have hr1 : QRLE.rKm F γ b j + 2 * (Da j + QUGSep.gk F.par j + Dr j + 2) ≤ QRLE.rK F γ b j := hz1 j hj
  have hr1' : QRLE.rKm F γ b (m + 1) + 2 * (Da (m + 1) + QUGSep.gk F.par (m + 1) + Dr (m + 1) + 2) ≤
      QRLE.rK F γ b (m + 1) := hz1 (m + 1) hm1
  have hanti : QRLE.rK F γ b j ≤ QRLE.rK F γ b (m + 1) := (hz3 (m + 1) j (by omega) hj).2
  have hrK : QRLE.rK F γ b (m + 1) =
      QRLE.padB F γ (b.k + 1) - QRLE.padB F γ (m + 1) - QUGSep.gk F.par m := rfl
  have hR : (QRLE.rKm F γ b j + QUGSep.gk F.par j) + QUGSep.gk F.par m + QRLE.padB F γ (m + 1) ≤
      QRLE.padB F γ (b.k + 1) := by omega
  obtain ⟨β, hβ, hβk, hqβ⟩ := I1TAdm.mem_birthsAt.mp hq
  have hA := hA0 P hP v bv hcore b hb hlt hsub β hβ
  have hlenq : q.2.2.len ≤ QUGSep.gk F.par m := hlen P hP v bv hcore b hb hlt hsub m hmk q hq
  have hBS : q.2.1.Sub q.2.2 := by
    rw [hqβ]
    exact hA.2
  have hpB : q.2.1.lo ≤ (p.val : ℤ) ∧ (p.val : ℤ) ≤ q.2.1.hi := by
    rw [he1]
    exact PX.RS.mem_clip.mp hp1'
  have hpS : (p.val : ℤ) ∈ (boxOf 0 L b.S (QRLE.rKm F γ b j + QUGSep.gk F.par j)).sites := by
    unfold QRLE.zoneM QRLE.ballS at hzone
    exact (Finset.mem_filter.mp hzone).2
  have hpL : (p.val : ℤ) ≤ (L : ℤ) - 1 := by
    have := p.isLt
    omega
  have hbbS : QUBxRowsRef.bbox F γ L m q.2.2 ⊆ QUBxRowsRef.bbox F γ L b.k b.S := by
    rw [bbox_eq, bbox_eq]
    exact QFGeoGOneCore.sites_box_mono (Nat.cast_nonneg _) hpL hpS (hS0 b hb) hpB hBS hlenq hR
  have hbb : QUBxRowsRef.bbox F γ L m q.2.2 ⊆ Qu e := by
    intro x hx
    have hx1 := hbbS hx
    have hx2 := hpiv bv hbv (hsub hx1)
    have hx0 : 0 ≤ x := by
      rw [bbox_eq] at hx
      exact QFGeoGOneCore.sites_nonneg hx
    exact mem_Qu_of_QuC hx2 hx0
  -- (3) the gate
  show ((QRLE.rS T F γ L e c ω j).gt Pc.iv).1 = 1
  rw [hrS]
  show ((FC.wRunC T.fp (WT F T.fp γ ω) (F.D L) ω 0 (QRM11L.startD T F γ L e c ω) I1Geom.reg0 c.hist j).gt
    Pc.iv).1 = 1
  rw [he2]
  exact I1WAgree.birthGate_one T.fp.ϑ_one (hω m q hq hbb)

/-- **`HLFGateOneQStmt` at every record class of `F3g`.** -/
theorem allRec_hlfGateOneQ_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (T : T2Par) (G : DRGeoP)
    (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFGateOneQStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep
  exact hlfGateOneQ_of
    (QRLE.zoneArith_F3g (Crec := Crec) P q γ (d := 0) (by norm_num))
    (QRLE.allRec_hlfA0 T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfGuardLenAll T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)
    (QRM11P.pq_allRec_pivInQuC (QXFinal3.F3g Crec P q) γ cut L ω j i t hcap pv τ hτ hne keep)
    (allRec_histNonneg (QXFinal3.F3g Crec P q) γ cut L ω j i t hcap pv τ hτ hne keep)

end QFGeoGOneTop
