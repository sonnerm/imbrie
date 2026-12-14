import imbrie.QFTyIR3
import imbrie.QLRun
import imbrie.QPEXBMeta
import imbrie.QPEXBVal
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QXFinal3

/-! # QFTyIChn · Type I, round 3, worker B: the per-witness T1 chain at `F3g`

Log: `imbrie/QF_TYI_Chn_log.md`. New file; nothing existing is edited.

Target: `QFTyIR3.T1WOfAtStmt Crec P` (`t1WOfAt`): from `LocPassAt`, `OutUnderAt` at the families `KBg`, `KmBg`, `KgBg`
(`c_p = 4000`, `r0 = 0`) at every witness with `Φ γ` and `0 < L`, the restricted pair `PrinLocT1W`, `GateLocT1W`
at `Φ γ`. Every step is per witness: the copies of `QRD4OChain.t1RunsKLp_wit`, `runsAt_KB`, `prinG_of_runs`,
`gateG_of_runs` with `GoodG` replaced by `Φ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFTyIChn

open MBL ImbrieModel PX PX.RS QPRun QPT1Def QPEXB QLRun QPT1Price QPRLT1 QXFinal3

section Wit
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}

/-- **`QRD4O.KLpAt` at one witness at `F3g`, `(KBg, KmBg)` (`c_p = 4000`, `r0 = 0`)**, from `LocPassAt` and
`OutUnderAt` at THIS witness only (`QFTyIPCTop.t1RunsKLp_of` unfolded at the witness). -/
theorem klpAt_of_at (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j) (hL0 : 0 < L)
    (hLP : QFTyIR3.LocPassAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
      (QUFinP.KBg Crec P QUConst.qStar 4000 0) (QUFinP.KmBg Crec P QUConst.qStar 4000 0) L e r ω H μ j)
    (hOU : QFTyIR3.OutUnderAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
      (QUFinP.KBg Crec P QUConst.qStar 4000 0) (QUFinP.KmBg Crec P QUConst.qStar 4000 0)
      (QUFinP.KgBg Crec P QUConst.qStar 4000 0) L e r ω H μ j) :
    QRD4O.KLpAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
      (QUFinP.KBg Crec P QUConst.qStar 4000 0) (QUFinP.KmBg Crec P QUConst.qStar 4000 0) L e r ω H μ j := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hK := QULi.famOK_QULk (F3g Crec P QUConst.qStar) 0 (QULd.pF 4000) QULq.gdB
  have hwk := QULk.w_F3gg P QUConst.qStar (by norm_num : 617 ≤ 4000) hL 0
    (QULq.gd_le_gdBg (Crec := Crec) P QUConst.qStar γ) L e r ω H μ j hW
  have hrq := QULq.rqT1_F3Bg (Crec := Crec) P QUConst.qStar hγ (by norm_num : 4000 ≤ 4000)
    (by norm_num : 0 ≤ 481) L e r ω H μ j hW hL0
  have hlp : ∀ k < j + 1, (∀ k' < k, QULi.LClock (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω
        (QUFinP.KBg Crec P QUConst.qStar 4000 0 L e j) (QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j) k') →
      (∀ k' ≤ k, LocEq (QUFinP.KBg Crec P QUConst.qStar 4000 0 L e j k')
        (LR.fRun ((F3g Crec P QUConst.qStar).Pr γ ω) ((F3g Crec P QUConst.qStar).D L)
          (F3g Crec P QUConst.qStar).par ((F3g Crec P QUConst.qStar).n γ) μ ω 0
          ((F3g Crec P QUConst.qStar).plus L) H k')
        (LR.fRun ((F3g Crec P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3g Crec P QUConst.qStar).D L)
          (F3g Crec P QUConst.qStar).par ((F3g Crec P QUConst.qStar).n γ) (maskL e r)
          (QPLR.wL e ω) 0 ((F3g Crec P QUConst.qStar).plus L) (decH r.1) k')) →
      (∀ k' < k, LocEq (QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j k')
        (I1JPass.gpassF ((F3g Crec P QUConst.qStar).Pr γ ω) (LR.fRun ((F3g Crec P QUConst.qStar).Pr γ ω)
          ((F3g Crec P QUConst.qStar).D L) (F3g Crec P QUConst.qStar).par
          ((F3g Crec P QUConst.qStar).n γ) μ ω 0 ((F3g Crec P QUConst.qStar).plus L) H k'))
        (I1JPass.gpassF ((F3g Crec P QUConst.qStar).Pr γ (QPLR.wL e ω))
          (LR.fRun ((F3g Crec P QUConst.qStar).Pr γ (QPLR.wL e ω))
          ((F3g Crec P QUConst.qStar).D L) (F3g Crec P QUConst.qStar).par
          ((F3g Crec P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
          ((F3g Crec P QUConst.qStar).plus L) (decH r.1) k'))) →
      QULi.LPass (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω
        (QUFinP.KBg Crec P QUConst.qStar 4000 0 L e j) (QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j) k :=
    fun k hk hlc hiv hmid => hLP k hk hwk hlc hiv hmid
  have hlr : ∀ k < j + 1, (∀ k' < k, QULi.LClock (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω
        (QUFinP.KBg Crec P QUConst.qStar 4000 0 L e j) (QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j) k') →
      QULi.LPass (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω
        (QUFinP.KBg Crec P QUConst.qStar 4000 0 L e j) (QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j) k →
      (∀ k' ≤ k, LocEq (QUFinP.KBg Crec P QUConst.qStar 4000 0 L e j k')
        (LR.fRun ((F3g Crec P QUConst.qStar).Pr γ ω) ((F3g Crec P QUConst.qStar).D L)
          (F3g Crec P QUConst.qStar).par ((F3g Crec P QUConst.qStar).n γ) μ ω 0
          ((F3g Crec P QUConst.qStar).plus L) H k')
        (LR.fRun ((F3g Crec P QUConst.qStar).Pr γ (QPLR.wL e ω)) ((F3g Crec P QUConst.qStar).D L)
          (F3g Crec P QUConst.qStar).par ((F3g Crec P QUConst.qStar).n γ) (maskL e r)
          (QPLR.wL e ω) 0 ((F3g Crec P QUConst.qStar).plus L) (decH r.1) k')) →
      (∀ k' ≤ k, LocEq (QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j k')
        (I1JPass.gpassF ((F3g Crec P QUConst.qStar).Pr γ ω) (LR.fRun ((F3g Crec P QUConst.qStar).Pr γ ω)
          ((F3g Crec P QUConst.qStar).D L) (F3g Crec P QUConst.qStar).par
          ((F3g Crec P QUConst.qStar).n γ) μ ω 0 ((F3g Crec P QUConst.qStar).plus L) H k'))
        (I1JPass.gpassF ((F3g Crec P QUConst.qStar).Pr γ (QPLR.wL e ω))
          (LR.fRun ((F3g Crec P QUConst.qStar).Pr γ (QPLR.wL e ω))
          ((F3g Crec P QUConst.qStar).D L) (F3g Crec P QUConst.qStar).par
          ((F3g Crec P QUConst.qStar).n γ) (maskL e r) (QPLR.wL e ω) 0
          ((F3g Crec P QUConst.qStar).plus L) (decH r.1) k'))) →
      QULi.LClock (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω
        (QUFinP.KBg Crec P QUConst.qStar 4000 0 L e j) (QUFinP.KmBg Crec P QUConst.qStar 4000 0 L e j) k := by
    intro k hk hlc hpass hiv hmid
    have hwide := QUFinP.wideBg hγ (by norm_num : 617 ≤ 4000) (by norm_num : 4000 ≤ 4000)
      (by norm_num : 0 ≤ 481) hW hL0 k hk hpass
    have hag := QULh.agree_of_wide (QULh.sameMeta_Pr' (F3g Crec P QUConst.qStar) γ ω (QPLR.wL e ω))
      (QULk.KgT_sub_KT 0 _ _ QULq.gdB L e j k) hwide.nW hwide.nL hwide.val (hiv k le_rfl)
    have hout := hOU k hk hwk hlc hpass hiv hmid
    exact QULr.cClockGR_locA' hL hW (QULk.KmT_sub_KT 0 _ _ QULq.gdB L e j)
      (QULk.KT_succ_sub_KmT 0 _ _ QULq.gdB L e j) (fun k _ => QULk.margin 0 _ _ QULq.gdB L e j k) hk hlc
      ⟨hpass, hag, QULr.reachAtom_Bg P QUConst.qStar hγ (by norm_num : 762 ≤ 4000) hW hk, hout.1, hout.2⟩
  obtain ⟨hiv, hmid, hlc⟩ := QULi.ivmid_row2 hL hW (hK.KQ L e j) (hK.mK L e j) (hK.Km1 L e j)
    (fun k _ => hK.margin L e j k) hwk hlp hlr (fun k hk => hrq k hk)
    (QULcH0.iv0_T1 hW hL0 (hK.K0 L e j))
  exact ⟨hlc, hiv, hmid⟩

/-- **`RunsAt` at `(KBg, KmBg)` (`c_p = 4000`, `r0 = 0`)** from `KLpAt` (`QRD4OChain.runsAt_KB` at `F3g`). -/
theorem runsAt_KBg (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j)
    (hk : QRD4O.KLpAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
      (QUFinP.KBg Crec P QUConst.qStar 4000 0) (QUFinP.KmBg Crec P QUConst.qStar 4000 0) L e r ω H μ j) :
    QRD4O.RunsAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
      (QUFinP.KBg Crec P QUConst.qStar 4000 0) (QUFinP.KmBg Crec P QUConst.qStar 4000 0) L e r ω H μ j :=
  ⟨⟨QULk.KmT_sub_KT 0 _ _ QULq.gdB L e j, QULk.KT_succ_sub_KmT 0 _ _ QULq.gdB L e j,
      QULk.w_F3gg P QUConst.qStar (by norm_num : 617 ≤ 4000) (QXFinal.legal_X P.densityBound hγ) 0
        (QULq.gd_le_gdBg (Crec := Crec) P QUConst.qStar γ) L e r ω H μ j hW⟩,
    ⟨QULk.KmT_sub_KT 0 _ _ QULq.gdB L e j, QULk.KT_succ_sub_KmT 0 _ _ QULq.gdB L e j, hk.l⟩,
    hk.iv, hk.mid, fun k _ => QULk.margin 0 _ _ QULq.gdB L e j k⟩

end Wit

section Gen
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
  {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}

/-- **`QRD4OChain.prinG_of_runs` with the witness predicate `Φ` in place of `GoodG`**. -/
theorem prinW_of_runs {Cc θ0 β' : ℝ} {Kc : Count.Consts} (Φ : QFTyIR3.WPred)
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hsch : ∀ m, (F.P γ).a m = F.par.a m)
    (R : QULm.PrinRestpC F par' γ (fun L e j => K L e j j))
    (hR : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → Φ L e r ω H μ j → 0 < L →
      QRD4O.RunsAt F par' γ K Km L e r ω H μ j) :
    QFTyIR3.PrinLocT1W F par' γ Φ := by
  have hrun : ∀ {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool}
      {j : ℕ}, RowWit F par' γ L e r ω H μ j → Φ L e r ω H μ j → 0 < L →
      LocEq (K L e j j) (runT F par' γ L ω μ H j).Y
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y := by
    intro L e r ω H μ j hW hg hL
    have h := hR L e r ω H μ j hW hg hL
    exact QPLR.locEq_trans
      (QULb.locCR _ _ _ _ _ _ _ _ (h.two hLg hW hL).c j (Nat.le_succ j))
      (QPLR.locEq_trans (h.iv j (Nat.le_succ j))
        (QULb.locCR _ _ _ _ _ _ _ _ (h.two hLg hW hL).c' j (Nat.le_succ j)).symm)
  refine ⟨?_, ?_⟩
  · intro L e n r ω H μ j hW hg i hi
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact (QULcL0.ord_empty_L0 _).elim i
    have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
    have eL' : (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y.st =
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st := by rw [hJ]
    obtain ⟨E, -⟩ := hrun hW hg hL
    obtain ⟨i', hs', hg', hbox, hbk⟩ := QULm.prin_coreC E rfl eL' (F.Pr γ ω)
      (F.Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))) F.bp 0 (runT F par' γ L ω μ H j).F
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F rfl
      (Pr_b F γ ω _) (Pr_reach F γ ω _) i (R.prinW L e n r ω H μ j hW hL i hi).1 hi.1
      (R.selFin L e r ω H μ j hW hL) (R.ctxC L e n r ω H μ j hW hL i hi)
    exact ⟨i', ⟨hs', hg'.trans hi.2.1, hbox ▸ hi.2.2.1, hbox ▸ hi.2.2.2⟩, hbk⟩
  · intro L e n r ω H μ j hW hg i hi u v _ hu hv i' _ hbk
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact (QULcL0.ord_empty_L0 _).elim i
    have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
    have eL' : (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y.st =
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st := by rw [hJ]
    obtain ⟨E, hE⟩ := hrun hW hg hL
    obtain ⟨hiK, hcl, hsup⟩ := R.prinW L e n r ω H μ j hW hL i hi
    have hcl' := R.nearL L e n r ω H μ j hW hL i hi i' hbk
    have key : ∀ (w : Config L) (Z : Finset ℤ), labSet e w = Z →
        PN.enear (runT F par' γ L ω μ H j).Y.st i w =
          PN.enear (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st i'
            (labL Z) := by
      intro w Z hZ
      subst hZ
      exact enear_core E hE rfl eL' i i' hiK hbk hcl hcl' hsup w _ (lab_agree w (R.sub L e j))
    unfold dL
    rw [key u _ hu, key v _ hv]

/-- **`QRD4OChain.gateG_of_runs` with the witness predicate `Φ` in place of `GoodG`**. -/
theorem gateW_of_runs {Cc θ0 β' : ℝ} {Kc : Count.Consts} (Φ : QFTyIR3.WPred)
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (G : QULm.GateMarginp F par' γ Km)
    (hR : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → Φ L e r ω H μ j → 0 < L →
      QRD4O.RunsAt F par' γ K Km L e r ω H μ j) :
    QFTyIR3.GateLocT1W F par' γ Φ := by
  refine ⟨fun L e r ω H μ j hW hg β hβ hbox => ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact QULm.gateLam_L0 F par' γ e r ω H μ β
  have h := hR L e r ω H μ j hW hg hL
  have hk : β.k < j + 1 := by simpa using (List.mem_filter.1 hβ).2
  by_cases hB : (clip L β.B).Nonempty
  · have hS := G.loc L e r ω H μ j hW hL β hβ hbox hB
    exact QPGLoc.lam_eq_of_birthLoc (by rfl)
      ((h.two hLg hW hL).birthLoc β.k hk (c := (β.C, β.B, β.S))
        (QPLR.trips_of_mem (QPRLVGate.mem_of_before_restrict hβ))
        (QPLR.trips_of_mem (QPLR.mem_decH_of_before hW.2.2.2.2.2.1 hβ)) hB hS) _ _
  · have hw : ∀ q, ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)).ori q).I.Nonempty :=
      fun q => (((h.w.clock β.k hk).interC.1.ival q).2)
    have hl : ∀ q, ((FC.wPassC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω)))
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)).ori q).I.Nonempty :=
      fun q => (((h.l.clock β.k hk).interC.1.ival q).2)
    have hCB : β.C.Sub β.B := (hW.2.1.recs β (QPRLVGate.mem_of_before_restrict hβ)).CB
    rw [QULm.birthOp_ghost _ _ hB hCB hl, QULm.birthOp_ghost _ _ hB hCB hw]

end Gen

/-! ## The headline -/

section Head
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **(B, chain) TARGET, proved** (`QFTyIR3.T1WOfAtStmt`): the restricted pair from the two per-witness step inputs
at the witnesses of `Φ γ`. -/
theorem t1WOfAt (P : DisorderLaw) : QFTyIR3.T1WOfAtStmt Crec P := by
  intro Φ hat γ hγ
  have hL' := QXFinal.legal_X P.densityBound hγ
  have hR : ∀ L e r ω H μ j, RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j →
      Φ γ L e r ω H μ j → 0 < L →
      QRD4O.RunsAt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
        (QUFinP.KBg Crec P QUConst.qStar 4000 0) (QUFinP.KmBg Crec P QUConst.qStar 4000 0) L e r ω H μ j :=
    fun L e r ω H μ j hW hΦ hL0 =>
      runsAt_KBg hγ hW (klpAt_of_at hγ hW hL0 (hat γ hγ L e r ω H μ j hW hΦ hL0).1
        (hat γ hγ L e r ω H μ j hW hΦ hL0).2)
  exact ⟨prinW_of_runs (Φ γ) hL' (fun _ => rfl)
      (QUFinP.prinRestpC_KBg P QUConst.qStar hγ (by norm_num) (by norm_num) (by norm_num)) hR,
    gateW_of_runs (Φ γ) hL'
      (QULm.gateMargin_inner (QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk (F3g Crec P QUConst.qStar).par) QULq.gdB)
        (QULq.hB_F3B P.densityBound (QPConstEx.epsOf γ) (by norm_num) (by norm_num))) hR⟩

end Head

end QFTyIChn
