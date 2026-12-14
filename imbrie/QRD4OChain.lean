import imbrie.QPEXBMeta
import imbrie.QPEXBVal
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRLVGate
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QLRun
import imbrie.QRD4W
import imbrie.QXFinal3

/-! # QRD4OChain · the T1 chain restated at witnesses of `rowBase''` rows (see `QR_D4O_log.md`)

`QRD4W.OpInWOff` is only needed because `QULr.T1ResBA` / `t1RunsKLp_BA` / `QUFinP.t1LocWRc_KB` / `GateLocT1` /
`QPRLVGate.tests_of` are typed for EVERY bare `RowWit`, while the consumers (`QCCert.mem_window_of`) read the
output at witnesses of `rowBase''` rows only (`GoodG`). Every induction in the chain (`QULi.ivmid_row2`,
`QULp.passL`, `QULi.cClockGR_locA'`) is per witness, so the port is plumbing: this file restates the
producers with the extra premise `GoodG`, calling the same per-witness lemmas.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRD4O

open MBL ImbrieModel PX PX.RS QPRun QPT1Def QPEXB QLRun QPT1Price QPRLT1 QXFinal3 QPRLK

/-- **A witness of a `rowBase''` row**: the row key of the witness is the key of a row `(n, r'')` whose base
contains `ω`. -/
def GoodG (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) :
    Prop :=
  ∃ (n : ℕ) (r'' : RowKey''), r''.1 = r ∧ ω ∈ rowBase'' F par' γ L e n r''

/-- **`QULk.T1RunsKLp` at one witness**: the three clauses `l`, `iv`, `mid`. -/
structure KLpAt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder)
    (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ) : Prop where
  l : ∀ k < j + 1,
    QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k
  iv : ∀ k ≤ j + 1,
    LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ k < j + 1,
    LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))

section Wit
variable {P : DisorderLaw} {q : Par} {γ : ℝ} {cp r0 : ℕ}

/-- **`QULr.t1RunsKLp_BA` at one witness**: `LocSupp` and the two outer supports at THIS witness only.
(`QULp.locPassR_of` / `QUFinP.locPassR_F3B` and `QULr.locRestR_of_postA` unfolded at the witness, then
`QULi.ivmid_row2`.) -/
theorem t1RunsKLp_wit (hγ : (F3 P q).InRange γ) (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) q.par1 γ L e r ω H μ j) (hL0 : 0 < L)
    (hsupp : QULp.LocSupp (F3 P q) q.par1 γ L e r ω j)
    (hout : ∀ k < j + 1, QULr.OutAt (F3 P q) q.par1 γ (QUFinP.KmB P q cp r0) (QUFinP.KgB P q cp r0)
      L e r ω j k) :
    KLpAt (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0) L e r ω H μ j := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hK := QULi.famOK_QULk (F3 P q) r0 (QULd.pF cp) QULq.gdB
  have hwk := QULk.w_F3g P q (by omega : 617 ≤ cp) hL r0 (QULq.gd_le_gdB P q γ) L e r ω H μ j hW
  have hjOf : jOf (F3 P q).par e = j :=
    jOf_eq ((show ∀ m, ((F3 P q).P γ).a m = (F3 P q).par.a m from fun _ => rfl) _ |>.symm.trans
      hW.2.2.2.2.1)
  have hrq := QULq.rqT1_F3B P q hγ hcp' hr0 L e r ω H μ j hW hL0
  have hlp : ∀ k < j + 1, (∀ k' < k, QULi.LClock (F3 P q) q.par1 γ L e r ω
        (QUFinP.KB P q cp r0 L e j) (QUFinP.KmB P q cp r0 L e j) k') →
      (∀ k' ≤ k, LocEq (QUFinP.KB P q cp r0 L e j k')
        (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k')
        (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) (maskL e r)
          (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k')) →
      (∀ k' < k, LocEq (QUFinP.KmB P q cp r0 L e j k')
        (I1JPass.gpassF ((F3 P q).Pr γ ω) (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
          ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k'))
        (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω))
          ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P q).plus L)
          (decH r.1) k'))) →
      QULi.LPass (F3 P q) q.par1 γ L e r ω (QUFinP.KB P q cp r0 L e j) (QUFinP.KmB P q cp r0 L e j) k := by
    intro k hk hlc _ hmid
    refine QULp.passL (Kg := QUFinP.KgB P q cp r0 L e j) hL hW hjOf
      (fun k => QULk.KmT_sub_KgT r0 _ _ _ L e j k) (fun k => QULk.KgT_sub_KT r0 _ _ _ L e j k)
      (fun k => QULk.KT_succ_sub_KmT r0 _ _ _ L e j k) (fun k _ => QULk.margin r0 _ _ _ L e j k)
      (fun k => QULk.KgT_succ_sub r0 _ _ _ L e j k) (QULq.gateMargin_F3B P q γ r0 _ _ L e j)
      (QUFinP.hSm_B P q γ hcp' hr0 L e j (QPLR.wL e ω)) hsupp hk (D := 617 * QPConstEx.aT (k + 1))
      (QULp.allDiam_formalL P q hL hW (by omega)) (QULp.allDiam_complL P q hL hW (by omega)) ?_
      (fun k' hk' => hwk k' (by omega)) hlc hmid
    intro x hx y h1 h2
    have hp : 617 * QPConstEx.aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ (by omega)
    exact QULk.reachMargin r0 _ _ _ L e j k x hx y (by omega) (by omega)
  have hlr : ∀ k < j + 1, (∀ k' < k, QULi.LClock (F3 P q) q.par1 γ L e r ω
        (QUFinP.KB P q cp r0 L e j) (QUFinP.KmB P q cp r0 L e j) k') →
      QULi.LPass (F3 P q) q.par1 γ L e r ω (QUFinP.KB P q cp r0 L e j) (QUFinP.KmB P q cp r0 L e j) k →
      (∀ k' ≤ k, LocEq (QUFinP.KB P q cp r0 L e j k')
        (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k')
        (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) (maskL e r)
          (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k')) →
      (∀ k' ≤ k, LocEq (QUFinP.KmB P q cp r0 L e j k')
        (I1JPass.gpassF ((F3 P q).Pr γ ω) (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
          ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k'))
        (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω))
          ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P q).plus L)
          (decH r.1) k'))) →
      QULi.LClock (F3 P q) q.par1 γ L e r ω (QUFinP.KB P q cp r0 L e j) (QUFinP.KmB P q cp r0 L e j) k := by
    intro k hk hlc hpass hiv hmid
    have hwide := QUFinP.wideB hγ (by omega : 617 ≤ cp) hcp' hr0 hW hL0 k hk hpass
    have hag := QULh.agree_of_wide (QULh.sameMeta_Pr' (F3 P q) γ ω (QPLR.wL e ω))
      (QULk.KgT_sub_KT r0 _ _ QULq.gdB L e j k) hwide.nW hwide.nL hwide.val (hiv k le_rfl)
    exact QULr.cClockGR_locA' hL hW (QULk.KmT_sub_KT r0 _ _ QULq.gdB L e j)
      (QULk.KT_succ_sub_KmT r0 _ _ QULq.gdB L e j) (fun k _ => QULk.margin r0 _ _ QULq.gdB L e j k) hk hlc
      ⟨hpass, hag, QULr.reachAtom_B P q hγ hcp hW hk, (hout k hk).1, (hout k hk).2⟩
  obtain ⟨hiv, hmid, hlc⟩ := QULi.ivmid_row2 hL hW (hK.KQ L e j) (hK.mK L e j) (hK.Km1 L e j)
    (fun k _ => hK.margin L e j k) hwk hlp hlr (fun k hk => hrq k hk)
    (QULcH0.iv0_T1 hW hL0 (hK.K0 L e j))
  exact ⟨hlc, hiv, hmid⟩

end Wit

/-! ## The two completed runs and `prin`, `gate` at a witness of a `rowBase''` row -/

/-- **`QULm.T1RunsWRp` at one witness** (its five clauses). -/
structure RunsAt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder)
    (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ) : Prop where
  w : QULb.CRunCFR par' (WT F par' γ ω) (F.D L) ω 0
    (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H (K L e j) (Km L e j) (j + 1)
  l : QULb.CRunCGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
    (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
    (K L e j) (Km L e j) (j + 1)
  iv : ∀ k ≤ j + 1,
    LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ k < j + 1,
    LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  margin : ∀ k < j + 1, QUGSep.Margin (K L e j (k + 1)) (Km L e j k) (QUGSep.gk F.par k)

section KB
variable {P : DisorderLaw} {q : Par} {cp r0 : ℕ}

/-- **`RunsAt` at QULk's families `KB`, `KmB`** from `KLpAt` (QUFinP's `t1LocWRc_KB` at one witness). -/
theorem runsAt_KB {γ : ℝ} (hγ : (F3 P q).InRange γ) (hcp : 617 ≤ cp)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) q.par1 γ L e r ω H μ j)
    (hk : KLpAt (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0) L e r ω H μ j) :
    RunsAt (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0) L e r ω H μ j :=
  ⟨⟨QULk.KmT_sub_KT r0 _ _ QULq.gdB L e j, QULk.KT_succ_sub_KmT r0 _ _ QULq.gdB L e j,
      QULk.w_F3g P q hcp (QXFinal.legal_X P.densityBound hγ) r0 (QULq.gd_le_gdB P q γ) L e r ω H μ j hW⟩,
    ⟨QULk.KmT_sub_KT r0 _ _ QULq.gdB L e j, QULk.KT_succ_sub_KmT r0 _ _ QULq.gdB L e j, hk.l⟩,
    hk.iv, hk.mid, fun k _ => QULk.margin r0 _ _ QULq.gdB L e j k⟩

end KB

section Two
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
  {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}

/-- **`QULm.T1RunsWRp.two` at one witness.** -/
theorem RunsAt.two {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (h : RunsAt F par' γ K Km L e r ω H μ j) (hW : RowWit F par' γ L e r ω H μ j) (_hL : 0 < L) :
    QULb.TwoRunsR par' (WT F par' γ ω) (WT F par' γ (QPLR.wL e ω)) (F.D L) ω (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) H (decH r.1)
      (K L e j) (Km L e j) (j + 1) :=
  ⟨QULb.CRunR.ofC rfl (QPLR.wit_hist hW).1 (QPLR.wit_hist hW).2
      (QULb.crunCR_wit hW (QULb.cRunCGR_wit hLg hW h.w) h.margin),
    QULb.CRunR.ofC rfl (decH_sorted r.1) (QUGSep.hAL_wit hW) (QULb.crunCR_loc hW h.l h.margin),
    h.iv, h.mid⟩

end Two

/-! ### `prin` at witnesses of `rowBase''` rows -/

/-- **`QPRLK.PrinLocT1''` at witnesses of `rowBase''` rows**: `ex`, `val` verbatim with the premise `GoodG`. -/
structure PrinG (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  ex : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist)
    (μ : ℤ → Bool) (j : ℕ), RowWit F par' γ L e r ω H μ j → GoodG F par' γ L e r ω →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∃ i', IsPrin F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F i' ∧
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
          ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.ord.entry
            i').book =
        (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book
  val : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist)
    (μ : ℤ → Bool) (j : ℕ), RowWit F par' γ L e r ω H μ j → GoodG F par' γ L e r ω →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∀ u v : Config L,
      (∀ c ∉ ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book,
        ∀ x ∈ (runT F par' γ L ω μ H j).Y.st.part.cell c, u x = v x) →
      labSet e u = r.2.2.1 → labSet e v = r.2.2.2 →
      ∀ i', IsPrin F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F i' →
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
          ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.ord.entry
            i').book =
        (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book →
      dL F par' γ L e r (QPT2Moment.sample (coords e) ω) i' =
        PN.enear (runT F par' γ L ω μ H j).Y.st i u - PN.enear (runT F par' γ L ω μ H j).Y.st i v

section Prin
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
  {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}

/-- **`QULm.prinLocT1''_of_locpC` at witnesses of `rowBase''` rows**: the local-run comparison `hR` only at
those witnesses; the principal's clauses `R` (`PrinRestpC`) are global and unconditional (`prinRestpC_KB`). -/
theorem prinG_of_runs {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hsch : ∀ m, (F.P γ).a m = F.par.a m)
    (R : QULm.PrinRestpC F par' γ (fun L e j => K L e j j))
    (hR : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → GoodG F par' γ L e r ω → 0 < L →
      RunsAt F par' γ K Km L e r ω H μ j) :
    PrinG F par' γ := by
  have hrun : ∀ {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool}
      {j : ℕ}, RowWit F par' γ L e r ω H μ j → GoodG F par' γ L e r ω → 0 < L →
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
    refine ⟨i', ⟨hs', hg'.trans hi.2.1, ?_⟩, hbk⟩
    rw [hbox]
    exact hi.2.2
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

end Prin

/-! ### `gate` and the birth tests at witnesses of `rowBase''` rows -/

/-- **`QPRLVGate.GateLocT1` at witnesses of `rowBase''` rows** (`lam` verbatim with the premise `GoodG`). -/
structure GateG (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  lam : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
    (j : ℕ), RowWit F par' γ L e r ω H μ j → GoodG F par' γ L e r ω →
    ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
      I1WRun.lam (birthOp (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω))).P
          (FC.wPassC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω)))
            (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)) β.C β.B)
          (clip L β.B) (clip L β.S) =
        I1WRun.lam (birthOp (WT F par' γ ω).P
          (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)) β.C β.B)
          (clip L β.B) (clip L β.S)

section Gate
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
  {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}

/-- **`QULm.gateLocT1_ofM` at witnesses of `rowBase''` rows**: the two runs `hR` only at those witnesses; the
guard margin `G` is global and unconditional (`QULm.gateMargin_inner`). -/
theorem gateG_of_runs {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (G : QULm.GateMarginp F par' γ Km)
    (hR : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → GoodG F par' γ L e r ω → 0 < L →
      RunsAt F par' γ K Km L e r ω H μ j) :
    GateG F par' γ := by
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

open QPRLVGate in
/-- **`QPRLVGate.tests_of` at witnesses of `rowBase''` rows** (`BirthTestsIn` of the local run). -/
theorem testsG_of (G : GateG F par' γ) :
    ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
      (j : ℕ), RowWit F par' γ L e r ω H μ j → GoodG F par' γ L e r ω →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e := by
  intro L e r ω H μ j hW hgood k q hq hbox
  obtain ⟨β, hβ, rfl, rfl⟩ := mem_decH hW.2.2.2.2.2.1 hq
  set ω' := ofBox e (QPT2Moment.sample (coords e) ω) with hω'
  have hk1 : (FC.wPassC par' (WT F par' γ ω') (runT F par' γ L ω' (maskL e r) (decH r.1) β.k)).st.k =
      β.k + 1 := QPRLBox.clock_runT F par' γ L ω' (maskL e r) (decH r.1) β.k
  have hk2 : (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)).st.k = β.k + 1 :=
    QPRLBox.clock_runT F par' γ L ω μ H β.k
  have hBoxEq : I1WRun.boxS F.bp (F.Pr γ ω') 0 L (β.k + 1) β.S =
      I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S := by
    unfold I1WRun.boxS
    rw [Pr_reach F γ ω ω', F.Pr_a γ ω', F.Pr_a γ ω]
  have hbox' : (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e := by
    rw [hk1, hBoxEq] at hbox
    exact hbox
  have hgap : I1WAgree.GapOK (WT F par' γ ω) ω 0
      (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)) (β.C, β.B, β.S) := by
    refine hW.2.2.2.1 β.k (β.C, β.B, β.S)
      (I1TAdm.mem_birthsAt.2 ⟨β, mem_of_before_restrict hβ, rfl, rfl⟩) ?_
    rw [hk2]
    exact hbox'
  have hg : I1WRun.gB (WT F par' γ ω') ω' 0 L
        (FC.wPassC par' (WT F par' γ ω') (runL F par' γ L e r (QPT2Moment.sample (coords e) ω)
          β.k)).st.k β.S =
      I1WRun.gB (WT F par' γ ω) ω 0 L
        (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)).st.k β.S := by
    have hk1' : (FC.wPassC par' (WT F par' γ ω') (runL F par' γ L e r
        (QPT2Moment.sample (coords e) ω) β.k)).st.k = β.k + 1 := hk1
    rw [hk1', hk2]
    simp only [I1WRun.gB, WT, hBoxEq, F.Pr_a]
    rw [hω', rad_ofBox ω hbox']
    rfl
  have hg0 : 0 < I1WRun.gB (WT F par' γ ω') ω' 0 L
        (FC.wPassC par' (WT F par' γ ω') (runL F par' γ L e r (QPT2Moment.sample (coords e) ω)
          β.k)).st.k β.S := by
    rw [hg]; exact hgap.1
  have hl := G.lam L e r ω H μ j hW hgood β hβ hbox'
  exact gapOK_transfer (Z' := FC.wPassC par' (WT F par' γ ω')
    (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)) (q := (β.C, β.B, β.S))
    hgap hg0 hg.le hl

end Gate

/-! ### `prin ∧ gate` from the restricted operator clause -/

/-- **`QRD4S.t1Cons_of_opInW` with the clause only at witnesses of `rowBase''` rows** (`QRD4W.OpInWG`): `prin`
and `gate` at those witnesses (`PrinG`, `GateG`), the chain `t1ResBA_of_opIn` / `t1RunsKLp_BA` /
`t1LocWRc_KB` / `GateLocT1` ported through `t1RunsKLp_wit`, `runsAt_KB`, `prinG_of_runs`, `gateG_of_runs`. -/
theorem t1ConsG_of_opInWG {P : DisorderLaw} (opIn : QRD4W.OpInWG P)
    (opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
      RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
        QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
          (QPT2Moment.sample (coords e) ω) t) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      PrinG (F3 P QUConst.qStar) QUConst.qStar.par1 γ ∧ GateG (F3 P QUConst.qStar) QUConst.qStar.par1 γ := by
  intro γ hγ
  have hL := QUDRFin.legal_F3 P QUConst.qStar hγ
  have hCA := QUSur.hCA_F3 P QUConst.qStar γ
  have hL' := QXFinal.legal_X P.densityBound hγ
  have hK : ∀ L e r ω H μ j, RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j →
      GoodG (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω → 0 < L →
      KLpAt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KB P QUConst.qStar 4000 0)
        (QUFinP.KmB P QUConst.qStar 4000 0) L e r ω H μ j := by
    intro L e r ω H μ j hW hg hL0
    refine t1RunsKLp_wit hγ (by norm_num) (by norm_num) (by norm_num) hW hL0 ?_ ?_
    · exact QUSup.locSupp_F3_of_opIn P QUConst.qStar hγ hW
        (fun t ht => opIn γ hγ L e r ω H μ j hW hL0 hg t (by have := QUSur.jOf_wit hL hW; omega))
        (opInF γ hγ L e r ω H μ j hW hL0)
    · intro k hk
      exact ⟨QUSup.outF_of_opIn hL hCA hW (k := k) (by omega)
          (fun t ht => opInF γ hγ L e r ω H μ j hW hL0 t (by omega)) _,
        QUSup.outC_of_opIn hL hCA hW (k := k) (by omega)
          (fun t ht => opIn γ hγ L e r ω H μ j hW hL0 hg t (by omega)) _⟩
  have hR : ∀ L e r ω H μ j, RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j →
      GoodG (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω → 0 < L →
      RunsAt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFinP.KB P QUConst.qStar 4000 0)
        (QUFinP.KmB P QUConst.qStar 4000 0) L e r ω H μ j :=
    fun L e r ω H μ j hW hg hL0 => runsAt_KB hγ (by norm_num) hW (hK L e r ω H μ j hW hg hL0)
  exact ⟨prinG_of_runs hL' (fun _ => rfl) (QUFinP.prinRestpC_KB P QUConst.qStar hγ (by norm_num)
      (by norm_num) (by norm_num)) hR,
    gateG_of_runs hL'
      (QULm.gateMargin_inner (QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk (F3 P QUConst.qStar).par) QULq.gdB)
        (QULq.hB_F3B P.densityBound (QPConstEx.epsOf γ) (by norm_num) (by norm_num))) hR⟩

end QRD4O
