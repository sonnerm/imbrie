import imbrie.QULrClock
import imbrie.QULrDiam
import imbrie.QUFinPB
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKRow
import imbrie.QXFinal3

/-! # QULrFin · the Type I residual without the field `reach`, and `RemainingNowPB` without it (worker QULr)

Round of 2026-12-07 (after UPDATE 22:25); log `QU_LR_log.md`.

`QUFinP.ReachR` (the field `reach` of `QUFinP.RemainingNowPB`) asks QULh's reach of atoms AND pending
records; its pending half is false in general (`QULrMech`). The consumer needs the reach of atoms only, the
pending records assigned to a birth lying in its guard by the local (G4) (`QULrClock`). The reach of atoms is
PROVED at QULk's families with gate depth `gdB` for `c_p ≥ 762` (`QULrDiam.reachAtom_B`). So:

* `ReachAtomAt`, `ReachRA` (the field with the reach of atoms), `reachRA_of_reachR` (QUFinP's field implies
  it), **`reachRA_F3B`** (proved, no hypothesis);
* `PostPassA`, `PostPassRA` (QUFinP's `PostPass`, `PostPassR` with the reach of atoms), `OutAt`, `OutR` (the two
  outer supports alone), `postPassRA_of_out` (the reach proved), `postPassRA_of_postPassR`;
* **`locRestR_of_postA`** (QUFinP's `locRestR_of_post` through `cClockGR_locA'`), `t1RunsKLp_BA`,
  `T1ResBA` (`LocSupp` and the outer supports only), **`t1Cons_of_resBA`** (`prin ∧ gate`);
* at `qStar`: `t1ResBA_of_opIn` (from the two operator clauses), **`RemainingNowPBr`** (QUFinP's
  `RemainingNowPB` without `reach`), `remainingNowPBr_of_PB`, `toRemaining3Br`,
  **`qaStatement_of_remainingNowPBr`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULr

open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Def QPT1Price QPRLT1 QPRLK QXFinal3

/-! ## 1. The field `reach` with the reach of atoms -/

/-- **The reach of the ATOMS of `Km k` in `A k`** on the local formal state after the pass of clock `k`. -/
def ReachAtomAt (F : RuleFam) (γ : ℝ) (Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) (L : ℕ)
    (e : CD.Key) (r : RowKey) (ω : Disorder) (j k : ℕ) : Prop :=
  ReachAtom (Km L e j k) (A L e j k)
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))

/-- **QUFinP's field `reach` with the reach of atoms only**, under the premises of `LocRestR`. -/
def ReachRA (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  QUFinP.UnderLocRest F par' γ K Km (ReachAtomAt F γ Km A)

/-- QUFinP's `ReachR` implies `ReachRA` (the restatement only weakens the field). -/
theorem reachRA_of_reachR {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {K Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (h : QUFinP.ReachR F par' γ K Km A) :
    ReachRA F par' γ K Km A := by
  intro L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  exact reachAtom_of_reach (h L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid)

/-- **`ReachRA` at `F3`, QULk's families at gate depth `gdB`, every `c_p ≥ 762`: PROVED** (no premise is read). -/
theorem reachRA_F3B (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 762 ≤ cp) :
    ReachRA (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0) (QUFinP.KgB P q cp r0) := by
  intro L e r ω H μ j hW _ k hk _ _ _ _ _
  exact reachAtom_B P q hγ hcp hW hk

/-! ## 2. The post-pass residual -/

/-- **The post-pass inputs of the local step at clock `k`** with the reach of atoms (QUFinP's `PostPass`). -/
structure PostPassA (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder)
    (j k : ℕ) : Prop where
  /-- the reach of the atoms of `Km k` in `A k` on the local formal state after the pass -/
  reach : ReachAtomAt F γ Km A L e r ω j k
  /-- QULh's outer supports of the local formal state after the pass (outside `A k`) -/
  outF : QULh.SuppOut (A L e j k)
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  /-- QULh's outer supports of the local completed state after the pass (outside `Km k`) -/
  outC : QULh.SuppOut (Km L e j k)
    (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k))

/-- **The post-pass residual** with the reach of atoms. -/
def PostPassRA (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  QUFinP.UnderLocRest F par' γ K Km (PostPassA F par' γ Km A)

/-- **The two outer supports** after the pass of clock `k` (QUSur's `outF`, `outC`). -/
def OutAt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L))
    (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (j k : ℕ) : Prop :=
  QULh.SuppOut (A L e j k)
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)) ∧
    QULh.SuppOut (Km L e j k)
      (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
        (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
          (decH r.1) k))

/-- **The outer supports at every clock of every row witness on positive volume**, under the premises of
`LocRestR` (the only post-pass residual left once the reach is proved). -/
def OutR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  QUFinP.UnderLocRest F par' γ K Km (OutAt F par' γ Km A)

/-- QUFinP's post-pass residual implies this one. -/
theorem postPassRA_of_postPassR {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {K Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (h : QUFinP.PostPassR F par' γ K Km A) :
    PostPassRA F par' γ K Km A := by
  intro L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  have h' := h L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  exact ⟨reachAtom_of_reach h'.reach, h'.outF, h'.outC⟩

/-- **The post-pass residual from the outer supports alone** (the reach of atoms PROVED, `c_p ≥ 762`). -/
theorem postPassRA_of_out {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 762 ≤ cp)
    (h : OutR (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0) (QUFinP.KgB P q cp r0)) :
    PostPassRA (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0) (QUFinP.KgB P q cp r0) := by
  intro L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  have h' := h L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  exact ⟨reachAtom_B P q hγ hcp hW hk, h'.1, h'.2⟩

/-! ## 3. The rest of the local clock and the Type I consequences -/

section Rest
variable {P : DisorderLaw} {q : Par} {γ : ℝ} {cp r0 : ℕ}

/-- **QULi's `LocRestR` at gate depth `gdB` from the post-pass residual with the reach of atoms**
(QUFinP's `locRestR_of_post` with QULh's `cClockGR_loc'` replaced by `cClockGR_locA'`). -/
theorem locRestR_of_postA (hγ : (F3 P q).InRange γ) (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (h : PostPassRA (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0) (QUFinP.KgB P q cp r0)) :
    QULi.LocRestR (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0) := by
  intro L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  have hL := QXFinal.legal_X P.densityBound hγ
  have hwide := QUFinP.wideB hγ hcp hcp' hr0 hW hL0 k hk hpass
  have hag := QULh.agree_of_wide (QULh.sameMeta_Pr' (F3 P q) γ ω (QPLR.wL e ω))
    (QULk.KgT_sub_KT r0 _ _ QULq.gdB L e j k) hwide.nW hwide.nL hwide.val (hiv k le_rfl)
  have hp : PostPassA (F3 P q) q.par1 γ (QUFinP.KmB P q cp r0) (QUFinP.KgB P q cp r0) L e r ω j k :=
    h L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  exact cClockGR_locA' hL hW (QULk.KmT_sub_KT r0 _ _ QULq.gdB L e j)
    (QULk.KT_succ_sub_KmT r0 _ _ QULq.gdB L e j) (fun k _ => QULk.margin r0 _ _ QULq.gdB L e j k) hk hlc
    ⟨hpass, hag, hp.reach, hp.outF, hp.outC⟩

/-- **QULi's `LocRestR` at gate depth `gdB` from the two outer supports alone** (`762 ≤ c_p ≤ 4000`; the reach
of atoms proved): the instance of `QUFinP.locRestR_of_post`'s conclusion that the assembly needs. -/
theorem locRestR_of_out (hγ : (F3 P q).InRange γ) (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (h : OutR (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0) (QUFinP.KgB P q cp r0)) :
    QULi.LocRestR (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0) :=
  locRestR_of_postA hγ (by omega) hcp' hr0 (postPassRA_of_out hγ hcp h)

/-- **QULk's `T1RunsKLp` at `gdB`** from `LocSupp` and the post-pass residual with the reach of atoms
(QULi's split induction; QUFinP's `t1RunsKLp_B` with `locRestR_of_postA`). -/
theorem t1RunsKLp_BA (hγ : (F3 P q).InRange γ) (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hsupp : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L →
      QULp.LocSupp (F3 P q) q.par1 γ L e r ω j)
    (hpost : PostPassRA (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0)
      (QUFinP.KgB P q cp r0)) :
    QULk.T1RunsKLp (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hT := QULi.t1RunsPos_F3_split P q hγ (QULi.famOK_QULk (F3 P q) r0 (QULd.pF cp) QULq.gdB)
    (fun L e r ω H μ j hW _ => QULk.w_F3g P q hcp hL r0 (QULq.gd_le_gdB P q γ) L e r ω H μ j hW)
    (QUFinP.locPassR_F3B P q hγ hcp hcp' hr0 hsupp) (locRestR_of_postA hγ hcp hcp' hr0 hpost)
    (QULq.rqT1_F3B P q hγ hcp' hr0)
  exact ⟨hT.l, hT.iv, hT.mid⟩

end Rest

/-- **The Type I residual at gate depth `gdB` without the reach** (coupling `γ`): QULp's `LocSupp` at every row
witness on positive volume, and the two outer supports after every local pass. -/
structure T1ResBA (P : DisorderLaw) (q : Par) (γ : ℝ) (cp r0 : ℕ) : Prop where
  /-- QULp's named support hypotheses of the local run -/
  supp : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L →
    QULp.LocSupp (F3 P q) q.par1 γ L e r ω j
  /-- QULh's outer supports after the local pass of clock `k` -/
  out : OutR (F3 P q) q.par1 γ (QUFinP.KB P q cp r0) (QUFinP.KmB P q cp r0) (QUFinP.KgB P q cp r0)

/-- QUFinP's residual `T1ResB` implies `T1ResBA`. -/
theorem t1ResBA_of_t1ResB {P : DisorderLaw} {q : Par} {γ : ℝ} {cp r0 : ℕ} (h : QUFinP.T1ResB P q γ cp r0) :
    T1ResBA P q γ cp r0 := by
  refine ⟨h.supp, ?_⟩
  intro L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  have h' := h.post L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  exact ⟨h'.outF, h'.outC⟩

/-- **`prin ∧ gate` (QUFinO's `T1Cons`) from the residual WITHOUT the reach, every coupling**
(`762 ≤ c_p ≤ 4000`, `r0 ≤ 441`). -/
theorem t1Cons_of_resBA (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 441) (h : ∀ γ, (F3 P q).InRange γ → T1ResBA P q γ cp r0) :
    ∀ γ, (F3 P q).InRange γ →
      QPRLK.PrinLocT1'' (F3 P q) q.par1 γ ∧ QPRLVGate.GateLocT1 (F3 P q) q.par1 γ :=
  QULm.t1_of_T1LocWRc P q fun γ hγ => QUFinP.t1LocWRc_KB P q hγ (by omega) hcp' hr0
    (t1RunsKLp_BA hγ (by omega) hcp' (by omega) (h γ hγ).supp (postPassRA_of_out hγ hcp (h γ hγ).out))

/-! ## 4. At `qStar`: the assembly without `reach` -/

section Star
variable {P : DisorderLaw} {γ : ℝ}

/-- **`T1ResBA` at `qStar` (`c_p = 4000`, `r0 = 0`) from the two operator clauses alone** (QUFinP's
`t1ResB_of_opIn` without the reach). -/
theorem t1ResBA_of_opIn (hγ : (F3 P QUConst.qStar).InRange γ)
    (ho : ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
      QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t)
    (hF : ∀ L e r ω H μ j, RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
      ∀ t < j, QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t) :
    T1ResBA P QUConst.qStar γ 4000 0 := by
  have hL := QUDRFin.legal_F3 P QUConst.qStar hγ
  have hCA := QUSur.hCA_F3 P QUConst.qStar γ
  refine ⟨fun L e r ω H μ j hW hL0 => ?_, fun L e r ω H μ j hW hL0 k hk _ _ _ _ _ => ?_⟩
  · have hR : QUFinP.LocRead P γ L e r (QPT2Moment.sample (coords e) ω) (j + 1) :=
      Or.inl ⟨ω, H, μ, j, hW, hL0, rfl, rfl⟩
    exact QUSup.locSupp_F3_of_opIn P QUConst.qStar hγ hW
      (fun t ht => ho L e r _ _ hR t (by have := QUSur.jOf_wit hL hW; omega)) (hF L e r ω H μ j hW hL0)
  · have hR : QUFinP.LocRead P γ L e r (QPT2Moment.sample (coords e) ω) (j + 1) :=
      Or.inl ⟨ω, H, μ, j, hW, hL0, rfl, rfl⟩
    exact ⟨QUSup.outF_of_opIn hL hCA hW (k := k) (by omega)
        (fun t ht => hF L e r ω H μ j hW hL0 t (by omega)) _,
      QUSup.outC_of_opIn hL hCA hW (k := k) (by omega)
        (fun t ht => ho L e r _ _ hR t (by omega)) _⟩

end Star

/-- **The final input at `qStar` WITHOUT the field `reach`**: QUFinP's `RemainingNowPB` minus `reach` (the
operator clauses, Type II locality, the `dr` route, `bx`; same types). -/
structure RemainingNowPBr (P : DisorderLaw) : Prop where
  /-- shared: the operator clause of the local completed run (rule `F.D L`), clocks `< N` -/
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  /-- Type I only: the operator clause of the local formal run, clocks `< j` -/
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  /-- Type II root locality: QULn's residual at QULd's families (`c_p = 4000`, `r0 = 0`) -/
  t2 : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULn.T2RunsND (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  /-- `dr`, later clocks: the frozen statements of one frame route -/
  dr_route : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ), ∃ (Rt : QUO2a.Route (F3 P QUConst.qStar)) (βf : ℝ)
    (Jf : QUO2a.WtFam) (Mf : QUO2a.EndFam) (Nf : QUO2a.SumFam), QUFinP.FrozenRoute P γ hγ Rt βf Jf Mf Nf
  /-- Type II: upstream's `bx` field, abstract -/
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBX.BXTheorem (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

section Thm
variable {P : DisorderLaw}

/-- `RemainingNowPB` gives `RemainingNowPBr` (drop `reach`). -/
theorem remainingNowPBr_of_PB (h : QUFinP.RemainingNowPB P) : RemainingNowPBr P :=
  ⟨h.opIn, h.opInF, h.t2, h.dr_route, h.bx⟩

/-- **`prin ∧ gate` from `RemainingNowPBr`** (Type I at gate depth `gdB`, `c_p = 4000`, `r0 = 0`; the reach of
atoms proved, the pending records through (G4)). -/
theorem t1Cons_of_PBr (h : RemainingNowPBr P) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLK.PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ ∧
        QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  t1Cons_of_resBA P QUConst.qStar (by norm_num) (by norm_num) (by norm_num)
    fun γ hγ => t1ResBA_of_opIn hγ (h.opIn γ hγ) (h.opInF γ hγ)

/-- **The field `dr` from `RemainingNowPBr`** (QUFinP's `dr_of_PB`, verbatim). -/
theorem dr_of_PBr (h : RemainingNowPBr P) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLK.DRT1Hyp'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ QXFinal2.K1 := by
  intro γ hγ
  obtain ⟨Rt, βf, Jf, Mf, Nf, hd⟩ := h.dr_route γ hγ
  exact QUFin.dr_now hγ (QUFinP.ext_of_opInR hγ (h.opIn γ hγ)) (QUFinP.late_of_frozenRoute hd).1
    (QUFinP.late_of_frozenRoute hd).2

/-- **`QXFinal3.Remaining3 P qStar` from `RemainingNowPBr`** (QUFinP's `toRemaining3B` with `t1Cons_of_PBr`). -/
theorem toRemaining3Br (h : RemainingNowPBr P) : Remaining3 P QUConst.qStar :=
  ⟨(QUConst.condQ_qStar P).S_pos, h.bx,
    fun γ hγ => QULn.t2_rl_N P QUConst.qStar γ hγ
      (QULn.t2LocN_of_D P QUConst.qStar hγ (by norm_num) (by norm_num) (by norm_num) (h.t2 γ hγ)),
    QUFin.iso_now P,
    fun γ hγ => (t1Cons_of_PBr h γ hγ).1,
    fun γ hγ => (t1Cons_of_PBr h γ hγ).2,
    QPMRStar.meas_qStar P,
    dr_of_PBr h⟩

end Thm

/-- **`QAStatement P` from `RemainingNowPBr P`** (no field `reach`). -/
theorem qaStatement_of_remainingNowPBr (P : DisorderLaw) (h : RemainingNowPBr P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3 P (toRemaining3Br h)

end QULr

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QULr
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Def QPT1Price QPRLT1 QPRLK QXFinal3

theorem postPassRA_of_outg {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    (hcp : 762 ≤ cp)
    (h : OutR (F3g Crec P q) q.par1 γ (QUFinP.KBg Crec P q cp r0) (QUFinP.KmBg Crec P q cp r0) (QUFinP.KgBg Crec P q cp r0)) :
    PostPassRA (F3g Crec P q) q.par1 γ (QUFinP.KBg Crec P q cp r0) (QUFinP.KmBg Crec P q cp r0) (QUFinP.KgBg Crec P q cp r0) := by
  intro L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  have h' := h L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  exact ⟨reachAtom_Bg P q hγ hcp hW hk, h'.1, h'.2⟩

end QULr
namespace QULr
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Def QPT1Price QPRLT1 QPRLK QXFinal3
variable {P : DisorderLaw} {q : Par} {γ : ℝ} {cp r0 : ℕ}

theorem locRestR_of_postAg (hγ : (F3g Crec P q).InRange γ) (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (h : PostPassRA (F3g Crec P q) q.par1 γ (QUFinP.KBg Crec P q cp r0) (QUFinP.KmBg Crec P q cp r0) (QUFinP.KgBg Crec P q cp r0)) :
    QULi.LocRestR (F3g Crec P q) q.par1 γ (QUFinP.KBg Crec P q cp r0) (QUFinP.KmBg Crec P q cp r0) := by
  intro L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  have hL := QXFinal.legal_X P.densityBound hγ
  have hwide := QUFinP.wideBg hγ hcp hcp' hr0 hW hL0 k hk hpass
  have hag := QULh.agree_of_wide (QULh.sameMeta_Pr' (F3g Crec P q) γ ω (QPLR.wL e ω))
    (QULk.KgT_sub_KT r0 _ _ QULq.gdB L e j k) hwide.nW hwide.nL hwide.val (hiv k le_rfl)
  have hp : PostPassA (F3g Crec P q) q.par1 γ (QUFinP.KmBg Crec P q cp r0) (QUFinP.KgBg Crec P q cp r0) L e r ω j k :=
    h L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  exact cClockGR_locA' hL hW (QULk.KmT_sub_KT r0 _ _ QULq.gdB L e j)
    (QULk.KT_succ_sub_KmT r0 _ _ QULq.gdB L e j) (fun k _ => QULk.margin r0 _ _ QULq.gdB L e j k) hk hlc
    ⟨hpass, hag, hp.reach, hp.outF, hp.outC⟩

theorem t1RunsKLp_BAg (hγ : (F3g Crec P q).InRange γ) (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hsupp : ∀ L e r ω H μ j, RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j → 0 < L →
      QULp.LocSupp (F3g Crec P q) q.par1 γ L e r ω j)
    (hpost : PostPassRA (F3g Crec P q) q.par1 γ (QUFinP.KBg Crec P q cp r0) (QUFinP.KmBg Crec P q cp r0)
      (QUFinP.KgBg Crec P q cp r0)) :
    QULk.T1RunsKLp (F3g Crec P q) q.par1 γ (QUFinP.KBg Crec P q cp r0) (QUFinP.KmBg Crec P q cp r0) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hT := QULi.t1RunsPos_F3_splitg P q hγ (QULi.famOK_QULk (F3g Crec P q) r0 (QULd.pF cp) QULq.gdB)
    (fun L e r ω H μ j hW _ => QULk.w_F3gg P q hcp hL r0 (QULq.gd_le_gdBg (Crec := Crec) P q γ) L e r ω H μ j hW)
    (QUFinP.locPassR_F3Bg P q hγ hcp hcp' hr0 hsupp) (locRestR_of_postAg hγ hcp hcp' hr0 hpost)
    (QULq.rqT1_F3Bg P q hγ hcp' hr0)
  exact ⟨hT.l, hT.iv, hT.mid⟩

end QULr
namespace QULr
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Def QPT1Price QPRLT1 QPRLK QXFinal3

structure T1ResBAg (P : DisorderLaw) (q : Par) (γ : ℝ) (cp r0 : ℕ) : Prop where
  /-- QULp's named support hypotheses of the local run -/
  supp : ∀ L e r ω H μ j, RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j → 0 < L →
    QULp.LocSupp (F3g Crec P q) q.par1 γ L e r ω j
  /-- QULh's outer supports after the local pass of clock `k` -/
  out : OutR (F3g Crec P q) q.par1 γ (QUFinP.KBg Crec P q cp r0) (QUFinP.KmBg Crec P q cp r0) (QUFinP.KgBg Crec P q cp r0)

end QULr
namespace QULr
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Def QPT1Price QPRLT1 QPRLK QXFinal3

theorem t1Cons_of_resBAg (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 441) (h : ∀ γ, (F3g Crec P q).InRange γ → (T1ResBAg Crec) P q γ cp r0) :
    ∀ γ, (F3g Crec P q).InRange γ →
      QPRLK.PrinLocT1'' (F3g Crec P q) q.par1 γ ∧ QPRLVGate.GateLocT1 (F3g Crec P q) q.par1 γ :=
  QULm.t1_of_T1LocWRcg P q fun γ hγ => QUFinP.t1LocWRc_KBg P q hγ (by omega) hcp' hr0
    (t1RunsKLp_BAg hγ (by omega) hcp' (by omega) (h γ hγ).supp (postPassRA_of_outg hγ hcp (h γ hγ).out))

end QULr
