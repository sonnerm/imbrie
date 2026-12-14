import imbrie.QULqKg
import imbrie.QULpPass
import imbrie.QULpPrin
import imbrie.QULhInd
import imbrie.QULmInner
import imbrie.QULmJB
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3
import imbrie.I1WRun
import imbrie.QPConstExGeom
import imbrie.QXFinal

/-! # QUFinPKB · the Type I residual at QULq's gate depth `gdB`, after QULp and QULq (worker QUFinP)

Round of 2026-12-07, second follow-up of QUFinR (coordinator's notes after QULp, QULq). Log: `QU_FINP_log.md`.

Families: QULk's `KT/KgT/KmT r0 (pF c_p) (gk (F3 P q).par) gdB` with QULq's gate depth
`gdB = gdA + 186 a_{k+1}` (`k ≥ 1`), agreement box **`A = Kg`** (QULh's form (α)); `617 ≤ c_p ≤ 4000`,
`r0 ≤ 441`.

* the local pass `QULi.LocPassR` from QULp's `LocSupp` (`locPassR_F3B`: QULp's `locPassR_of` with QULq's
  `gateMargin_F3B` and the guard bound `hSm_B` from QULq's `hB_F3B`; QULp's proof at `gdA`, verbatim);
* the windows at `(Kg k, K k)`: clock `0` from the depth `gdB 0 = 25161` (`deepKgB0`), clocks `≥ 1` QULq's
  `rqT1s_Kg_F3B`; at `Km`, QULq's `rqT1_F3B`;
* QULh's `WidePass` at `A = Kg` (`wideB`): the witness's half QULq's `nW_wit_B`, `closW_wit_B`; the local
  `nL`, `clos'` from QULp's `allDiam_formalL` and QULq's `wide_F3B`; the local atom supports from the pass;
* the rest of the local clock, `QULi.LocRestR` (`locRestR_of_post`), from the agreement on `Kg` after the
  pass (`QULh.agree_of_wide`) and the post-pass residual `PostPassR` (QULh's reach of `Km k` in `Kg k` and
  the two outer supports), asked under every premise of `LocRestR`;
* `T1RunsKLp` at `gdB` by QULi's split induction (`t1RunsPos_F3_split`), the witness's clocks QULk's `w_F3g`;
* `prin ∧ gate`: QULm's `T1LocWRc` assembly redone at `gdB` (`prinRestpC_KB`, `t1LocWRc_KB`; QULq's
  `hN_F3B`, `hB_F3B`), the local diameter at the principal's clock from QULp's `diamL_F3` (no hypothesis).

**`T1ResB P q γ c_p r0`** = QULp's `LocSupp` at every row witness on positive volume, and `PostPassR`;
**`t1Cons_of_resB`**: `prin ∧ gate` from it. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUFinP

open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QLRun
open QPT1Def QPT1Price QPRLT1 QXFinal3

/-! ## 1. The families at the gate depth `gdB` -/

/-- QULk's family `K` at QULq's gate depth `gdB`. -/
abbrev KB (P : DisorderLaw) (q : Par) (cp r0 : ℕ) : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L) :=
  QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB

/-- QULk's agreement family `Kg` at `gdB` (QULh's `A`). -/
abbrev KgB (P : DisorderLaw) (q : Par) (cp r0 : ℕ) : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L) :=
  QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB

/-- QULk's family `Km` at `gdB`. -/
abbrev KmB (P : DisorderLaw) (q : Par) (cp r0 : ℕ) : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L) :=
  QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB

/-! ## 2. The local pass at `gdB` (QULp's proof) -/

section Pass
open I1WRun PX.FC QPConstEx

/-- **Guards of births with box in `Q` lie in `Km` at `gdB`** (QULp's `hSm_QULk` with QULq's `hB_F3B`). -/
theorem hSm_B (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (L : ℕ) (e : CD.Key) (j : ℕ) (ω' : Disorder) :
    ∀ k' (S : PP.Iv), (boxS (F3 P q).bp ((F3 P q).Pr γ ω') 0 L (k' + 1) S).sites ⊆ resBox e →
      clip L S ⊆ QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L e j k' := by
  intro k' S hbox
  refine (QULd.clip_inner_of_boxS hbox).trans (QULd.inner_anti ?_)
  exact QULq.hB_F3B P.densityBound (epsOf γ) hcp hr0 k'

/-- **`QULi.LocPassR` at the gate depth `gdB`** from QULp's `LocSupp` at every row witness of positive
volume (QULp's `locPassR_F3` at `gdB`: the diameters `617 a_{k+1}` within the reach margin `c_p a_{k+1}`). -/
theorem locPassR_F3B (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hsupp : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L →
      QULp.LocSupp (F3 P q) q.par1 γ L e r ω j) :
    QULi.LocPassR (F3 P q) q.par1 γ (KB P q cp r0) (KmB P q cp r0) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  refine QULp.locPassR_of (Kg := KgB P q cp r0) hL
    (fun _ => rfl) (fun L e j k => QULk.KmT_sub_KgT r0 _ _ _ L e j k)
    (fun L e j k => QULk.KgT_sub_KT r0 _ _ _ L e j k) (fun L e j k => QULk.KT_succ_sub_KmT r0 _ _ _ L e j k)
    (fun L e j k => QULk.margin r0 _ _ _ L e j k) (fun L e j k => QULk.KgT_succ_sub r0 _ _ _ L e j k)
    (fun L e j => QULq.gateMargin_F3B P q γ r0 _ _ L e j)
    (fun L e j ω' => hSm_B P q γ hcp' hr0 L e j ω') (fun k => 617 * aT (k + 1))
    (fun L e r ω H μ j hW k hk => QULp.allDiam_formalL P q hL hW hk)
    (fun L e r ω H μ j hW k hk => QULp.allDiam_complL P q hL hW hk) ?_ hsupp
  intro L e j k x hx y h1 h2
  have hp : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
  exact QULk.reachMargin r0 _ _ _ L e j k x hx y (by omega) (by omega)

end Pass

/-! ## 3. The windows and QULh's wide pass at `A = Kg` -/

section Wide
variable {P : DisorderLaw} {q : Par} {γ : ℝ} {cp r0 : ℕ}

/-- **`Kg 0` at `gdB` is deep enough for the clock-`0` windows** (`≥ gdB 0 = 25161 ≥ 481`). -/
theorem deepKgB0 (L : ℕ) (e : CD.Key) (j : ℕ) :
    ∀ x ∈ KgB P q cp r0 L e j 0, ∀ y : Fin L,
      (y : ℤ) ≤ x + ((12 * ((F3 P q).P γ).a 1 + (reach (F3 P q).bp ((F3 P q).P γ) 1 + 1) : ℕ) : ℤ) →
      (x : ℤ) ≤ y + ((12 * ((F3 P q).P γ).a 1 + (reach (F3 P q).bp ((F3 P q).P γ) 1 + 1) : ℕ) : ℤ) →
        (y : ℤ) ∈ resBox e := by
  intro x hx y h1 h2
  have e0 : reach (F3 P q).bp ((F3 P q).P γ) 1 = 0 := by
    have := QULd.reach_bpT P.densityBound (QPConstEx.epsOf γ) 0
    show reach (QPConstEx.bpT P.densityBound) (QPConstEx.PT (QPConstEx.epsOf γ)) 1 = 0
    simpa using this
  have hd : 12 * ((F3 P q).P γ).a 1 + (reach (F3 P q).bp ((F3 P q).P γ) 1 + 1) ≤
      QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB 0 := by
    have h25 := QULk.gd_le_dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB 0
    have h0 : QULq.gdB 0 = 25161 := rfl
    rw [e0]
    show 12 * QPConstEx.aT 1 + (0 + 1) ≤ _
    rw [QPConstEx.aT_one]
    omega
  have hx' : x ∈ QULd.inner L (resBox e)
      (12 * ((F3 P q).P γ).a 1 + (reach (F3 P q).bp ((F3 P q).P γ) 1 + 1)) :=
    QULd.inner_anti hd hx
  exact QULd.mem_inner.1 hx' y h1 h2

/-- **The windows at `(Kg k, K k)`, gate depth `gdB`, every clock `k < j + 1`** (clock `0` by depth, clocks
`≥ 1` QULq's `rqT1s_Kg_F3B`). -/
theorem rqB (hγ : (F3 P q).InRange γ) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {L : ℕ} {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) q.par1 γ L e r ω H μ j) (hL0 : 0 < L) (k : ℕ) (hk : k < j + 1) :
    QULi.RqAt ((F3 P q).Pr γ ω) ((F3 P q).Pr γ (QPLR.wL e ω)) (KgB P q cp r0 L e j k)
      (KB P q cp r0 L e j k) (QULi.fW (F3 P q) γ L ω μ H k) (QULi.fL (F3 P q) γ L e r ω k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact QULi.rqAt_of_winBox ω
      (QULi.winBoxAt_zero (QULi.book_wit (QXFinal.legal_X P.densityBound hγ) hW) (deepKgB0 L e j))
  · exact QULq.rqT1s_Kg_F3B P q hγ hcp' hr0 L e r ω H μ j hW hL0 k hk hk1

/-- **QULh's `WidePass` at `A = Kg`, gate depth `gdB`, clock `k`**, given the local pass of clock `k`: the
witness's half QULq's, the local `nL`/`clos'` from QULp's formal diameter, the local atom supports from the
pass, the windows `rqB`. -/
theorem wideB (hγ : (F3 P q).InRange γ) (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {L : ℕ}
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) q.par1 γ L e r ω H μ j) (hL0 : 0 < L) (k : ℕ) (hk : k < j + 1)
    (hpass : QPLR.PassC q.par1 (WT (F3 P q) q.par1 γ (QPLR.wL e ω)) (KB P q cp r0 L e j k)
      (KmB P q cp r0 L e j k)
      (FC.wRunC q.par1 (WT (F3 P q) q.par1 γ (QPLR.wL e ω)) ((F3 P q).D L) (QPLR.wL e ω) 0
        (FC.fstartY ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 L
          ((F3 P q).plus L)) I1Geom.reg0 (decH r.1) k)
      (QPLR.fZ (WT (F3 P q) q.par1 γ (QPLR.wL e ω)) ((F3 P q).D L)
        (FC.fstartY ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 L
          ((F3 P q).plus L)) I1Geom.reg0 (decH r.1) k)) :
    QULh.WidePass (F3 P q) γ L e r ω H μ (KB P q cp r0 L e j) (KgB P q cp r0 L e j) k := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hd := QULp.allDiam_formalL P q hL hW (k := k) (by omega)
  refine ⟨QULq.nW_wit_B P q hcp' hL hW hr0 k, ?_, ?_⟩
  · exact I1RPRun.NearOK.of ((QULh.minv_runL hL hW k (by omega)).1.nearInv)
      (QULk.widePos r0 _ _ QULq.gdB L e j (QULq.wide_F3B hcp' hr0 k) hd)
  · exact ⟨QULi.sameVal_Pr (F3 P q) γ ω (QPLR.wL e ω), (QULi.supp_wit hL hW k).1,
      (QULk.formal_wit P q hcp hL hW r0 (QUGSep.gk (F3 P q).par) QULq.gdB k).asupF,
      hpass.val.asup', QULq.closW_wit_B P q hcp' hL hW hr0 k,
      QULk.wideClos r0 _ _ QULq.gdB L e j (QULq.wide_F3B hcp' hr0 k) hd, rqB hγ hcp' hr0 hW hL0 k hk⟩

end Wide

/-! ## 4. The post-pass residual and the rest of the local clock -/

/-- **A clause `Φ` at every clock of every row witness on positive volume, under every premise of QULi's
`LocRestR`** (the witness's clocks, the local clocks below `k`, the local pass of clock `k`, `iv` and `mid`
up to `k`). -/
def UnderLocRest (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L))
    (Φ : (L : ℕ) → CD.Key → RowKey → Disorder → ℕ → ℕ → Prop) : Prop :=
  ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    (∀ k' < j + 1, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H (K L e j) (Km L e j) k') →
    (∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k') →
    QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K L e j k) (Km L e j k)
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)
      (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k) →
    (∀ k' ≤ k, LocEq (K L e j k')
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k')
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k')) →
    (∀ k' ≤ k, LocEq (Km L e j k')
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k'))) →
    Φ L e r ω j k

/-- **QULh's reach of `Km k` in `A k`** on the local formal state after the pass of clock `k`. -/
def ReachAt (F : RuleFam) (γ : ℝ) (Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) (L : ℕ)
    (e : CD.Key) (r : RowKey) (ω : Disorder) (j k : ℕ) : Prop :=
  QULh.Reach (Km L e j k) (A L e j k)
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))

/-- **The post-pass inputs of QULh's local step at clock `k`** (`QULh.LocIn'` without `pass`, `agree`). -/
structure PostPass (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder)
    (j k : ℕ) : Prop where
  /-- QULh's reach of `Km k` in `A k` on the local formal state after the pass -/
  reach : ReachAt F γ Km A L e r ω j k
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

/-- **The post-pass residual** at the families `K`, `Km` and the agreement family `A`. -/
def PostPassR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  UnderLocRest F par' γ K Km (PostPass F par' γ Km A)

/-- **The post-pass reach alone** (the part of `PostPassR` that QUSur's two inputs do not give). -/
def ReachR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  UnderLocRest F par' γ K Km (ReachAt F γ Km A)

section Rest
variable {P : DisorderLaw} {q : Par} {γ : ℝ} {cp r0 : ℕ}

/-- **QULi's `LocRestR` at `gdB`** from the post-pass residual at `A = Kg`: the agreement on `Kg` after the
pass from the wide pass (`QULh.agree_of_wide`), then QULh's `cClockGR_loc'`. -/
theorem locRestR_of_post (hγ : (F3 P q).InRange γ) (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (h : PostPassR (F3 P q) q.par1 γ (KB P q cp r0) (KmB P q cp r0) (KgB P q cp r0)) :
    QULi.LocRestR (F3 P q) q.par1 γ (KB P q cp r0) (KmB P q cp r0) := by
  intro L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  have hL := QXFinal.legal_X P.densityBound hγ
  have hwide := wideB hγ hcp hcp' hr0 hW hL0 k hk hpass
  have hag := QULh.agree_of_wide (QULh.sameMeta_Pr' (F3 P q) γ ω (QPLR.wL e ω))
    (QULk.KgT_sub_KT r0 _ _ QULq.gdB L e j k) hwide.nW hwide.nL hwide.val (hiv k le_rfl)
  have hp : PostPass (F3 P q) q.par1 γ (KmB P q cp r0) (KgB P q cp r0) L e r ω j k :=
    h L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  exact QULh.cClockGR_loc' hL hW (QULk.KmT_sub_KT r0 _ _ QULq.gdB L e j)
    (QULk.KT_succ_sub_KmT r0 _ _ QULq.gdB L e j) (fun k _ => QULk.margin r0 _ _ QULq.gdB L e j k) hk hlc
    ⟨hpass, hag, hp.reach, hp.outF, hp.outC⟩

/-- **QULk's `T1RunsKLp` at `gdB`** from `LocSupp` and the post-pass residual (QULi's split induction; the
witness's clocks QULk's `w_F3g`, the windows at `Km` QULq's `rqT1_F3B`). -/
theorem t1RunsKLp_B (hγ : (F3 P q).InRange γ) (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hsupp : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L →
      QULp.LocSupp (F3 P q) q.par1 γ L e r ω j)
    (hpost : PostPassR (F3 P q) q.par1 γ (KB P q cp r0) (KmB P q cp r0) (KgB P q cp r0)) :
    QULk.T1RunsKLp (F3 P q) q.par1 γ (KB P q cp r0) (KmB P q cp r0) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hT := QULi.t1RunsPos_F3_split P q hγ (QULi.famOK_QULk (F3 P q) r0 (QULd.pF cp) QULq.gdB)
    (fun L e r ω H μ j hW _ => QULk.w_F3g P q hcp hL r0 (QULq.gd_le_gdB P q γ) L e r ω H μ j hW)
    (locPassR_F3B P q hγ hcp hcp' hr0 hsupp) (locRestR_of_post hγ hcp hcp' hr0 hpost)
    (QULq.rqT1_F3B P q hγ hcp' hr0)
  exact ⟨hT.l, hT.iv, hT.mid⟩

end Rest

/-! ## 5. `prin ∧ gate` at `gdB` (QULm's assembly, QULq's margins, QULp's local diameter) -/

section Prin
open QXFinal

/-- **`PrinRestpC` at QULk's `KT` with gate depth `gdB`**, no hypothesis (QULm's `prinRestpC_KA` with
QULq's `hN_F3B` and the local diameter QULp's `diamL_F3`). -/
theorem prinRestpC_KB (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 441) :
    QULm.PrinRestpC (F3 P q) q.par1 γ (fun L e j => KB P q cp r0 L e j j) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hN : ∀ j, QULk.dK r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB j + QULk.DpT cp 40 j ≤
      reach (F3 P q).bp ((F3 P q).P γ) (j + 1) + 1 + 12 * ((F3 P q).P γ).a (j + 1) :=
    QULq.hN_F3B P.densityBound (QPConstEx.epsOf γ) hcp' (by omega)
  have hsch : ∀ m, ((F3 P q).P γ).a m = (F3 P q).par.a m := fun _ => rfl
  refine ⟨?_, ?_, ?_, fun L e r ω H μ j hW _ => QULj.selFin_F3 P q hγ L e r ω H μ j hW,
    QULm.ctxC_F3 P q γ⟩
  · intro L e j x hx
    exact QULd.inner_mem hx
  · intro L e n r ω H μ j hW hL0 i hi
    have hd : QULk.dK r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB j ≤
        reach (F3 P q).bp ((F3 P q).P γ) (j + 1) + 1 + 12 * ((F3 P q).P γ).a (j + 1) :=
      (Nat.le_add_right _ _).trans (hN j)
    have hdW : QLPass.AllDiam (QULk.DpT cp 40 j) (runT (F3 P q) q.par1 γ L ω μ H j).Y := by
      rcases j with _ | j
      · exact (QULj.diam0_F3 P q γ le_rfl L e r ω H μ hW).1
      · exact (QULk.allDiam_wit_cp P q hcp hL hW (j + 1)).2
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact QULd.prin_book_inner hi hd ((QULfRun.stInv_runT hL hW j).book.anchor i)
      · exact QULd.prin_book_inner hi hd hy
    · intro a ha x hx
      rw [QURLNear.mem_near_iff] at ha
      obtain ⟨y, hy⟩ := ha
      rw [Finset.mem_inter] at hy
      obtain ⟨hx1, hx2⟩ := QULd.near_of_diam hdW hy.1 hx
      obtain ⟨hy1, hy2⟩ := QPKeys.ivOf_mem hy.2
      exact QULd.prin_inner (m := QULk.DpT cp 40 j) hi (hN j) (by omega) (by omega)
    · intro a _
      exact QLPass.supp_mono ((QUDRSupp.supp_rowWit hL hW j).1 a) Finset.subset_union_left
  · intro L e n r ω H μ j hW hL0 i hi
    have hJ : jOf (F3 P q).par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
    rw [hJ]
    intro i' hb a ha x hx
    rw [QURLNear.mem_near_iff, hb] at ha
    obtain ⟨y, hy⟩ := ha
    rw [Finset.mem_inter] at hy
    have hdL : QLPass.AllDiam (QULk.DpT cp 40 j)
        (runL (F3 P q) q.par1 γ L e r (QPT2Moment.sample (coords e) ω) j).Y := by
      rcases j with _ | j
      · exact (QULj.diam0_F3 P q γ le_rfl L e r ω H μ hW).2
      · exact QULp.diamL_F3 P q hcp hL L e r ω H μ (j + 1) hW (Nat.succ_pos j)
    obtain ⟨hx1, hx2⟩ := QULd.near_of_diam hdL hy.1 hx
    obtain ⟨hy1, hy2⟩ := QPKeys.ivOf_mem hy.2
    exact QULd.prin_inner (m := QULk.DpT cp 40 j) hi (hN j) (by omega) (by omega)

/-- **QULm's `T1LocWRc` at `F3` at gate depth `gdB`** from QULk's `T1RunsKLp` at `gdB` alone. -/
theorem t1LocWRc_KB (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 441)
    (hT : QULk.T1RunsKLp (F3 P q) q.par1 γ (KB P q cp r0) (KmB P q cp r0)) :
    QULm.T1LocWRc (F3 P q) q.par1 γ :=
  ⟨KB P q cp r0, KmB P q cp r0,
    ⟨fun L e r ω H μ j hW _ => ⟨QULk.KmT_sub_KT r0 _ _ QULq.gdB L e j,
        QULk.KT_succ_sub_KmT r0 _ _ QULq.gdB L e j,
        QULk.w_F3g P q hcp (QXFinal.legal_X P.densityBound hγ) r0 (QULq.gd_le_gdB P q γ) L e r ω H μ j hW⟩,
      fun L e r ω H μ j hW hL0 => ⟨QULk.KmT_sub_KT r0 _ _ QULq.gdB L e j,
        QULk.KT_succ_sub_KmT r0 _ _ QULq.gdB L e j, hT.l L e r ω H μ j hW hL0⟩,
      hT.iv, hT.mid, fun L e r ω H μ j _ _ k _ => QULk.margin r0 _ _ QULq.gdB L e j k⟩,
    prinRestpC_KB P q hγ hcp hcp' hr0,
    QULm.gateMargin_inner (QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB)
      (QULq.hB_F3B P.densityBound (QPConstEx.epsOf γ) hcp' (by omega))⟩

end Prin

/-! ## 6. The residual and `prin ∧ gate` -/

/-- **The Type I residual at gate depth `gdB`** (coupling `γ`): QULp's `LocSupp` at every row witness on
positive volume, and the post-pass residual at `(K, Km, Kg)`. -/
structure T1ResB (P : DisorderLaw) (q : Par) (γ : ℝ) (cp r0 : ℕ) : Prop where
  /-- QULp's named support hypotheses of the local run (QUGCd's `LocRunHyp`, `FormalLoc` at clocks `< j`) -/
  supp : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L →
    QULp.LocSupp (F3 P q) q.par1 γ L e r ω j
  /-- QULh's reach of `Km k` in `Kg k` and the outer supports, after the local pass of clock `k` -/
  post : PostPassR (F3 P q) q.par1 γ (KB P q cp r0) (KmB P q cp r0) (KgB P q cp r0)

/-- **`prin ∧ gate` (QUFinO's `T1Cons`) from the residual at gate depth `gdB`, every coupling.** -/
theorem t1Cons_of_resB (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 441) (h : ∀ γ, (F3 P q).InRange γ → T1ResB P q γ cp r0) :
    ∀ γ, (F3 P q).InRange γ →
      QPRLK.PrinLocT1'' (F3 P q) q.par1 γ ∧ QPRLVGate.GateLocT1 (F3 P q) q.par1 γ :=
  QULm.t1_of_T1LocWRc P q fun γ hγ => t1LocWRc_KB P q hγ hcp hcp' hr0
    (t1RunsKLp_B hγ hcp hcp' (by omega) (h γ hγ).supp (h γ hγ).post)

end QUFinP

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QUFinP
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QLRun
open QPT1Def QPT1Price QPRLT1 QXFinal3

abbrev KBg (P : DisorderLaw) (q : Par) (cp r0 : ℕ) : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L) :=
  QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB

abbrev KgBg (P : DisorderLaw) (q : Par) (cp r0 : ℕ) : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L) :=
  QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB

abbrev KmBg (P : DisorderLaw) (q : Par) (cp r0 : ℕ) : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L) :=
  QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB

end QUFinP
namespace QUFinP
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QLRun
open QPT1Def QPT1Price QPRLT1 QXFinal3
open I1WRun PX.FC QPConstEx

theorem hSm_Bg (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (L : ℕ) (e : CD.Key) (j : ℕ) (ω' : Disorder) :
    ∀ k' (S : PP.Iv), (boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω') 0 L (k' + 1) S).sites ⊆ resBox e →
      clip L S ⊆ QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L e j k' := by
  intro k' S hbox
  refine (QULd.clip_inner_of_boxS hbox).trans (QULd.inner_anti ?_)
  exact QULq.hB_F3B P.densityBound (epsOf γ) hcp hr0 k'

theorem locPassR_F3Bg (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hsupp : ∀ L e r ω H μ j, RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j → 0 < L →
      QULp.LocSupp (F3g Crec P q) q.par1 γ L e r ω j) :
    QULi.LocPassR (F3g Crec P q) q.par1 γ (KBg Crec P q cp r0) (KmBg Crec P q cp r0) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  refine QULp.locPassR_of (Kg := (KgBg Crec) P q cp r0) hL
    (fun _ => rfl) (fun L e j k => QULk.KmT_sub_KgT r0 _ _ _ L e j k)
    (fun L e j k => QULk.KgT_sub_KT r0 _ _ _ L e j k) (fun L e j k => QULk.KT_succ_sub_KmT r0 _ _ _ L e j k)
    (fun L e j k => QULk.margin r0 _ _ _ L e j k) (fun L e j k => QULk.KgT_succ_sub r0 _ _ _ L e j k)
    (fun L e j => (QULq.gateMargin_F3Bg (Crec := Crec)) P q γ r0 _ _ L e j)
    (fun L e j ω' => (hSm_Bg (Crec := Crec)) P q γ hcp' hr0 L e j ω') (fun k => 617 * aT (k + 1))
    (fun L e r ω H μ j hW k hk => QULp.allDiam_formalLg P q hL hW hk)
    (fun L e r ω H μ j hW k hk => QULp.allDiam_complLg P q hL hW hk) ?_ hsupp
  intro L e j k x hx y h1 h2
  have hp : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
  exact QULk.reachMargin r0 _ _ _ L e j k x hx y (by omega) (by omega)

end QUFinP
namespace QUFinP
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QLRun
open QPT1Def QPT1Price QPRLT1 QXFinal3
variable {P : DisorderLaw} {q : Par} {γ : ℝ} {cp r0 : ℕ}

theorem deepKgB0g (L : ℕ) (e : CD.Key) (j : ℕ) :
    ∀ x ∈ (KgBg Crec) P q cp r0 L e j 0, ∀ y : Fin L,
      (y : ℤ) ≤ x + ((12 * ((F3g Crec P q).P γ).a 1 + (reach (F3g Crec P q).bp ((F3g Crec P q).P γ) 1 + 1) : ℕ) : ℤ) →
      (x : ℤ) ≤ y + ((12 * ((F3g Crec P q).P γ).a 1 + (reach (F3g Crec P q).bp ((F3g Crec P q).P γ) 1 + 1) : ℕ) : ℤ) →
        (y : ℤ) ∈ resBox e := by
  intro x hx y h1 h2
  have e0 : reach (F3g Crec P q).bp ((F3g Crec P q).P γ) 1 = 0 := by
    have := QULd.reach_bpT P.densityBound (QPConstEx.epsOf γ) 0
    show reach (QPConstEx.bpT P.densityBound) (QPConstEx.PT (QPConstEx.epsOf γ)) 1 = 0
    simpa using this
  have hd : 12 * ((F3g Crec P q).P γ).a 1 + (reach (F3g Crec P q).bp ((F3g Crec P q).P γ) 1 + 1) ≤
      QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB 0 := by
    have h25 := QULk.gd_le_dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB 0
    have h0 : QULq.gdB 0 = 25161 := rfl
    rw [e0]
    show 12 * QPConstEx.aT 1 + (0 + 1) ≤ _
    rw [QPConstEx.aT_one]
    omega
  have hx' : x ∈ QULd.inner L (resBox e)
      (12 * ((F3g Crec P q).P γ).a 1 + (reach (F3g Crec P q).bp ((F3g Crec P q).P γ) 1 + 1)) :=
    QULd.inner_anti hd hx
  exact QULd.mem_inner.1 hx' y h1 h2

theorem rqBg (hγ : (F3g Crec P q).InRange γ) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {L : ℕ} {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j) (hL0 : 0 < L) (k : ℕ) (hk : k < j + 1) :
    QULi.RqAt ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).Pr γ (QPLR.wL e ω)) (KgBg Crec P q cp r0 L e j k)
      (KBg Crec P q cp r0 L e j k) (QULi.fW (F3g Crec P q) γ L ω μ H k) (QULi.fL (F3g Crec P q) γ L e r ω k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact QULi.rqAt_of_winBox ω
      (QULi.winBoxAt_zero (QULi.book_wit (QXFinal.legal_X P.densityBound hγ) hW) (deepKgB0g (Crec := Crec) L e j))
  · exact QULq.rqT1s_Kg_F3Bg P q hγ hcp' hr0 L e r ω H μ j hW hL0 k hk hk1

theorem wideBg (hγ : (F3g Crec P q).InRange γ) (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {L : ℕ}
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j) (hL0 : 0 < L) (k : ℕ) (hk : k < j + 1)
    (hpass : QPLR.PassC q.par1 (WT (F3g Crec P q) q.par1 γ (QPLR.wL e ω)) (KBg Crec P q cp r0 L e j k)
      (KmBg Crec P q cp r0 L e j k)
      (FC.wRunC q.par1 (WT (F3g Crec P q) q.par1 γ (QPLR.wL e ω)) ((F3g Crec P q).D L) (QPLR.wL e ω) 0
        (FC.fstartY ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).n γ) (maskL e r) (QPLR.wL e ω) 0 L
          ((F3g Crec P q).plus L)) I1Geom.reg0 (decH r.1) k)
      (QPLR.fZ (WT (F3g Crec P q) q.par1 γ (QPLR.wL e ω)) ((F3g Crec P q).D L)
        (FC.fstartY ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).n γ) (maskL e r) (QPLR.wL e ω) 0 L
          ((F3g Crec P q).plus L)) I1Geom.reg0 (decH r.1) k)) :
    QULh.WidePass (F3g Crec P q) γ L e r ω H μ (KBg Crec P q cp r0 L e j) (KgBg Crec P q cp r0 L e j) k := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hd := QULp.allDiam_formalLg P q hL hW (k := k) (by omega)
  refine ⟨QULq.nW_wit_Bg P q hcp' hL hW hr0 k, ?_, ?_⟩
  · exact I1RPRun.NearOK.of ((QULh.minv_runL hL hW k (by omega)).1.nearInv)
      (QULk.widePos r0 _ _ QULq.gdB L e j (QULq.wide_F3B hcp' hr0 k) hd)
  · exact ⟨QULi.sameVal_Pr (F3g Crec P q) γ ω (QPLR.wL e ω), (QULi.supp_wit hL hW k).1,
      (QULk.formal_witg P q hcp hL hW r0 (QUGSep.gk (F3g Crec P q).par) QULq.gdB k).asupF,
      hpass.val.asup', QULq.closW_wit_Bg P q hcp' hL hW hr0 k,
      QULk.wideClos r0 _ _ QULq.gdB L e j (QULq.wide_F3B hcp' hr0 k) hd, rqBg hγ hcp' hr0 hW hL0 k hk⟩

theorem locRestR_of_postg (hγ : (F3g Crec P q).InRange γ) (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (h : PostPassR (F3g Crec P q) q.par1 γ (KBg Crec P q cp r0) (KmBg Crec P q cp r0) (KgBg Crec P q cp r0)) :
    QULi.LocRestR (F3g Crec P q) q.par1 γ (KBg Crec P q cp r0) (KmBg Crec P q cp r0) := by
  intro L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  have hL := QXFinal.legal_X P.densityBound hγ
  have hwide := wideBg hγ hcp hcp' hr0 hW hL0 k hk hpass
  have hag := QULh.agree_of_wide (QULh.sameMeta_Pr' (F3g Crec P q) γ ω (QPLR.wL e ω))
    (QULk.KgT_sub_KT r0 _ _ QULq.gdB L e j k) hwide.nW hwide.nL hwide.val (hiv k le_rfl)
  have hp : PostPass (F3g Crec P q) q.par1 γ (KmBg Crec P q cp r0) (KgBg Crec P q cp r0) L e r ω j k :=
    h L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid
  exact QULh.cClockGR_loc' hL hW (QULk.KmT_sub_KT r0 _ _ QULq.gdB L e j)
    (QULk.KT_succ_sub_KmT r0 _ _ QULq.gdB L e j) (fun k _ => QULk.margin r0 _ _ QULq.gdB L e j k) hk hlc
    ⟨hpass, hag, hp.reach, hp.outF, hp.outC⟩

theorem t1RunsKLp_Bg (hγ : (F3g Crec P q).InRange γ) (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hsupp : ∀ L e r ω H μ j, RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j → 0 < L →
      QULp.LocSupp (F3g Crec P q) q.par1 γ L e r ω j)
    (hpost : PostPassR (F3g Crec P q) q.par1 γ (KBg Crec P q cp r0) (KmBg Crec P q cp r0) (KgBg Crec P q cp r0)) :
    QULk.T1RunsKLp (F3g Crec P q) q.par1 γ (KBg Crec P q cp r0) (KmBg Crec P q cp r0) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hT := QULi.t1RunsPos_F3_splitg P q hγ (QULi.famOK_QULk (F3g Crec P q) r0 (QULd.pF cp) QULq.gdB)
    (fun L e r ω H μ j hW _ => QULk.w_F3gg P q hcp hL r0 (QULq.gd_le_gdBg (Crec := Crec) P q γ) L e r ω H μ j hW)
    (locPassR_F3Bg P q hγ hcp hcp' hr0 hsupp) (locRestR_of_postg hγ hcp hcp' hr0 hpost)
    (QULq.rqT1_F3Bg P q hγ hcp' hr0)
  exact ⟨hT.l, hT.iv, hT.mid⟩

end QUFinP
namespace QUFinP
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QLRun
open QPT1Def QPT1Price QPRLT1 QXFinal3
open QXFinal

theorem prinRestpC_KBg (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 441) :
    QULm.PrinRestpC (F3g Crec P q) q.par1 γ (fun L e j => (KBg Crec) P q cp r0 L e j j) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hN : ∀ j, QULk.dK r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB j + QULk.DpT cp 40 j ≤
      reach (F3g Crec P q).bp ((F3g Crec P q).P γ) (j + 1) + 1 + 12 * ((F3g Crec P q).P γ).a (j + 1) :=
    QULq.hN_F3B P.densityBound (QPConstEx.epsOf γ) hcp' (by omega)
  have hsch : ∀ m, ((F3g Crec P q).P γ).a m = (F3g Crec P q).par.a m := fun _ => rfl
  refine ⟨?_, ?_, ?_, fun L e r ω H μ j hW _ => QULj.selFin_F3g P q hγ L e r ω H μ j hW,
    (QULm.ctxC_F3g (Crec := Crec)) P q γ⟩
  · intro L e j x hx
    exact QULd.inner_mem hx
  · intro L e n r ω H μ j hW hL0 i hi
    have hd : QULk.dK r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB j ≤
        reach (F3g Crec P q).bp ((F3g Crec P q).P γ) (j + 1) + 1 + 12 * ((F3g Crec P q).P γ).a (j + 1) :=
      (Nat.le_add_right _ _).trans (hN j)
    have hdW : QLPass.AllDiam (QULk.DpT cp 40 j) (runT (F3g Crec P q) q.par1 γ L ω μ H j).Y := by
      rcases j with _ | j
      · exact (QULj.diam0_F3g (Crec := Crec) P q γ le_rfl L e r ω H μ hW).1
      · exact (QULk.allDiam_wit_cpg P q hcp hL hW (j + 1)).2
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact QULd.prin_book_inner hi hd ((QULfRun.stInv_runT hL hW j).book.anchor i)
      · exact QULd.prin_book_inner hi hd hy
    · intro a ha x hx
      rw [QURLNear.mem_near_iff] at ha
      obtain ⟨y, hy⟩ := ha
      rw [Finset.mem_inter] at hy
      obtain ⟨hx1, hx2⟩ := QULd.near_of_diam hdW hy.1 hx
      obtain ⟨hy1, hy2⟩ := QPKeys.ivOf_mem hy.2
      exact QULd.prin_inner (m := QULk.DpT cp 40 j) hi (hN j) (by omega) (by omega)
    · intro a _
      exact QLPass.supp_mono ((QUDRSupp.supp_rowWit hL hW j).1 a) Finset.subset_union_left
  · intro L e n r ω H μ j hW hL0 i hi
    have hJ : jOf (F3g Crec P q).par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
    rw [hJ]
    intro i' hb a ha x hx
    rw [QURLNear.mem_near_iff, hb] at ha
    obtain ⟨y, hy⟩ := ha
    rw [Finset.mem_inter] at hy
    have hdL : QLPass.AllDiam (QULk.DpT cp 40 j)
        (runL (F3g Crec P q) q.par1 γ L e r (QPT2Moment.sample (coords e) ω) j).Y := by
      rcases j with _ | j
      · exact (QULj.diam0_F3g (Crec := Crec) P q γ le_rfl L e r ω H μ hW).2
      · exact QULp.diamL_F3g P q hcp hL L e r ω H μ (j + 1) hW (Nat.succ_pos j)
    obtain ⟨hx1, hx2⟩ := QULd.near_of_diam hdL hy.1 hx
    obtain ⟨hy1, hy2⟩ := QPKeys.ivOf_mem hy.2
    exact QULd.prin_inner (m := QULk.DpT cp 40 j) hi (hN j) (by omega) (by omega)

theorem t1LocWRc_KBg (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 441)
    (hT : QULk.T1RunsKLp (F3g Crec P q) q.par1 γ (KBg Crec P q cp r0) (KmBg Crec P q cp r0)) :
    QULm.T1LocWRc (F3g Crec P q) q.par1 γ :=
  ⟨(KBg Crec) P q cp r0, (KmBg Crec) P q cp r0,
    ⟨fun L e r ω H μ j hW _ => ⟨QULk.KmT_sub_KT r0 _ _ QULq.gdB L e j,
        QULk.KT_succ_sub_KmT r0 _ _ QULq.gdB L e j,
        QULk.w_F3gg P q hcp (QXFinal.legal_X P.densityBound hγ) r0 (QULq.gd_le_gdBg (Crec := Crec) P q γ) L e r ω H μ j hW⟩,
      fun L e r ω H μ j hW hL0 => ⟨QULk.KmT_sub_KT r0 _ _ QULq.gdB L e j,
        QULk.KT_succ_sub_KmT r0 _ _ QULq.gdB L e j, hT.l L e r ω H μ j hW hL0⟩,
      hT.iv, hT.mid, fun L e r ω H μ j _ _ k _ => QULk.margin r0 _ _ QULq.gdB L e j k⟩,
    prinRestpC_KBg P q hγ hcp hcp' hr0,
    QULm.gateMargin_inner (QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB)
      (QULq.hB_F3B P.densityBound (QPConstEx.epsOf γ) hcp' (by omega))⟩

end QUFinP
namespace QUFinP
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QLRun
open QPT1Def QPT1Price QPRLT1 QXFinal3

structure T1ResBg (P : DisorderLaw) (q : Par) (γ : ℝ) (cp r0 : ℕ) : Prop where
  /-- QULp's named support hypotheses of the local run (QUGCd's `LocRunHyp`, `FormalLoc` at clocks `< j`) -/
  supp : ∀ L e r ω H μ j, RowWit (F3g Crec P q) q.par1 γ L e r ω H μ j → 0 < L →
    QULp.LocSupp (F3g Crec P q) q.par1 γ L e r ω j
  /-- QULh's reach of `Km k` in `Kg k` and the outer supports, after the local pass of clock `k` -/
  post : PostPassR (F3g Crec P q) q.par1 γ (KBg Crec P q cp r0) (KmBg Crec P q cp r0) (KgBg Crec P q cp r0)

end QUFinP
namespace QUFinP
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QLRun
open QPT1Def QPT1Price QPRLT1 QXFinal3

theorem t1Cons_of_resBg (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 441) (h : ∀ γ, (F3g Crec P q).InRange γ → (T1ResBg Crec) P q γ cp r0) :
    ∀ γ, (F3g Crec P q).InRange γ →
      QPRLK.PrinLocT1'' (F3g Crec P q) q.par1 γ ∧ QPRLVGate.GateLocT1 (F3g Crec P q) q.par1 γ :=
  QULm.t1_of_T1LocWRcg P q fun γ hγ => t1LocWRc_KBg P q hγ hcp hcp' hr0
    (t1RunsKLp_Bg hγ hcp hcp' (by omega) (h γ hγ).supp (h γ hγ).post)

end QUFinP
