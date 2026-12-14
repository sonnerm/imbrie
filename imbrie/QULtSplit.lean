import imbrie.QLPass
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QLRun
import imbrie.QPConstExFam
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QULtWin

/-! # QULtSplit · the class step split into the PASS and the REST (worker QULt)

Round of 2026-12-07 22:25 (extra worker); log `QU_LT_log.md`.

QULi's Type I induction has two accepted shapes for the local step: one step (`LocStepR`) or the split
`LocPassR` (the pass of clock `k`) + `LocRestR` (the rest of the clock, given the pass AND `mid` at `k`):
QULp delivers the pass (`QULp.locPassR_F3`, from the support hypothesis `LocSupp`), QULh/QUFinPKB the rest
(`QUFinPKB.locRestR_of_post`, from the post-pass inputs). Here the Type II twins, so that a Type II port of
QULp's pass and of QULh's rest plugs in clause by clause:

* `Pass2` (the field `pass` of `QULb.CClockGR` of the second run), `valSt2P`, `midStep2P` (`mid` at `k`
  from the PASS of the second run alone: the full side is proved);
* `ClsPassB`, `ClsRestB` (the Type II twins of `QULi.LocPassR`, `QULi.LocRestR`, at QULk's families with gate
  depth `gdB`), **`clsStepB_of_split`**, **`t2_rl_F3P`**: the field `t2_rl` from `ClsPassB` and `ClsRestB`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULt

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.FH QLPass
open QPRun QPT2Cat QPT2Cover QPRLT2 QLRun

/-- **The pass of the second run at clock `k`** (the field `pass` of `QULb.CClockGR`). -/
abbrev Pass2 (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : FH.Hist)
    (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop :=
  QPLR.PassC T.fp (wpar T F γ ω') (K k) (Km k)
    (FC.wRunC T.fp (wpar T F γ ω') (F.D L) ω' 0
      (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' k)
    (Z2 T F γ L ω' μ' H' k)

section Step
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- RLV's `ValSt` at clock `k ≤ j` from the PASS of the second run. -/
theorem valSt2P (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {μ' : ℤ → Bool} {H' : FH.Hist} {K Km : ℕ → Finset (Fin L)} {k : ℕ}
    (hkj : k ≤ j) (hclF : QLShell.AllClos (Km k) (K k) (QULg.RF T F γ L ω j k).Y)
    (hlp : Pass2 T F γ L ω' μ' H' K Km k)
    (hrq : QULi.RqAt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k) (QULg.ZF T F γ L ω j k)
      (Z2 T F γ L ω' μ' H' k)) :
    ValSt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k) (QULg.ZF T F γ L ω j k)
      (Z2 T F γ L ω' μ' H' k) :=
  have hw := QULg.cClockG_full (T := T) hL hϑ hτ hfp hu L j k hkj (Kf := K) (Kmf := Km) hclF
  ⟨QULi.sameVal_Pr F γ ω ω', osupF hL hϑ hτ hu L j k hkj, hw.pass.val.asup', hlp.val.asup',
    hw.pass.val.clos', hlp.val.clos', hrq⟩

/-- **`mid` at clock `k ≤ j` from the pass of the second run** (the full side is proved). -/
theorem midStep2P (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {μ' : ℤ → Bool} {H' : FH.Hist} {K Km : ℕ → Finset (Fin L)}
    (hmK : ∀ k, Km k ⊆ K k) {k : ℕ} (hkj : k ≤ j)
    (hclF : QLShell.AllClos (Km k) (K k) (QULg.RF T F γ L ω j k).Y)
    (hlp : Pass2 T F γ L ω' μ' H' K Km k)
    (hrq : QULi.RqAt (wpar T F γ ω).P (wpar T F γ ω').P (Km k) (K k) (QULg.ZF T F γ L ω j k)
      (Z2 T F γ L ω' μ' H' k))
    (hiv : LocEq (K k) (QULg.ZF T F γ L ω j k) (Z2 T F γ L ω' μ' H' k)) :
    LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
      (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)) :=
  have hw := QULg.cClockG_full (T := T) hL hϑ hτ hfp hu L j k hkj (Kf := K) (Kmf := Km) hclF
  QULi.midStep (QULi.sameMeta_Pr F γ ω ω') (hmK k) hw.pass.nearF hlp.nearF
    (valSt2P hL hϑ hτ hfp hu hkj hclF hlp hrq) hiv

end Step

section F3
open QPConstEx QXFinal3

/-- **The PASS of the class run at QULk's families, gate depth `gdB`** (the Type II twin of
`QULi.LocPassR`): the pass at clock `k ≤ j` from the full run's clocks (proved), the class clocks below `k`,
`iv` at the clocks `≤ k` and `mid` below `k`. -/
def ClsPassB (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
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
      (∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (QULg.ZF T F γ L ω j k')
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) →
      (∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
          (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k'))) →
      Pass2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k

/-- **The REST of the class clock** (the Type II twin of `QULi.LocRestR`): the clock at `k ≤ j` from the
full run's clocks, the class clocks below `k`, the class PASS at `k`, `iv` at the clocks `≤ k` and `mid` at
the clocks `≤ k` (INCLUDING `k`). -/
def ClsRestB (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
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
      C2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k

/-- **The class step from the pass and the rest** (`617 ≤ c_p ≤ 4000`, `r0 ≤ 481`): `mid` at `k` is
derived from the class pass at `k` (`midStep2P`: the full side, the windows `rqT2B_F3` and the full run's
margin from `diamF_F3`). -/
theorem clsStepB_of_split (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (hp : ClsPassB (T3 P q) (F3 P q) γ r0 cp)
    (hr : ClsRestB (T3 P q) (F3 P q) γ r0 cp) : ClsStepB (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hfull hlc hiv hmid
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hpass := hp L ω j i t hj hf c hc k hk hfull hlc hiv hmid
  have hclF : QLShell.AllClos
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (QULg.RF (T3 P q) (F3 P q) γ L ω j k).Y := by
    have hd := diamF_F3 P q hγ hf k
    have hm : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
    exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
      QULk.pass _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega)))
  have midk := midStep2P hL hϑ hτ rfl hf.1 (fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k)
    (Nat.lt_succ_iff.1 hk) hclF hpass (rqT2B_F3 P q hγ (by omega) hcp' hr0 L ω j i t hj hf c hc k hk)
    (hiv k le_rfl)
  refine hr L ω j i t hj hf c hc k hk hfull hlc hpass hiv fun k' hk' => ?_
  rcases Nat.lt_or_ge k' k with h | h
  · exact hmid k' h
  · obtain rfl : k' = k := by omega
    exact midk

/-- **The field `QXFinal3.Remaining3.t2_rl` from the class PASS and the class REST** at QULk's families with
gate depth `gdB` (`617 ≤ c_p ≤ 4000`, `r0 ≤ 481`). -/
theorem t2_rl_F3P (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hp : ∀ γ, (F3 P q).InRange γ → ClsPassB (T3 P q) (F3 P q) γ r0 cp)
    (hr : ∀ γ, (F3 P q).InRange γ → ClsRestB (T3 P q) (F3 P q) γ r0 cp) :
    ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ :=
  t2_rl_F3L P q hcp hcp' hr0 fun γ hγ => clsStepB_of_split P q hγ hcp hcp' hr0 (hp γ hγ) (hr γ hγ)

end F3

end QULt
