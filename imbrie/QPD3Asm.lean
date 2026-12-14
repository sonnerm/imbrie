import imbrie.QPD3Cls
import imbrie.QPD3Pass
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QXFinal3
import imbrie.QLRun
import imbrie.QULtBox
import imbrie.QULtIv

/-! # QPD3Asm · `QPS6eIv.ClsStepF` assembled at `F3` (roadmap D3, ladder step 5)

Log: `QP_D3_log.md`.

**`clsStepF_of_D3`**: `ClsStepF (T3 P q) (F3 P q) γ r0 cp` (`617 ≤ c_p ≤ 4000`, `r0 ≤ 481`) from four named
residuals:

1. `OpInCls`: the operator clause `opIn` of the FILTERED completed class run at every clock (bare and positive
   atoms of the state after the pass assigned to a birth act inside the clip of its declared guard);
2. `OpInFCls`: the same clause on the class FORMAL run (QUGCd's `FormalLoc.opIn`);
3. `HbBF`: `hb'` (births absorbing no nonzero bad record, gate `≠ 1` at the unfiltered pass state, lie off
   `KgT2 k`), under `ClsStepF`'s inputs;
4. `ClsInBAF`: `ClsInAF` (agreement of the formal runs on `Kg` after the pass, reach of ATOMS, outer supports
   of the class formal state outside `Kg` and of the filtered pass state outside `Km`), under `ClsStepF`'s
   inputs, the pass at `k`, `mid` and `midF` at `k`.

Everything else is a theorem: the register/roster clauses (`QPD3Res`, `QPD3Ros`), Lemma G's other inputs
(`QPS6eLgR`), `nearC`, `nearF`, `val` (`QPD3Pass`), (G4) on the formal state (`g4Z_res`), `mid` and `midF`
at `k`, `interC`, `interF`, and the step clauses from `ClsInAF` (`cClockGF_clsA`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPD3

open ImbrieModel PX PX.PW PX.RS PX.FH I1OpRun I1WRun PX.FC
open QPRun QPT2Cat QPT2Cover QPRLT2 QXFinal3
open PX.LR QLRun
open QULt (Z2 KT2 KmT2 KgT2)

/-- **Residual 1: `opIn` of the filtered completed class run**, at every capped shell of step `≥ 1`, every
class with the actual local data, every clock `≤ j`. -/
def OpInCls (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, OpInS T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k) (birthsAt c.hist k)

/-- **Residual 2: `opIn` of the class formal run** (`FormalLoc.opIn`), same quantifiers. -/
def OpInFCls (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, OpInZ (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k))
        (birthsAt c.hist k)

/-- **Residual 3: `hb'`** under `ClsStepF`'s inputs at `k` (`QPS6eLgR.lg_C2F_R`'s second residual verbatim). -/
def HbBF (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1,
      (∀ k' < j + 1, QUGSep.CClockG T.fp (wpar T F γ ω) (F.D L) ω 0 (QULg.Y0F T F γ L ω)
        (QULg.HF F γ L ω j)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') →
      (∀ k' < k, QPS6eIv.C2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') →
      (∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (QULg.ZF T F γ L ω j k')
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) →
      (∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
          (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k'))) →
      (∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k').Y
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) →
      (∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (QPS6eIv.Z2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k')) →
      ∀ k' < k, ∀ b ∈ birthsAt c.hist k',
        (∀ p, AsgPend (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
              (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
                (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k')) b.1 p →
          QPFRowPend.Bad (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
              (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
                (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k')) (QPGhE.tstCls c k') p →
          ((FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
              (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
                (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k')).st.pend.entry p).op = 0) →
        (birthGate (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (ext (QuC (key F γ ω L j i)) ω) 0
            (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
              (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
                (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k')) b).1 ≠ 1 →
          Disjoint (RS.clip L b.2.1)
            (KgT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)

/-- **Residual 4: the post-pass inputs `ClsInAF`** under `ClsStepF`'s inputs, the filtered pass at `k`, and
`mid`, `midF` at `k` (agreement box `A = KgT2`). -/
def ClsInBAF (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1,
      (∀ k' < j + 1, QUGSep.CClockG T.fp (wpar T F γ ω) (F.D L) ω 0 (QULg.Y0F T F γ L ω)
        (QULg.HF F γ L ω j)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') →
      (∀ k' < k, QPS6eIv.C2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') →
      (∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (QULg.ZF T F γ L ω j k')
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) →
      (∀ k' ≤ k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
          (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k'))) →
      (∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k').Y
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) →
      (∀ k' ≤ k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (QPS6eIv.Z2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k')) →
      QPLR.PassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
        (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k)
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k) →
      ClsInAF T F γ L ω j (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KgT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k

variable (P : DisorderLaw) (q : Par)

/-- **`ClsStepF` at `F3` from the four residuals** (`617 ≤ c_p ≤ 4000`, `r0 ≤ 481`). -/
theorem clsStepF_of_D3 {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hop : OpInCls (T3 P q) (F3 P q) γ) (hopF : OpInFCls (T3 P q) (F3 P q) γ)
    (hb : HbBF (T3 P q) (F3 P q) γ r0 cp) (hi : ClsInBAF (T3 P q) (F3 P q) γ r0 cp) :
    QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hfull hlc hiv hmid hloc hmF
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hkj : k ≤ j := Nat.lt_succ_iff.1 hk
  -- the pass at `k`
  have hpass := passF_C2F P q hγ hcp hf hc k (fun j' hj' => hop L ω j i t hj hf c hc j' (by omega))
    (fun j' hj' => hopF L ω j i t hj hf c hc j' (by omega))
    (hb L ω j i t hj hf c hc k hk hfull hlc hiv hmid hloc hmF) hlc (fun k' hk' => hloc k' hk'.le) hmid
  -- `mid` at `k`
  have hrq := QULt.rqT2B_F3 P q hγ (by omega) hcp' hr0 L ω j i t hj hf c hc k hk
  have hmK := QULk.KmT_sub_KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L (key (F3 P q) γ ω L j i) j k
  have midk : LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k))
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k)) :=
    QULi.midStep (QULi.sameMeta_Pr (F3 P q) γ ω _) hmK (hfull k hk).pass.nearF hpass.nearF
      ⟨QULi.sameVal_Pr (F3 P q) γ ω _, QULt.osupF hL hϑ hτ hf.1 L j k hkj, (hfull k hk).pass.val.asup',
        hpass.val.asup', (hfull k hk).pass.val.clos', hpass.val.clos', hrq⟩ (hiv k le_rfl)
  -- `midF` at `k`
  have h1 := QPLR.locEq_trans midk (QLRun.LocEq.symm (QPLR.passLoc hmK hpass (hloc k le_rfl)))
  have midFk := QPS6eBr.locEq_zeroBad_real_F3 P q hγ (ω' := ext (QuC (key (F3 P q) γ ω L j i)) ω) hf.1 hc k h1
  have hm := QPLR.locEq_trans (QLRun.LocEq.symm midk) midFk
  exact cClockGF_clsA hL hϑ hτ rfl hf.1 hc.1 hk (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k))
    hpass hm (hi L ω j i t hj hf c hc k hk hfull hlc hiv
      (fun k' hk' => by
        rcases Nat.lt_or_ge k' k with h | h
        · exact hmid k' h
        · obtain rfl : k' = k := by omega
          exact midk)
      hloc
      (fun k' hk' => by
        rcases Nat.lt_or_ge k' k with h | h
        · exact hmF k' h
        · obtain rfl : k' = k := by omega
          exact midFk)
      hpass)

end QPD3

/-! ## Generic siblings at F3g Crec -/

open scoped Classical
namespace QPD3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX PX.PW PX.RS PX.FH I1OpRun I1WRun PX.FC
open QPRun QPT2Cat QPT2Cover QPRLT2 QXFinal3
open PX.LR QLRun
open QULt (Z2 KT2 KmT2 KgT2)
variable (P : DisorderLaw) (q : Par)
/-- Generic sibling at `F3g Crec` of `clsStepF_of_D3`. -/
theorem clsStepF_of_D3g {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hop : OpInCls (T3g Crec P q) (F3g Crec P q) γ) (hopF : OpInFCls (T3g Crec P q) (F3g Crec P q) γ)
    (hb : HbBF (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hi : ClsInBAF (T3g Crec P q) (F3g Crec P q) γ r0 cp) :
    QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hfull hlc hiv hmid hloc hmF
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hkj : k ≤ j := Nat.lt_succ_iff.1 hk
  -- the pass at `k`
  have hpass := passF_C2Fg P q hγ hcp hf hc k (fun j' hj' => hop L ω j i t hj hf c hc j' (by omega))
    (fun j' hj' => hopF L ω j i t hj hf c hc j' (by omega))
    (hb L ω j i t hj hf c hc k hk hfull hlc hiv hmid hloc hmF) hlc (fun k' hk' => hloc k' hk'.le) hmid
  -- `mid` at `k`
  have hrq := QULt.rqT2B_F3g P q hγ (by omega) hcp' hr0 L ω j i t hj hf c hc k hk
  have hmK := QULk.KmT_sub_KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L (key (F3g Crec P q) γ ω L j i) j k
  have midk : LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k))
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k)) :=
    QULi.midStep (QULi.sameMeta_Pr (F3g Crec P q) γ ω _) hmK (hfull k hk).pass.nearF hpass.nearF
      ⟨QULi.sameVal_Pr (F3g Crec P q) γ ω _, QULt.osupF hL hϑ hτ hf.1 L j k hkj, (hfull k hk).pass.val.asup',
        hpass.val.asup', (hfull k hk).pass.val.clos', hpass.val.clos', hrq⟩ (hiv k le_rfl)
  -- `midF` at `k`
  have h1 := QPLR.locEq_trans midk (QLRun.LocEq.symm (QPLR.passLoc hmK hpass (hloc k le_rfl)))
  have midFk := QPS6eBr.locEq_zeroBad_real_F3g P q hγ (ω' := ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) hf.1 hc k h1
  have hm := QPLR.locEq_trans (QLRun.LocEq.symm midk) midFk
  exact cClockGF_clsA hL hϑ hτ rfl hf.1 hc.1 hk (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k))
    hpass hm (hi L ω j i t hj hf c hc k hk hfull hlc hiv
      (fun k' hk' => by
        rcases Nat.lt_or_ge k' k with h | h
        · exact hmid k' h
        · obtain rfl : k' = k := by omega
          exact midk)
      hloc
      (fun k' hk' => by
        rcases Nat.lt_or_ge k' k with h | h
        · exact hmF k' h
        · obtain rfl : k' = k := by omega
          exact midFk)
      hpass)

end QPD3

