import imbrie.QPS6eLgRF3
import imbrie.QPS6eLgRRun
import imbrie.QPRun
import imbrie.QLRun
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QXFinal3
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QULtBox
import imbrie.QULtIv

/-! # QPS6eLgRAsm · `ClsStepF.pass.lg` assembled at `F3` (roadmap S6e)

Log `QP_S6ELGR_log.md`. **`lg_C2F_R`**: the field `pass.lg` of `QPS6eIv.C2F … flC … k` (Lemma G at the
filtered class state, box `KmT2 k`, QULk's families at gate depth `gdB`), at every capped shell, every class with
the actual local data, `617 ≤ c_p`, from three named inputs only:

1. `hcl`: QUGCd's per-clock clauses WITHOUT `diag` (`ClockLocNDS`: register clauses, cells, partition coherence,
   guards in cells, `C ⊆ B`, nonempty origins, (A2) in operator form, (G4), finitely many nonzero absorbed
   records) at the filtered class run's clocks `≤ k`; the twin of QULp's `LocSupp` for the local run;
2. `hb'`: every birth of a clock `k' < k` that absorbs NO nonzero bad record, if its gate read at the UNFILTERED
   pass state `wPassC (R2F k')` is `≠ 1`, has its quantum interval off the gate box `KgT2 k` (the same kind of
   statement as the gate input of the unfiltered class run);
3. the `ClsStepF` inputs below `k`: the filtered class clocks `C2F`, `locF`, Dan's `mid`.

Discharged in Lean: `StInv` (`stInv_runF_nd`, with `Book` from the formal run), `AllClos` (`allClos_R2F`),
the gate input `hz'` of births absorbing a nonzero bad record (`hz_runF` with `PSuppBase`/origins from `MInv`
(`facts_R2F`), `RealIso` from `mid`/`pass`/`locF` and the real run's isolation (`realIso_cls`), the class
history (`hist_cls`) and QULk's guard margin). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPS6eLgR

open ImbrieModel PX PX.RS QPRun QLRun I1OpRun I1WRun
open QXFinal3 QPT2Cat QPT2Cover QPRLT2
open QULt (Z2 KT2 KmT2 KgT2)

variable {L : ℕ}

variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **`(C2F … flC … k).pass.lg` at `F3`** (gate box `KgT2 k`), from `ClockLocNDS` of the filtered class run at
the clocks `≤ k`, the gates `hb'` of the births absorbing no nonzero bad record (read at the unfiltered pass
state), and the `ClsStepF` inputs `C2F`, `locF`, `mid` below `k`. -/
theorem lg_C2F_R (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) (k : ℕ)
    (hcl : ∀ j' ≤ k, ClockLocNDS (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) j') (birthsAt c.hist j'))
    (hb' : ∀ k' < k, ∀ b ∈ birthsAt c.hist k',
      (∀ p, AsgPend (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
          (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')) b.1 p →
        QPFRowPend.Bad (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
          (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')) (QPGhE.tstCls c k') p →
        ((FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')).st.pend.entry p).op = 0) →
      (birthGate (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
          (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0
          (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')) b).1 ≠ 1 →
        Disjoint (RS.clip L b.2.1)
          (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k))
    (hpass : ∀ k' < k, QPS6eIv.C2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k')
    (hloc : ∀ k' < k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k')
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k').Y
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k'))
    (hmid : ∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k'))
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k'))) :
    LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
        (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k))
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k).Y) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hfl := QPS6eRun.zeroFilter_zeroBad (L := L)
    (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P (fun k => QPGhE.tstCls c k)
  have hst := stInv_runF_nd hfl rfl
    (PX.SJ.withRq_valid (F3 P q).bp ((F3 P q).P γ) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 hL.valid).ε_pos.le
    (QUSup.startS_fstartY_any _ _ _ _ _ _ _) (fun c => ⟨c, Partition.single_cell c⟩) rfl
    (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) k (fun j' hj' => hcl j' hj'.le) (hcl k le_rfl).reg
    (hcl k le_rfl).gcell (facts_R2F P q hγ hf hc hfl k).1
  have hz := hz_runF (bs := fun k => QPGhE.tstCls c k) k
    (Km := KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
    (Kin := fun k' => KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c
      (k' + 1))
    (K := KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
    (g := QUGSep.gk (F3 P q).par)
    (fun k' hk' => (hcl k' hk'.le).G4) (fun k' _ => (facts_R2F P q hγ hf hc hfl k').2.1)
    (fun k' _ => (facts_R2F P q hγ hf hc hfl k').2.2)
    (fun k' hk' => realIso_cls P q hγ hf hc k' (hpass k' hk') (hloc k' hk') (hmid k' hk'))
    (fun k' _ => hist_cls P q hγ hf hc k') (fun k' _ => QULk.margin _ _ _ _ L _ j k')
    (fun k' hk' => (QULk.KgT_sub_KT _ _ _ _ L _ j k).trans (KT2_anti P q (L := L) (by omega)))
  exact lg_runF_zeroBad' (T3 P q).fp _ _ _ 0 _ I1Geom.reg0 c.hist (fun k => QPGhE.tstCls c k) k
    (QULk.KmT_sub_KgT _ _ _ _ L _ j k) hst hb' hz (allClos_R2F P q hγ hcp hf hc hfl k)

end QPS6eLgR

/-! ## Generic siblings at F3g Crec -/

open scoped Classical
namespace QPS6eLgR
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX PX.RS QPRun QLRun I1OpRun I1WRun
open QXFinal3 QPT2Cat QPT2Cover QPRLT2
open QULt (Z2 KT2 KmT2 KgT2)
variable {L : ℕ}
variable (P : DisorderLaw) (q : Par) {γ : ℝ}
/-- Generic sibling at `F3g Crec` of `lg_C2F_R`. -/
theorem lg_C2F_Rg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ)
    (hcl : ∀ j' ≤ k, ClockLocNDS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) j') (birthsAt c.hist j'))
    (hb' : ∀ k' < k, ∀ b ∈ birthsAt c.hist k',
      (∀ p, AsgPend (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
          (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')) b.1 p →
        QPFRowPend.Bad (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
          (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')) (QPGhE.tstCls c k') p →
        ((FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')).st.pend.entry p).op = 0) →
      (birthGate (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
          (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
          (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')) b).1 ≠ 1 →
        Disjoint (RS.clip L b.2.1)
          (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k))
    (hpass : ∀ k' < k, QPS6eIv.C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k')
    (hloc : ∀ k' < k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k')
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k').Y
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k'))
    (hmid : ∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k'))
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k'))) :
    LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
        (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k))
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k).Y) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hfl := QPS6eRun.zeroFilter_zeroBad (L := L)
    (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P (fun k => QPGhE.tstCls c k)
  have hst := stInv_runF_nd hfl rfl
    (PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 hL.valid).ε_pos.le
    (QUSup.startS_fstartY_any _ _ _ _ _ _ _) (fun c => ⟨c, Partition.single_cell c⟩) rfl
    (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) k (fun j' hj' => hcl j' hj'.le) (hcl k le_rfl).reg
    (hcl k le_rfl).gcell (facts_R2Fg P q hγ hf hc hfl k).1
  have hz := hz_runF (bs := fun k => QPGhE.tstCls c k) k
    (Km := KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
    (Kin := fun k' => KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c
      (k' + 1))
    (K := KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
    (g := QUGSep.gk (F3g Crec P q).par)
    (fun k' hk' => (hcl k' hk'.le).G4) (fun k' _ => (facts_R2Fg P q hγ hf hc hfl k').2.1)
    (fun k' _ => (facts_R2Fg P q hγ hf hc hfl k').2.2)
    (fun k' hk' => realIso_clsg P q hγ hf hc k' (hpass k' hk') (hloc k' hk') (hmid k' hk'))
    (fun k' _ => hist_clsg P q hγ hf hc k') (fun k' _ => QULk.margin _ _ _ _ L _ j k')
    (fun k' hk' => (QULk.KgT_sub_KT _ _ _ _ L _ j k).trans (KT2_antig P q (L := L) (by omega)))
  exact lg_runF_zeroBad' (T3g Crec P q).fp _ _ _ 0 _ I1Geom.reg0 c.hist (fun k => QPGhE.tstCls c k) k
    (QULk.KmT_sub_KgT _ _ _ _ L _ j k) hst hb' hz (allClos_R2Fg P q hγ hcp hf hc hfl k)

end QPS6eLgR

