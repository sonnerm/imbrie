import imbrie.QPD3bGate
import imbrie.QPD3bAgree
import imbrie.QPD3bOut
import imbrie.I1OpRun
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QXFinal3
import imbrie.QULtIv

/-! # QPD3bAsm · `ClsStepF` at `F3` from the two operator clauses alone (roadmap D3)

Log: `QP_D3B_log.md`.

* **`clsInBAF_F3`**: residual 4 of `clsStepF_of_D3` (`ClsInBAF`) from `OpInCls` and `OpInFCls`, at
  `762 ≤ c_p ≤ 4000`, `r0 ≤ 481`: `agree` (`agree_res`), `reach` (`reachAtom_res`, needs `c_p ≥ 762`),
  `outF` (`outF_res`, formal `opIn` below `k`), `outC` (`outC_res`, completed `opIn` up to `k`, at the
  filtered state).
* residual 3 (`HbBF`) is `hbBF_F3` (no operator hypothesis).
* **`clsStepF_of_opIn`**: `QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ r0 cp` from `OpInCls` and `OpInFCls` only. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPD3

open ImbrieModel PX PX.PW PX.FH I1OpRun PX.FC
open QPRun QPT2Cat QXFinal3
open PX.LR
open QULt (Z2)

variable {L : ℕ}

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- `outF_res` for a history given as an equation (the class history `c.hist`). -/
theorem outF_eq {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict Q H) (k : ℕ)
    (hopF : ∀ j' < k, OpInZ (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω').P
      (Z2 (T3 P q) (F3 P q) γ L ω' μ' H' j')) (birthsAt H' j'))
    (V : Finset (Fin L)) :
    QULh.SuppOut V (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω').P (Z2 (T3 P q) (F3 P q) γ L ω' μ' H' k)) := by
  subst hH'
  exact outF_res P q hL hA Q ω' μ' k hopF V

/-- `outC_res` for a history given as an equation. -/
theorem outC_eq {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict Q H)
    {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ)
    (hop : ∀ j' ≤ k, OpInS (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω')
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' H' fl j') (birthsAt H' j'))
    (V : Finset (Fin L)) :
    QULh.SuppOut V (QPS6eIv.Z2F (T3 P q) (F3 P q) γ L ω' μ' H' fl k) := by
  subst hH'
  exact outC_res P q hL hA Q ω' μ' hfl k hop V

/-- **Residual 4 of `clsStepF_of_D3` (`ClsInBAF`) from the two operator clauses** (`762 ≤ c_p ≤ 4000`,
`r0 ≤ 481`). -/
theorem clsInBAF_F3 (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hop : OpInCls (T3 P q) (F3 P q) γ) (hopF : OpInFCls (T3 P q) (F3 P q) γ) :
    ClsInBAF (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hfull _ hiv _ _ _ hpass
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hkj : k ≤ j := Nat.lt_succ_iff.1 hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact agree_res P q hγ hcp' hr0 hf.1 c hc.1 hkj (hfull k hk).pass.val.asup' hpass.val.asup' (hiv k le_rfl)
  · exact reachAtom_res P q hγ hcp hf.1 c _ _ hc.1 k
  · exact outF_eq P q hL hA _ _ _ hc.1 k (fun j' hj' => hopF L ω j i t hj hf c hc j' (by omega)) _
  · exact outC_eq P q hL hA _ _ _ hc.1 (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) k
      (fun j' hj' => hop L ω j i t hj hf c hc j' (by omega)) _

/-- **`ClsStepF` at `F3` from the two operator clauses alone** (`762 ≤ c_p ≤ 4000`, `r0 ≤ 481`): residual 3
(`HbBF`) is `hbBF_F3`, residual 4 (`ClsInBAF`) is `clsInBAF_F3`. -/
theorem clsStepF_of_opIn (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hop : OpInCls (T3 P q) (F3 P q) γ) (hopF : OpInFCls (T3 P q) (F3 P q) γ) :
    QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ r0 cp :=
  clsStepF_of_D3 P q hγ (by omega) hcp' hr0 hop hopF (hbBF_F3 P q hγ hcp' hr0)
    (clsInBAF_F3 P q hγ hcp hcp' hr0 hop hopF)

/-- The constants of `clsStepF_of_opIn` are admissible: `c_p = 4000`, `r0 = 0` (the values of
`QULt.RemainingNowPT`). -/
theorem clsStepF_of_opIn_4000 (hγ : (F3 P q).InRange γ) (hop : OpInCls (T3 P q) (F3 P q) γ)
    (hopF : OpInFCls (T3 P q) (F3 P q) γ) : QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ 0 4000 :=
  clsStepF_of_opIn P q hγ (by norm_num) le_rfl (by norm_num) hop hopF

end F3

end QPD3

/-! ## Generic siblings at F3g Crec -/

open scoped Classical
namespace QPD3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX PX.PW PX.FH I1OpRun PX.FC
open QPRun QPT2Cat QXFinal3
open PX.LR
open QULt (Z2)
variable {L : ℕ}
section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}
/-- Generic sibling at `F3g Crec` of `outF_eq`. -/
theorem outF_eqg {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict Q H) (k : ℕ)
    (hopF : ∀ j' < k, OpInZ (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' H' j')) (birthsAt H' j'))
    (V : Finset (Fin L)) :
    QULh.SuppOut V (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' H' k)) := by
  subst hH'
  exact outF_resg P q hL hA Q ω' μ' k hopF V

/-- Generic sibling at `F3g Crec` of `outC_eq`. -/
theorem outC_eqg {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict Q H)
    {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ)
    (hop : ∀ j' ≤ k, OpInS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω')
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' H' fl j') (birthsAt H' j'))
    (V : Finset (Fin L)) :
    QULh.SuppOut V (QPS6eIv.Z2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' H' fl k) := by
  subst hH'
  exact outC_resg P q hL hA Q ω' μ' hfl k hop V

/-- Generic sibling at `F3g Crec` of `clsInBAF_F3`. -/
theorem clsInBAF_F3g (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hop : OpInCls (T3g Crec P q) (F3g Crec P q) γ) (hopF : OpInFCls (T3g Crec P q) (F3g Crec P q) γ) :
    ClsInBAF (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hfull _ hiv _ _ _ hpass
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hkj : k ≤ j := Nat.lt_succ_iff.1 hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact agree_resg P q hγ hcp' hr0 hf.1 c hc.1 hkj (hfull k hk).pass.val.asup' hpass.val.asup' (hiv k le_rfl)
  · exact reachAtom_resg P q hγ hcp hf.1 c _ _ hc.1 k
  · exact outF_eqg P q hL hA _ _ _ hc.1 k (fun j' hj' => hopF L ω j i t hj hf c hc j' (by omega)) _
  · exact outC_eqg P q hL hA _ _ _ hc.1 (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) k
      (fun j' hj' => hop L ω j i t hj hf c hc j' (by omega)) _

/-- Generic sibling at `F3g Crec` of `clsStepF_of_opIn`. -/
theorem clsStepF_of_opIng (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hop : OpInCls (T3g Crec P q) (F3g Crec P q) γ) (hopF : OpInFCls (T3g Crec P q) (F3g Crec P q) γ) :
    QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp :=
  clsStepF_of_D3g P q hγ (by omega) hcp' hr0 hop hopF (hbBF_F3g P q hγ hcp' hr0)
    (clsInBAF_F3g P q hγ hcp hcp' hr0 hop hopF)

/-- Generic sibling at `F3g Crec` of `clsStepF_of_opIn_4000`. -/
theorem clsStepF_of_opIn_4000g (hγ : (F3g Crec P q).InRange γ) (hop : OpInCls (T3g Crec P q) (F3g Crec P q) γ)
    (hopF : OpInFCls (T3g Crec P q) (F3g Crec P q) γ) : QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  clsStepF_of_opIng P q hγ (by norm_num) le_rfl (by norm_num) hop hopF

end F3

end QPD3

