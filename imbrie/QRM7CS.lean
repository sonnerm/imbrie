import imbrie.QRM7BC
import imbrie.QRM7W5c
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QXFinal3
import imbrie.QPBXTCCls

/-! # QRM7CS: `CoreSepR` at `F3g`, unconditional (clip-to-Λ repair, 2026-12-09)

`coreSepR_F3g`: `CoreSepR (F3g …) γ A p 145410` from `birthCellR_F3g` and `birthLoLtR_F3g` (`QRM7BC`, both
unconditional) and `histSpanR_F3g` (`QRM7W5c`). Hypotheses: `InRange γ` and `0 < q.S` only.
`coreSum_F3g`: the consumer form (`Σ_P min(n, M_P) ≤ (1 + p/(p−1)·C_R/A) n`, clause 3 for sites `y < L`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cover QXFinal3

namespace QRM7

open PX.FH QPBXTCCls

section Run
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ : ℝ}

/-- **`CoreSepR` at F3g, unconditional** (`A = 10^16`, `p`, `C_R = 145410`). -/
theorem coreSepR_F3g (hS : 0 < q.S) (hγ : (F3g Crec P q).InRange γ) :
    CoreSepR (F3g Crec P q) γ (F3g Crec P q).par.A (F3g Crec P q).par.p 145410 :=
  coreSepR_F3g_of hγ (birthCellR_F3g hγ) (birthLoLtR_F3g hγ) (histSpanR_F3g hS hγ)

/-- **The consumer form at F3g, unconditional.** -/
theorem coreSum_F3g (hS : 0 < q.S) (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) :
    ∃ (Pc : Finset ℕ) (cb : BirthRec → ℕ) (M : ℕ → ℕ),
      (∀ b ∈ histF (F3g Crec P q) γ L ω j i, cb b ∈ Pc ∧ tgF (F3g Crec P q) γ b ≤ M (cb b) ∧
        ∀ y : ℤ, InCell b y → y < (L : ℤ) →
          QUY1Tree.rootCell (St (F3g Crec P q) γ ω L j) y.toNat = cb b) ∧
      ∑ Q ∈ Pc, (min (grade (F3g Crec P q) γ ω L j i) (M Q) : ℝ) ≤
        (1 + (F3g Crec P q).par.p / ((F3g Crec P q).par.p - 1) * 145410 / 10 ^ 16) *
          grade (F3g Crec P q) γ ω L j i :=
  coreSum_F3g_of hγ (birthCellR_F3g hγ) (birthLoLtR_F3g hγ) (histSpanR_F3g hS hγ) hf

end Run

end QRM7
