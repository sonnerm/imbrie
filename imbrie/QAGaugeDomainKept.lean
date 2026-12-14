import imbrie.QPBXTCCert

/-! # The records retained by the all-pivot selection -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QPBXTCCert

namespace QAGauge.Box

def Kept (F : QPRun.RuleFam) (γ : ℝ) (cut : QPBXTCStop.CutFam F γ)
    (Q : (L : ℕ) → CD.Key → ℕ → QPT2Cat.T2Class → Prop) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (QPT2Cover.St F γ ω L j).ord.idx)
    (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx), QPT2Cover.CapFail F γ L ω j i t →
      ∀ τ ∈ QPBXTCStop.ltYCx F γ cut L ω j i t, QPBXTC.CLEx.lEvalC τ ≠ 0 →
        ∀ keep : QPBXT.SInfo L → Bool,
          (∀ r ∈ (recC F γ L ω j i (fun _ => true) keep τ).rows, r.t < j) →
            Q L (QPT2Cover.key F γ ω L j i) (QPT2Cover.grade F γ ω L j i) (recC F γ L ω j i (fun _ => true) keep τ)

end QAGauge.Box
