import imbrie.QAEncoderProtectedNested
import imbrie.QAEncoderProtectedUnmoved
import imbrie.QAEncoderProtectedRotors
import imbrie.QAEncoderProtectedDomains

/-! # Every earlier birth meeting a tested guard is also tested -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS

namespace QAProtected


variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "H₀" => QPRLT1.decH (Prod.fst (Prod.fst r))
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

variable {x y : QPT1Price.coords e → ℝ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y

variable {i : ℕ}

theorem fixed_at_test (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hi : i ≤ k)
    (ht : QUO2a.Tst F₀ γ L e r.1 (k,(I1OpRun.birthsAt H₀ k).get τ.1)) :
    FrameFix T₀ i k (clip L (I1VCompose.tS τ)) := by
  refine frame_fix (grades_here hγ) hi fun t hit htk =>
    watch_here hs hγ hr hx hy hit (htk.trans ht.2.1) ?_
  exact fun _ hn => nested_test (register hγ hr) htk ht hn

theorem unmoved_at_test (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hi : i ≤ k)
    (ht : QUO2a.Tst F₀ γ L e r.1 (k,(I1OpRun.birthsAt H₀ k).get τ.1)) :
    Unmoved T₀ i k (clip L (I1VCompose.tS τ)) := by
  have hl := QFEtAuditR6.locRun_dStar hs hγ hr
  have hp := (actual_support F₀ p₀ γ e r.1 x (hl x hx) (hi.trans_lt ht.2.1)).1
  refine unmoved (grades_here hγ) hi hp fun t hit htk =>
    watch_here hs hγ hr hx hy hit (htk.trans ht.2.1) ?_
  exact fun _ hn => nested_test (register hγ hr) htk ht hn

end QAProtected
