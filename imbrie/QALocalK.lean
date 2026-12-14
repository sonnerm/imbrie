import imbrie.QALocalKStock
import imbrie.QAEncoderProtectedShift
import imbrie.QAGaugeGateUniform
import imbrie.QAPending

/-! # Local control of a newly born operator under different rotations -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS

namespace QAProtected.Local
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {x y : QPT1Price.coords e → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "V₀" => windows Crec P L e
local notation "TG" => Prices.shifted F₀ p₀ γ L e n r x y
local notation "ε₀" => QPConstEx.epsOf γ
local notation "d₀" => (fun c : QPT1Price.coords e => |x c - y c|)

theorem kb_bound (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) {j : ℕ} (hj : j < J₀)
    (ν : I1OpStep.TIx L ((TG).bs j)) (hc : clip L (I1VCompose.tS ν) ⊆ V₀ j)
    {A u : ℕ → ℝ} {S : Finset (QPT1Price.coords e)} {φ : QPT1Price.coords e → Fin L → ℝ}
    {E : I1RLDefs.LocIso (QUNear.UL L) ((TG).zA j) ((TG).zB j)}
    (hA : ∀ m ≤ j, 1 ≤ A (m+1)) (ha : Monotone A)
    (hu : ∀ m ≤ j, 93 ≤ u (m+1)) (hu' : Antitone u)
    (hm : QAGauge.Monitor (V₀ j) (A (j+1)) ε₀ (u (j+1)) S φ d₀ ((QAGauge.rateLedger TG A u ε₀ φ).z j) E) :
    QAGauge.Triangle.birthDelta TG j (((TG).bs j).get ν.1) ≤
      QAGauge.Triangle.flat (A (j+1)) ε₀ (u (j+1)) S φ d₀ (QPConstEx.aT (j+1)) (clip L (I1VCompose.tS ν)) := by
  have h := table_stock hs hγ hr hx y hj ν hc hA ha hu hu' φ
  have ok := Prices.shifted_ok hγ hr hx hy
  refine (posted (T := TG) (A := A) (r := u) hm ok hj
    (QAExcess.pair_finite (par' := p₀) (r := r.1) (QUDRFin.legal_F3g P QUConst.qStar hγ) x y j)
    (table_sep (y := y) hs hγ hr hx hj) ν (table_inside hγ hr x y hj ν hc) hc).trans ?_
  exact (h.entry (dv := d₀) (S := S) (m := j) (Nat.lt_succ_self j) (fun _ => abs_nonneg _) ν
    (table_zone hs hγ hr hx y hj ν).subset).2

end QAProtected.Local

