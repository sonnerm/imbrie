import imbrie.QAEncoderProtectedTests
import imbrie.QAEncoderProtectedLight
import imbrie.QAEncoderProtectedFreeChoice
import imbrie.QAEncoderProtectedRows
import imbrie.QALocalRegion

/-! # Later clocks need only high-grade variations, even on tested pending sums -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected

def HighBudget {L : ℕ} (T : QUNv.TwoRun L) (V U : ℕ → Finset (Fin L))
    (i N : ℕ) (H : Finset (Fin L)) (ε D : ℝ) : Prop :=
  ∀ ok : T.OK N, ∃ (a : ∀ j, Record (T.rA j).Y → ℝ) (b : ∀ j, Record (T.zA j) → ℝ)
      (Ψ : QAExcess.Frames T),
    Under (a i) (2 * rate ε i * D) ∧
    ∀ j, i ≤ j → ∀ hj : j < N,
      (∃ E, SplitBound T j (V j) E (a j)) ∧
      (∃ E, Upper j ok hj (QPConstEx.aT i) (prior T i j ∪ H) (U j) E Ψ (b j)) ∧
      Transfer T j (a j) (b j) (a (j+1)) (rate ε j * D)


variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "B₀" => I1WRun.boxS (QPRun.RuleFam.bp F₀) (QPRun.RuleFam.P F₀ γ) 0 L (k+1) (I1VCompose.tS τ)
local notation "S₀" => QARadial.columns e B₀
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ


variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y

local notation "V₀" => Local.windows Crec P L e
local notation "C₀" => QUGCbStmt.chg (L := L) (Prod.fst r)
local notation "U₀" => Local.need C₀ J₀ V₀
local notation "R₀" => insideBuffer (L := L) (I1OpStep.tB τ) k

theorem pay_upper (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (h : QAChoose.Selected J₀ r k τ)
    (he : Exterior T₀ (I1OpStep.tB τ) k)
    (hi : k+1 ≤ j) (hj : j < J₀) (ok : (T₀).OK J₀)
    {E : I1RLDefs.LocIso (QUNear.UL L) ((T₀).zA j) ((T₀).zB j)} {Ψ : QAExcess.Frames T₀}
    {b : Record ((T₀).zA j) → ℝ}
    (hp : Upper j ok hj (QPConstEx.aT (k+1)) (prior T₀ (k+1) j ∪ R₀) (U₀ j) E Ψ b) :
    StockBound j ok hj (U₀ j) E Ψ b := by
  obtain ⟨_,_,hm⟩ := moving_later hγ hr hx hy h he hi hj
  obtain ⟨_,hf⟩ := hm.replace E
  refine upper_of_zero j ok hj hp hf.1 ?_
  intro ν hν hΦ q hq hl
  have ht := tested_contact (τ := ν) hγ hr hx (Local.region (y := y) hs hγ hr hx)
    hj (Finset.mem_filter.mp hν).2
  exact no_light_price hs hγ hr hx hy h hi hj ok hf (ν := ν) ht hΦ hq hl

theorem high_to_reserves (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (h : QAChoose.Selected J₀ r k τ)
    (he : Exterior T₀ (I1OpStep.tB τ) k)
    {D : ℝ} (hp : HighBudget T₀ V₀ U₀ (k+1) J₀ R₀ ε₀ D) :
    RunBudget T₀ V₀ U₀ (k+1) J₀ ε₀ D := by
  intro ok
  obtain ⟨a,b,Ψ,ha,hh⟩ := hp ok
  refine ⟨a,b,Ψ,ha,fun j hi hj => ?_⟩
  obtain ⟨hs',⟨E,hE⟩,ht⟩ := hh j hi hj
  exact ⟨hs',⟨E,pay_upper hs hγ hr hx hy h he hi hj ok hE⟩,ht⟩

theorem later_charges (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    {u : ℝ} (hx : x ∈ D₀) (hy : SLPolar.dil S₀ u x ∈ D₀) (h : QAChoose.Selected J₀ r k τ)
    (he : Exterior (QARoster.pair F₀ p₀ γ L e r.1 x (SLPolar.dil S₀ u x)) (I1OpStep.tB τ) k)
    (hp : HighBudget (QARoster.pair F₀ p₀ γ L e r.1 x (SLPolar.dil S₀ u x)) V₀ U₀ (k+1) J₀ R₀ ε₀
      (∑ j ∈ S₀, |x j - SLPolar.dil S₀ u x j|)) :
    LocalCaps (QARoster.pair F₀ p₀ γ L e r.1 x (SLPolar.dil S₀ u x)) V₀ U₀ (k+1) J₀
      ((∑ j ∈ S₀, (8 * rate ε₀ (k+1)) * |x j|) * |u-1| / 2) :=
  core_of_reserves hγ hr hx hy h (high_to_reserves hs hγ hr hx hy h he hp)

end QAProtected
