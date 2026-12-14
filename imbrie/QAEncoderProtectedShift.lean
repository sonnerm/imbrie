import imbrie.QAEncoderProtectedObserve
import imbrie.QAEncoderProtectedGauge

/-! # Monitor the aligned provider at the same clocks as the physical pair -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX.PW

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ


variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y

local notation "V₀" => Local.windows Crec P L e


def shifted (F : QPRun.RuleFam) (p : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : QPRLK.RowKey'') (x y : QPT1Price.coords e → ℝ) : QUNv.TwoRun L :=
  { QARoster.pair F p γ L e r.1 x y with R1 := QUP3.provG F p γ L e n r x y }

def WindowEstimate (V : Finset (Fin L)) (ε : ℝ)
    {κ : Type} (S : Finset κ) (site : κ → ℤ) (dv : κ → ℝ) (Y Z : GState L) : Prop :=
  ∃ (W u : ℝ) (ψ : κ → Fin L → ℝ) (tb : κ → Y.st.aIdx → ℝ),
    93 ≤ u ∧ W ≤ ε ^ (93-u) ∧ (∀ c z, lengthAt (site c) z ≤ ψ c z) ∧
      ∃ e : I1RLDefs.LocIso (QUNear.UL L) Y Z, QAGauge.Monitor V W ε u S ψ dv tb e

theorem align_estimate {κ : Type} {V : Finset (Fin L)} {ε : ℝ}
    {S : Finset κ} {site : κ → ℤ} {dv : κ → ℝ} {Y Y' Z : GState L} {p : QPGauge.Phase (Config L)}
    (he : WindowEstimate V ε S site dv Y Z) (hr : QUP3.PRel p Y' Z) :
    Aligned V p ε S site dv Y Y' := by
  obtain ⟨W,u,ψ,tb,hs⟩ := he
  exact ⟨Z,W,u,ψ,tb,hr,hs⟩

def Comparison (T : QUNv.TwoRun L) (V : ℕ → Finset (Fin L)) (N : ℕ) (ε : ℝ)
    {κ : Type} (S : Finset κ) (site : κ → ℤ) (dv : κ → ℝ) : Prop :=
  ∀ j < N, WindowEstimate (V j) ε S site dv (T.rA j).Y (T.rB j).Y ∧
    WindowEstimate (V j) ε S site dv (T.zA j) (T.zB j)

local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "A₀" => QUP3.runAy F₀ p₀ γ L e r y
local notation "G₀" => QUP3.runGy F₀ p₀ γ L e n r x y (fun _ _ => false)
local notation "site₀" => (fun c : QPT1Price.coords e => Prod.fst (Subtype.val c))
local notation "d₀" => (fun c : QPT1Price.coords e => |x c - y c|)


theorem shifted_ok (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) (hy : y ∈ D₀) :
    (TG).OK J₀ := by
  have hr' := hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)
  have h := QUDRFin.legal_F3g P QUConst.qStar hγ
  have ok := QAExcess.ok_of_domain hγ hr hx hy
  have hy' := QRS5P.rowReg h hr' hy.1
  exact ⟨ok.okA,fun _ hj => (QRS4F.okRun_of_reg hy' (TG).R1 (TG).cn hj.le).1,ok.neA,
    fun _ hj => (QRS4F.okRun_of_reg hy' (TG).R1 (TG).cn hj.le).2.1,ok.nePA,
    fun _ hj => (QRS4F.okRun_of_reg hy' (TG).R1 (TG).cn hj.le).2.2⟩

theorem shifted_frames (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) (hy : y ∈ D₀) :
    ∃ Ψ : ℕ → QPGauge.Phase (Config L), ∀ j < J₀, QPD7.GRelF (Ψ j) (A₀ j) (G₀ j) := by
  have h : ∀ j, ∃ p : QPGauge.Phase (Config L), j < J₀ → QPD7.GRelF p (A₀ j) (G₀ j) := by
    intro j
    by_cases hj : j < J₀
    · obtain ⟨p,hp⟩ := gauges hs hγ hr hx hy hj
      exact ⟨p,fun _ => hp⟩
    exact ⟨QPGauge.Phase.one,fun h => (hj h).elim⟩
  exact Classical.axiomOfChoice h

omit [QRPC.Adm Crec] in
theorem shifted_estimates {S : Finset (QPT1Price.coords e)}
    (he : Comparison TG V₀ J₀ ε₀ S site₀ d₀) (hj : j < J₀)
    {Ψ : QPGauge.Phase (Config L)} (ht : QPD7.GRelF Ψ (A₀ j) (G₀ j)) :
    Aligned (V₀ j) Ψ ε₀ S site₀ d₀ ((T₀).rA j).Y ((T₀).rB j).Y ∧
    Aligned (V₀ j) Ψ ε₀ S site₀ d₀ ((T₀).zA j) ((T₀).zB j) :=
  ⟨align_estimate (he j hj).1 ht.1.1,
   align_estimate (he j hj).2 (QUP3.pass_rel p₀ (QUP3.Wy F₀ p₀ γ e y) ht.1)⟩

end Prices
end QAProtected
