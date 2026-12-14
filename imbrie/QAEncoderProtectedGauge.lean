import imbrie.QALocalRegion
import imbrie.QPD7Loc
import imbrie.QUP3Gauge

/-! # Aligned frames exist on the regularized radial rows -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX.RS QUP3 QPD7

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}

theorem slices {F : QPRun.RuleFam} {p : I1FRun.Params} {r : QPT1Price.RowKey} {b : QUO2aRun.Trip}
    (h : MFI.SupportedOn (clip L b.2.2) (QUO2b.Kb F p γ L e r j b x)) :
    QUO2b.SlicesOnGuard F p γ L e r j b x := by
  intro v
  refine ⟨fun i => v ⟨i.1,(Finset.mem_sdiff.mp i.2).2⟩,?_⟩
  unfold QUDRBirth.birthSlice
  apply PX.RS.slice_congr h
  intro i hi
  rw [I1WRun.ctxOut,dite_eq_left (Finset.mem_sdiff.mpr ⟨hi,i.2⟩)]

theorem inside_guard (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hj : j < J₀) (ν : I1OpStep.TIx L (bsj r j)) :
    let b := (bsj r j).get ν.1
    MFI.SupportedOn (clip L b.2.2) (QUO2b.Kb F₀ p₀ γ L e r.1 j b x) := by
  intro b
  have hl := QFEtAuditR6.locRun_dStar hs hγ hr x hx
  have ht := ((own_supp_loc F₀ p₀ γ L e r x hl hj).2.2.1 ν).2
  have he : (I1OpStep.sPart L (Rj F₀ p₀ γ L e r x j)).cell
      (I1OpStep.sCell (Rj F₀ p₀ γ L e r x j) (bsj r j) ν) =
      clip L (I1VCompose.tS ν) := (Local.region (y := x) hs hγ hr hx).cell j hj ν
  rw [he,ZAy_eq] at ht
  exact ht

theorem clock (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hj : j < J₀) :
    ClockOwn F₀ p₀ γ L e r x (fun _ _ => false) j := by
  exact clockOwn_of_loc F₀ p₀ γ L e r x _ (QFEtAuditR6.locRun_dStar hs hγ hr x hx) hj
    (simpleTested_of F₀ p₀ γ L e n r x hx.1 (F3_eps_nonnegg (Crec := Crec) P QUConst.qStar γ)
      j fun ν _ => slices (inside_guard hs hγ hr hx hj ν))
    (tabCanon_false F₀ p₀ γ L e r x j)

local notation "A₀" => runAy F₀ p₀ γ L e r y
local notation "G₀" => runGy F₀ p₀ γ L e n r x y (fun _ _ => false)

theorem from_clocks (F : QPRun.RuleFam) (p : I1FRun.Params)
    (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : QPRLK.RowKey'') (x y : QPT1Price.coords e → ℝ)
    (hD : F.D L = QPDFull.Dfull L)
    (h : ∀ m < QPT1Price.jOf F.par e, ClockLoc F p γ L e r x y (fun _ _ => false) m)
    (hj : j < QPT1Price.jOf F.par e) :
    ∃ Ψ : QPGauge.Phase (Config L), GRelF Ψ (runAy F p γ L e r y j)
      (runGy F p γ L e n r x y (fun _ _ => false) j) := by
  have h0 : I1VFrame.FA (Y0y F p γ L e r y).st := (h 0 (Nat.zero_lt_of_lt hj)).fa
  exact run_relF p (Wy F p γ e y) (QUO2aRun.ownAt F γ L e y)
    (provG F p γ L e n r x y) (fun _ _ => false) (QPRLT1.ofBox e y) 0
    (Y0y F p γ L e r y) I1Geom.reg0 (QPRLT1.decH r.1.1) (QPT1Price.jOf F.par e) h0
    (fun m hm => stepHypF_row F p γ L e n r x y (fun _ _ => false) hD m (h m hm))
    j hj.le

theorem gauges (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀) :
    ∃ Ψ : QPGauge.Phase (Config L), GRelF Ψ (A₀ j) (G₀ j) := by
  exact from_clocks F₀ p₀ γ L e n r x y rfl
    (fun m hm => clockLoc_of_own F₀ p₀ γ L e r y _ x m
      (clock hs hγ hr hx hm) (clock hs hγ hr hy hm)) hj

end Prices
end QAProtected
