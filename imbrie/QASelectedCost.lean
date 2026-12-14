import imbrie.QASelectedSplit
import imbrie.QAProtectedTwoSides
import imbrie.QAProtectedRead

/-! # Reducing the initial core error to two local comparisons -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "Y₀" => QAMultiCore.middle r τ
local notation "w₀" => QPRLT1.labL (Prod.snd (Prod.snd (Prod.snd (Prod.fst r))))

variable {x y : QPT1Price.coords e → ℝ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "S₀" => stable T₀ (k+1) J₀ w₀ Y₀
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

def Exterior (T : QUNv.TwoRun L) (B : PP.Iv) (k : ℕ) : Prop :=
  ((leftSide L B k).Nonempty → QLRun.LocEq (leftSide L B k) (T.rA (k+1)).Y (T.rB (k+1)).Y) ∧
  ((rightSide L B k).Nonempty → QLRun.LocEq (rightSide L B k) (T.rA (k+1)).Y (T.rB (k+1)).Y)

theorem start_protected (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (h : QAChoose.Selected J₀ r k τ)
    (he : Exterior T₀ (I1OpStep.tB τ) k) : ∃ D, At T₀ (k+1) S₀ D 0 := by
  have hl := QFEtAuditR6.locRun_dStar hs hγ hr
  have hsf := (safe hs hγ hr hx hy h).maximal w₀ Y₀
  have hd : QLPass.AllDiam (617 * QPConstEx.aT (k+2)) ((T₀).rA (k+1)).Y := by
    change QLPass.AllDiam _ (QUO2aRun.runR F₀ p₀ γ L e r.1 (QUO2aRun.ownAt F₀ γ L e x)
      (fun _ _ => false) x (k+1)).Y
    rw [QUO2aRun.runR_own]
    exact row_diam hγ hr x (k+1)
  exact at_zero (QAExcess.ok_of_domain hγ hr hx hy) hsf h.lt
    (physical_run F₀ p₀ γ e r.1 x (hl x hx) (k+1) h.lt)
    (physical_run F₀ p₀ γ e r.1 y (hl y hy) (k+1) h.lt)
    he.1 he.2 (split_side hd (fun _ hz => buffer_stable P h (register hγ hr) hz))

end QAProtected
