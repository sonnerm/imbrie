import imbrie.QAEncoderProtectedZone

/-! # Earlier assignments confined to a present Type I window -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "V₀" => Local.windows Crec P L e
local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀

omit [QRPC.Adm Crec] in
theorem nested_before (hj : j ≤ J₀) (hk : k < j) : Z₀ j ⊆ V₀ k := by
  have hu : Z₀ j ⊆ Z₀ (k+1) := by
    have h : ∀ m, k+1 ≤ m → m ≤ J₀ → Z₀ m ⊆ Z₀ (k+1) := by
      intro m hm
      induction m,hm using Nat.le_induction with
      | base => exact fun _ => Finset.Subset.refl _
      | succ m _ ih => exact fun h => (zone_next h).trans ((zone_current h).trans (ih (by omega)))
    exact h j hk hj
  exact hu.trans (zone_next (hk.trans_le hj))

theorem floors_before (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) (hj : j ≤ J₀)
    {U : Finset (Fin L)} (hu : U ⊆ Z₀ j) : QAGauge.LocalFloor TG U j := by
  intro m hm τ hτ
  have hk := hm.trans_le hj
  have hz := Local.table_zone hs hγ hr hx y hk τ
  have hc := hz.symm.subset.trans ((show I1RLDefs.aSupp ((TG).rA (m+1)).Y (.inr τ) ⊆ U from hτ).trans
    (hu.trans (nested_before hj hm)))
  have h := Local.region (y := y) hs hγ hr hx
  exact QAGauge.floorAt (TG).W.P ((TG).zA m) ((TG).reg m) ((TG).bs m) ((TG).tA m)
    ((TG).cnj m) τ (h.cell m hk τ) (Local.table_inside hγ hr x y hk τ hc)

end Prices
end QAProtected
