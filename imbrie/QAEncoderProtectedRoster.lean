import imbrie.QAEncoderProtectedEntries
import imbrie.QAEncoderProtectedLater
import imbrie.QALocalMirror

/-! # Reducing the radial estimate to entrywise motion on the selected windows -/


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
local notation "ε₀" => QPConstEx.epsOf γ

variable {x y : QPT1Price.coords e → ℝ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "V₀" => Local.windows Crec P L e
local notation "C₀" => QUGCbStmt.chg (L := L) (Prod.fst r)
local notation "U₀" => Local.need C₀ J₀ V₀

def Motion (T : QUNv.TwoRun L) (V U : ℕ → Finset (Fin L))
    (i N : ℕ) (H : Finset (Fin L)) (ε D : ℝ) : Prop :=
  ∀ ok : T.OK N, ∃ (φ : Fin L → ℝ) (Ψ : QAExcess.Frames T), Profile φ D ∧
    ∀ j, i ≤ j → ∀ hj : j < N,
      (∃ E, Ordinary T j (V j) (ε ^ 5) φ E) ∧
      (∃ E, Pending j ok hj (U j) (prior T i j ∪ H) (threshold i) (ε ^ 5) φ E Ψ)

variable {i : ℕ} {H : Finset (Fin L)} {D : ℝ}

theorem costs (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (h : Motion T₀ V₀ U₀ i J₀ H ε₀ D)
    (ok : (T₀).OK J₀) :
    ∃ (a : ∀ j, Record ((T₀).rA j).Y → ℝ) (b : ∀ j, Record ((T₀).zA j) → ℝ)
      (Ψ : QAExcess.Frames T₀), Under (a i) (2 * rate ε₀ i * D) ∧
      ∀ j, i ≤ j → ∀ hj : j < J₀,
        (∃ E, SplitBound T₀ j (V₀ j) E (a j)) ∧
        (∃ E, Upper j ok hj (threshold i) (prior T₀ i j ∪ H) (U₀ j) E Ψ (b j)) ∧
        Transfer T₀ j (a j) (b j) (a (j+1)) (rate ε₀ j * D) := by
  obtain ⟨φ,Ψ,hp,hf⟩ := h ok
  have hd := actual_decay hγ
  have inv := fun j => Local.inventory_before (k := j) hγ hr hx hy
  refine ⟨before T₀ (ε₀ ^ 5) φ i J₀ V₀,
    fun j => price (ε₀ ^ 5) φ i (V₀ j) ((T₀).zA j),Ψ,before_under hd hp inv,?_⟩
  intro j hi hj
  obtain ⟨⟨E,hE⟩,⟨F,hF⟩⟩ := hf j hi hj
  exact ⟨⟨E,ordinary_price hγ hr hx hy hi hj hE⟩,⟨F,pending_price hs hγ hr hx hj ok hp hF⟩,
    transfer hd hp hj (grades_here hγ) (Local.nested hj) inv (Local.inventory_after hγ hr hx hy hj)⟩

theorem high (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (h : Motion T₀ V₀ U₀ (k+1) J₀ H ε₀ D) :
    HighBudget T₀ V₀ U₀ (k+1) J₀ H ε₀ D := by
  intro ok
  have hc := costs hs hγ hr hx hy h ok
  rw [threshold,ite_eq_right (Nat.succ_ne_zero k)] at hc
  exact hc

theorem all (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (h : Motion T₀ V₀ U₀ 0 J₀ H ε₀ D) :
    RunBudget T₀ V₀ U₀ 0 J₀ ε₀ D := by
  intro ok
  obtain ⟨a,b,Ψ,hb,hc⟩ := costs hs hγ hr hx hy h ok
  refine ⟨a,b,Ψ,hb,fun j hi hj => ?_⟩
  obtain ⟨ho,⟨E,hE⟩,ht⟩ := hc j hi hj
  exact ⟨ho,⟨E,Reorder.refl _,fun ν hν q hq => ((hE ν hν).2 q hq).2 (Nat.zero_le _)⟩,ht⟩

end Prices
end QAProtected
