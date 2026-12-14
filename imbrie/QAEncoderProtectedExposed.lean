import imbrie.QAEncoderProtectedTransport
import imbrie.QAEncoderProtectedInter
import imbrie.QAEncoderProtectedDomains
import imbrie.QAEncoderProtectedSides
import imbrie.QASelectedCost

/-! # Exact transport for all the old stock assigned to later births -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS

namespace QAProtected

def Side {L : ℕ} (B : PP.Iv) (k : ℕ) (V : Finset (Fin L)) : Prop :=
  V ⊆ leftSide L B k ∨ V ⊆ rightSide L B k

theorem Side.mono {L : ℕ} {B : PP.Iv} {k : ℕ} {K V : Finset (Fin L)}
    (hs : Side B k K) (h : V ⊆ K) : Side B k V :=
  hs.imp (h.trans ·) (h.trans ·)

theorem sides_disjoint {L : ℕ} (B : PP.Iv) (k : ℕ) :
    Disjoint (leftSide L B k) (rightSide L B k) := by
  refine Finset.disjoint_left.mpr fun i hi hi' => ?_
  have := (Finset.mem_filter.mp hi).2
  have := (Finset.mem_filter.mp hi').2
  have := B.le
  omega


variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r


variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y


theorem first_frame (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (he : Exterior T₀ (I1OpStep.tB τ) k)
    (E : I1RLDefs.LocIso (QUNear.UL L) ((T₀).rA (k+1)).Y ((T₀).rB (k+1)).Y) :
    ∃ f, Transport (QPConstEx.aT (k+1)) (Side (I1OpStep.tB τ) k) E f (changeFrame T₀ (k+1) (k+1)) := by
  let P₁ := (T₀).W.P
  let P₂ := (T₀).W'.P
  have ha := pend_in_base (Z := ((T₀).rA (k+1)).Y) P₁ ((T₀).πA (k+1)) (inter_here hγ hr x (k+1))
  have hb := pend_in_base (Z := ((T₀).rB (k+1)).Y) P₂ ((T₀).πB (k+1)) (inter_here hγ hr y (k+1))
  obtain ⟨f,hf,h⟩ := Reorder.two_sides E (fun q => (ha q).1) (fun q => (hb q).1)
    (QPConstEx.aT (k+1)) (sides_disjoint _ _) he.1 he.2
  refine ⟨f,hf,?_⟩
  intro q hq hd
  rw [changeFrame_start, QPGauge.cj_one_left]
  exact h q.1 (hd.mono (ha q.1).2) hq

theorem moving_later (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (h : QAChoose.Selected J₀ r k τ) (he : Exterior T₀ (I1OpStep.tB τ) k)
    (hj : k+1 ≤ j) (hJ : j < J₀) : MovingPass T₀ (Side (I1OpStep.tB τ) k) (k+1) j := by
  have ok := QAExcess.ok_of_domain hγ hr hx hy
  have hi : Nonempty (I1RLDefs.LocIso (QUNear.UL L) ((T₀).rA 0).Y ((T₀).rB 0).Y) :=
    QRS4C.frzTwo_start F₀ p₀ γ L e r.1 (fun _ _ => false) (fun _ => 1) x y
  obtain ⟨e0⟩ := hi
  obtain ⟨E, _, _⟩ := QUNv.TwoRun.run_inv ok (fun _ {_ _} _ => True) (fun _ {_ _} _ => True)
    e0 trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (k+1) h.lt
  exact transport_run ok ⟨e0⟩ (grades_here hγ) (fun _ _ hsub hs => hs.mono hsub)
    ⟨E,first_frame hγ hr he E⟩ hj hJ

theorem exposed_later (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (h : QAChoose.Selected J₀ r k τ) (hj : k+1 ≤ j) (hJ : j < J₀)
    (ν : I1OpStep.TIx L ((T₀).bs j)) (q : ((T₀).zA j).st.pend.idx)
    (hq : q ∈ QFEcFrz.stockC (T₀).W.P ((T₀).zA j) ((T₀).reg j) ((T₀).bs j) ((T₀).tA j) ν) :
    Side (I1OpStep.tB τ) k (((T₀).zA j).st.part.phys (((T₀).zA j).st.pend.entry q).base) := by
  have hd : Side (I1OpStep.tB τ) k (clip L (I1OpStep.tB ν)) :=
    future_side h (register hγ hr) hj hJ ν
  exact hd.mono (stock_inside (T := T₀) (inside_here hs hγ hr hx hJ)
    (QAExcess.pair_finite (QUDRFin.legal_F3g P QUConst.qStar hγ) x y j) hq)

end QAProtected
