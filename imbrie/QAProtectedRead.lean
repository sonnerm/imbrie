import imbrie.QAProtectedRun
import imbrie.QAExcessRow
import imbrie.QAPromote
import imbrie.QASelect

/-! # A protected diagonal cancels between a birth gap and the final row -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.RS

namespace QAProtected
variable {L : ℕ} {D : Op L} {A : ℝ}

theorem read (X Y : State L) (u v : Config L) (h : ‖Y.D - X.D - D‖ ≤ A) :
    |(QABalance.energy Y u v - QABalance.energy X u v) - ((D u u).re - (D v v).re)| ≤ 2 * A := by
  let M := Y.D - X.D - D
  have he : (QABalance.energy Y u v - QABalance.energy X u v) - ((D u u).re - (D v v).re) =
      (M u u).re - (M v v).re := by
    simp only [M, QABalance.energy, Matrix.sub_apply, Complex.sub_re, Weak.eref]
    ring
  rw [he, two_mul]
  exact (abs_sub _ _).trans (add_le_add ((QUP4Mat.re_diag_le M u).trans h)
    ((QUP4Mat.re_diag_le M v).trans h))

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {x y : QPT1Price.coords e → ℝ} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e

theorem safe (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) (hy : y ∈ D₀)
    {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)} (h : QAChoose.Selected J₀ r k τ) :
    Safe T₀ (clip L (I1VCompose.tS τ)) (k+1) J₀ := by
  have ok := QAExcess.ok_of_domain hγ hr hx hy
  have hi : Nonempty (I1RLDefs.LocIso (QUNear.UL L) ((T₀).rA 0).Y ((T₀).rB 0).Y) :=
    QRS4C.frzTwo_start F₀ p₀ γ L e r.1 (fun _ _ => false) (fun _ => 1) x y
  have hl := QFEtAuditR6.locRun_dStar hs hγ hr
  refine ⟨hi, fun _ _ => rfl, ?_, fun j hj υ => QAExcess.physical F₀ p₀ γ L e r x rfl (hl x hx) hj υ,
    ?_, QAExcess.actual_diag F₀ p₀ γ e r.1 x y (hl y hy)⟩
  · intro j hj hJ υ
    exact I1UBirth.disjoint_clip (h.last j hj hJ _ (List.get_mem _ υ.1))
  · intro j hj υ
    rw [← QAExcess.reg_eq ok hi hj.le]
    exact QAExcess.physical F₀ p₀ γ L e r y rfl (hl y hy) hj υ

end QAProtected

