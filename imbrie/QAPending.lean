import imbrie.QARoster
import imbrie.QFEcFrz
import imbrie.QFEcFrzAsg

/-! # The pending sum only charges finitely many matched records once -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QFEcFrz

namespace QAExcess
variable {L : ℕ}

section Fibre
variable {Z : GState L} {P : PX.Params}
  (R : PP.Reg) (bs : List QUO2aRun.Trip) (tr : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ)
local notation "G" => QUO2aRun.stepDataT P Z R bs tr

theorem mem_stock (hf : AsgFin P Z R bs tr) (τ : I1OpStep.TIx L bs) (q : Z.st.pend.idx) :
    q ∈ stockC P Z R bs tr τ ↔ (G).asgQ q = some τ := by
  unfold stockC
  rw [dite_eq_left (hf τ)]
  exact Set.Finite.mem_toFinset _

theorem disjoint_stock (hf : AsgFin P Z R bs tr) {τ υ : I1OpStep.TIx L bs} (h : τ ≠ υ) :
    Disjoint (stockC P Z R bs tr τ) (stockC P Z R bs tr υ) := by
  refine Finset.disjoint_left.mpr fun q hq hq' => h (Option.some.inj ?_)
  exact ((mem_stock R bs tr hf τ q).mp hq).symm.trans ((mem_stock R bs tr hf υ q).mp hq')

theorem fibre_sum (hf : AsgFin P Z R bs tr) (τ : I1OpStep.TIx L bs) (a : Z.st.pend.idx → Op L) :
    (∑' q, if (G).asgQ q = some τ then a q else 0) = ∑ q ∈ stockC P Z R bs tr τ, a q := by
  have h : (∑' q, if (G).asgQ q = some τ then a q else 0) =
      ∑ q ∈ stockC P Z R bs tr τ, if (G).asgQ q = some τ then a q else 0 :=
    tsum_eq_sum fun q hq => ite_eq_right (mt (mem_stock R bs tr hf τ q).mpr hq)
  exact h.trans (Finset.sum_congr rfl fun q hq => ite_eq_left ((mem_stock R bs tr hf τ q).mp hq))

end Fibre

theorem pair_finite {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : QPT1Price.RowKey}
    {C θ β : ℝ} {K : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K)
    (x y : QPT1Price.coords e → ℝ) (j : ℕ) :
    let T := QARoster.pair F par' γ L e r x y
    AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) := by
  intro T
  exact QFEcFrzAsg.asgFin_of_pendGF T j
    (ImbrieClosure.LowGradePending.pendGF_provider_pass (F.D L) par'
      (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) (QPRLT1.ofBox e x) 0 I1Geom.reg0
      rfl (QPRLT1.decH_sorted r.1) (PX.SJ.withRq_valid F.bp (F.P γ) (QPRLT1.ofBox e x) 0 hL.valid)
      (QULh.minv_start hL (QPRLT1.ofBox e x) (QPRLT1.maskL e r) (QPRLT1.ofBox e x) 0 (F.plus L)).pendGF j)

end QAExcess

