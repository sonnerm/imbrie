import imbrie.QUCoreStep

/-!
# Diagonal energy differences and strong-step charges

Defines the diagonal energy difference `energy`, its sum expansion
`sum_energy`, the per-table strong-step `charge`, and the clock-indexed
readout `atClock`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW

namespace QABalance
variable {L : ℕ}

def energy (X : State L) (u v : Config L) : ℝ := Weak.eref X u - Weak.eref X v

theorem sum_energy (X : State L) (u v : Config L) :
    energy X u v = ∑ j, QUCore.dd (X.atom j).op u v := by
  unfold energy
  rw [PN.eref_eq_sum, PN.eref_eq_sum, ← Finset.sum_sub_distrib]
  rfl

section Strong
variable {Z : GState L}

def charge (g : GData Z) (cn : g.tIdx → Bool) (u v : Config L) (t : g.tIdx) : ℝ :=
  QUCore.dd (QUO2aRun.outAtom g cn (.inr t)).op u v -
    ∑ i ∈ Finset.univ.filter (fun i => g.asgA i = some t), QUCore.dd (Z.inter.st.atom i).op u v

end Strong

section History
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (e : CD.Key) (r : QPT1Price.RowKey)
  (R : QUO2aRun.Prov L) (cn : QUO2aRun.TabMode) (x : QPT1Price.coords e → ℝ)

def atClock (j : ℕ) : ℝ :=
  energy (QUO2aRun.runR F par' γ L e r R cn x j).Y.st (QPRLT1.labL r.2.2.1) (QPRLT1.labL r.2.2.2)

end History
end QABalance
