import imbrie.QABalance
import imbrie.QFEtOff

/-!
# Centered packets for the strong-step correction

Use the diagonal energy of the removed atoms as a scalar shift in each
label's slice, and express the strong-step charge via the centered packet.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX.PW PX.RS QABalance

namespace QACentered
variable {L : ℕ}

structure Packet (L : ℕ) where
  A : Op L
  removed : Config L → ℝ

namespace Packet
variable (B : Finset (Fin L)) (p : Packet L) (u : Config L)

def value : ℝ := QUGaugeBorel.eig (BHFibers.slice B p.A (BHFibers.labels B u).2)
  (BHFibers.labels B u).1 - p.removed u

end Packet

section Data
variable {Z : GState L} (g : GData Z) (t : g.tIdx)

def packet : Packet L where
  A := g.Atab t
  removed u := ∑ i ∈ Finset.univ.filter (fun i => g.asgA i = some t),
    (((Z.inter.st.atom i).op) u u).re

theorem charge_eq (B : Finset (Fin L))
    (hc : (QUO2aRun.outAtom g (fun _ => false) (.inr t)).op = QUO2aRun.canonTab B (g.Atab t))
    (u v : Config L) :
    charge g (fun _ => false) u v t =
      Packet.value B (packet g t) u - Packet.value B (packet g t) v := by
  unfold charge
  rw [hc, QUCore.dd_canonTab, QUCore.tabΛ_eq_eig]
  unfold QUCore.dd
  rw [Finset.sum_sub_distrib]
  unfold Packet.value
  exact sub_sub_sub_comm _ _ _ _

end Data

section Row
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (e : CD.Key) (r : QPRLK.RowKey'')
  {k : ℕ} (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)) (x : QPT1Price.coords e → ℝ)

def data : Packet L :=
  packet (QUCore.gC F par' γ L e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x k) τ

theorem actual (hD : F.D L = QPDFull.Dfull L)
    (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) x) (hk : k < QPT1Price.jOf F.par e) :
    (data F par' γ e r τ x).A.IsHermitian ∧
    charge (QUCore.gC F par' γ L e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x k)
      (fun _ => false) (QPRLT1.labL r.1.2.2.1) (QPRLT1.labL r.1.2.2.2) τ =
      Packet.value (clip L (I1OpStep.tB τ)) (data F par' γ e r τ x) (QPRLT1.labL r.1.2.2.1) -
      Packet.value (clip L (I1OpStep.tB τ)) (data F par' γ e r τ x) (QPRLT1.labL r.1.2.2.2) := by
  have hl := (QPD7.own_supp_loc F par' γ L e r x h hk).2.2.1
  have hs := QRRA.own_sep_loc F par' γ L e r x h hk
  have hh := QFEtOff.hermZ F par' γ L e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x k
  constructor
  · change ((I1OpStep.stepData (F.Pr γ (QPRLT1.ofBox e x)) (F.D L) (QUP3.ZAy F par' γ L e r x k)
      (QPD7.Rj F par' γ L e r x k) (QUP3.bsj r k)).Atab τ).IsHermitian
    erw [I1VFrame.Atab_eq _ (F.D L) _ _ _ hs τ]
    exact I1VFrame.birthOp_herm _ _ hh _ _
  · exact charge_eq _ _ _ (QRRA.ftab_canon (F.Pr γ (QPRLT1.ofBox e x)) (QUP3.ZAy F par' γ L e r x k)
      (QPD7.Rj F par' γ L e r x k) (QUP3.bsj r k) (F.D L) hD hh hl hs τ) _ _

end Row
end QACentered
