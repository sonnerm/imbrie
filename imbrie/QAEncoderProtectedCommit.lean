import imbrie.QAEncoderProtectedRotated
import imbrie.QAGaugeGateBudget

/-! # A pair of monitors through the canonical diagonalization step -/


set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX

namespace QAProtected


namespace Prices
open QAGauge.Triangle
variable {L N j : ℕ} {T : QUNv.TwoRun L} {U K : Finset (Fin L)} {W ε : ℝ}
  {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {A u : ℕ → ℝ}

structure StrongInputs (T : QUNv.TwoRun L) (j : ℕ) (K U : Finset (Fin L)) : Prop where
  zeroMode : T.cnj j = fun _ => false
  sub : K ⊆ U
  shape : Shapes (T.zA j) j
  frozen : Watch T (j+1) j K
  herm : I1WHerm.HermSt (T.zA j).st
  herm' : I1WHerm.HermSt (T.zB j).st
  ca : ∀ ν, QRRA.TabIsCanon T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) ν
  cb : ∀ ν, QRRA.TabIsCanon T.W'.P (T.zB j) (T.reg j) (T.bs j) (T.tB j) ν
  finite : QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)
  inside : QAGauge.AssignedIn T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (fun _ => false) K U
  p2 : PW.P2 (T.zA j)
  bb : QULe.PendBB (T.zA j).st

abbrev committed (T : QUNv.TwoRun L) (j : ℕ) {N : ℕ} (ok : T.OK N) (hj : j < N)
    (E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j)) :=
  QUNear.stepIsoU T.hm E (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) (T.tB j)
    (T.cnj j)

def AfterCommit (T : QUNv.TwoRun L) (j : ℕ) {N : ℕ} (ok : T.OK N) (hj : j < N)
    (K : Finset (Fin L)) (A u : ℕ → ℝ) (ε : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) (E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j)) : Prop :=
  QAGauge.Monitor K (A (j+1)) ε (u (j+1)) S φ dv
    (QFEcFrz.ledgNext T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j)
      (A (j+1)) ε (u (j+1)) φ (QFEcFrz.stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j))
      ((QAGauge.rateLedger T A u ε φ).z j)) (committed T j ok hj E)

theorem StrongInputs.commit {E : I1RLDefs.LocIso (QUNear.UL L) (T.zA j) (T.zB j)} (g : StrongInputs T j K U) (ok : T.OK N) (hj : j < N)
    (hε : 0 < ε) (he : ε ≤ 1) (hd : ∀ c, 0 ≤ dv c) (hu : 0 ≤ u (j+1))
    (hW : 0 ≤ W) (hA : 0 ≤ A (j+1)) (h : W + toll j * A (j+1) ≤ A (j+1))
    (hm : QAGauge.Monitor U W ε (u (j+1)) S φ dv ((QAGauge.rateLedger T A u ε φ).z j) E)
    (hb : QAGauge.Major U (T.zA j) T.W.P.Γ)
    (hp : QAGauge.Monitor U (A (j+1)) ε (u (j+1)) S φ dv ((QAGauge.rateLedger T A u ε φ).z j) E →
      ∀ {D : Finset (Fin L)} {M M' : Op L} {s : Fin L} {m : ℕ} {w : ℝ}, Shape D M s m →
        QPConstEx.aT (j+1) ≤ m → D ⊆ K → ‖M‖ ≤ |w| * T.W.P.Γ ^ m →
        swung (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).Tall
          (QUO2aRun.stepDataT T.W'.P (T.zB j) (T.reg j) (T.bs j) (T.tB j)).Tall M M' ≤ ‖M' - M‖ +
          QAGauge.pay (toll j * A (j+1)) ε (u (j+1)) S φ dv w m s) :
    AfterCommit T j ok hj K A u ε S φ dv E := by
  have hδ : 0 ≤ toll j * A (j+1) := mul_nonneg (by unfold toll; positivity) hA
  have hm' : QAGauge.Monitor U (A (j+1)) ε (u (j+1)) S φ dv ((QAGauge.rateLedger T A u ε φ).z j) E :=
    hm.transfer hW ((le_add_of_nonneg_right hδ).trans h) hε he le_rfl hd (fun _ _ => le_rfl)
  have hv := rotated (T := T) (j := j) (ok.nePA j hj) (ok.nePB j hj) g.sub g.shape
    g.frozen hW hδ h hε he hd hm hb (hp hm')
  unfold AfterCommit committed
  rw [g.zeroMode]
  exact monitor_strong (T.reg j) (T.bs j) (T.tA j) (T.tB j) (ok.nePA j hj) (ok.nePB j hj)
    T.hm hA hε.le he hu hd g.herm g.herm' g.ca g.cb g.finite g.sub g.inside g.p2 g.bb hm' hv

end Prices
end QAProtected
