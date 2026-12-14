import imbrie.RecordStageReference
import imbrie.ScaleRunReset

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.RecordStage.Principal
variable {L : ℕ}

def keep (p : Principal L) (l r : ℕ) (i : Fin L) :=
  p.inner.lo-l ≤ p.o+i.val ∧ p.o+i.val ≤ p.inner.hi+r

/-- Resetting exterior tensor factors fixes the numerator. -/
def ResetLocal (p : Principal L) (ω : Disorder) := ∀ l r,
  ScaleRun.resetMatrix (p.keep l r) (p.O.expr ω) = p.O.expr ω

private theorem nested (p : Principal L) (l r i j : ℕ) (s : Config L) (hl : l ≤ i) (hr : r ≤ j) :
    p.labels l r (p.labels i j s) = p.labels l r s ∧
      p.labels i j (p.labels l r s) = p.labels l r s := by
  constructor <;> funext k <;> unfold labels ScaleRun.plusReset <;>
    split_ifs <;> first | rfl | omega

private theorem outer_gap (p : Principal L) (ω : Disorder) (s t : Config L) (l r : ℕ)
    (hl : l ≤ p.leftDist) (hr : r ≤ p.rightDist) :
    p.energyGap ω (p.labels l r s) (p.labels l r t) p.leftDist p.rightDist = p.energyGap ω s t l r := by
  simp only [energyGap,bare,gap,(p.nested 0 0 l r s (by omega) (by omega)).1,
    (p.nested 0 0 l r t (by omega) (by omega)).1,(p.nested l r _ _ s hl hr).2,
    (p.nested l r _ _ t hl hr).2]

theorem physical_context (p : Principal L) (ω : Disorder) (ports : p.Ports ω)
    (localW : p.ResetLocal ω) (l r : ℕ) (hl : l ≤ p.leftDist) (hr : r ≤ p.rightDist) (s t : Config L) :
    ScaleRun.resetMatrix (p.keep l r) (p.whole ω) s t =
      (p.f ω (p.energyGap ω s t l r) : ℂ) * p.O.expr ω s t := by
  have numerator := congrFun (congrFun (localW l r) s) t
  unfold ScaleRun.resetMatrix at numerator ⊢
  by_cases same : ∀ i, ¬p.keep l r i → s i = t i
  · rw [ite_eq_left same] at numerator ⊢
    change p.O.expr ω (p.labels l r s) (p.labels l r t) = p.O.expr ω s t at numerator
    let a := p.labels l r s
    let b := p.labels l r t
    change (p.f ω (((p.reference ω) a a).re-((p.reference ω) b b).re) : ℂ) *
      p.O.expr ω a b = _
    change p.O.expr ω a b = _ at numerator
    rw [numerator]
    by_cases hz : p.O.expr ω s t = 0
    · simp [hz]
    · have gaps := ports.correct a b (numerator.trans_ne hz)
      rw [p.outer_gap ω s t l r hl hr] at gaps
      rw [gaps]
  · rw [ite_eq_right same] at numerator ⊢
    simp [← numerator]

end ImbrieModel.RecordStage.Principal
