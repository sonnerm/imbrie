import imbrie.QPEvents
import imbrie.QMIndep

/-! # QPIndep · the field `indep` for the run's events, unconditionally

Round QA (2026-12-07), designer DP. Design: `QP_design.md` §3, group A.

Agent M1 proved `QMIndep.indep_of_cylinders`: for every law, an event family whose members depend
only on `QMCoords.coords e` (the three coordinates of every site of `box e`) satisfies the field
`MachineReadout.indep` verbatim. `QPCyl.DepOn E (box e)` is the same notion
(`depOn_iff_dependsOnCoords`), and every `QPEvents.Ev F γ L e` has it (`QPEvents.Ev_depOn`: null,
mask, gap at its collared key, hull). Hence `indep_Ev`, **with no hypothesis**.

The keys of the box-Hamiltonian events are collared:
the gap member of `J = [lo + 1, hi]` sits at `(a, lo, hi)`, the
regular seed hulls at `Q̂_g = [min Q_g − 1, max Q_g]` (`QPEvents.regKey`). -/

set_option autoImplicit false

noncomputable section
open ImbrieModel QPEvents

namespace QPIndep

/-- `DepOn E (box e)` is M1's `DependsOnCoords E (coords e)`. -/
theorem depOn_iff_dependsOnCoords (E : Set Disorder) (e : CD.Key) :
    QPCyl.DepOn E (CD.box e) ↔ QMLaw.DependsOnCoords E (QMCoords.coords e) := by
  constructor
  · intro h ω ω' hc hm
    exact h (fun x hx => ⟨hc (x, 0) hx, hc (x, 1) hx, hc (x, 2) hx⟩) hm
  · intro h ω ω' hb hm
    refine h (fun k hk => ?_) hm
    obtain ⟨x, c⟩ := k
    obtain ⟨e0, e1, e2⟩ := hb x hk
    fin_cases c
    · exact e0
    · exact e1
    · exact e2

/-- Every member of the run's event family is local in M1's sense. -/
theorem Ev_dependsOnCoords (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) :
    QMLaw.DependsOnCoords (Ev F γ L e) (QMCoords.coords e) :=
  (depOn_iff_dependsOnCoords _ e).mp (Ev_depOn F γ L e)

/-- **The field `indep` for the run's events**, every law, every coupling, every volume. -/
theorem indep_Ev (P : DisorderLaw) (F : QPRun.RuleFam) (γ : ℝ) :
    ∀ L (S : Finset CD.Key), (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Disjoint (CD.box e) (CD.box e')) →
      law P (⋂ e ∈ S, Ev F γ L e) ≤ ∏ e ∈ S, law P (Ev F γ L e) :=
  QMIndep.indep_of_cylinders P (Ev F γ) (fun L e => Ev_dependsOnCoords F γ L e)

end QPIndep
