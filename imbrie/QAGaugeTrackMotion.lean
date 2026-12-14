import imbrie.QAGaugeTrack

/-! # Propagation of the shifted table cost

The tracked atoms are bare or tables. Their correspondence is
unchanged when a new positive cohort is attached. At a strong step
an eligible table can draw on the cost of these atoms and the motion
of assigned positives and pending records.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.PW
namespace QAGauge.Track
variable {L : ℕ} {Z : GState L} {P : PX.Params}

def NonPos (a : Track Z) : Prop := ∀ j, a.pick j → ¬ (Z.st.atom j).IsPos

theorem pass_nonPos (a : Track Z) (ha : a.NonPos) (π : I1WPass.Prim Z.st)
    (lng : Z.st.ord.idx → Prop) : (a.pass (P := P) π lng).NonPos := by
  rintro (j|i) h
  · exact ha j h
  · exact False.elim h

theorem next_nonPos (g : GData Z) (cn : g.tIdx → Bool) (b : g.tIdx → Prop)
    (a : Track Z) (ha : a.NonPos) : (a.next g cn b).NonPos := by
  rintro (j|τ) h
  · exact ha j.1 h
  · rintro ⟨p,s,α,I,hk⟩
    have hkind : ((QUO2aRun.outR g cn).st.atom (.inr τ)).kind = .table (g.tCore τ) (g.rho τ) := by
      show (cond (cn τ)
        (⟨QUO2aRun.canonTab (g.tCore τ) (g.Atab τ), .table (g.tCore τ) (g.rho τ), {g.tCell τ}⟩ : PX.Atom L g.part.n)
        (g.toStrongData.out.atom (.inr τ))).kind = _
      cases cn τ <;> rfl
    cases hkind.symm.trans hk

structure Fits (a : Track Z) (g : GData Z) (b : g.tIdx → Prop) : Prop where
  assigned : ∀ τ, b τ → ∀ i ∈ assignedTo g τ, a.pick i ∨ (Z.st.atom i).IsPos
  off : ∀ τ, b τ → ∀ σ, MFI.SupportedOn (g.tCore σ)ᶜ (shiftOp (∑ i ∈ assignedTo g τ, a.piece i))

end QAGauge.Track
