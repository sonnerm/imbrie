import imbrie.I1MPass

/-! # Residual support without diagonal positive atoms or tables

The principal and every shell lie inside the first layer. Each
positive atom meeting this layer is in the second layer. A table acts
inside one cell, so it either meets the first layer in its own cell or
commutes with the shell. Only the surviving bare atoms need the
entrywise commutation argument.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX I1MPass
namespace QAGauge
variable {L : ℕ}

structure SupportND (X : State L) : Prop where
  ord : ∀ i, MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op ∧
    X.part.IsBooking (X.ord.entry i).book
  pend : ∀ q, MFI.SupportedOn (X.part.phys (X.pend.entry q).base) (X.pend.entry q).op ∧
    X.part.IsBooking (X.pend.entry q).base
  pos : ∀ j, (X.atom j).IsPos → MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op ∧
    X.part.IsBooking (X.atom j).book
  bare : ∀ j src, (X.atom j).kind = .bare src → MFI.SupportedOn (bareSites src) (X.atom j).op ∧
    bareSites src ⊆ X.part.phys (X.atom j).book
  table : ∀ j, (X.atom j).IsTable → ∃ c, MFI.SupportedOn (X.part.cell c) (X.atom j).op
  j5o : ∀ j src i, (X.atom j).kind = .bare src →
    ¬ bareSites src ⊆ X.part.phys (X.ord.entry i).book → Commute (X.atom j).op (X.ord.entry i).op
  j5p : ∀ j src q, (X.atom j).kind = .bare src →
    ¬ bareSites src ⊆ X.part.phys (X.pend.entry q).base → Commute (X.atom j).op (X.pend.entry q).op

  diag : ∀ j src, (X.atom j).kind = .bare src → (X.atom j).op.IsDiag
  commute : ∀ j src, (X.atom j).kind = .bare src → ∀ a, Commute (X.atom j).op (X.atom a).op

variable {X : State L}

theorem SupportND.of_sInv (h : SInv X) : SupportND X :=
  ⟨h.ord,h.pend,h.pos,h.bare,h.table,h.j5o,h.j5p, fun j _ _ => h.diag j,
    fun j _ _ a => WeakB.commute_diag (h.diag j) (h.diag a)⟩

end QAGauge
