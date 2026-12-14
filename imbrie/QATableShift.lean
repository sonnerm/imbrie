import imbrie.QAExterior
import imbrie.QPGaugeAlg
import imbrie.QUO2aRun
import imbrie.QCTab
import imbrie.QUNvStep
import imbrie.QUP3Gauge

/-!
# Following an exterior diagonal contribution through a table

A common exterior field may already have entered the sum of the
assigned tables. The new ordered table inherits it with exactly the
same coefficient. In particular, replacing one table by another does
not increase the norm of the residual after subtracting this field.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel.BHFibers QPGauge QUO2aRun QAExterior

namespace QATableShift
variable {L : ℕ} {B : Finset (Fin L)} {D A A' : Op L}

structure Exterior (B : Finset (Fin L)) (D : Op L) : Prop where
  diag : D.IsDiag
  herm : D.IsHermitian
  scalar : ∀ u, centered B u D = 0

theorem of_support {S : Finset (Fin L)} (h : MFI.SupportedOn S D) (hd : Disjoint S B)
    (ha : D.IsDiag) (hh : D.IsHermitian) : Exterior B D :=
  ⟨ha, hh, fun u => exterior B u hh h hd⟩

theorem Exterior.shift (he : Exterior B D) (ha : A.IsHermitian) :
    canonTab B (A + D) = canonTab B A + D := by
  ext u v : 1
  by_cases huv : u = v
  · subst v
    have h := sub_eq_zero.mp (he.scalar u)
    let e := (labels B u).2
    have h₁ : (slice B A e).IsHermitian := ha.submatrix _
    have h₂ : (slice B (A + D) e).IsHermitian := (ha.add he.herm).submatrix _
    have hw := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le h₂ h₁ (D u u).re (labels B u).1
    have hs : slice B (A + D) e - slice B A e - ((D u u).re : ℂ) • 1 = 0 := by
      rw [← QUO2b.slice_sub, add_sub_cancel_left, h, sub_self]
    rw [hs, norm_zero] at hw
    have heig := sub_eq_iff_eq_add.mp (sub_eq_zero.mp (abs_nonpos_iff.mp hw))
    rw [Matrix.add_apply, QCTab.canonTab_diag, QCTab.canonTab_diag,
      QUGaugeBorel.eig_of h₂, QUGaugeBorel.eig_of h₁, heig, Complex.ofReal_add,
      Complex.conj_eq_iff_re.mp (he.herm.apply u u), add_comm]
  · rw [Matrix.add_apply, QUP3.canonTab_isDiag B (A + D) huv, QUP3.canonTab_isDiag B A huv,
      he.diag huv, add_zero]

theorem Exterior.pass (he : Exterior B D) (ha : A.IsHermitian) (ha' : A'.IsHermitian)
    (Ψ : Phase (Config L)) :
    ‖canonTab B A' - canonTab B A - D‖ ≤ ‖cj Ψ.U A' - A - D‖ := by
  have h := QUNv.canonTab_sub_le (Q := B) (A := A + D) (A' := cj Ψ.U A')
    (fun _ => (ha.add he.herm).submatrix _) (fun _ => (cj_isHermitian Ψ.U ha').submatrix _)
  rwa [QUP3.canonTab_cj, he.shift ha, ← sub_sub, ← sub_sub] at h

end QATableShift
