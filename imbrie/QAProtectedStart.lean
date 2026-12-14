import imbrie.QAProtected
import imbrie.QRRARoute

/-! # At a birth, shifts supported in its guard have zero residual cost -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX.PW

namespace QAProtected
variable {L : ℕ} {S : Finset (Fin L)} {Z Z' : GState L}

structure Physical (Z : GState L) : Prop where
  diag : ∀ j, (Z.st.atom j).op.IsDiag
  herm : I1WHerm.HermSt Z.st
  supp : QUT1Ref.AtomSupp Z.st

theorem physical_run (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (e : CD.Key)
    (r : QPT1Price.RowKey) (x : QPT1Price.coords e → ℝ)
    (h : QUGCdRun.LocRunHyp F par' γ L e r (F.D L) x)
    (j : ℕ) (hj : j ≤ QPT1Price.jOf F.par e) :
    Physical (QUO2aRun.runR F par' γ L e r (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x j).Y := by
  have hv := (QUGCdRun.h1_local h).1 j hj
  refine ⟨?_, (QRRA.hermSt_wRunR_any (QUSup.herm_startStYm (QPT1Def.WT F par' γ (QPRLT1.ofBox e x)).P
    (F.n γ) (QPRLT1.maskL e r) (QPRLT1.ofBox e x) 0 L (F.plus L)) j).1, ?_⟩
  · rw [QUO2aRun.runR_own]; exact hv.sinv.diag
  · rw [QUO2aRun.runR_own]; exact hv.atomSupp

def delta (E : I1RLDefs.LocIso (QUNear.UL L) Z Z') (j : Z.st.aIdx) : Op L :=
  (Z'.st.atom (QUNear.eaU E j)).op - (Z.st.atom j).op

def charge (S : Finset (Fin L)) (A : Op L) : ℝ :=
  if MFI.SupportedOn S A then 0 else ‖A‖

def residual (S : Finset (Fin L)) (E : I1RLDefs.LocIso (QUNear.UL L) Z Z') : ℝ :=
  ∑ j, charge S (delta E j)

theorem booked (hx : Physical Z) (hy : Physical Z') (E : I1RLDefs.LocIso (QUNear.UL L) Z Z')
    (j : Z.st.aIdx) (hj : Z.st.part.phys (Z.st.atom j).book ⊆ S) :
    charge S (delta E j) = 0 := by
  refine ite_eq_left ?_
  intro i hi P
  have hne : i ∉ Z.st.part.phys (Z.st.atom j).book := fun h => hi (hj h)
  have hne' : i ∉ Z'.st.part.phys (Z'.st.atom (QUNear.eaU E j)).book := by
    rw [QUNear.eaU_apply, E.ea_book]; exact hne
  exact (hy.supp _ i hne' P).sub_right (hx.supp _ i hne P)

theorem chosen (hx : Physical Z) (hy : Physical Z') (E : I1RLDefs.LocIso (QUNear.UL L) Z Z')
    (S : Finset (Fin L)) :
    ∃ D : Op L, Covers S D (residual S E) E := by
  let c := fun j => if MFI.SupportedOn S (delta E j) then delta E j else 0
  refine ⟨∑ j, c j, c, fun j => charge S (delta E j), ?_, rfl, ?_, le_rfl⟩
  · intro j
    unfold c
    split_ifs with hs
    · refine ⟨hs, ?_, ?_⟩
      · intro i k hik
        rw [delta, Matrix.sub_apply, hy.diag _ hik, hx.diag _ hik, sub_zero]
      · exact (show (Z'.st.atom (QUNear.eaU E j)).op.IsHermitian from hy.herm.atom _).sub
          (show (Z.st.atom j).op.IsHermitian from hx.herm.atom _)
    · exact Shift.zero
  · intro j Ψ
    rw [QPGauge.cj_of_isDiag Ψ (hy.diag _)]
    change ‖delta E j - c j‖ ≤ charge S (delta E j)
    unfold c charge
    split_ifs <;> simp

end QAProtected

