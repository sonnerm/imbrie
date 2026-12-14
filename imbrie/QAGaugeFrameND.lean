import imbrie.QAGaugeResidual
import imbrie.QUSupStart

/-! # Frame facts for a run without diagonal positive atoms

Only surviving bare atoms need to commute with the accumulated
frame. This follows from commutation with each new rotation. The
table guard property is propagated also in canonical mode.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS
namespace QAGauge
variable {L : ℕ} {Z : GState L} {F : PP.Reg}

structure FrameND (Z : GState L) (F : PP.Reg) : Prop where
  supp : SupportND Z.st
  x2 : I1MStep.X2 Z.st F
  ne : ∀ j K r, (Z.st.atom j).kind = .table K r → K.Nonempty
  frame : ∀ j src, (Z.st.atom j).kind = .bare src → Commute (Z.st.atom j).op (Z.st.S : Op L)
  off : ∀ j src, (Z.st.atom j).kind = .bare src → ∀ Pc ∈ F.cores, Disjoint (bareSites src) (clip L Pc.iv)

theorem FrameND.start (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder)
    (o : ℤ) (plus : Config L) : FrameND (FC.fstartY P n μ ω o L plus) I1Geom.reg0 := by
  have h := QUSup.startS_fstartY_any P n μ ω o L plus
  have hn : ∀ j K r, ((FC.fstartY P n μ ω o L plus).st.atom j).kind ≠ .table K r := by
    rintro (b|i) K r hk
    · change AtomKind.bare _ = _ at hk
      cases hk
    · change AtomKind.pos _ _ _ _ = _ at hk
      cases hk
  refine ⟨SupportND.of_sInv h.s,fun j K r hk => (hn j K r hk).elim,
    fun j K r hk => (hn j K r hk).elim,?_,?_⟩
  · intro j src hk
    have he : ((FC.fstartY P n μ ω o L plus).st.S : Op L) = 1 := by
      rw [I1VCompose.S_eq_prod]
      exact List.prod_eq_one fun _ ha => by obtain ⟨c,-,rfl⟩ := List.mem_map.1 ha; rfl
    rw [he]
    exact Commute.one_right _
  · intro j src hk Pc hPc
    cases hPc

end QAGauge
