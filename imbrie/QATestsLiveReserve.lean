import imbrie.QATestsLiveStrong
import imbrie.QATestsArmPrepared

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open MBL PX PX.PW PX.RS

variable {L : ℕ}

/-- The reserve of a large pending record can be a proper subinterval.
It is enough when the whole booking collapses into one guard cell. -/
def Reserve (X : Partition L) (Y : GState L) (I : Finset (Fin L))
    (b d : ℕ) (B : Finset (Fin X.n)) : Prop :=
  b ≤ d → ∃ K ⊆ B, K.Nonempty ∧ ∀ g ≥ d, Available Y I g (X.rebook Y.st.part K)

def Ready (X : Partition L) (Y : GState L) (Z : Partition L)
    (I : Finset (Fin L)) (T G : Finset (Fin Z.n))
    (b d : ℕ) (B : Finset (Fin X.n)) : Prop :=
  Prepared X Y Z I T G b d B ∧ Reserve X Y I b d B

def ReadyAt (X Y : GState L) (Z : Partition L) (I S : Finset (Fin L))
    (T G : Finset (Fin Z.n)) (b : ℕ) : Prop :=
  ∀ q : X.st.pend.idx, (X.st.pend.entry q).op ≠ 0 → (X.ori q).I = I →
    X.st.part.phys (X.st.pend.entry q).base ⊆ S →
    Ready X.st.part Y Z I T G b (X.st.pend.entry q).grade (X.st.pend.entry q).base

theorem ready_strong {W V : GState L} {Z : Partition L} {I S : Finset (Fin L)}
    {T G : Finset (Fin Z.n)} {b : ℕ} (g : GData W)
    (P : PX.Params) (D : Diag L) (R : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (hb : P.b V.st.k ≤ b) (hX : W.st.part.Refines g.part) (hr : g.part.Refines Z)
    (ho : ∀ q : g.out.st.pend.idx, (g.out.ori q).I = (W.ori q.1).I)
    (hp : ReadyAt W V Z I S T G b) :
    let g' := I1OpStep.stepData P D V R bs
    g.part.Refines g'.part → V.st.part.Refines g'.part →
    ReadyAt g.out g'.out Z I S T G b := by
  intro g' hY hV q hn he hh
  have hsub := (W.st.part.phys_subset_rebook g.part (W.st.pend.entry q.1).base).trans hh
  obtain ⟨hp,hs⟩ := hp q.1 (active_carry (V := (g.Tall : Op L)) hn) ((ho q).symm.trans he) hsub
  constructor
  case right =>
    intro hd
    obtain ⟨K,hk,hnk,ha⟩ := hs hd
    refine ⟨_, W.st.part.rebook_mono g.part hk,?_,?_⟩
    · obtain ⟨x,hx⟩ := W.st.part.phys_nonempty hnk
      exact ⟨g.part.cellOf x,g.part.mem_phys.mp (W.st.part.phys_subset_rebook g.part _ hx)⟩
    intro d hd'
    change Available g'.out I d (g.part.rebook g'.part (W.st.part.rebook g.part K))
    rw [rebook_trans W.st.part hY,← rebook_trans W.st.part hV]
    exact (available_strong P D V R bs (hb.trans (hd.trans hd')) (ha d hd')).1
  rcases hp with ⟨hbd,hav⟩ | h
  · refine Or.inl ⟨hbd,?_⟩
    intro d hd
    change Available g'.out I d (g.part.rebook g'.part
      (W.st.part.rebook g.part (W.st.pend.entry q.1).base))
    rw [rebook_trans W.st.part hY,← rebook_trans W.st.part hV]
    exact (available_strong P D V R bs (hb.trans (hbd.trans hd)) (hav d hd)).1
  right
  refine balance_rebook (R' := fun K p => Lifted g.part g'.out.st p K)
    hX hr ?_ h
  intro K _ p _ hl
  exact lifted_rebook g' hl hY hV

end QATests
