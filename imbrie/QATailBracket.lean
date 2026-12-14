import imbrie.QATailBarrier
import imbrie.QCurrentTailWordGeometry

/-! # The two implications preserved by a nonzero commutator -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX

namespace QATail
variable {L : ℕ} {O R : Finset ℕ} {a b : ℕ} {Y : State L} {S : Finset ℕ} {A B : Op L}

structure Signal (Y : State L) (a b : ℕ) (R : Finset ℕ) (A : Op L) : Prop where
  interval : QUPortLen.IvN R
  support : MFI.SupportedOn (QRM7.QCurrentTail.cellSites Y R) A
  before : b ∉ R → QFClsPin.BlkD (strip Y a b) A
  after : a ∈ R → b ∈ R → QFClsPin.dph (strip Y a b) A = 0

theorem Signal.left (h : Signal Y a b R A) (g : Signal Y a b S B)
    (ha : a ∈ R) (ha' : a ∉ S) (hb : b ∈ R ∪ S)
    (hsep : (middle a b).Nonempty → b ∈ R → b ∉ S) :
    QFClsPin.dph (strip Y a b) (PX.comm A B) = 0 := by
  by_cases hbr : b ∈ R
  · have hp : QFClsPin.BlkD (strip Y a b) B := by
      by_cases he : (middle a b).Nonempty
      · exact g.before (hsep he hbr)
      · exact strip_block he _ _
    rw [QFClsKw.comm_neg_swap,QFClsKw.dph_neg',QFClsPin.dph_comm hp,h.after ha hbr]
    simp only [PX.comm, mul_zero, zero_mul, sub_self, neg_zero]
  · exact cross_comm h.interval g.interval ha ((Finset.mem_union.mp hb).resolve_left hbr)
      hbr ha' h.support g.support (h.before hbr)

theorem Signal.bracket (h : Signal Y a b R A) (g : Signal Y a b S B)
    (ha : a ∈ R → a ∉ S)
    (hb : (middle a b).Nonempty → b ∈ R → b ∉ S) (hn : PX.comm B A ≠ 0) :
    Signal Y a b (R ∪ S) (PX.comm B A) := by
  refine ⟨QRM7.QCurrentTail.interval_union_of_nonzero_comm Y h.interval g.interval h.support g.support hn,?_,?_,?_⟩
  · rw [QRM7.QCurrentTail.cellSites_union,Finset.union_comm]
    exact QFClsKw.supp_comm g.support h.support
  · intro hn'
    exact QFClsKw.blkD_comm (g.before (fun h => hn' (Finset.mem_union_right _ h)))
      (h.before (fun h => hn' (Finset.mem_union_left _ h)))
  · intro hu hv
    rcases Finset.mem_union.mp hu with hu|hu
    · rw [QFClsKw.comm_neg_swap,QFClsKw.dph_neg',h.left g hu (ha hu) hv hb,neg_zero]
    · rw [Finset.union_comm] at hv
      exact g.left h hu (fun hx => ha hx hu) hv (fun he hy hx => hb he hx hy)

theorem Signal.merge (d : Barrier O a b) (h : Signal Y a b R A) (g : Signal Y a b S B)
    (hrep : ∀ x ∈ R, x ∈ S → x ∈ O) (hn : PX.comm B A ≠ 0) :
    Signal Y a b (R ∪ S) (PX.comm B A) :=
  h.bracket g (fun hx hy => d.inner (hrep _ hx hy))
    (fun he hx hy => d.outer he (hrep _ hx hy)) hn

end QATail
