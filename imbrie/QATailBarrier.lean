import imbrie.QCurrentTailSupport
import imbrie.QFClsKw

/-! # A commutator crossing two ordered cells vanishes after dephasing between them -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX

namespace QATail
variable {L : ℕ} {R : Finset ℕ} {a b : ℕ}

def middle (a b : ℕ) : Finset ℕ := Finset.Ioo (min a b) (max a b)
def strip (Y : State L) (a b : ℕ) : Finset (Fin L) := QRM7.QCurrentTail.cellSites Y (middle a b)

structure Barrier (O : Finset ℕ) (a b : ℕ) : Prop where
  inner : a ∉ O
  outer : (middle a b).Nonempty → b ∉ O
  repeated : middle a b ⊆ O

variable {Y : State L} {S : Finset ℕ} {A B : Op L}

theorem middle_iff {v : ℕ} : v ∈ middle a b ↔ (a < v ∧ v < b) ∨ (b < v ∧ v < a) := by
  rw [middle,Finset.mem_Ioo]
  omega

theorem overlap (hr : QUPortLen.IvN R) (hs : QUPortLen.IvN S)
    (ha : a ∈ R) (hb : b ∈ S) (hbr : b ∉ R) (has : a ∉ S)
    {c : ℕ} (hc : c ∈ R) (hd : c ∈ S) : c ∈ middle a b := by
  have h1 : ¬ (a ≤ b ∧ b ≤ c) := fun h => hbr (hr a ha c hc b h.1 h.2)
  have h2 : ¬ (c ≤ b ∧ b ≤ a) := fun h => hbr (hr c hc a ha b h.1 h.2)
  have h3 : ¬ (b ≤ a ∧ a ≤ c) := fun h => has (hs b hb c hd a h.1 h.2)
  have h4 : ¬ (c ≤ a ∧ a ≤ b) := fun h => has (hs c hd b hb a h.1 h.2)
  rw [middle_iff]
  omega

theorem trapped (hr : QUPortLen.IvN R) (ha : a ∉ R) (hb : b ∉ R)
    {c : ℕ} (hc : c ∈ R) (hd : c ∈ middle a b) : R ⊆ middle a b := by
  intro v hv
  have h1 : ¬ (v ≤ a ∧ a ≤ c) := fun h => ha (hr v hv c hc a h.1 h.2)
  have h2 : ¬ (c ≤ a ∧ a ≤ v) := fun h => ha (hr c hc v hv a h.1 h.2)
  have h3 : ¬ (v ≤ b ∧ b ≤ c) := fun h => hb (hr v hv c hc b h.1 h.2)
  have h4 : ¬ (c ≤ b ∧ b ≤ v) := fun h => hb (hr c hc v hv b h.1 h.2)
  rw [middle_iff] at hd ⊢
  omega

theorem strip_block (h : ¬(middle a b).Nonempty) (Y : State L) (A : Op L) :
    QFClsPin.BlkD (strip Y a b) A := by
  rw [QFClsPin.blkD_iff_entries]
  intro u v hn
  exact False.elim (hn (by
    intro y hy
    exact False.elim (h ⟨_,(Finset.mem_filter.mp hy).2⟩)))

theorem cross_comm (hr : QUPortLen.IvN R) (hs : QUPortLen.IvN S)
    (ha : a ∈ R) (hb : b ∈ S) (hbr : b ∉ R) (has : a ∉ S)
    (hx : MFI.SupportedOn (QRM7.QCurrentTail.cellSites Y R) A)
    (hy : MFI.SupportedOn (QRM7.QCurrentTail.cellSites Y S) B)
    (hp : QFClsPin.BlkD (strip Y a b) A) :
    QFClsPin.dph (strip Y a b) (PX.comm A B) = 0 := by
  let K := strip Y a b
  have aux : ∀ T : Finset (Fin L), T ⊆ T \ K ∪ K := by
    intro T z hz
    by_cases hk : z ∈ K
    · exact Finset.mem_union_right _ hk
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hk⟩)
  apply QFClsKx.killExt L K (QRM7.QCurrentTail.cellSites Y R \ K)
    (QRM7.QCurrentTail.cellSites Y S \ K) A B hp
    (QFClsKw.supp_mono hx (aux _)) (QFClsKw.supp_mono hy (aux _))
  refine Finset.disjoint_left.mpr ?_
  intro y h1 h2
  obtain ⟨hr',hn⟩ := Finset.mem_sdiff.mp h1
  have hs' := (Finset.mem_sdiff.mp h2).1
  exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ y,
    overlap hr hs ha hb hbr has (Finset.mem_filter.mp hr').2 (Finset.mem_filter.mp hs').2⟩)

end QATail
