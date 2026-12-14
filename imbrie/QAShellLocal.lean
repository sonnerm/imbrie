import imbrie.QAShellFormula
import imbrie.I1MSupp

/-! # Remove the distant diagonal from all six reset contexts -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX

namespace QAShell

variable {L : ℕ} (X : State L) (i : X.ord.idx)

/-- Only atoms meeting the original booking can affect a matrix entry. -/
def near : Finset X.aIdx :=
  Finset.univ.filter (fun j => ¬ Disjoint (X.part.phys (X.ord.entry i).book)
    (X.part.phys (X.atom j).book))

def localEnergy : Ref L := fun l r u => ∑ j ∈ near X i, PZ.aVal X i j l r u

theorem remote (hs : MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op)
    {j : X.aIdx} (hj : j ∉ near X i) (l r : ℕ) {u v : Config L}
    (hne : Weak.goff X i u v ≠ 0) :
    PZ.aVal X i j l r u = PZ.aVal X i j l r v := by
  have huv : Transfer.lift X.part (Weak.goff X i) (Transfer.enc X.part u) (Transfer.enc X.part v) ≠ 0 := by
    change Transfer.pull X.part (Transfer.lift X.part (Weak.goff X i)) u v ≠ 0
    rwa [Transfer.pull_lift]
  have ha : PV.AgreeOff (X.ord.entry i).book (Transfer.enc X.part u) (Transfer.enc X.part v) :=
    of_not_not (fun hm => huv ((Transfer.lift_local X.part (I1MSupp.goff_supp' hs)).zero _ _ hm))
  apply ((Weak.frame X i).atom j).reads
  intro k hk
  rw [PV.Frame.ev_apply,PV.Frame.ev_apply]
  split
  · refine ha k (fun hk' => hj ?_)
    obtain ⟨x,hx⟩ := X.part.cell_nonempty k
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,Finset.not_disjoint_iff.2
      ⟨x,X.part.cell_subset_phys hk' hx,X.part.cell_subset_phys hk hx⟩⟩
  · rfl

theorem reads_local (hs : MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op) :
    Reads X i (localEnergy X i) := by
  intro l r u v huv
  change (∑ j, PZ.aVal X i j l r u) - (∑ j, PZ.aVal X i j l r v) = _
  unfold localEnergy
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
    sub_eq_zero.mpr (remote X i hs hj l r huv)).symm

end QAShell
