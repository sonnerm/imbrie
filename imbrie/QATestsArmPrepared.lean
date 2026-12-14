import imbrie.QATestsArmAdvance
import imbrie.QATestsPending

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}


/-- Pending seeds which still admit an exact ordinary-or-pending copy
can be continued in the original ledger. All other seeds maintain two
independent side budgets until the release. -/
def Prepared (X : Partition L) (Y : GState L) (Z : Partition L)
    (I : Finset (Fin L)) (T G : Finset (Fin Z.n))
    (b p : ℕ) (B : Finset (Fin X.n)) : Prop :=
  (b ≤ p ∧ ∀ g ≥ p, Available Y I g (X.rebook Y.st.part B)) ∨
    GuardBalance X Z (fun K q => Lifted X Y.st q K) (Z.meeting I) T G b B p

variable {X Z : Partition L} {Y : GState L} {T G : Finset (Fin Z.n)}
    {I : Finset (Fin L)} {B : Finset (Fin X.n)} {a b p : ℕ}

theorem arm_sdiff (h : X.Refines Z) :
    (X.rebook Z B \ Z.meeting I).card ≤ (B \ X.meeting I).card := by
  refine (Finset.card_le_card ?_).trans (X.card_rebook_le h (B \ X.meeting I))
  intro k hk
  obtain ⟨hb,hi⟩ := Finset.mem_sdiff.mp hk
  obtain ⟨c,hc,hsub⟩ := (X.mem_rebook_iff h).mp hb
  refine (X.mem_rebook_iff h).mpr ⟨c,Finset.mem_sdiff.mpr ⟨hc,?_⟩,hsub⟩
  intro h'
  obtain ⟨-,x,hx⟩ := Finset.mem_filter.mp h'
  obtain ⟨hxc,hxi⟩ := Finset.mem_inter.mp hx
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,Finset.mem_inter.mpr ⟨hsub hxc,hxi⟩⟩)

theorem prepared_interior (h : X.Refines Z) (hi : (Z.meeting I).Nonempty)
    (hbg : X.rebook Z B ⊆ G) (hc : (X.rebook Z B \ Z.meeting I).card ≤ 3*p) :
    Prepared X Y Z I T G b p B := by
  right
  refine balance_seed ((empty_earlier h).mpr ?_) ((empty_earlier h).mpr ?_)
    ((marks_cost hi T (X.rebook Z B)).trans hc)
  all_goals
    rw [← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨x,hx⟩
    obtain ⟨hx,hn⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_filter.mp hn).2.1 (hbg hx)

theorem prepared_origin (h : X.Refines Z) (hv : MarginsValid (Z.meeting I) T G a b)
    (he : X.phys B = I) : Prepared X Y Z I T G b p B := by
  have hbi : X.rebook Z B = Z.meeting I := congrArg Z.meeting he
  exact prepared_interior h hv.1
    (hbi.subset.trans (hv.2.1.trans hv.2.2.2.1)) (by rw [hbi,Finset.sdiff_self,Finset.card_empty]; omega)

theorem prepared_low (h : X.Refines Z) (hv : MarginsValid (Z.meeting I) T G a b)
    (hb : X.IsBooking B) (hi : I ⊆ X.phys B)
    (hc : (B \ X.meeting I).card ≤ 3*p) (hp : p < b) :
    Prepared X Y Z I T G b p B := by
  obtain ⟨hne,-,-,htg,-,hm,ha,hb',-⟩ := hv
  have hcard := (arm_sdiff (I := I) (B := B) h).trans hc
  refine prepared_interior h hne ?_ hcard
  by_contra hn
  have hsub : Z.meeting I ⊆ X.rebook Z B := by
    intro c hc
    obtain ⟨-,x,hx⟩ := Finset.mem_filter.mp hc
    obtain ⟨hxc,hxi⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,Finset.mem_inter.mpr ⟨hxc,hi hxi⟩⟩
  have := exit_span hne hsub (X.rebook_isBooking hb).2 hm (fun h => hn (h.trans htg))
  omega

end QATests
