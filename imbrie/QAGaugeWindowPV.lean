import imbrie.QAGaugeWindowLayer

/-! # Local reconstruction of the crowded sum

The remote atoms can fail to be supported on their bookings. Their
diagonal reads in the PV frame are still constant on the transitions
of this principal. Thus the full inverse can use the actual local
reference. This localizes the reconstruction argument of AstraReconstruct.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW

namespace QAGauge

variable {L : ℕ} {Y : GState L} {P : Params} {i : Y.st.ord.idx}

structure LocalRead (Y : GState L) (i : Y.st.ord.idx) : Prop where
  book : Y.st.part.IsBooking (Y.st.ord.entry i).book
  supp : MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (Y.st.ord.entry i).op
  herm : (Y.st.ord.entry i).op.IsHermitian
  atom : ∀ j ∈ touching Y i, MFI.SupportedOn (Y.st.part.phys (Y.st.atom j).book) (Y.st.atom j).op
  buf : ∀ j ∈ touching Y i, j ∉ Y.st.posSet → ¬ (Y.st.atom j).book ⊆ (Y.st.ord.entry i).book →
    ShellA.EC (Y.st.atom j).op (Weak.goff Y.st i)

local notation "E" => Y.st.part
local notation "W" => Weak.goff Y.st i


theorem LocalRead.remote (h : LocalRead Y i) {j : Y.st.aIdx} (hj : j ∉ touching Y i) :
    PV.Commutes (Transfer.atomOf E (Y.st.atom j)) (Transfer.lift E W) := by
  intro u v huv
  apply (Transfer.atomOf E (Y.st.atom j)).reads
  intro k hk
  have ha : PV.AgreeOff (Y.st.ord.entry i).book u v :=
    of_not_not (fun hm => huv ((Transfer.lift_local E (I1MSupp.goff_supp' h.supp)).zero _ _ hm))
  refine ha k (fun hk' => hj ?_)
  obtain ⟨x,hx⟩ := Y.st.part.cell_nonempty k
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,Finset.not_disjoint_iff.2
    ⟨x,Y.st.part.cell_subset_phys (Finset.mem_union_left _ hk') hx,Y.st.part.cell_subset_phys hk hx⟩⟩

theorem LocalRead.buffer (h : LocalRead Y i) (z : Config L) :
    (Weak.frame {Y.st with plus := z} i).BareBuffer Y.st.posSet (Transfer.lift E W) := by
  intro j hj hnot
  by_cases ht : j ∈ touching Y i
  · have hn : ¬ (Y.st.atom j).book ⊆ (Y.st.ord.entry i).book := by
      have hP : (Weak.frame {Y.st with plus := z} i).P = (Y.st.ord.entry i).book := State.pvFrame_P _ h.book
      rw [hP] at hnot
      exact hnot
    intro u v huv
    have hne : W (Transfer.dec E u) (Transfer.dec E v) ≠ 0 :=
      fun h0 => huv (by simp [Transfer.lift,h0])
    change (Transfer.atomOf E (Y.st.atom j)).val u = (Transfer.atomOf E (Y.st.atom j)).val v
    rw [Transfer.atomOf_val E (h.atom j ht),Transfer.atomOf_val E (h.atom j ht),h.buf j ht hj hn _ _ hne]
  · exact h.remote ht

def localRef (Y : GState L) (i : Y.st.ord.idx) := refOn Y.st (layerSites Y.st i)

def invRef (P : Params) (Y : GState L) (i : Y.st.ord.idx) : Op L :=
  AHMultiplier.schur (fun x => (Weak.fd P Y.st i x : ℂ)) (fun s => (localRef Y i s s).re)
    (Weak.goff Y.st i)

theorem LocalRead.gap (h : LocalRead Y i) (z u v : Config L) (hne : W u v ≠ 0) :
    (Weak.frame {Y.st with plus := z} i).E (Transfer.enc E u) - (Weak.frame {Y.st with plus := z} i).E (Transfer.enc E v) =
      (localRef Y i u u).re - (localRef Y i v v).re := by
  have huv : Transfer.lift E W (Transfer.enc E u) (Transfer.enc E v) ≠ 0 := by
    change Transfer.pull E (Transfer.lift E W) u v ≠ 0
    rwa [Transfer.pull_lift]
  unfold PV.Frame.E localRef refOn
  rw [Matrix.sum_apply, Matrix.sum_apply, Complex.re_sum, Complex.re_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_congr rfl (g := fun j =>
    (Transfer.atomOf E (Y.st.atom j)).val (Transfer.enc E u) -
    (Transfer.atomOf E (Y.st.atom j)).val (Transfer.enc E v)) ?_).trans ?_
  · intro j hj
    rw [Transfer.atomOf_val E (h.atom j hj),Transfer.atomOf_val E (h.atom j hj),
      Transfer.dec_enc,Transfer.dec_enc]
  · exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => sub_eq_zero.mpr (h.remote hj _ _ huv))

theorem LocalRead.reconstruct (h : LocalRead Y i) (P : Params) (z : Config L) :
    ∑ t ∈ Weak.shells Y.st i, Weak.A P {Y.st with plus := z} i t = invRef P Y i := by
  have hW : PV.Local (Weak.frame {Y.st with plus := z} i).P (Transfer.lift E W) := by
    rw [show (Weak.frame {Y.st with plus := z} i).P = (Y.st.ord.entry i).book from State.pvFrame_P _ h.book]
    exact Transfer.lift_local E (I1MSupp.goff_supp' h.supp)
  have hq : (Weak.frame {Y.st with plus := z} i).q < Y.st.part.n := by
    show PX.hi (Y.st.ord.entry i).book < Y.st.part.n
    simp only [PX.hi,h.book.1,↓reduceDIte]
    exact ((Y.st.ord.entry i).book.max' h.book.1).isLt
  have hsum := ShellA.sum_admissible (Weak.frame {Y.st with plus := z} i) (Weak.fd P Y.st i)
    (Transfer.lift E W) hW (h.buffer z) hq
  have hfull : Transfer.pull E ((Weak.frame {Y.st with plus := z} i).full (Weak.fd P Y.st i) (Transfer.lift E W)) = invRef P Y i := by
    ext u v
    rw [PV.Frame.full,Transfer.pull_ofScalar_lift]
    by_cases hne : W u v = 0
    · simp [invRef,AHMultiplier.schur,hne]
    · rw [h.gap z u v hne]
      rfl
  have hherm : (Weak.goff Y.st i).IsHermitian := by
    show star W = W
    unfold Weak.goff Weak.gd
    rw [star_sub,WeakA.pinch_herm h.herm,show star (Y.st.ord.entry i).op = _ from h.herm]
  have hskew : (invRef P Y i)ᴴ = -invRef P Y i :=
    I1Herm.schur_odd_skew _ (Weak.fd P Y.st i) (fun x => fW_neg P.χ (Weak.win P Y.st i) x) hherm
  have ha : antisym (invRef P Y i) = invRef P Y i := by
    unfold antisym
    rw [hskew,sub_neg_eq_add,← two_smul ℂ,smul_smul]
    norm_num
  unfold Weak.A
  rw [← ShellA.antisym_sum,← Transfer.pull_sum]
  exact (congrArg antisym ((congrArg (Transfer.pull E) hsum).trans hfull)).trans ha

end QAGauge
