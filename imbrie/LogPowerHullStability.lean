import imbrie.LogPowerHullEpoch
import imbrie.FrozenEpochMaskResponse
import imbrie.LogCubedEpochFootprintTrial

/-! # Clear-fiber stability and support coverage of the mixed-epoch mask -/

noncomputable section
open MBL MBL.LightCone MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical

namespace ImbrieModel.Multiscale.LogPowerHull
open FiniteOrder FrozenEpoch
variable {P : DisorderLaw} {o : ℤ} {L : ℕ}

theorem LocalMarks.ball_paid (A : LocalMarks P o L) (d : ℕ) (ω : Disorder) (i : Fin L)
    (mark : i ∈ A.mask ω) : ∃ I ∈ (A.pad d).paid ω, ball i d ⊆ I := by
  apply collarInterval_contained (M := BoundedMBL.pad d (A.mask ω))
  exact ⟨⟨i,by simp [ball]⟩,fun _ hj => Finset.mem_biUnion.mpr ⟨i,mark,hj⟩,ball_interval i d⟩

/-- On clear fibers of any hull family paying each marked footprint, the
complete local mask is stable under a longitudinal resampling. -/
theorem LocalMarks.mask_eq_of_clear (A : LocalMarks P o L) (H : Disorder → Hulls L)
    (pay : ∀ ω i, i ∈ A.mask ω → ∃ I ∈ H ω, ball i A.radius ⊆ I)
    (ω : Disorder) (i : Fin L) (x y : ℝ)
    (hx : Clear (H (vary ω (o+i.val) x)) i) (hy : Clear (H (vary ω (o+i.val) y)) i) :
    A.mask (vary ω (o+i.val) x) = A.mask (vary ω (o+i.val) y) := by
  apply FrozenEpoch.mask_eq_of_clear o A.radius A.mask H _ pay ω i x y hx hy
  intro ω₁ ω₂ j eq
  exact A.reads j ω₁ ω₂ (LogCubedEpochFootprint.chunk_eq eq (Finset.mem_singleton_self j))

/-- Enlarging the anchor mask's padding to its coordinate radius makes the
hard mask stable on every two-ended clear fiber. -/
theorem LocalMarks.mask_eq_of_clear_padded (A : LocalMarks P o L) (d : ℕ) (room : A.radius ≤ d)
    (ω : Disorder) (i : Fin L) (x y : ℝ)
    (hx : Clear ((A.pad d).paid (vary ω (o+i.val) x)) i)
    (hy : Clear ((A.pad d).paid (vary ω (o+i.val) y)) i) :
    A.mask (vary ω (o+i.val) x) = A.mask (vary ω (o+i.val) y) := by
  apply A.mask_eq_of_clear (A.pad d).paid _ ω i x y hx hy
  intro v j hit
  obtain ⟨I,hI,fit⟩ := A.ball_paid d v j hit
  exact ⟨I,hI,(ball_subset_ball (by simpa using room)).trans fit⟩

theorem History.old_subset_next (H : History P o L) (d : ℕ) (fresh : LocalMarks P o L) (ω : Disorder) :
    H.certificate.mask ω ⊆ (H.next d fresh).certificate.mask ω := by
  rw [History.mask_next]
  intro i hi
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,by simp [ball]⟩)

/-- The incoming occupied mask is contained in the new mask even before
its terminal or response padding is applied. -/
theorem History.occupied_subset_next (H : History P o L) (oldPad added : ℕ) (fresh : LocalMarks P o L)
    (room : oldPad ≤ added) (ω : Disorder) :
    (H.certificate.pad oldPad).mask ω ⊆ (H.next added fresh).certificate.mask ω := by
  rw [History.mask_next]
  intro i hi
  obtain ⟨j,hj,near⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,hj,ball_subset_ball (by simpa using room) near⟩)

/-- Outgoing clearance implies incoming clearance pointwise, when the
incoming paid family is the occupied history. -/
theorem History.clear_old_of_new (H : History P o L) (oldPad added D : ℕ) (fresh : LocalMarks P o L)
    (room : oldPad ≤ added) (ω : Disorder) (i : Fin L)
    (clear : Clear (((H.next added fresh).grow D).certificate.paid ω) i) :
    Clear ((H.certificate.pad oldPad).paid ω) i := by
  apply ((H.certificate.pad oldPad).clear_iff i ω).mpr
  intro hit
  apply (((H.next added fresh).grow D).certificate.clear_iff i ω).mp clear
  rw [History.mask_grow]
  have inc := H.occupied_subset_next oldPad added fresh room ω hit
  exact Finset.mem_biUnion.mpr ⟨i,inc,by simp [ball]⟩

/-- The old occupied mask is stable even though the outgoing reference
also reserves fresh tests. -/
theorem History.old_mask_eq_of_clear (H : History P o L) (oldPad added D : ℕ) (fresh : LocalMarks P o L)
    (room : H.certificate.radius ≤ D) (ω : Disorder) (i : Fin L) (x y : ℝ)
    (hx : Clear (((H.next added fresh).grow D).certificate.paid (vary ω (o+i.val) x)) i)
    (hy : Clear (((H.next added fresh).grow D).certificate.paid (vary ω (o+i.val) y)) i) :
    (H.certificate.pad oldPad).mask (vary ω (o+i.val) x) =
      (H.certificate.pad oldPad).mask (vary ω (o+i.val) y) := by
  apply congrArg (pad oldPad)
  apply H.certificate.mask_eq_of_clear ((H.next added fresh).grow D).certificate.paid _ ω i x y hx hy
  intro v j hit
  have mark := H.old_subset_next added fresh v hit
  obtain ⟨I,hI,fit⟩ := (H.next added fresh).certificate.ball_paid D v j mark
  rw [LocalMarks.paid,History.mask_grow]
  exact ⟨I,hI,(ball_subset_ball (by simpa using room)).trans fit⟩

/-- The outgoing paid halo covers every disorder coordinate capable of
changing a failed test in a live short support. -/
theorem nextHistory_failed_paid_reads (H : History P o L) (oldPad : ℕ) (ref : InstalledReference o L)
    (W R D : ℕ) (g : ℝ) (room : W+R ≤ D)
    (reads : GapReads ref R) (slope : ref.slope ≤ 1)
    (measClear : ∀ i, MeasurableSet {ω | Clear (ref.paid ω) i})
    (offOld : ∀ᵐ ω ∂law P, ∀ i, i ∉ (H.certificate.pad oldPad).mask ω → Clear (ref.paid ω) i)
    (ω : Disorder) (F : Region L) (short : F.card ≤ W)
    (int : ∀ a ∈ F, ∀ b ∈ F, Finset.Icc a b ⊆ F)
    (failed : ¬Pass (ref.energy ω) g ref.collar ((H.certificate.pad oldPad).mask ω) F)
    (i : Fin L) (hit : i ∈ pad R F) :
    ¬Clear (((nextHistory H oldPad ref W R g reads slope measClear offOld).grow D).certificate.paid ω) i := by
  let K := nextHistory H oldPad ref W R g reads slope measClear offOld
  obtain ⟨j,hj,fit⟩ := nextHistory_covers H oldPad ref W R g reads slope measClear offOld ω F short int failed
  obtain ⟨I,hI,pay⟩ := K.certificate.ball_paid D ω j hj
  apply rejected_support_pays_reads fit _ hit
  refine ⟨I,?_,(ball_subset_ball (by simpa using room)).trans pay⟩
  rw [LocalMarks.paid,History.mask_grow]
  exact hI

end ImbrieModel.Multiscale.LogPowerHull
