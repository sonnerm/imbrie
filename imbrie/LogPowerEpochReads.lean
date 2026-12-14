import imbrie.LogPowerReads
import imbrie.FrozenEpochBanks

/-! # A single coordinate radius throughout all rotations of an epoch -/
noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.LogPower
open FiniteOrder LogCubedEpochFootprint FrozenEpoch Interaction LogPowerHull
variable {P : DisorderLaw} {o : ℤ} {L R b : ℕ} {ref : InstalledReference o L}
    {old : LocalMarks P o L} {g : ℝ}

theorem pass_congr (reads : GapReads ref R) (gap : R ≤ b) (mask : ref.collar+old.radius ≤ b)
    {S : Region L} {ω ω' : Disorder} (same : Agree o b S ω ω') :
    Pass (ref.energy ω) g ref.collar (old.mask ω) S ↔ Pass (ref.energy ω') g ref.collar (old.mask ω') S := by
  have localMask (j : Fin L) (hit : j ∈ pad ref.collar S) : j ∈ old.mask ω ↔ j ∈ old.mask ω' := by
    obtain ⟨i,hi,near⟩ := Finset.mem_biUnion.mp hit
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near
    apply old.reads j
    exact LogPowerHull.chunk_eq_of_near (chunk_eq same hi) (by omega) (by omega) mask
  have dis : Disjoint (pad ref.collar S) (old.mask ω) ↔ Disjoint (pad ref.collar S) (old.mask ω') := by
    simp only [Finset.disjoint_left]
    exact ⟨fun h j hj mem => h hj ((localMask j hj).mpr mem),fun h j hj mem => h hj ((localMask j hj).mp mem)⟩
  unfold Pass
  constructor
  · rintro ⟨yes,f⟩
    exact ⟨dis.mp yes,fun s u ne hit => (reads (same.mono le_rfl gap) s u hit) ▸ f s u ne hit⟩
  · rintro ⟨yes,f⟩
    exact ⟨dis.mpr yes,fun s u ne hit => (reads (same.mono le_rfl gap) s u hit).symm ▸ f s u ne hit⟩

theorem trial_reads {X : Disorder → Interaction L (Region L)} (src : Reads o b X)
    (reads : GapReads ref R) (gap : R ≤ b) (mask : ref.collar+old.radius ≤ b) :
    Reads o b (fun ω => accepted (ref.energy ω) g ref.collar (old.mask ω) (X ω).offPart) ∧
    Reads o b (fun ω => deferred (ref.energy ω) g ref.collar (old.mask ω) (X ω).offPart) ∧
    Reads o b (fun ω => generator (ref.energy ω) g ref.collar (old.mask ω) (X ω).offPart (ref.local_gaps ω)) := by
  have accept : Reads o b (fun ω => accepted (ref.energy ω) g ref.collar (old.mask ω) (X ω).offPart) := by
    intro ω ω' S same
    simp only [FrozenEpoch.accepted_piece,src S same,pass_congr reads gap mask same]
  refine ⟨accept,?_,?_⟩
  · intro ω ω' S same
    simp only [FrozenEpoch.deferred_piece,src S same,pass_congr reads gap mask same]
  · intro ω ω' S same
    rw [FrozenEpoch.generator_piece,FrozenEpoch.generator_piece]
    apply Finset.sum_congr rfl
    intro K _
    by_cases eq : pad ref.collar K = S
    · have sub : K ⊆ S := by
        intro i hi
        rw [← eq]
        exact Finset.mem_biUnion.mpr ⟨i,hi,by simp [ball]⟩
      simp only [eq,ite_true,← accept K (same.mono sub le_rfl)]
      let V := (accepted (ref.energy ω) g ref.collar (old.mask ω) (X ω).offPart).piece K
      have supp : MFI.SupportedOn K V := (accepted (ref.energy ω) g ref.collar (old.mask ω) (X ω).offPart).bySupport.supported K
      change swGenerator (ref.energy ω) V = swGenerator (ref.energy ω') V
      ext s u
      by_cases zero : V s u = 0
      · simp [swGenerator,zero]
      · have labels (j) (hj : j ∉ K) : s j = u j := by
          by_contra ne
          exact zero (HeavyTail.apply_eq_zero_of_commute_z V j (supp j hj (pauli 2)).symm s u ne)
        simp only [swGenerator,Matrix.of_apply,reads (same.mono sub gap) s u labels]
    · simp only [eq,ite_false]

structure EpochReads (o : ℤ) (b : ℕ) (B : Disorder → FrozenEpoch.Banks L) : Prop where
  D : Reads o b (fun ω => (B ω).D)
  P : Reads o b (fun ω => (B ω).P)
  R : Reads o b (fun ω => (B ω).R)
  E : Reads o b (fun ω => (B ω).E)

theorem epoch_reads {X : Disorder → Interaction L (Region L)} (src : Reads o b X)
    (reads : GapReads ref R) (gap : R ≤ b) (mask : ref.collar+old.radius ≤ b) (W j : ℕ) :
    EpochReads o b (fun ω => FrozenEpoch.Banks.run (ref.energy ω) g ref.collar W
      (old.mask ω) (ref.local_gaps ω) (X ω) j) := by
  induction j with
  | zero => exact ⟨fun ⦃_ _⦄ _ _ => rfl,fun ⦃_ _⦄ _ _ => rfl,(src.short W).bySupport,(src.long W).bySupport⟩
  | succ j prev =>
    obtain ⟨ac,de,gen⟩ := trial_reads (g:=g) prev.R reads gap mask
    have T := (gen.correction ((prev.D.append prev.P).append prev.R) ac).hermitianPart
    exact ⟨(prev.D.append prev.R.diagPart).bySupport,(prev.P.append de).bySupport,
      (T.short W).bySupport,((gen.errorTransport prev.E).append (T.long W)).bySupport⟩

end ImbrieModel.Multiscale.LogPower
