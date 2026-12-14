import imbrie.ext.bounded_mbl.PhysicalRatioLookahead
import imbrie.ext.bounded_mbl.LocalChargeRepair
import imbrie.ext.bounded_mbl.RepairedFrameEnergy
import imbrie.ext.bounded_mbl.RepairedBoundaryWindows
import imbrie.ext.bounded_mbl.SecondIslandRepair
import imbrie.ext.bounded_mbl.OrbitalRowLaw

/-! # Joint true ratio failures after the first sweep and exact island repair

Fix the failed hopping bonds and their guarded partition. On the corresponding
samples the exact first sweep leaves the physical partial Hamiltonian plus a
sitewise O(x³) remainder. The same supported frame diagonalizes the partial
Hamiltonian and transports that remainder. Its diagonal drift across a tested
pair is charged only at the spins which actually change. -/

open MBL Matrix MBL.Imbrie MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator Classical
noncomputable section
namespace BoundedMBL.SweptLocalRepairWindows
open Multiscale Interaction PhysicalRatioLookahead LocalChargeRepair RepairedBlockSpectrum
variable {L : ℕ}

/-- The exact first sweep followed by the prescribed charge-preserving repair. -/
def repaired (A : Region L) (c : Composition L) (hc : FrozenCuts A c) (J Δ x : ℝ) (ω : Disorder) : Op L :=
  inEigenbasis (frame A c hc J Δ (fun j => ω j.val)) (rotated J Δ x ω)

def siteCost (m : ℕ) (x : ℝ) := (2*(m:ℝ)+1)*(massConstant*x^3)

private theorem partial_restrict (A : Region L) (J Δ : ℝ) (ω : Disorder) :
    partialHam J Δ (fields (fun j : Fin L => ω j.val)) 0 A=partialHam J Δ ω 0 A := by
  simp [partialHam,boxHam,chainHam,fields]

/-- The residual interaction is the actual transported Lie remainder word by
word. Its mass and padded supports are independent of the total chain length. -/
theorem repaired_form :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ},0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ)
      (A : Region L) (c : Composition L) (hc : FrozenCuts A c) (m : ℕ) (_len : ∀ b,c.blocksFun b ≤ m)
      (ω : Disorder), failedMask J Δ x L ω=A →
      let S := frame A c hc J Δ (fun j => ω j.val)
      let D := inEigenbasis S (partialHam J Δ ω 0 A)
      ∃ E : Interaction L (Region L ⊕ Region L),
        repaired A c hc J Δ x ω=D+E.total ∧ D.IsDiag ∧
        (∀ s : Config L, (D s s).re=partialFrameEnergy A J Δ (frame A c hc J Δ) (fun j => ω j.val) s) ∧
        (∀ k, E.region k=pad m ((sweepTail J Δ x ω).region k) ∧
          E.term k=inEigenbasis S ((sweepTail J Δ x ω).term k)) ∧
        E.Intervals ∧ E.Bounded 0 (siteCost m x) := by
  obtain ⟨δ,hδ,run⟩ := scaled_remainder
  refine ⟨δ,hδ,?_⟩
  intro J x hx sm hop Δ L A c hc m len ω pattern S D
  let R := sweepTail (L:=L) J Δ x ω
  obtain ⟨eq,ints,bank⟩ := run hx sm hop Δ L ω
  have incoming : rotated J Δ x ω=partialHam J Δ ω 0 A+R.total := by
    rw [eq,pattern]
    congr 1
    simp [partialHam,failedSource,select,hopping,total]
  obtain ⟨diag,keep,_⟩ := frame_spec A c hc J Δ (fun j => ω j.val)
  rw [partial_restrict] at diag
  let E := islandTransport (S:=S) c keep R m len
  refine ⟨E,?_,diag,fun s => ?_,fun _ => ⟨rfl,rfl⟩,islandTransport_intervals c keep R m len ints,?_⟩
  · simp only [repaired,incoming,E,islandTransport_total,D,S,inEigenbasis,mul_add,add_mul]
  · rw [partialFrameEnergy,partial_restrict]
  · have hp := massConstant_pos
    simpa [E,siteCost] using islandTransport_bound_at c keep R m len (by norm_num : (0:ℝ)≤0)
      (by positivity) (bank.weaken (by norm_num : (0:ℝ)≤1)) ints

private theorem compare {κ : Type} [Fintype κ] {Y D : Op L} (E : Interaction L κ)
    (eq : Y=D+E.total) (diag : D.IsDiag) {b : ℝ} (mass : E.Bounded 0 b)
    {s t : Config L} (ne : s≠t) {q z : ℝ} (hq : 0<q)
    (bad : q*|(Y s s).re-(Y t t).re-z|<‖Y s t‖) :
    |(D s s).re-(D t t).re-z|≤b*(q⁻¹+2*(FreeRotation.changedSites s t).card) := by
  let F := FreeRotation.changedSites s t
  have agree (i) (hi : i∉F) : s i=t i := by simpa [F,FreeRotation.changedSites] using hi
  have drift := energy_difference_le mass agree
  have en (w : Config L) : E.energy w=(E.total w w).re := by simp [Interaction.energy,total,Matrix.sum_apply]
  simp only [en] at drift
  obtain ⟨i,flip⟩ := Function.ne_iff.mp ne
  have num : ‖Y s t‖≤b := by simpa [eq,diag ne] using entry_bound E mass i flip
  have paid : |(Y s s).re-(Y t t).re-z|≤b/q := (le_div_iff₀ hq).mpr (by nlinarith only [bad.le,num])
  have gap : (D s s).re-(D t t).re-z =
      ((Y s s).re-(Y t t).re-z)-((E.total s s).re-(E.total t t).re) := by
    rw [eq]; simp only [Matrix.add_apply,Complex.add_re]; ring
  rw [gap]
  apply (abs_sub ..).trans ((add_le_add paid drift).trans_eq ?_)
  dsimp only [F]; ring

/-- Samplewise comparison valid simultaneously for every prescribed failed
pattern and every ratio threshold. Only the realization matching the pattern
is used, before applying any estimate under the disorder law. -/
theorem actual_ratio_window :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ},0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ)
      (A : Region L) (c : Composition L) (hc : FrozenCuts A c) (m : ℕ), (∀ b,c.blocksFun b ≤ m) →
      ∀ (ω : Disorder), failedMask J Δ x L ω=A → ∀ s t : Config L,s≠t → ∀ {z q : ℝ},0<q →
      let Y := repaired A c hc J Δ x ω
      let G := partialFrameEnergy A J Δ (frame A c hc J Δ) (fun j => ω j.val)
      q*|(Y s s).re-(Y t t).re-z|<‖Y s t‖ → |G s-G t-z| ≤
        siteCost m x*(q⁻¹+2*(FreeRotation.changedSites s t).card) := by
  obtain ⟨δ,hδ,run⟩ := repaired_form
  refine ⟨δ,hδ,?_⟩
  intro J x hx sm hop Δ L A c hc m len ω pattern s t ne z q hq Y G bad
  obtain ⟨E,split,diag,form,_,_,bd⟩ := run hx sm hop Δ L A c hc m len ω pattern
  simpa only [form] using compare E split diag bd ne hq bad

/-- Every tested label is evaluated on the same repaired, full first-swept
matrix. A fixed pattern may depend on any of the moved fields. The measure
bound uses the unconditional true diagonal energies of the prescribed cut. -/
theorem joint_ratio_failures :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ},0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ)
      (A : Region L) (c : Composition L) (hc : FrozenCuts A c) (m : ℕ) (_len : ∀ b,c.blocksFun b ≤ m)
      {ι : Type} [Fintype ι] (move : Finset (Fin c.length)) (s t : ι → Config L) (z q : ι → ℝ),
      (∀ i,0<q i) → ∀ {e : ℝ},0<e →
      Function.Surjective (fun h : move → ℝ => fun i => ∑ j : move,(transfer c.index (s i) (t i) j:ℝ)*h j) →
      let Y := repaired A c hc J Δ x
      law {ω | failedMask J Δ x L ω=A ∧ ∀ i,q i*|((Y ω) (s i) (s i)).re-((Y ω) (t i) (t i)).re-z i| <
        ‖(Y ω) (s i) (t i)‖} ≤
        (ENNReal.ofReal (1+e))^(Finset.univ.filter (fun j => c.index j∈move)).card*
          ∏ i, ENNReal.ofReal ((siteCost m x*((q i)⁻¹+2*(FreeRotation.changedSites (s i) (t i)).card))/(2*e)) := by
  obtain ⟨δ,hδ,run⟩ := actual_ratio_window
  refine ⟨δ,hδ,?_⟩
  intro J x hx sm hop Δ L A c hc m len ι _ move s t z q hq e he onto Y
  let U := frame A c hc J Δ
  let G := partialFrameEnergy A J Δ U
  have entries (s t : Config L) : Measurable fun x => (U x : Op L) s t :=
    (measurable_subtype_coe.comp (frame_measurable A c hc J Δ)).eval_matrix
  have mG := measurable_partialFrameEnergy A J Δ U entries
  have sh := partial_frame_energy_shift c.index A J Δ U (frame_shift A c hc J Δ) (frame_charge A c hc J Δ)
  let fee (i : ι) := siteCost m x*((q i)⁻¹+2*(FreeRotation.changedSites (s i) (t i)).card)
  have wins := covariant_windows c.index G mG sh 0 move s t z fee he onto
  obtain ⟨w,hw⟩ := onto (fun _ => 1)
  have ne (i) : s i≠t i := by
    intro eq
    have h := congrFun hw i
    simp [transfer,bareGapCoefficient,eq] at h
  apply (measure_mono ?_).trans wins
  intro ω h i
  have incl := run hx sm hop Δ L A c hc m len ω h.1 (s i) (t i) (ne i) (hq i) (h.2 i)
  simpa only [Nat.zero_add,fee,G,U] using incl

end BoundedMBL.SweptLocalRepairWindows
