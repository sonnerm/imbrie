import imbrie.ext.bounded_mbl.SecondIslandRepair

/-! # Exact repair on the interval hulls of arbitrary retained interactions -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale

variable {L : ℕ} {κ ι : Type} [Fintype κ] [Fintype ι]

/-- A retained term blocks every cut between its anchor and any site it uses. -/
def mergedCut (a : κ → Fin L) (W : κ → Region L) (j : ℕ) : Prop :=
  ∀ t, ∀ x ∈ W t, ((a t).val ≤ j ↔ x.val ≤ j)

theorem same_block_of_cut_agreement (c : Composition L) (x y : Fin L)
    (agree : ∀ j (hj : j+1<L), c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,hj⟩ →
      (x.val ≤ j ↔ y.val ≤ j)) : c.index x = c.index y := by
  suffices h : ∀ (u v : Fin L), u ≤ v →
      (∀ j (hj : j+1<L), c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,hj⟩ →
        (u.val ≤ j ↔ v.val ≤ j)) → c.index u = c.index v by
    rcases le_total x y with le | le
    · exact h x y le agree
    · exact (h y x le fun j hj neq => (agree j hj neq).symm).symm
  intro u v uv hag
  let b := c.index u
  have hu := (HeavyTail.index_eq_iff c b u).mp rfl
  apply Eq.symm
  apply (HeavyTail.index_eq_iff c b v).mpr
  change u.val ≤ v.val at uv
  refine ⟨by omega,?_⟩
  by_contra! far
  let j := c.sizeUpTo b + c.blocksFun b - 1
  have endpt : j+1 = c.sizeUpTo b + c.blocksFun b := by dsimp [j]; omega
  have jl : j+1<L := by omega
  have left : c.index ⟨j,by omega⟩ = b := (HeavyTail.index_eq_iff c b _).mpr ⟨by dsimp; omega,by dsimp; omega⟩
  have cut : c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,jl⟩ := by
    intro e
    have hi := ((HeavyTail.index_eq_iff c b _).mp (e.symm.trans left)).2
    change j+1 < _ at hi
    omega
  have := (hag j jl cut).mp (by omega)
  omega

/-- Diagonalize the retained terms together, including diagonal terms that depend on
mobile spins. A crossing diagonal energy may depend arbitrarily on frozen spectators.
The partition and all gates are constructed from the input. -/
theorem mergedCore_repair (A : Interaction L κ) (a : κ → Fin L) (F : Region L)
    (herm : ∀ t, (A.term t).IsHermitian) (flip : ∀ t, FlipsIn F (A.term t))
    (d : Config L → ℂ) (spect : ∀ s t : Config L, (∀ i ∉ F, s i=t i) → d s=d t)
    (R : Interaction L ι) {μ b : ℝ} (hm : 0≤μ) (hb : 0≤b)
    (bound : R.Bounded μ b) (ints : R.Intervals) :
    ∃ c : Composition L, ∃ S : Frame L,
      (∀ j (hj : j+1<L), c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,hj⟩ ↔ mergedCut a A.region j) ∧
      (∀ Z, BlockClosed c Z → ∀ X, MFI.SupportedOn Z X → MFI.SupportedOn Z (inEigenbasis S X)) ∧
      FlipsIn F S.val ∧ (inEigenbasis S (A.total + diagonal d)).IsDiag ∧
      ∀ m : ℕ, 1 ≤ m → (∀ o, o+m<L → ∃ j, o≤j ∧ j<o+m ∧ mergedCut a A.region j) →
      ∃ E : Interaction L ι, inEigenbasis S (A.total+diagonal d+R.total) =
        inEigenbasis S (A.total+diagonal d)+E.total ∧ E.Intervals ∧
        E.Bounded μ (Real.exp (μ*(2*m))*((2*m+1)*b)) := by
  classical
  obtain ⟨c,hc,hlen⟩ := WeakLink.exists_composition_of_cuts L (mergedCut a A.region)
  let owner (t : κ) := c.index (a t)
  let terms (k : Fin c.length) := Finset.univ.filter fun t => owner t=k
  let H (k : Fin c.length) := ∑ t ∈ terms k, A.term t
  have total : ∑ k, H k = A.total := by
    simp [H,terms,Finset.sum_fiberwise,Interaction.total]
  have hh (k) : (H k).IsHermitian := by
    change (∑ t ∈ terms k, A.term t)ᴴ = _
    simp only [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun t _ => herm t
  have ctrl (k) : ControlledOn F (HeavyTail.blockSites c k) (H k) := by
    constructor
    · intro s u h
      simp only [H,Matrix.sum_apply]
      exact Finset.sum_eq_zero fun t _ => flip t s u h
    · intro i hi P
      apply Commute.sum_right
      intro t ht
      apply A.supported t i
      intro hit
      apply hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have eq := same_block_of_cut_agreement c (a t) i fun j hj h => (hc j hj).mp h t i hit
      exact eq.symm.trans (Finset.mem_filter.mp ht).2
  have fixed (S : Frame L) (hf : FlipsIn F S.val) : Commute S.val (diagonal d) := by
    ext s t
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases eq : ∀ i ∉ F, s i=t i
    · rw [spect s t eq,mul_comm]
    · push Not at eq
      rw [hf s t eq,zero_mul,mul_zero]
  choose U hU diag using fun k => exists_controlled_diagonalizer (ctrl k) (hh k)
  obtain ⟨hd,keep,fl⟩ := rotate_block_product c H (diagonal d) F ctrl (isDiag_diagonal _) fixed U hU diag
  rw [total] at hd
  refine ⟨c,_,hc,keep,fl,hd,?_⟩
  intro m pos windows
  let E := islandTransport c keep R m (hlen m pos windows)
  refine ⟨E,?_,islandTransport_intervals _ _ R _ _ ints,islandTransport_bound_at _ _ R _ _ hm hb bound ints⟩
  rw [show E.total = _ from islandTransport_total c keep R m (hlen m pos windows)]
  simp [inEigenbasis,mul_add,add_mul]

/-- Fixed support-indexed families may contain zero terms at every possible
interval. Erase those support labels before taking connected components. -/
def liveRegions {η : Type} (A : Interaction L η) : Interaction L η := by
  classical
  exact {
    region := fun t => if A.term t=0 then ∅ else A.region t
    term := A.term
    supported := fun t => by
      split_ifs with h
      · rw [h]
        exact fun _ _ _ => Commute.zero_right _
      · exact A.supported t }

/-- Omit spectator-only diagonal supports from the cut geometry. Keeping the zero
terms on empty supports lets the result use fixed index types. -/
def touchingDiagonal {η : Type} (D : Interaction L η) (F : Region L) : Interaction L η where
  region t := if Disjoint (D.region t) F then ∅ else D.region t
  term t := if Disjoint (D.region t) F then 0 else D.term t
  supported t := by
    split_ifs with h
    · exact fun _ _ _ => Commute.zero_right _
    · exact D.supported t

/-- Resolve a physical diagonal into terms touching the active spins and a
spectator energy which is exactly constant on each flip sector. -/
theorem mergedCore_diagonal_split_explicit {η : Type} [Fintype η]
    (D : Interaction L η) (realD : D.RealDiagonal)
    (C : Interaction L κ) (F : Region L)
    (herm : ∀ t, (C.term t).IsHermitian) (flip : ∀ t, FlipsIn F (C.term t)) :
    let A := liveRegions (C.append (touchingDiagonal D F))
    let d := (D.select fun t => Disjoint (D.region t) F).energy
    A.total+diagonal (fun s => (d s : ℂ)) = D.total+C.total ∧
      (∀ s t : Config L, (∀ i ∉ F, s i=t i) → d s=d t) ∧
      (∀ x, (A.term x).IsHermitian) ∧ (∀ x, FlipsIn F (A.term x)) := by
  classical
  let T := touchingDiagonal D F
  let Q := D.select fun t => Disjoint (D.region t) F
  let A := liveRegions (C.append T)
  have split : D.total=T.total+Q.total := by
    rw [Interaction.total,Interaction.total,Interaction.total,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : Disjoint (D.region t) F <;> simp [T,Q,touchingDiagonal,Interaction.select,h]
  have diagQ := (realD.select fun t => Disjoint (D.region t) F).total_eq
  have eq : A.total+diagonal (fun s => (Q.energy s : ℂ)) = D.total+C.total := by
    change (C.append T).total+_= _
    rw [← diagQ,split,Interaction.append_total]; abel
  have sp (s t : Config L) (agree : ∀ i ∉ F, s i=t i) : Q.energy s=Q.energy t := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : Disjoint (D.region x) F
    · apply Q.diagonal_entry_congr
      exact fun j hj => agree j (Finset.disjoint_left.mp h hj)
    · simp [Q,Interaction.select,h]
  have hh (x) : (A.term x).IsHermitian := by
    cases x with
    | inl k => exact herm k
    | inr j =>
      change (if Disjoint (D.region j) F then 0 else D.term j).IsHermitian
      split_ifs
      · exact Matrix.isHermitian_zero
      · rw [realD j]
        exact isHermitian_diagonal_of_self_adjoint _ (by funext i; simp)
  have hf (x) : FlipsIn F (A.term x) := by
    cases x with
    | inl k => exact flip k
    | inr j =>
      change FlipsIn F (if Disjoint (D.region j) F then 0 else D.term j)
      split_ifs
      · exact fun _ _ _ => rfl
      · rw [realD j]
        exact flipsIn_diagonal _ _
  exact ⟨eq,sp,hh,hf⟩

theorem mergedCore_diagonal_split {η : Type} [Fintype η]
    (D : Interaction L η) (realD : D.RealDiagonal)
    (C : Interaction L κ) (F : Region L)
    (herm : ∀ t, (C.term t).IsHermitian) (flip : ∀ t, FlipsIn F (C.term t)) :
    let A := liveRegions (C.append (touchingDiagonal D F))
    ∃ d : Config L → ℝ, A.total+diagonal (fun s => (d s : ℂ)) = D.total+C.total ∧
      (∀ s t : Config L, (∀ i ∉ F, s i=t i) → d s=d t) ∧
      (∀ x, (A.term x).IsHermitian) ∧ (∀ x, FlipsIn F (A.term x)) := by
  exact ⟨_,mergedCore_diagonal_split_explicit D realD C F herm flip⟩

/-- Physical diagonal interactions can cross a merged core at any range. The terms
which read a mobile site contribute their full support to the merge. The remaining
terms stay diagonal in the common repair frame, even if they cross many cuts. -/
theorem mergedCore_repair_interactions {η : Type} [Fintype η]
    (D : Interaction L η) (realD : D.RealDiagonal)
    (C : Interaction L κ) (F : Region L) (a : κ ⊕ η → Fin L)
    (herm : ∀ t, (C.term t).IsHermitian) (flip : ∀ t, FlipsIn F (C.term t))
    (R : Interaction L ι) {μ b : ℝ} (hm : 0≤μ) (hb : 0≤b)
    (bound : R.Bounded μ b) (ints : R.Intervals) :
    let W := (liveRegions (C.append (touchingDiagonal D F))).region
    ∃ c : Composition L, ∃ S : Frame L,
      (∀ j (hj : j+1<L), c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,hj⟩ ↔ mergedCut a W j) ∧
      (∀ Z, BlockClosed c Z → ∀ X, MFI.SupportedOn Z X → MFI.SupportedOn Z (inEigenbasis S X)) ∧
      FlipsIn F S.val ∧ (inEigenbasis S (D.total+C.total)).IsDiag ∧
      ∀ m : ℕ, 1 ≤ m → (∀ o, o+m<L → ∃ j, o≤j ∧ j<o+m ∧ mergedCut a W j) →
      ∃ E : Interaction L ι, inEigenbasis S (D.total+C.total+R.total) =
        inEigenbasis S (D.total+C.total)+E.total ∧ E.Intervals ∧
        E.Bounded μ (Real.exp (μ*(2*m))*((2*m+1)*b)) := by
  let A := liveRegions (C.append (touchingDiagonal D F))
  obtain ⟨d,eq,sp,hh,hf⟩ := mergedCore_diagonal_split D realD C F herm flip
  have h := mergedCore_repair A a F hh hf (fun s => (d s : ℂ))
    (fun s t hag => congrArg Complex.ofReal (sp s t hag)) R hm hb bound ints
  rw [eq] at h
  exact h

end BoundedMBL
