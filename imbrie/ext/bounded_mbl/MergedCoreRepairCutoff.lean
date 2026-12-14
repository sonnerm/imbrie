import imbrie.ext.bounded_mbl.MergedCoreRepair

/-! # Size cutoff for general merged resonances -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale

variable {L : ℕ} {κ ι : Type} [Fintype κ] [Fintype ι]

/-- Suppress every term whose owning merged block exceeds the size cutoff. -/
def mergedSmall (A : Interaction L κ) (a : κ → Fin L) (c : Composition L) (m : ℕ) :
    Interaction L κ where
  region t := if c.blocksFun (c.index (a t)) ≤ m then A.region t else ∅
  term t := if c.blocksFun (c.index (a t)) ≤ m then A.term t else 0
  supported t := by split_ifs <;> first | exact A.supported t | exact fun _ _ _ => Commute.zero_right _

omit [Fintype κ] in
private theorem mergedCut_mono (a : κ → Fin L) {W V : κ → Region L}
    (sub : ∀ t, W t ⊆ V t) {j : ℕ} (h : mergedCut a V j) : mergedCut a W j :=
  fun t x hx => h t x (sub t hx)

omit [Fintype κ] in
theorem mergedSmall_windows (A : Interaction L κ) (a : κ → Fin L) (c : Composition L)
    (hc : ∀ j (hj : j+1<L), c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,hj⟩ ↔ mergedCut a A.region j)
    (m : ℕ) (hm : 1 ≤ m) (o : ℕ) (ho : o+m<L) :
    ∃ j, o≤j ∧ j<o+m ∧ mergedCut a (mergedSmall A a c m).region j := by
  let i : Fin L := ⟨o,by omega⟩
  let k := c.index i
  have hi := (HeavyTail.index_eq_iff c k i).mp rfl
  change c.sizeUpTo k ≤ o ∧ o < c.sizeUpTo k + c.blocksFun k at hi
  by_cases small : c.blocksFun k ≤ m
  · let j := c.sizeUpTo k+c.blocksFun k-1
    have endpt : j+1=c.sizeUpTo k+c.blocksFun k := by dsimp [j]; omega
    have jl : j+1<L := by omega
    have left : c.index ⟨j,by omega⟩=k := (HeavyTail.index_eq_iff c k _).mpr ⟨by dsimp; omega,by dsimp; omega⟩
    have cut : c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,jl⟩ := by
      intro e
      have hi' := ((HeavyTail.index_eq_iff c k _).mp (e.symm.trans left)).2
      change j+1 < _ at hi'
      omega
    refine ⟨j,by omega,by omega,mergedCut_mono a (fun t => ?_) ((hc j jl).mp cut)⟩
    change (if _ then A.region t else ∅) ⊆ A.region t
    split_ifs <;> simp
  · refine ⟨o,le_rfl,by omega,?_⟩
    intro t x hx
    change x ∈ (if _ then A.region t else ∅) at hx
    split_ifs at hx with short
    · have same := same_block_of_cut_agreement c (a t) x fun j hj h => (hc j hj).mp h t x hx
      let b := c.index (a t)
      have ha := (HeavyTail.index_eq_iff c b (a t)).mp rfl
      have hxx := (HeavyTail.index_eq_iff c b x).mp same.symm
      by_contra ne
      have mid : c.index i = b := (HeavyTail.index_eq_iff c b i).mpr (by
        change c.sizeUpTo b ≤ o ∧ o < c.sizeUpTo b + c.blocksFun b
        omega)
      exact small (by change c.blocksFun (c.index i) ≤ m; rwa [mid])
    · simp at hx

theorem agree_at_boundary (c : Composition L) (x y : Fin L) (eq : c.index x = c.index y)
    (j : ℕ) (hj : j+1<L) (cut : c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,hj⟩) :
    x.val≤j ↔ y.val≤j := by
  let b := c.index x
  have hx := (HeavyTail.index_eq_iff c b x).mp rfl
  have hy := (HeavyTail.index_eq_iff c b y).mp eq.symm
  by_contra ne
  apply cut
  have h₁ : c.index ⟨j,by omega⟩=b := (HeavyTail.index_eq_iff c b _).mpr ⟨by dsimp; omega,by dsimp; omega⟩
  have h₂ : c.index ⟨j+1,hj⟩=b := (HeavyTail.index_eq_iff c b _).mpr ⟨by dsimp; omega,by dsimp; omega⟩
  exact h₁.trans h₂.symm

/-- All small merged components are repaired simultaneously. The unrepaired terms
stay in their original oversized components at full strength. Ordinary input errors
incur only the cutoff transport cost, independently of the largest merged core. -/
theorem mergedCore_cutoff_preserves (A : Interaction L κ) (a : κ → Fin L) (F : Region L)
    (herm : ∀ t, (A.term t).IsHermitian) (flip : ∀ t, FlipsIn F (A.term t))
    (d : Config L → ℂ) (spect : ∀ s t : Config L, (∀ i ∉ F, s i=t i) → d s=d t)
    (m : ℕ) (hm : 1 ≤ m) (R : Interaction L ι) {μ b : ℝ} (hμ : 0≤μ) (hb : 0≤b)
    (bound : R.Bounded μ b) (ints : R.Intervals) :
    ∃ c : Composition L, ∃ S : Frame L, ∃ B : Interaction L κ, ∃ E : Interaction L ι,
      (∀ j (hj : j+1<L), c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,hj⟩ ↔ mergedCut a A.region j) ∧
      (∀ k X, MFI.SupportedOn (HeavyTail.blockSites c k) X →
        MFI.SupportedOn (HeavyTail.blockSites c k) (inEigenbasis S X)) ∧
      FlipsIn F S.val ∧
      (inEigenbasis S ((mergedSmall A a c m).total+diagonal d)).IsDiag ∧
      inEigenbasis S (A.total+diagonal d+R.total) =
        inEigenbasis S ((mergedSmall A a c m).total+diagonal d)+B.total+E.total ∧
      (∀ t, B.term t ≠ 0 → m<c.blocksFun (c.index (a t)) ∧
        B.region t=HeavyTail.blockSites c (c.index (a t)) ∧ ‖B.term t‖=‖A.term t‖) ∧
      E.Intervals ∧ E.Bounded μ (Real.exp (μ*(2*m))*((2*m+1)*b)) := by
  classical
  obtain ⟨c,hc,_⟩ := WeakLink.exists_composition_of_cuts L (mergedCut a A.region)
  let T := mergedSmall A a c m
  let big (t : κ) := m<c.blocksFun (c.index (a t))
  have hh (t) : (T.term t).IsHermitian := by
    change (if _ then A.term t else 0).IsHermitian
    split_ifs <;> first | exact herm t | exact Matrix.isHermitian_zero
  have hf (t) : FlipsIn F (T.term t) := by
    change FlipsIn F (if _ then A.term t else 0)
    split_ifs <;> first | exact flip t | exact fun _ _ _ => rfl
  obtain ⟨v,S,hv,keep,fl,diag,trans⟩ := mergedCore_repair T a F hh hf d spect R hμ hb bound ints
  obtain ⟨E,he,ei,eb⟩ := trans m hm (mergedSmall_windows A a c hc m hm)
  have sub (t) : T.region t ⊆ A.region t := by
    change (if _ then A.region t else ∅) ⊆ A.region t
    split_ifs <;> simp
  have refines (x y : Fin L) (eq : v.index x=v.index y) : c.index x=c.index y :=
    same_block_of_cut_agreement c x y fun j hj cut =>
      agree_at_boundary v x y eq j hj ((hv j hj).mpr (mergedCut_mono a sub ((hc j hj).mp cut)))
  have closed (k : Fin c.length) : BlockClosed v (HeavyTail.blockSites c k) := by
    intro q
    by_cases dis : Disjoint (HeavyTail.blockSites v q) (HeavyTail.blockSites c k)
    · exact Or.inr dis
    obtain ⟨x,hx,hk⟩ := Finset.not_disjoint_iff.mp dis
    refine Or.inl fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact (refines y x ((Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm)).trans
      (Finset.mem_filter.mp hk).2
  let Q := A.select big
  let B : Interaction L κ := {
    region := fun t => HeavyTail.blockSites c (c.index (a t))
    term := fun t => inEigenbasis S (Q.term t)
    supported := fun t => keep _ (closed _) _ ((Q.supported t).mono fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(same_block_of_cut_agreement c (a t) x
        fun j hj cut => (hc j hj).mp cut t x hx).symm⟩) }
  have bt : B.total=inEigenbasis S Q.total := by
    simp [B,Interaction.total,inEigenbasis,Finset.mul_sum,Finset.sum_mul]
  have split : A.total=T.total+Q.total := by
    rw [Interaction.total,Interaction.total,Interaction.total,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : c.blocksFun (c.index (a t)) ≤ m <;>
      simp [T,Q,big,Interaction.select,mergedSmall,h,lt_of_not_ge,not_lt_of_ge]
  refine ⟨c,S,B,E,hc,fun k X => keep _ (closed k) X,fl,diag,?_,?_,ei,eb⟩
  · rw [split,bt,show T.total+Q.total+diagonal d+R.total=(T.total+diagonal d+R.total)+Q.total by abel,
      show inEigenbasis S (T.total+diagonal d+R.total+Q.total)=
        inEigenbasis S (T.total+diagonal d+R.total)+inEigenbasis S Q.total by simp [inEigenbasis,mul_add,add_mul],
      he]
    abel
  · intro t nz
    by_cases h : big t
    · exact ⟨h,rfl,by simp [B,Q,Interaction.select,h,norm_inEigenbasis]⟩
    · exact False.elim (nz (by simp [B,Q,Interaction.select,h,inEigenbasis]))

theorem mergedCore_cutoff (A : Interaction L κ) (a : κ → Fin L) (F : Region L)
    (herm : ∀ t, (A.term t).IsHermitian) (flip : ∀ t, FlipsIn F (A.term t))
    (d : Config L → ℂ) (spect : ∀ s t : Config L, (∀ i ∉ F, s i=t i) → d s=d t)
    (m : ℕ) (hm : 1 ≤ m) (R : Interaction L ι) {μ b : ℝ} (hμ : 0≤μ) (hb : 0≤b)
    (bound : R.Bounded μ b) (ints : R.Intervals) :
    ∃ c : Composition L, ∃ S : Frame L, ∃ B : Interaction L κ, ∃ E : Interaction L ι,
      (∀ j (hj : j+1<L), c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,hj⟩ ↔ mergedCut a A.region j) ∧
      FlipsIn F S.val ∧
      (inEigenbasis S ((mergedSmall A a c m).total+diagonal d)).IsDiag ∧
      inEigenbasis S (A.total+diagonal d+R.total) =
        inEigenbasis S ((mergedSmall A a c m).total+diagonal d)+B.total+E.total ∧
      (∀ t, B.term t ≠ 0 → m<c.blocksFun (c.index (a t)) ∧
        B.region t=HeavyTail.blockSites c (c.index (a t)) ∧ ‖B.term t‖=‖A.term t‖) ∧
      E.Intervals ∧ E.Bounded μ (Real.exp (μ*(2*m))*((2*m+1)*b)) := by
  obtain ⟨c,S,B,E,hc,_,h⟩ := mergedCore_cutoff_preserves A a F herm flip d spect m hm R hμ hb bound ints
  exact ⟨c,S,B,E,hc,h⟩

/-- Cutoff repair in the scale coordinates. A long diagonal interaction that sees
a mobile spin is merged and may be reserved. A diagonal term seeing only frozen
spins is installed without enlarging any component. -/
theorem mergedCore_cutoff_interactions {η : Type} [Fintype η]
    (D : Interaction L η) (realD : D.RealDiagonal)
    (C : Interaction L κ) (F : Region L) (a : κ ⊕ η → Fin L)
    (herm : ∀ t, (C.term t).IsHermitian) (flip : ∀ t, FlipsIn F (C.term t))
    (m : ℕ) (hm : 1 ≤ m) (R : Interaction L ι) {μ b : ℝ} (hμ : 0≤μ) (hb : 0≤b)
    (bound : R.Bounded μ b) (ints : R.Intervals) :
    let A := liveRegions (C.append (touchingDiagonal D F))
    ∃ c : Composition L, ∃ S : Frame L, ∃ K : Op L,
      ∃ B : Interaction L (κ ⊕ η), ∃ E : Interaction L ι,
      (∀ j (hj : j+1<L), c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,hj⟩ ↔ mergedCut a A.region j) ∧
      FlipsIn F S.val ∧ K.IsDiag ∧ K.IsHermitian ∧
      inEigenbasis S (D.total+C.total+R.total)=K+B.total+E.total ∧
      (∀ t, B.term t ≠ 0 → m<c.blocksFun (c.index (a t)) ∧
        B.region t = HeavyTail.blockSites c (c.index (a t)) ∧ ‖B.term t‖=‖A.term t‖) ∧
      E.Intervals ∧ E.Bounded μ (Real.exp (μ*(2*m))*((2*m+1)*b)) := by
  let A := liveRegions (C.append (touchingDiagonal D F))
  obtain ⟨d,eq,sp,hh,hf⟩ := mergedCore_diagonal_split D realD C F herm flip
  obtain ⟨c,S,B,E,hc,fl,di,form,large,ei,eb⟩ := mergedCore_cutoff A a F hh hf
    (fun s => (d s : ℂ)) (fun s t h => congrArg Complex.ofReal (sp s t h)) m hm R hμ hb bound ints
  rw [eq] at form
  refine ⟨c,S,_,B,E,hc,fl,di,isHermitian_inEigenbasis (IsHermitian.add ?_ ?_),form,large,ei,eb⟩
  · let T := mergedSmall A a c m
    change (∑ t, T.term t)ᴴ=_
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro t _
    change (if _ then A.term t else 0).IsHermitian
    split_ifs <;> first | exact hh t | exact Matrix.isHermitian_zero
  · exact isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)

end BoundedMBL
