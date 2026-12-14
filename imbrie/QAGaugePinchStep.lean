import imbrie.QAGaugePinchTrack

/-! # Charging only positive terms meeting the affected sites

A birth in the zone can be estimated using only assigned positive
terms whose original supports meet the affected set, in addition to
the pending terms and the costs of the absorbed tables.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX.PW
namespace QAGauge.Track
variable {L : ℕ} {Z Z' : GState L} {G : Finset (Fin L)} {D : ℝ}

def contact (G : Finset (Fin L)) (Z : GState L) (η : Z.st.aIdx → ℝ) (i : Z.st.aIdx) :=
  if (Z.st.atom i).IsPos ∧ ¬ Disjoint (I1RLDefs.kindSupp (Z.st.atom i).kind) G then η i else 0

theorem PartialCost.mono {a : Track Z} {E : I1RLDefs.LocIso (QUNear.UL L) Z Z'} {D' : ℝ}
    (ha : PartialCost G a E D) (h : D ≤ D') : PartialCost G a E D' := by
  obtain ⟨p,hp,hq,hc⟩ := ha
  exact ⟨p,hp,hq,hc.trans h⟩

theorem PartialCost.next {a : Track Z} (g : GData Z) (cn : g.tIdx → Bool) (b : g.tIdx → Prop)
    {Y : GState L} (e' : I1RLDefs.LocIso (QUNear.UL L) (QUO2aRun.outR g cn) Y)
    (p : Z.st.aIdx → ℝ) (d : g.tIdx → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∑ i, p i ≤ D)
    (hold : ∀ i : {i // g.asgA i = none}, a.pick i.1 →
      BlockCost G (Z.st.atom i.1).op (Y.st.atom (QUNear.eaU e' (.inl i))).op (a.mark i.1) (p i.1))
    (hnew : ∀ τ, b τ →
      BlockCost G ((QUO2aRun.outAtom g cn (.inr τ)).op) (Y.st.atom (QUNear.eaU e' (.inr τ))).op
        (∑ i ∈ assignedTo g τ, a.piece i) ((∑ i ∈ assignedTo g τ, p i) + d τ)) :
    PartialCost G (a.next g cn b) e' (D + ∑ τ, if b τ then d τ else 0) := by
  refine ⟨Sum.elim (fun i => p i.1) (fun τ =>
    (∑ i ∈ assignedTo g τ, p i) + if b τ then d τ else 0),?_,?_,?_⟩
  · rintro (i|τ)
    · exact hp i.1
    · dsimp only [Sum.elim_inr]
      split
      next h => exact (hnew τ h).nonneg
      next => exact add_nonneg (Finset.sum_nonneg fun _ _ => hp _) le_rfl
  · rintro (i|τ) hi
    · exact hold i hi
    · have hτ : b τ := hi
      dsimp only [Sum.elim_inr]
      rw [ite_eq_left hτ]
      exact hnew τ hτ
  · refine (Fintype.sum_sum_type _).trans_le ?_
    simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
    rw [← add_assoc]
    exact add_le_add ((sum_assigned g p).trans_le hd) le_rfl

theorem asum_block {ι κ : Type} [Fintype ι] [DecidableEq κ] (asg : ι → Option κ) (τ : κ)
    (a b : ι → Op L) (p p' : κ → Op L) (s : Finset ι) (hs : ∀ i, i ∈ s ↔ asg i = some τ)
    (f : ι → Config L → ℝ) (d : ι → ℝ)
    (h : ∀ i ∈ s, BlockCost G (a i) (b i) (f i) (d i)) :
    BlockCost G (QUP4Mat.asum asg a p τ) (QUP4Mat.asum asg b p' τ) (∑ i ∈ s, f i)
      ((∑ i ∈ s, d i) + ‖p' τ - p τ‖) := by
  have he : Finset.univ.filter (fun i => asg i = some τ) = s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs]
  unfold QUP4Mat.asum
  rw [he]
  have hb := (BlockCost.sum h).add (BlockCost.zero (A := p τ) (A' := p' τ) le_rfl)
  rw [add_zero] at hb
  exact hb

end QAGauge.Track
