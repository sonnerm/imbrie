import imbrie.FrozenEpochRun
import imbrie.FrozenEpochGrouping
import imbrie.LogCubedBareRunResponse

/-! # Canonical support banks for the entire frozen run -/

noncomputable section
open MBL MBL.Imbrie Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FrozenEpoch

open LogCubedEpochRates LogCubedEpochFootprint Interaction

structure Banks (L : ℕ) where
  D : Interaction L (Region L)
  P : Interaction L (Region L)
  R : Interaction L (Region L)
  E : Interaction L (Region L)

variable {L : ℕ}

def Banks.start (W : ℕ) (X : Interaction L (Region L)) : Banks L where
  D := (LogCubedBareResponse.zeroBank L).bySupport
  P := (LogCubedBareResponse.zeroBank L).bySupport
  R := (X.short W).bySupport
  E := (X.long W).bySupport

def Banks.step (e : Config L → ℝ) (g : ℝ) (d W : ℕ) (old : Region L)
    (loc : ∀ F, LocalEnergyDifferences e F (pad d F)) (b : Banks L) : Banks L :=
  let G := generator e g d old b.R.offPart loc
  let S := accepted e g d old b.R.offPart
  let T := (SweptPulledLie.correction G ((b.D.append b.P).append b.R) S).hermitianPart
  { D := (b.D.append b.R.diagPart).bySupport
    P := (b.P.append (deferred e g d old b.R.offPart)).bySupport
    R := (T.short W).bySupport
    E := ((LogSquaredSweep.errorTransport G b.E).append (T.long W)).bySupport }

def Banks.run (e : Config L → ℝ) (g : ℝ) (d W : ℕ) (old : Region L)
    (loc : ∀ F, LocalEnergyDifferences e F (pad d F)) (X : Interaction L (Region L)) : ℕ → Banks L
  | 0 => Banks.start W X
  | j+1 => (Banks.run e g d W old loc X j).step e g d W old loc

variable {γ t A ν : ℝ} {o : ℤ} {ω : Disorder} {d j slots : ℕ} {marks old : Region L}
  {background : Op L}

structure Banks.Represents (b : Banks L) (x : Stage γ t o ω L A ν j marks background) : Prop where
  diag : x.D.bySupport = b.D
  reserve : x.P.bySupport = b.P
  active : x.R.bySupport = b.R
  error : Discarded x b.E

theorem Banks.start_reached (c : Room A ν d) (U : Frame L) (background : Op L)
    (X : Interaction L (Region L)) (xi : X.Intervals) (herm : ∀ j, (X.term j).IsHermitian)
    (bd : X.Bounded ν (Real.exp (-A)))
    (form : inEigenbasis U (boxHam γ ω o L) = background + X.total) :
    ∃ x : Stage γ t o ω L A ν 0 marks background, Control U x slots ∧
      (Banks.start (width A) X).Represents x := by
  obtain ⟨x,h,D,P,R,E⟩ := start_with_banks c U background X xi herm bd form
  have zero_piece (S : Region L) : (LogCubedBareResponse.zeroBank L).piece S = 0 := by
    unfold Interaction.piece
    apply Finset.sum_eq_zero
    intro T _
    change (if T = S then (0:Op L) else 0) = 0
    split_ifs <;> rfl
  exact ⟨x,h,grouped_ext (fun S => (D S).trans (zero_piece S).symm),
    grouped_ext (fun S => (P S).trans (zero_piece S).symm),R,E⟩

set_option maxHeartbeats 800000 in
theorem Banks.step_reached {κ : Type} [Fintype κ] (c : Room A ν d) (later : j+1 ≤ rotations ν)
    (e : Config L → ℝ) (P : Interaction L κ) (inside : ∀ k, P.term k ≠ 0 → P.region k ⊆ old)
    (loc : ∀ F, LocalEnergyDifferences e F (pad d F))
    (cover : Covers e (gapFloor A) d (width A) old marks) (U₀ : Frame L)
    (x : Stage γ t o ω L A ν j marks (diagonal (fun s => (e s:ℂ))+P.total))
    (h : Control U₀ x slots) (b : Banks L) (rep : b.Represents x)
    (small : 2*generatorMass A j ≤ 1/((slots:ℝ)+1)) :
    ∃ y : Stage γ t o ω L A ν (j+1) marks (diagonal (fun s => (e s:ℂ))+P.total),
      Control U₀ y slots ∧ (b.step e (gapFloor A) d (width A) old loc).Represents y := by
  obtain ⟨y,hy,dy,py,ry,ey⟩ :=
    advance_with_banks c later e P inside loc cover U₀ x h b.E rep.error small
  have D (S : Region L) : x.D.piece S = b.D.piece S := by rw [← rep.diag,piece_grouped]
  have P' (S : Region L) : x.P.piece S = b.P.piece S := by rw [← rep.reserve,piece_grouped]
  have R (S : Region L) : x.R.piece S = b.R.piece S := by rw [← rep.active,piece_grouped]
  let g := gapFloor A
  let G := generator e g d old x.R.offPart loc
  let G' := generator e g d old b.R.offPart loc
  have gen (S : Region L) : G.piece S = G'.piece S := by
    have eq := (generator_bySupport e g d old x.R loc).symm
    rw [rep.active] at eq
    exact congrArg (fun Z : Interaction L (Region L) => Z.term S) eq
  let T := (SweptPulledLie.correction G ((x.D.append x.P).append x.R)
    (accepted e g d old x.R.offPart)).hermitianPart
  let T' := (SweptPulledLie.correction G' ((b.D.append b.P).append b.R)
    (accepted e g d old b.R.offPart)).hermitianPart
  have corr (S : Region L) : T.piece S = T'.piece S := by
    simp only [T,T',hermitianPart_piece]
    apply congrArg (fun M : Op L => (selfAdjointPart ℝ M : Op L))
    exact correction_piece_eq_on S (fun U _ => gen U)
      (fun U _ => by simp only [piece_append,D,P',R])
      (fun U _ => by simp only [FrozenEpoch.accepted_piece,R])
  have err : ((LogSquaredSweep.errorTransport G b.E).append (T.long (width A))).bySupport =
      (b.step e g d (width A) old loc).E := by
    change _ = ((LogSquaredSweep.errorTransport G' b.E).append (T'.long (width A))).bySupport
    apply grouped_ext
    intro S
    simp only [piece_append,long_piece,corr,
      errorTransport_piece_eq_on S (fun U _ => gen U) (fun _ _ => rfl)]
  refine ⟨y,hy,dy.trans (grouped_ext ?_),py.trans (grouped_ext ?_),
    ry.trans (grouped_ext ?_),?_⟩
  · intro S
    simp only [piece_append,diag_piece,D,R]
  · intro S
    simp only [piece_append,FrozenEpoch.deferred_piece,P',R]
  · intro S
    change (T.short (width A)).piece S = (T'.short (width A)).piece S
    simp only [Interaction.short_piece,corr]
  · rw [← err]
    exact ey

theorem Banks.run_reached {κ : Type} [Fintype κ] (c : Room A ν d)
    (small : ∀ j < rotations ν, 2*generatorMass A j ≤ 1/((slots:ℝ)+1)) (e : Config L → ℝ)
    (P : Interaction L κ) (inside : ∀ k, P.term k ≠ 0 → P.region k ⊆ old)
    (loc : ∀ F, LocalEnergyDifferences e F (pad d F))
    (cover : Covers e (gapFloor A) d (width A) old marks) (U : Frame L)
    (X : Interaction L (Region L)) (xi : X.Intervals) (herm : ∀ j, (X.term j).IsHermitian)
    (bd : X.Bounded ν (Real.exp (-A)))
    (form : inEigenbasis U (boxHam γ ω o L) = diagonal (fun s => (e s:ℂ))+P.total+X.total)
    (j : ℕ) (limit : j ≤ rotations ν) :
    ∃ y : Stage γ t o ω L A ν j marks (diagonal (fun s => (e s:ℂ))+P.total), Control U y slots ∧
      (Banks.run e (gapFloor A) d (width A) old loc X j).Represents y := by
  induction j with
  | zero => exact Banks.start_reached c U _ X xi herm bd form
  | succ j ih =>
    obtain ⟨x,h,rep⟩ := ih (Nat.le_of_succ_le limit)
    exact Banks.step_reached c limit e P inside loc cover U x h _ rep
      (small j (Nat.lt_of_succ_le limit))

end ImbrieModel.Multiscale.FrozenEpoch
