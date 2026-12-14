import imbrie.ext.bounded_mbl.CoreFreeLieResponse
import imbrie.ext.bounded_mbl.SweptPulledLie
import imbrie.Model

/-! # Coordinate locality of the interaction banks in the first epoch -/

noncomputable section
open MBL MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogCubedEpochFootprint
open Interaction

variable {L : ℕ} {ι κ χ ξ : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype ξ]

/-- All three disorder channels agree within radius `r` of each support
site. The window includes coordinates outside the finite spin box. -/
def Agree (o : ℤ) (r : ℕ) (S : Region L) (ω ω' : Disorder) : Prop :=
  ∀ i ∈ S, ∀ j : ℤ, o+i.val-r ≤ j → j ≤ o+i.val+r →
    field ω j = field ω' j ∧ transverse ω j = transverse ω' j ∧ bond ω j = bond ω' j

theorem Agree.mono {o : ℤ} {r r' : ℕ} {S T : Region L} {ω ω' : Disorder}
    (h : Agree o r' T ω ω') (sub : S ⊆ T) (radius : r ≤ r') : Agree o r S ω ω' := by
  intro i hi j lo up
  exact h i (sub hi) j (by omega) (by omega)

theorem piece_grouped (A : Interaction L ι) (S : Region L) : A.bySupport.piece S = A.piece S := by
  change (∑ T : Region L, if T = S then A.piece T else 0) = _
  rw [Finset.sum_eq_single S] <;> simp_all

theorem piece_append (A : Interaction L ι) (B : Interaction L κ) (S : Region L) :
    (A.append B).piece S = A.piece S+B.piece S := by
  simp only [Interaction.piece, Interaction.append, Fintype.sum_sum_type]
  rfl

omit [Fintype ι] [Fintype κ] in
/-- A nested word reads only generator and source terms with support in its
declared output support, even when some commutators vanish. -/
theorem nested_term_eq_on {A A' : Interaction L ι} {B B' : Interaction L κ} (S : Region L)
    (ha : ∀ j, A.region j ⊆ S → A.term j = A'.term j)
    (hb : ∀ j, B.region j ⊆ S → B.term j = B'.term j) (n : ℕ) :
    ∀ j, (nested A B n).region j ⊆ S → (nested A B n).term j = (nested A' B' n).term j := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    rintro ⟨i,j⟩ inside
    change A.region i ∪ (nested A B n).region j ⊆ S at inside
    have left := ha i (Finset.subset_union_left.trans inside)
    have right := ih j (Finset.subset_union_right.trans inside)
    simp only [nested, bracket, left, right]

theorem nested_piece_eq_on {A A' : Interaction L ι} {B B' : Interaction L κ}
    (regA : A.region = A'.region) (regB : B.region = B'.region) (S : Region L)
    (ha : ∀ j, A.region j ⊆ S → A.term j = A'.term j)
    (hb : ∀ j, B.region j ⊆ S → B.term j = B'.term j) (n : ℕ) :
    (nested A B n).piece S = (nested A' B' n).piece S := by
  unfold Interaction.piece
  apply Finset.sum_congr rfl
  intro j _
  rw [← congrFun (nested_regions regA regB n) j]
  by_cases hit : (nested A B n).region j = S
  · rw [ite_eq_left hit, ite_eq_left hit, nested_term_eq_on S ha hb n j hit.le]
  · simp only [hit, ite_false]

/-- Regrouping by support permits different source and generator labels on
the two samples. Every order, and hence the full Lie tail, reads only
physical support components contained in `S`. -/
theorem lieTail_term_eq_on {A : Interaction L ι} {A' : Interaction L κ}
    {B : Interaction L χ} {B' : Interaction L ξ} (c : ℕ → ℝ) (S : Region L)
    (ha : ∀ T ⊆ S, A.piece T = A'.piece T)
    (hb : ∀ T ⊆ S, B.piece T = B'.piece T) :
    (lieTail A B c).term S = (lieTail A' B' c).term S := by
  have group (C : Interaction L ι) (D : Interaction L χ) :
      lieTail C.bySupport D.bySupport c = lieTail C D c := by
    rw [lieTail_bySupport_generator, lieTail_bySupport_source]
  have group' (C : Interaction L κ) (D : Interaction L ξ) :
      lieTail C.bySupport D.bySupport c = lieTail C D c := by
    rw [lieTail_bySupport_generator, lieTail_bySupport_source]
  rw [← group A B, ← group' A' B']
  apply tsum_congr
  intro n
  rw [piece_scaled, piece_scaled, nested_piece_eq_on (A := A.bySupport) (A' := A'.bySupport)
    (B := B.bySupport) (B' := B'.bySupport) rfl rfl S ha hb n]

/-- The same dependence statement holds for each grouped support of the
exact swept correction, including both families of Lie terms. -/
theorem correction_piece_eq_on {α β : Type} [Fintype α] [Fintype β]
    {A : Interaction L ι} {A' : Interaction L κ} {B : Interaction L χ} {B' : Interaction L ξ}
    {V : Interaction L α} {V' : Interaction L β} (S : Region L)
    (ha : ∀ T ⊆ S, A.piece T = A'.piece T)
    (hb : ∀ T ⊆ S, B.piece T = B'.piece T)
    (hv : ∀ T ⊆ S, V.piece T = V'.piece T) :
    (SweptPulledLie.correction A B V).piece S = (SweptPulledLie.correction A' B' V').piece S := by
  have kept (T) (hT : T ⊆ S) :
      (SweptPulledLie.kept B V).piece T = (SweptPulledLie.kept B' V').piece T := by
    simp only [SweptPulledLie.kept, piece_append, piece_scaled, hb T hT, hv T hT]
  simp only [SweptPulledLie.correction, piece_append, lieTail_piece,
    lieTail_term_eq_on elimCoeff S ha hv, lieTail_term_eq_on transportCoeff S ha kept]

end ImbrieModel.Multiscale.LogCubedEpochFootprint
