import imbrie.LogCubedEpochFootprint
import imbrie.FiniteOrderTrial

/-! # Support regrouping and coordinate reads of the bare trial -/

noncomputable section
open MBL MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogCubedEpochFootprint
open Interaction FiniteOrderTrial FiniteScaleHull

variable {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

private def diagMap : Op L →+ Op L where
  toFun := realDiag
  map_zero' := by simp [realDiag]
  map_add' X Y := by simp only [realDiag, Matrix.add_apply, Complex.add_re, Complex.ofReal_add, ← Matrix.diagonal_add]

@[simp] private theorem diagMap_apply (X : Op L) : diagMap X = realDiag X := rfl

def offMap : Op L →+ Op L := AddMonoidHom.id _ - diagMap

@[simp] theorem offMap_apply (X : Op L) : offMap X = X-realDiag X := by simp [offMap]

def swMap (e : Config L → ℝ) : Op L →+ Op L where
  toFun := swGenerator e
  map_zero' := by ext; simp [swGenerator]
  map_add' X Y := by ext; simp [swGenerator, mul_add]

@[simp] theorem swMap_apply (e : Config L → ℝ) (X : Op L) : swMap e X = swGenerator e X := rfl

def selectMap (p : Region L → Prop) (S : Region L) : Op L →+ Op L :=
  if p S then offMap else 0

theorem regroup_map (A B : Interaction L ι) (W : Region L → Region L)
    (f : Region L → Op L →+ Op L) (reg : ∀ j, B.region j = W (A.region j))
    (term : ∀ j, B.term j = f (A.region j) (A.term j)) (S : Region L) :
    B.piece S = ∑ K : Region L, if W K = S then f K (A.piece K) else 0 := by
  simp only [Interaction.piece, reg, term]
  calc
    _ = ∑ j, ∑ K : Region L, if A.region j = K then (if W K = S then f K (A.term j) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (A.region j)]
      · simp
      · intro K _ ne
        simp [Ne.symm ne]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro K _
      by_cases hit : W K = S
      · simp only [hit, ite_true, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases eq : A.region j = K <;> simp [eq]
      · simp [hit]

theorem regroup_same (A B : Interaction L ι) (f : Region L → Op L →+ Op L)
    (reg : ∀ j, B.region j = A.region j) (term : ∀ j, B.term j = f (A.region j) (A.term j))
    (S : Region L) : B.piece S = f S (A.piece S) := by
  rw [regroup_map A B id f reg term, Finset.sum_eq_single S] <;> simp_all

theorem diag_piece (A : Interaction L ι) (S : Region L) : A.diagPart.piece S = realDiag (A.piece S) :=
  regroup_same A A.diagPart (fun _ => diagMap) (fun _ => rfl) (fun _ => rfl) S

theorem short_piece (A : Interaction L ι) (w : ℕ) (S : Region L) :
    (A.short w).piece S = if S.card < w then A.piece S else 0 := by
  let f (T : Region L) : Op L →+ Op L := if T.card < w then AddMonoidHom.id _ else 0
  have eq := regroup_same A (A.short w) f (fun _ => rfl) (fun j => by
    by_cases h : (A.region j).card < w <;> simp [f, Interaction.short, Interaction.select, h]) S
  by_cases h : S.card < w <;> simpa [f, h] using eq

theorem accepted_piece (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) (A : Interaction L ι) (S : Region L) :
    (accepted w g o ω A).piece S = if passes w g o ω S then A.piece S-realDiag (A.piece S) else 0 := by
  have eq := regroup_same A (accepted w g o ω A) (selectMap (passes w g o ω)) (fun _ => rfl)
    (fun j => by
      by_cases h : passes w g o ω (A.region j) <;>
        simp [accepted, Interaction.select, selectMap, offMap, Interaction.offPart, Interaction.difference,
          Interaction.diagPart, h]) S
  by_cases h : passes w g o ω S <;> simpa [selectMap, offMap, h] using eq

theorem deferred_piece (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) (A : Interaction L ι) (S : Region L) :
    (deferred w g o ω A).piece S = if ¬passes w g o ω S then A.piece S-realDiag (A.piece S) else 0 := by
  have eq := regroup_same A (deferred w g o ω A) (selectMap fun S => ¬passes w g o ω S)
    (fun _ => rfl) (fun j => by
      by_cases h : passes w g o ω (A.region j) <;>
        simp [deferred, Interaction.select, selectMap, offMap, Interaction.offPart, Interaction.difference,
          Interaction.diagPart, h]) S
  by_cases h : passes w g o ω S <;> simpa [selectMap, offMap, h] using eq

theorem generator_piece (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) (A : Interaction L ι) (S : Region L) :
    (generator w g o ω A).piece S = ∑ K : Region L,
      if pad 1 K = S then swGenerator (bareEnergy ω o) ((accepted w g o ω A).piece K) else 0 :=
  regroup_map (accepted w g o ω A) (generator w g o ω A) (pad 1) (fun _ => swMap (bareEnergy ω o))
    (fun _ => rfl) (fun _ => rfl) S

theorem grouped_ext {A : Interaction L ι} {B : Interaction L κ}
    (h : ∀ S, A.piece S = B.piece S) : A.bySupport = B.bySupport := by
  have equality {X Y : Interaction L (Region L)} (reg : X.region = Y.region) (terms : X.term = Y.term) : X = Y := by
    cases X
    cases Y
    congr
  exact equality rfl (funext h)

theorem accepted_bySupport (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) (A : Interaction L ι) :
    (accepted w g o ω A.bySupport).bySupport = (accepted w g o ω A).bySupport := by
  apply grouped_ext
  intro S
  rw [accepted_piece, accepted_piece, piece_grouped]

theorem deferred_bySupport (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) (A : Interaction L ι) :
    (deferred w g o ω A.bySupport).bySupport = (deferred w g o ω A).bySupport := by
  apply grouped_ext
  intro S
  rw [deferred_piece, deferred_piece, piece_grouped]

theorem generator_bySupport (w : ℕ) (g : ℝ) (o : ℤ) (ω : Disorder) (A : Interaction L ι) :
    (generator w g o ω A.bySupport).bySupport = (generator w g o ω A).bySupport := by
  apply grouped_ext
  intro S
  simp_rw [generator_piece, accepted_piece, piece_grouped]

theorem chunk_eq {o : ℤ} {r : ℕ} {S : Region L} {ω ω' : Disorder} (h : Agree o r S ω ω')
    {i : Fin L} (hi : i ∈ S) : chunk o i.val r ω = chunk o i.val r ω' := by
  funext q
  rcases q with ⟨a, j⟩
  let z : ℤ := o+i.val-r+j.val
  have reads := h i hi z (by dsimp [z]; omega) (by have := j.isLt; dsimp [z]; omega)
  fin_cases a
  · exact reads.1
  · exact reads.2.1
  · exact reads.2.2

theorem passes_congr {w : ℕ} {g : ℝ} {o : ℤ} {S : Region L} {ω ω' : Disorder}
    (h : Agree o (w+2) S ω ω') : passes w g o ω S ↔ passes w g o ω' S := by
  by_cases ne : S.Nonempty
  · rw [passes_of_nonempty w g o ω ne, passes_of_nonempty w g o ω' ne, chunk_eq h (S.min'_mem ne)]
  · simp [passes, center, ne]

/-- An eligible bare gap reads the longitudinal field and both incident
bonds of each changed site. -/
theorem bare_gap_congr {o : ℤ} {S : Region L} {ω ω' : Disorder} (h : Agree o 1 S ω ω')
    (s u : Config L) (same : ∀ j ∉ S, s j = u j) :
    bareEnergy ω o s-bareEnergy ω o u = bareEnergy ω' o s-bareEnergy ω' o u := by
  induction S using Finset.induction_on generalizing s with
  | empty => rw [funext fun j => same j (by simp)]; simp
  | insert i S hi ih =>
    have hS := h.mono (Finset.subset_insert i S) (le_refl 1)
    by_cases eq : s i = u i
    · apply ih hS s
      intro j hj
      by_cases sameSite : j = i
      · simpa [sameSite] using eq
      · exact same j (by simp [sameSite,hj])
    · let v := flip s i
      have after : ∀ j ∉ S, v j = u j := by
        intro j hj
        by_cases sameSite : j = i
        · subst j
          change flip s i i = u i
          rw [flip_same]
          generalize s i = a at eq ⊢
          generalize u i = b at eq ⊢
          fin_cases a <;> fin_cases b <;> simp_all
        · rw [show v j = s j from flip_other s sameSite]
          exact same j (by simp [sameSite,hj])
      have reads (j : ℤ) (lo : o+i.val-1 ≤ j) (up : j ≤ o+i.val+1) :=
        h i (Finset.mem_insert_self ..) j (by simpa using lo) (by simpa using up)
      have first : bareEnergy ω o s-bareEnergy ω o v = bareEnergy ω' o s-bareEnergy ω' o v := by
        dsimp only [v]
        rw [bareEnergy_flip_sub, bareEnergy_flip_sub, (reads _ (by linarith) (by linarith)).1,
          (reads (o+i.val-1) le_rfl (by linarith)).2.2, (reads (o+i.val) (by linarith) (by linarith)).2.2]
      linarith only [first, ih hS v after]

theorem accepted_piece_congr {w : ℕ} {g : ℝ} {o : ℤ} {S : Region L} {ω ω' : Disorder}
    {A : Interaction L ι} {B : Interaction L κ}
    (h : Agree o (w+2) S ω ω') (eq : A.piece S = B.piece S) :
    (accepted w g o ω A).piece S = (accepted w g o ω' B).piece S := by
  rw [accepted_piece, accepted_piece, eq, propext (passes_congr h)]

theorem deferred_piece_congr {w : ℕ} {g : ℝ} {o : ℤ} {S : Region L} {ω ω' : Disorder}
    {A : Interaction L ι} {B : Interaction L κ}
    (h : Agree o (w+2) S ω ω') (eq : A.piece S = B.piece S) :
    (deferred w g o ω A).piece S = (deferred w g o ω' B).piece S := by
  rw [deferred_piece, deferred_piece, eq, propext (passes_congr h)]

/-- The physical trial generator for a grouped support needs only the bare
gap and test coordinates and the source pieces inside that support. -/
theorem generator_piece_congr {w : ℕ} {g : ℝ} {o : ℤ} {S : Region L} {ω ω' : Disorder}
    {A : Interaction L ι} {B : Interaction L κ}
    (h : Agree o (w+2) S ω ω') (eq : ∀ K ⊆ S, A.piece K = B.piece K) :
    (generator w g o ω A).piece S = (generator w g o ω' B).piece S := by
  rw [generator_piece, generator_piece]
  apply Finset.sum_congr rfl
  intro K _
  by_cases region : pad 1 K = S
  · have sub : K ⊆ S := by
      intro j hj
      rw [← region]
      exact Finset.mem_biUnion.mpr ⟨j, hj, by simp [ball]⟩
    have nearby := h.mono sub (le_refl (w+2))
    simp only [region, ite_true, ← accepted_piece_congr nearby (eq K sub)]
    let V := (accepted w g o ω A).piece K
    have support : MFI.SupportedOn K V := (accepted w g o ω A).bySupport.supported K
    change swGenerator (bareEnergy ω o) V = swGenerator (bareEnergy ω' o) V
    ext s u
    by_cases zero : V s u = 0
    · simp [swGenerator, zero]
    · have same (j) (out : j ∉ K) : s j = u j := by
        by_contra ne
        exact zero (HeavyTail.apply_eq_zero_of_commute_z V j (support j out (pauli 2)).symm s u ne)
      simp only [swGenerator, Matrix.of_apply, bare_gap_congr (h.mono sub (by omega)) s u same]
  · simp only [region, ite_false]

theorem bareFlips_piece_congr {γ : ℝ} {o : ℤ} {S : Region L} {r : ℕ} {ω ω' : Disorder}
    (h : Agree o r S ω ω') : (bareFlips γ ω o L).piece S = (bareFlips γ ω' o L).piece S := by
  unfold Interaction.piece
  apply Finset.sum_congr rfl
  intro j _
  change (if ({j} : Region L) = S then flipTerm γ ω o j else 0) =
    (if ({j} : Region L) = S then flipTerm γ ω' o j else 0)
  by_cases eq : ({j} : Region L) = S
  · have reads := (h j (eq ▸ Finset.mem_singleton_self j) (o+j.val) (by omega) (by omega)).2.1
    simp only [eq, ite_true, flipTerm, reads]
  · simp only [eq, ite_false]

end ImbrieModel.Multiscale.LogCubedEpochFootprint
