import imbrie.Prefix

/-! A local ordinary sector for the raw residual of each pending origin. -/
noncomputable section
open MBL Matrix BoundedMBL.Interaction
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Prefix
open Birth.Stage (Cutoff Numerics)
variable {L : ℕ}

def residual (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (x : Regular L) : Regular L :=
  let g := invert χ n ω o x
  {x with row := fun s => x.row s - gap ω o x s * g.row s
          reads := fun s t h => by dsimp only; rw [x.reads s t h, gap_reads ω o x s t h, g.reads s t h]
          paired := fun s => by
            have h : gap ω o x (s+x.flip) = -gap ω o x s := by simp [gap,GraphRecursion.add_cancel_right]
            have hp : g.row (s+x.flip) = -g.row s := g.paired s
            simp [h,hp,x.paired]}

theorem residual_value (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (x : Regular L) :
    (residual χ n ω o x).value = ad (invert χ n ω o x).value (bareDiagonal ω o L) + x.value := by
  ext s t
  simp only [Term.value,ad_apply,bareDiagonal,Matrix.add_apply,Matrix.sub_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul,GraphRotation.op,residual,invert,gap]
  split <;> rename_i h
  · subst t
    simp only [↓reduceIte]
    push_cast
    ring
  · simp [h]

theorem fresh_words (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (j : ℕ)
    (gs : List (Generator L)) (x : Regular L) :
    HasSum (fun k => total ((layer gs [residual χ n ω o x] k).map (scale ((k+1).factorial : ℝ)⁻¹)))
      (fresh j (bareDiagonal ω o L) (total gs) (invert χ n ω o) x).current := by
  apply (GraphRotation.ConnectorGraded.Exact.defectSum_hasSum _ _).congr_fun
  intro k
  simp [scaled_total,layer_total,residual_value]

theorem residual_filter (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (x : Regular L)
    (s : Config L) : (residual χ n ω o x).row s =
      (1-χ.χ (gap ω o x s / cutoff n ω o x.visit)) * x.row s := by
  change x.row s - gap ω o x s * (χ.fδ _ (gap ω o x s) * x.row s) = _
  by_cases h : gap ω o x s = 0
  · simp [h,χ.zero 0 (by norm_num)]
  · unfold Cutoff.fδ
    field_simp

theorem full_words (gs : List (Generator L)) (xs : List (Regular L)) :
    HasSum (fun k => total ((layer gs xs k).map (scale (k.factorial : ℝ)⁻¹)))
      (conjugate (total gs) (total xs)) := by
  apply (hasSum_ad _ _).congr_fun
  intro k
  simp [scaled_total,layer_total]

/-- An individual sector in the expansion of a tail, before the scalar from each rotation. -/
inductive Tail.Occurs {N : ℕ} : Tail L N → Regular L → Prop where
  | series {words above conv k x} (hx : x ∈ words k) : Occurs (.series words above conv) x
  | rotate {gs t x k y} (hx : Occurs t x) (hy : y ∈ layer gs [x] k) : Occurs (.rotate gs t) y
  | left {t u x} (hx : Occurs t x) : Occurs (.add t u) x
  | right {t u x} (hx : Occurs u x) : Occurs (.add t u) x

theorem tail_floor {N : ℕ} {t : Tail L N} {x : Regular L} (h : t.Occurs x) : N < x.degree := by
  have monotone (gs : List (Generator L)) (xs : List (Regular L)) (hs : ∀ z ∈ xs, N < z.degree)
      (k : ℕ) : ∀ z ∈ layer gs xs k, N < z.degree := by
    induction k with
    | zero => exact hs
    | succ k ih =>
      intro z hz
      obtain ⟨g,_,hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨y,hy,hz⟩ := List.mem_flatMap.mp hz
      split at hz
      · obtain rfl := List.mem_singleton.mp hz
        exact (ih y hy).trans_le (Nat.le_add_left ..)
      · contradiction
  induction h with
  | @series words above conv k x hx => exact above k x hx
  | rotate _ hy ih => exact monotone _ _ (by simpa using ih) _ _ hy
  | left _ ih | right _ ih => exact ih

end ImbrieModel.Prefix
