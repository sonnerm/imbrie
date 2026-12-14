import imbrie.ext.bounded_mbl.Elimination

/-! # Regrouping an absolutely convergent local expansion by its support -/

open MBL Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL.Interaction

universe u
variable {L : ℕ} {ι : Type u} [Fintype ι]

/-- Combine terms on the identical set of physical sites. -/
def piece (V : Interaction L ι) (S : Finset (Fin L)) : Op L :=
  ∑ x, if V.region x = S then V.term x else 0

private def pieceMass (V : Interaction L ι) (μ : ℝ) (S : Finset (Fin L)) :=
  ∑ x, if V.region x = S then V.weight μ x else 0

private theorem pieceMass_nonneg (V : Interaction L ι) (μ : ℝ) (S : Finset (Fin L)) :
    0 ≤ pieceMass V μ S := Finset.sum_nonneg fun x _ => by split_ifs <;> first | exact weight_nonneg .. | rfl

private theorem piece_weight_le (V : Interaction L ι) (μ : ℝ) (S : Finset (Fin L)) :
    Real.exp (μ*S.card)*‖piece V S‖ ≤ pieceMass V μ S := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : V.region x=S <;> simp [h,weight]

private theorem piece_support (V : Interaction L ι) (S : Finset (Fin L)) : MFI.SupportedOn S (piece V S) := by
  intro j hj P
  apply Commute.sum_right
  intro x _
  split_ifs with h
  · exact V.supported x j (h ▸ hj) P
  · exact Commute.zero_right _

private theorem sum_piece (V : Interaction L ι) : ∑ S, piece V S = V.total := by
  simp only [piece,Finset.sum_comm (s := Finset.univ (α := Finset (Fin L))) (t := Finset.univ (α := ι))]
  simp [total]

private theorem sum_pieceMass (V : Interaction L ι) (μ : ℝ) (i : Fin L) :
    (∑ S : Finset (Fin L), if i ∈ S then pieceMass V μ S else 0) = siteMass V μ i := by
  calc
    _ = ∑ S : Finset (Fin L), ∑ x, if V.region x=S then (if i ∈ V.region x then V.weight μ x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hi : i ∈ S
      · simp only [hi,ite_true,pieceMass]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : V.region x=S <;> simp [hx,hi]
      · simp only [hi,ite_false]
        symm
        apply Finset.sum_eq_zero
        intro x _
        by_cases hx : V.region x=S <;> simp [hx,hi]
    _ = _ := by rw [Finset.sum_comm]; simp [siteMass]

/-- Use the physical support itself as the label, combining duplicate supports. -/
def bySupport (A : Interaction L ι) : Interaction L (Finset (Fin L)) :=
  ⟨id,piece A,piece_support A⟩

theorem bySupport_total (A : Interaction L ι) : A.bySupport.total = A.total := sum_piece A

theorem bySupport_bounded {A : Interaction L ι} {μ b : ℝ} (h : A.Bounded μ b) :
    A.bySupport.Bounded μ b := by
  intro i
  apply le_trans _ (h i)
  change _ ≤ siteMass A μ i
  rw [← sum_pieceMass]
  apply Finset.sum_le_sum; intro S _
  by_cases hi : i ∈ S
  · simpa [bySupport,weight,hi] using piece_weight_le A μ S
  · simp [bySupport,hi]

theorem bySupport_witness (A : Interaction L ι) (S : Finset (Fin L)) (nz : A.bySupport.term S ≠ 0) :
    ∃ x, A.region x=S ∧ A.term x ≠ 0 := by
  by_contra! no
  apply nz
  apply Finset.sum_eq_zero; intro x _
  by_cases hx : A.region x=S <;> simp [hx,no]

/-- In finite volume the exact sum can again be used as a finite interaction.
Its sitewise strength is the sum of the order budgets. Terms with empty
support are assumed zero to keep scalar offsets outside this norm. -/
theorem resum_local {κ : ℕ → Type u} [∀ n,Fintype (κ n)] (V : (n : ℕ) → Interaction L (κ n))
    {μ b : ℝ} (hm : 0 ≤ μ)
    (empty : ∀ n x, (V n).region x=∅ → (V n).term x=0)
    (bound : ∀ i, Summable (fun n => siteMass (V n) μ i) ∧ ∑' n, siteMass (V n) μ i ≤ b) :
    ∃ R : Interaction L (Finset (Fin L)), HasSum (fun n => (V n).total) R.total ∧ R.Bounded μ b ∧
      (∀ S, R.region S=S) ∧ ∀ S, HasSum (fun n => piece (V n) S) (R.term S) := by
  have summ (S : Finset (Fin L)) : Summable fun n => pieceMass (V n) μ S := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · have z (n : ℕ) : pieceMass (V n) μ ∅=0 := by
        apply Finset.sum_eq_zero
        intro x _
        split_ifs with h
        · simp [weight,empty n x h]
        · rfl
      simp [z]
    apply Summable.of_nonneg_of_le (fun n => pieceMass_nonneg ..) _ (bound i).1
    intro n
    rw [← sum_pieceMass]
    have upper := Finset.single_le_sum (s := Finset.univ)
      (f := fun S => if i ∈ S then pieceMass (V n) μ S else 0)
      (fun S _ => by split_ifs <;> first | exact pieceMass_nonneg .. | rfl) (Finset.mem_univ S)
    simpa only [hi,ite_true] using upper
  have hs (S : Finset (Fin L)) : HasSum (fun n => piece (V n) S) (∑' n,piece (V n) S) := by
    apply Summable.hasSum
    apply (summ S).of_norm_bounded
    intro n
    refine le_trans ?_ (piece_weight_le (V n) μ S)
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hm (Nat.cast_nonneg _)))
  let R : Interaction L (Finset (Fin L)) := {
    region := id
    term := fun S => ∑' n, piece (V n) S
    supported := fun S j hj P => by
      apply ((hs S).mul_left (siteOp j P)).unique
      apply ((hs S).mul_right (siteOp j P)).congr_fun
      exact fun n => (piece_support (V n) S j hj P).eq }
  refine ⟨R,?_,?_,fun _ => rfl,hs⟩
  · have grouped := hasSum_sum (s := Finset.univ) (fun S _ => hs S)
    exact grouped.congr_fun fun n => (sum_piece (V n)).symm
  · intro i
    have term (S : Finset (Fin L)) : R.weight μ S ≤ ∑' n, pieceMass (V n) μ S := by
      let w := Real.exp (μ*S.card)
      have positive : 0 < w := Real.exp_pos _
      have each (n : ℕ) : ‖piece (V n) S‖ ≤ w⁻¹*pieceMass (V n) μ S :=
        (le_inv_mul_iff₀ positive).mpr (piece_weight_le (V n) μ S)
      have h := (hs S).norm_le_of_bounded ((summ S).hasSum.mul_left w⁻¹) each
      exact (le_inv_mul_iff₀ positive).mp h
    calc
      _ ≤ ∑ S : Finset (Fin L), ∑' n, if i ∈ S then pieceMass (V n) μ S else 0 := by
        apply Finset.sum_le_sum
        intro S _
        change (if i ∈ S then R.weight μ S else 0) ≤ _
        by_cases h : i ∈ S <;> simp [h,term]
      _ = ∑' n, siteMass (V n) μ i := by
        rw [← Summable.tsum_finsetSum]
        · simp only [sum_pieceMass]
        · intro S _
          by_cases h : i ∈ S <;> simp [h,summ]
      _ ≤ b := (bound i).2

theorem resum {κ : ℕ → Type u} [∀ n,Fintype (κ n)] (V : (n : ℕ) → Interaction L (κ n))
    {μ b : ℝ} (hm : 0 ≤ μ) {X : Op L} (series : HasSum (fun n => (V n).total) X)
    (empty : ∀ n x, (V n).region x=∅ → (V n).term x=0)
    (bound : ∀ i, Summable (fun n => siteMass (V n) μ i) ∧ ∑' n, siteMass (V n) μ i ≤ b) :
    ∃ R : Interaction L (Finset (Fin L)), R.total=X ∧ R.Bounded μ b ∧
      (∀ S, R.region S=S) ∧ ∀ S, R.term S=∑' n, piece (V n) S := by
  obtain ⟨R,ser,bd,reg,terms⟩ := resum_local V hm empty bound
  exact ⟨R,ser.unique series,bd,reg,fun S => (terms S).tsum_eq.symm⟩

variable {κ χ : Type u} [Fintype κ] [Fintype χ]

/-- Scale each term while retaining its declared support. -/
def scaled (z : ℝ) (V : Interaction L ι) : Interaction L ι where
  region := V.region
  term x := (z : ℂ) • V.term x
  supported x j hj P := (V.supported x j hj P).smul_right _

/-- Keep both families of terms, even when the supports overlap. -/
def append (V : Interaction L κ) (E : Interaction L χ) : Interaction L (κ ⊕ χ) where
  region := Sum.elim V.region E.region
  term := Sum.elim V.term E.term
  supported := fun x => by cases x with | inl x => exact V.supported x | inr x => exact E.supported x

theorem scaled_total (z : ℝ) (V : Interaction L ι) : (scaled z V).total = (z:ℂ) • V.total := by
  simp [total,scaled,Finset.smul_sum]

theorem append_total (V : Interaction L κ) (E : Interaction L χ) : (V.append E).total = V.total+E.total := by
  simp [append,total,Fintype.sum_sum_type]

theorem scaled_mass {z : ℝ} (hz : 0 ≤ z) (V : Interaction L ι) (μ : ℝ) (i : Fin L) :
    siteMass (scaled z V) μ i = z*siteMass V μ i := by
  simp only [siteMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hi : i ∈ V.region x <;> simp [scaled,hi,weight,norm_smul,abs_of_nonneg hz,mul_left_comm]

theorem append_mass (V : Interaction L κ) (E : Interaction L χ) (μ : ℝ) (i : Fin L) :
    siteMass (V.append E) μ i = siteMass V μ i + siteMass E μ i := by
  simp [siteMass,append,weight,Fintype.sum_sum_type]
  rfl

/-- The two families of local commutators contributing at order `n`. -/
def orderTerm (A : Interaction L ι) (V : Interaction L κ) (E : Interaction L χ) (n : ℕ) :=
  (scaled (elimCoeff n) (nested A V n)).append (scaled ((n+1).factorial : ℝ)⁻¹ (nested A E n))

omit [Fintype ι] [Fintype κ] in
private theorem nested_nonempty (A : Interaction L ι) (V : Interaction L κ)
    (hv : ∀ x, (V.region x).Nonempty) (n : ℕ) : ∀ x, ((nested A V n).region x).Nonempty := by
  induction n with
  | zero => exact hv
  | succ n ih => exact fun ⟨_,x⟩ => (ih x).mono (Finset.subset_union_right)

/-- Exact finite interaction for the conjugated remainder. This output can
be split into a new diagonal and a new perturbation in the following step. -/
theorem elimination_interaction (A : Interaction L ι) (V : Interaction L κ) (E : Interaction L χ)
    (D : Op L) (cancel : A.total*D-D*A.total+V.total = E.total)
    (vne : ∀ x, (V.region x).Nonempty) (ene : ∀ x, (E.region x).Nonempty)
    {μ ν a b c : ℝ} (hν : 0 ≤ ν) (h : ν < μ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : A.Bounded μ a) (hV : V.Bounded μ b) (hE : E.Bounded μ c)
    (small : 4*Real.exp 1*a/(μ-ν) < 1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    ∃ R : Interaction L (Finset (Fin L)),
      exp A.total*(D+V.total)*exp (-A.total) = D+R.total ∧ R.Bounded ν ((b*q+c)/(1-q)) ∧
      (∀ S, R.region S=S) ∧ ∀ S, R.term S=∑' n, piece (orderTerm A V E n) S := by
  let P := orderTerm A V E
  have totalP (n : ℕ) : (P n).total = (elimCoeff n : ℂ) • (nested A V n).total +
      ((n+1).factorial : ℂ)⁻¹ • (nested A E n).total := by
    simp [P,orderTerm,scaled_total,append_total]
  have sum := (hasSum_elimination A V E D cancel).congr_fun totalP
  have mass (i : Fin L) (n : ℕ) : siteMass (P n) ν i = elimCoeff n*siteMass (nested A V n) ν i+
      siteMass (nested A E n) ν i/(n+1).factorial := by
    dsimp only [P,orderTerm]
    rw [append_mass,scaled_mass (elimCoeff_bounds n).1,
      scaled_mass (by positivity),div_eq_inv_mul]
  have empty (n : ℕ) (x) : (P n).region x=∅ → (P n).term x=0 := by
    intro eq
    cases x with
    | inl x => exact ((nested_nonempty A V vne n x).ne_empty eq).elim
    | inr x => exact ((nested_nonempty A E ene n x).ne_empty eq).elim
  obtain ⟨R,eq,hR,reg,terms⟩ := resum P hν sum empty (fun i => by
    simpa only [mass] using elimination_mass A V E hν h ha hb hc hA hV hE small i)
  exact ⟨R,by rw [eq]; abel,hR,reg,terms⟩

end BoundedMBL.Interaction
