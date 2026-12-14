import imbrie.GraphRecursiveResponse

/-! # Longitudinal response of one recursive BCH class at a fixed row

A word with p attached children keeps a factor 2⁻ᵖ until all its signed
placements are summed. A completed class is the numerator at the next
generator attachment. Only then is its amplitude capped.
-/

noncomputable section
namespace ImbrieModel.GraphFloorResponse

inductive ClassWord (ε : ℝ) (earlier : (ℝ → ℝ) → Prop) : ℕ → ℕ → (ℝ → ℝ) → Prop where
  | seed {a : ℝ} (bound : |a| ≤ ε^19) : ClassWord ε earlier 1 0 (fun _ => a)
  | attach {b d p B G D} (basePos : 1 ≤ b) (genPos : 1 ≤ d) (ratio : d ≤ 2*b) (old : earlier D) :
      ClassWord ε earlier b p B → ClassWord ε earlier d 0 G →
      ClassWord ε earlier (b+d) (p+1) (fun x => B x * generator ε d G D x)
  | collect {n p} (m : ℕ) (c : Fin m → ℝ) (f : Fin m → ℝ → ℝ)
      (budget : ∑ j, |c j| ≤ 2^p) (words : ∀ j, ClassWord ε earlier n p (f j)) :
      ClassWord ε earlier n 0 (fun x => ∑ j, c j * f j x)

private theorem Response.enlarge {ε L w v : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (h : Response ε L n w f) (le_ : w ≤ v) (he : 0 ≤ ε) (hL : 0 ≤ L) : Response ε L n v f where
  mass_nonneg := h.mass_nonneg.trans le_
  smooth := h.smooth
  value x := (h.value x).trans (by gcongr)
  field x := (h.field x).trans (by gcongr)

private theorem response_sum {ι : Type*} (S : Finset ι) {ε L : ℝ} {n : ℕ}
    (f : ι → ℝ → ℝ) (w : ι → ℝ) (h : ∀ j ∈ S, Response ε L n (w j) (f j)) :
    Response ε L n (∑ j ∈ S, w j) (fun x => ∑ j ∈ S, f j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; exact ⟨le_rfl, contDiff_const, by simp, by simp⟩
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem ClassWord.response {ε L : ℝ} {earlier n p f} (word : ClassWord ε earlier n p f)
    (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L)
    (gaps : ∀ D, earlier D → ContDiff ℝ 1 D ∧ ∀ x, |deriv D x| ≤ L) :
    Response ε L n (22^(n-1)/2^p) f := by
  induction word with
  | seed bound => simpa using Response.seed he.le hL bound
  | @attach b d p B G D hb hd ratio old _ _ base gen =>
    simp only [pow_zero, div_one] at gen
    apply (base.attach he small hL ratio gen D (gaps D old).1 (gaps D old).2).enlarge _ he.le hL
    have gc : 1 ≤ (22:ℝ)^(d-1) := one_le_pow₀ (by norm_num)
    have exp : b+d-1 = (b-1)+(d-1)+1 := by omega
    calc
      (22^(b-1)/2^p : ℝ)*(3+8*22^(d-1)) ≤ (22^(b-1)/2^p)*(11*22^(d-1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = 22^(b+d-1)/2^(p+1) := by rw [exp, pow_succ, pow_add, pow_succ]; field_simp; ring
  | @collect n p m c f budget words ih =>
    have total := response_sum Finset.univ (fun j x => c j*f j x)
      (fun j => |c j| * (22^(n-1)/2^p)) (fun j _ => (ih j).scale (c j))
    apply total.enlarge _ he.le hL
    rw [← Finset.sum_mul, pow_zero, div_one]
    exact (mul_le_mul_of_nonneg_right budget (by positivity)).trans_eq (by field_simp)

/-- Only classes that can read the resampled field enter the derivative
bound. Indices and active sets may be chosen separately at each spin row. -/
theorem fixed_row_degree {ι : Type*} [DecidableEq ι] (S reads : Finset ι)
    (f : ι → ℝ → ℝ) {ε L C : ℝ} {n : ℕ} {earlier}
    (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L) (_hC : 0 ≤ C)
    (gaps : ∀ D, earlier D → ContDiff ℝ 1 D ∧ ∀ x, |deriv D x| ≤ L)
    (words : ∀ i ∈ S, ClassWord ε earlier n 0 (f i))
    (count : (reads.card : ℝ) ≤ C^n) (x : ℝ)
    (outside : ∀ i ∈ S, i ∉ reads → deriv (f i) x = 0) :
    |deriv (fun t => ∑ i ∈ S, f i t) x| ≤ L*(22*C*ε^17)^n := by
  have h (i) (hi : i ∈ S) := (words i hi).response he small hL gaps
  have hd := HasDerivAt.fun_sum (u := S) (fun i hi => ((h i hi).smooth.differentiable (by norm_num) x).hasDerivAt)
  rw [hd.deriv]
  have eq : ∑ i ∈ S ∩ reads, deriv (f i) x = ∑ i ∈ S, deriv (f i) x :=
    Finset.sum_subset Finset.inter_subset_left (fun i hi miss =>
      outside i hi (fun hr => miss (Finset.mem_inter.mpr ⟨hi,hr⟩)))
  rw [← eq]
  have each (i) (hi : i ∈ S ∩ reads) :
      |deriv (f i) x| ≤ L*22^n*ε^(17*n) := by
    have field := (h i (Finset.mem_inter.mp hi).1).field x
    simp only [pow_zero, div_one] at field
    exact field.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)) hL) (by positivity))
  have card : ((S ∩ reads).card : ℝ) ≤ C^n :=
    (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := reads)) :
      ((S ∩ reads).card : ℝ) ≤ reads.card).trans count
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S ∩ reads, L*22^n*ε^(17*n) := Finset.sum_le_sum each
    _ ≤ C^n*(L*22^n*ε^(17*n)) := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    _ = _ := by rw [pow_mul]; simp only [mul_pow]; ring

end ImbrieModel.GraphFloorResponse
