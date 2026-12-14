import imbrie.LLAStepStatements

/-! # `embed` is a unital star-algebra embedding onto the operators supported in a subinterval

Proofs of `EmbedHom`, `EmbedSupported`, `EmbedExp` (task 11), and `EmbedNorm`,
`EmbedSurjective`, for the definition `embed` of `imbrie/LLAStepStatements.lean`, unchanged.
-/

open Matrix MBL MFI NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ImbrieModel.LLAStep

open ImbrieModel.FrozenSector (Interval)

variable {L n : ℕ}

/-- The sites outside the subinterval carry the same configuration. -/
def Out (I : Interval L n) (s t : Config L) : Prop := ∀ j, j ∉ sites I → s j = t j

instance (I : Interval L n) (s t : Config L) : Decidable (Out I s t) := by
  unfold Out; infer_instance

theorem mem_sites (I : Interval L n) (j : Fin L) :
    j ∈ sites I ↔ I.start ≤ j.val ∧ j.val < I.start + n := by
  simp [sites]

theorem embed_apply (I : Interval L n) (A : Op n) (s t : Config L) :
    embed I A s t = if Out I s t then A (fun i => s (I.site i)) (fun i => t (I.site i)) else 0 :=
  rfl

theorem site_mem_sites (I : Interval L n) (i : Fin n) : I.site i ∈ sites I := by
  rw [mem_sites]
  have := i.isLt
  exact ⟨by simp [Interval.site], by simp [Interval.site]⟩

theorem fill_out (I : Interval L n) (s : Config L) (v : Config n) : Out I s (I.fill s v) := by
  intro j hj
  rw [mem_sites] at hj
  simp [Interval.fill, hj]

theorem fill_of_out (I : Interval L n) {s t : Config L} (h : Out I s t) :
    I.fill s (fun i => t (I.site i)) = t := by
  funext j
  by_cases hj : I.start ≤ j.val ∧ j.val < I.start + n
  · have hi : j = I.site ⟨j.val - I.start, by omega⟩ := by
      apply Fin.ext; simp [Interval.site]; omega
    rw [hi, Interval.fill_site]
  · have : j ∉ sites I := fun h' => hj ((mem_sites I j).1 h')
    simp [Interval.fill, hj, h j this]

theorem out_refl (I : Interval L n) (s : Config L) : Out I s s := fun _ _ => rfl

theorem out_symm (I : Interval L n) {s t : Config L} (h : Out I s t) : Out I t s :=
  fun j hj => (h j hj).symm

theorem out_trans (I : Interval L n) {s t u : Config L} (h : Out I s t) (h' : Out I t u) :
    Out I s u := fun j hj => (h j hj).trans (h' j hj)

/-- Sum over the configurations that agree with `s` outside the subinterval. -/
theorem sum_out (I : Interval L n) (s : Config L) (h : Config L → ℂ) :
    ∑ u : Config L, (if Out I s u then h u else 0) = ∑ v : Config n, h (I.fill s v) := by
  classical
  have hinj : Function.Injective (I.fill s) := by
    intro a b eq
    funext j
    simpa only [Interval.fill_site] using congrFun eq (I.site j)
  rw [← Finset.sum_image (s := (Finset.univ : Finset (Config n))) (g := I.fill s)
    (f := h) (fun a _ b _ e => hinj e)]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hu
    exact ⟨fun i => u (I.site i), fill_of_out I hu⟩
  · rintro ⟨v, rfl⟩
    exact fill_out I s v

theorem fill_in (I : Interval L n) (s : Config L) (v : Config n) :
    (fun i => I.fill s v (I.site i)) = v := by
  funext i; exact Interval.fill_site I s v i

theorem embed_mul (I : Interval L n) (A B : Op n) :
    embed I (A * B) = embed I A * embed I B := by
  classical
  ext s t
  simp only [embed_apply, Matrix.mul_apply]
  simp only [ite_mul, zero_mul]
  rw [sum_out I s (fun u => A (fun i => s (I.site i)) (fun i => u (I.site i)) *
    (if Out I u t then B (fun i => u (I.site i)) (fun i => t (I.site i)) else 0))]
  by_cases h : Out I s t
  · simp only [h, ↓reduceIte]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have : Out I (I.fill s v) t := out_trans I (out_symm I (fill_out I s v)) h
    simp only [this, ↓reduceIte, fill_in]
  · simp only [h, ↓reduceIte]
    refine (Finset.sum_eq_zero (fun v _ => ?_)).symm
    have : ¬ Out I (I.fill s v) t := fun h' => h (out_trans I (fill_out I s v) h')
    simp [this]

theorem embed_add (I : Interval L n) (A B : Op n) :
    embed I (A + B) = embed I A + embed I B := by
  ext s t
  simp only [embed_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem embed_smul (I : Interval L n) (c : ℂ) (A : Op n) :
    embed I (c • A) = c • embed I A := by
  ext s t
  simp only [embed_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem embed_star (I : Interval L n) (A : Op n) : embed I (star A) = star (embed I A) := by
  ext s t
  simp only [embed_apply, Matrix.star_apply]
  by_cases h : Out I s t
  · simp [h, out_symm I h]
  · have : ¬ Out I t s := fun h' => h (out_symm I h')
    simp [h, this]

theorem embed_one (I : Interval L n) : embed I (1 : Op n) = 1 := by
  classical
  ext s t
  simp only [embed_apply, Matrix.one_apply]
  by_cases h : s = t
  · subst h; simp [out_refl]
  · by_cases ho : Out I s t
    · have : (fun i => s (I.site i)) ≠ (fun i => t (I.site i)) := by
        intro e
        have h1 := fill_of_out I ho
        rw [← e] at h1
        exact h ((fill_of_out I (out_refl I s)).symm.trans h1)
      simp [ho, h, this]
    · simp [ho, h]

theorem embed_zero (I : Interval L n) : embed I (0 : Op n) = 0 := by
  ext s t; simp [embed_apply]

/-- `embed` as a unital star-algebra homomorphism. -/
def embedHom (I : Interval L n) : Op n →⋆ₐ[ℂ] Op L where
  toFun := embed I
  map_one' := embed_one I
  map_mul' := embed_mul I
  map_zero' := embed_zero I
  map_add' := embed_add I
  commutes' c := by
    have : (algebraMap ℂ (Op n)) c = c • (1 : Op n) := by simp [Algebra.algebraMap_eq_smul_one]
    simp only [this, embed_smul, embed_one, Algebra.algebraMap_eq_smul_one]
  map_star' := embed_star I

theorem embedHom_apply (I : Interval L n) (A : Op n) : embedHom I A = embed I A := rfl

/-! ### The three statements -/

theorem embedHom_statement : EmbedHom := by
  intro L n I A B c
  exact ⟨embed_mul I A B, embed_add I A B, embed_smul I c A, embed_star I A, embed_one I⟩

theorem embedSupported_statement : EmbedSupported := by
  intro L n I A j hj P
  classical
  ext s t
  rw [siteOp_mul_apply, mul_siteOp_apply]
  simp only [embed_apply]
  have hjn : j ∉ sites I := hj
  -- in-box parts do not move when `j` is updated
  have key : ∀ (u : Config L) (b : Fin 2), (fun i => Function.update u j b (I.site i))
      = fun i => u (I.site i) := by
    intro u b; funext i
    have : I.site i ≠ j := fun e => hjn (e ▸ site_mem_sites I i)
    simp [Function.update_of_ne this]
  simp only [key]
  have hout : ∀ (b : Fin 2), Out I (Function.update s j b) t ↔
      (b = t j ∧ ∀ k, k ∉ sites I → k ≠ j → s k = t k) := by
    intro b
    constructor
    · intro h
      refine ⟨?_, fun k hk e => ?_⟩
      · simpa using h j hjn
      · simpa [Function.update_of_ne e] using h k hk
    · rintro ⟨rfl, h⟩ k hk
      by_cases e : k = j
      · subst e; simp
      · simpa [Function.update_of_ne e] using h k hk e
  have hout' : ∀ (b : Fin 2), Out I s (Function.update t j b) ↔
      (b = s j ∧ ∀ k, k ∉ sites I → k ≠ j → s k = t k) := by
    intro b
    constructor
    · intro h
      refine ⟨?_, fun k hk e => ?_⟩
      · simpa using (h j hjn).symm
      · simpa [Function.update_of_ne e] using h k hk
    · rintro ⟨rfl, h⟩ k hk
      by_cases e : k = j
      · subst e; simp
      · simpa [Function.update_of_ne e] using h k hk e
  simp only [hout, hout']
  by_cases h : ∀ k, k ∉ sites I → k ≠ j → s k = t k
  · simp only [Fin.sum_univ_two, and_iff_left h]
    generalize s j = a
    generalize t j = b
    fin_cases a <;> fin_cases b <;> simp [mul_comm]
  · simp [h]

theorem embedExp_statement : EmbedExp := by
  intro L n I A
  have hc : Continuous (embedHom I) :=
    LinearMap.continuous_of_finiteDimensional (embedHom I).toLinearMap
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (embedHom I) hc A
    ((NormedSpace.expSeries_radius_eq_top ℂ (Op n)).symm ▸ edist_lt_top _ _)

/-! ### Surjectivity onto the operators supported in the subinterval -/

/-- A supported operator has no entry between configurations that differ at an outside site. -/
theorem supported_entry_zero {S : Finset (Fin L)} {X : Op L} (hX : SupportedOn S X)
    {j : Fin L} (hj : j ∉ S) {s t : Config L} (hst : s j ≠ t j) : X s t = 0 := by
  classical
  have hc := (hX j hj (Matrix.of fun x y => if x = s j ∧ y = s j then (1 : ℂ) else 0)).eq
  have := congrFun (congrFun hc s) t
  rw [siteOp_mul_apply, mul_siteOp_apply] at this
  simp only [Fin.sum_univ_two, Matrix.of_apply] at this
  have h1 : (t j = s j) = False := eq_false (fun e => hst e.symm)
  have e1 : Function.update s j (s j) = s := Function.update_eq_self _ _
  generalize s j = a at *
  fin_cases a <;> simp_all

/-- Changing an outside site of both configurations, where they agree, does not change the entry. -/
theorem supported_entry_update {S : Finset (Fin L)} {X : Op L} (hX : SupportedOn S X)
    {j : Fin L} (hj : j ∉ S) {s t : Config L} (hst : s j = t j) (b : Fin 2) :
    X s t = X (Function.update s j b) (Function.update t j b) := by
  classical
  have hc := (hX j hj (Matrix.of fun x y => if x = b ∧ y = s j then (1 : ℂ) else 0)).eq
  have := congrFun (congrFun hc (Function.update s j b)) t
  rw [siteOp_mul_apply, mul_siteOp_apply] at this
  simp only [Fin.sum_univ_two, Matrix.of_apply, Function.update_self] at this
  have e1 : Function.update (Function.update s j b) j (s j) = s := by
    rw [Function.update_idem]; exact Function.update_eq_self _ _
  have e2 : ∀ c : Fin 2, Function.update (Function.update s j b) j c = Function.update s j c := by
    intro c; rw [Function.update_idem]
  simp only [e2, ← hst] at this
  obtain ⟨a, ha⟩ : ∃ a, s j = a := ⟨_, rfl⟩
  have e3 : Function.update s j a = s := by rw [← ha]; exact Function.update_eq_self _ _
  have e4 : Function.update t j a = t := by rw [← ha, hst]; exact Function.update_eq_self _ _
  rw [ha] at this
  clear e1 hc
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    simp [e3, e4] at this ⊢ <;> exact this

/-- Replace the sites of `T` by the reference configuration `w`. -/
def reset (T : Finset (Fin L)) (w s : Config L) : Config L := fun k => if k ∈ T then w k else s k

theorem supported_entry_reset {S : Finset (Fin L)} {X : Op L} (hX : SupportedOn S X) (w : Config L)
    (T : Finset (Fin L)) (hT : ∀ j ∈ T, j ∉ S) :
    ∀ s t : Config L, (∀ k, k ∉ S → s k = t k) → X s t = X (reset T w s) (reset T w t) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro s t _
    have h0 : ∀ u : Config L, reset ∅ w u = u := fun u => by funext k; simp [reset]
    rw [h0 s, h0 t]
  | insert j T hjT ih =>
    intro s t hst
    have hjS : j ∉ S := hT j (Finset.mem_insert_self _ _)
    have ih' := ih (fun k hk => hT k (Finset.mem_insert_of_mem hk)) s t hst
    have hr : ∀ u : Config L, reset (insert j T) w u = Function.update (reset T w u) j (w j) := by
      intro u; funext k
      by_cases hk : k = j
      · subst hk; simp [reset]
      · simp [reset, hk]
    rw [ih', hr, hr]
    refine supported_entry_update hX hjS ?_ _
    simp [reset, hjT, hst j hjS]

theorem reset_sites (I : Interval L n) (w s : Config L) :
    reset (Finset.univ.filter fun k => k ∉ sites I) w s = I.fill w (fun i => s (I.site i)) := by
  funext k
  by_cases hk : k ∈ sites I
  · have h2 := (mem_sites I k).1 hk
    have hi : k = I.site ⟨k.val - I.start, by omega⟩ := by
      apply Fin.ext; simp [Interval.site]; omega
    simp only [reset, Finset.mem_filter, Finset.mem_univ, true_and, hk, not_true_eq_false,
      ↓reduceIte, Interval.fill, h2, and_self, dite_true]
    exact congrArg s hi
  · have h2 : ¬ (I.start ≤ k.val ∧ k.val < I.start + n) := fun h => hk ((mem_sites I k).2 h)
    simp [reset, hk, Interval.fill, h2]

theorem embedSurjective_statement : EmbedSurjective := by
  intro L n I X hX
  classical
  refine ⟨Matrix.of fun v v' => X (I.fill (fun _ => 0) v) (I.fill (fun _ => 0) v'), ?_⟩
  ext s t
  rw [embed_apply, Matrix.of_apply]
  by_cases h : Out I s t
  · simp only [h, ↓reduceIte]
    have := supported_entry_reset hX (fun _ => 0) (Finset.univ.filter fun k => k ∉ sites I)
      (by simp) s t h
    rw [this, reset_sites, reset_sites]
  · simp only [h, ↓reduceIte]
    obtain ⟨j, hj, hne⟩ : ∃ j, j ∉ sites I ∧ s j ≠ t j := by
      by_contra hcon
      exact h (fun j hj => by_contra fun e => hcon ⟨j, hj, e⟩)
    exact (supported_entry_zero hX hj hne).symm

/-! ### Isometry -/

theorem embed_injective (I : Interval L n) : Function.Injective (embed I : Op n → Op L) := by
  intro A B h
  ext v v'
  have := congrFun (congrFun h (I.fill (fun _ => 0) v)) (I.fill (fun _ => 0) v')
  simp only [embed_apply, fill_in] at this
  have ho : Out I (I.fill (fun _ => 0) v) (I.fill (fun _ => 0) v') := by
    intro j hj
    rw [mem_sites] at hj
    simp [Interval.fill, hj]
  simpa only [ho, ↓reduceIte] using this

theorem embedNorm_statement : EmbedNorm := by
  intro L n I A
  exact NonUnitalStarAlgHom.norm_map (embedHom I) (embed_injective I) A

/-! ### Witnesses -/

theorem site_injective (I : Interval L n) {i i' : Fin n} (h : I.site i = I.site i') : i = i' := by
  apply Fin.ext
  have := congrArg Fin.val h
  simp [Interval.site] at this
  exact this

/-- The embedding of a one-site operator is the one-site operator at the shifted site. -/
theorem embed_siteOp (I : Interval L n) (i : Fin n) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    embed I (siteOp i P) = siteOp (I.site i) P := by
  classical
  ext s t
  simp only [embed_apply, siteOp, Matrix.of_apply]
  have hiff : (Out I s t ∧ ∀ i' : Fin n, i' ≠ i → s (I.site i') = t (I.site i')) ↔
      ∀ j, j ≠ I.site i → s j = t j := by
    constructor
    · rintro ⟨ho, hin⟩ j hj
      by_cases hm : j ∈ sites I
      · have h2 := (mem_sites I j).1 hm
        have hi : j = I.site ⟨j.val - I.start, by omega⟩ := by
          apply Fin.ext; simp [Interval.site]; omega
        rw [hi]
        exact hin _ (fun e => hj (by rw [hi, e]))
      · exact ho j hm
    · intro h
      exact ⟨fun j hj => h j (fun e => hj (e ▸ site_mem_sites I i)),
        fun i' hi' => h _ (fun e => hi' (site_injective I e))⟩
  by_cases h : ∀ j, j ≠ I.site i → s j = t j
  · have h' := hiff.2 h
    simp only [h'.1, ↓reduceIte]
    exact if_congr ⟨fun _ => h, fun _ => h'.2⟩ rfl rfl
  · have : ¬ (Out I s t ∧ ∀ i' : Fin n, i' ≠ i → s (I.site i') = t (I.site i')) :=
      fun hh => h (hiff.1 hh)
    simp only [h, ↓reduceIte]
    by_cases ho : Out I s t
    · simp only [ho, ↓reduceIte]
      have : ¬ ∀ i' : Fin n, i' ≠ i → s (I.site i') = t (I.site i') := fun hh => this ⟨ho, hh⟩
      simp [this]
    · simp [ho]

/-- Witness: `L = 3`, subinterval of length 2 starting at 1. -/
def I32 : Interval 3 2 := ⟨1, by norm_num⟩

theorem witness_siteOp (P : Matrix (Fin 2) (Fin 2) ℂ) :
    embed I32 (siteOp (0 : Fin 2) P) = siteOp (⟨1, by norm_num⟩ : Fin 3) P ∧
    embed I32 (siteOp (1 : Fin 2) P) = siteOp (⟨2, by norm_num⟩ : Fin 3) P := by
  constructor
  · exact embed_siteOp I32 0 P
  · exact embed_siteOp I32 1 P

theorem witness_sites : sites I32 = {(⟨1, by norm_num⟩ : Fin 3), ⟨2, by norm_num⟩} := by
  decide

/-- An instance of each proved statement on the small box. -/
theorem witness_statements (A B : Op 2) :
    embed I32 (A * B) = embed I32 A * embed I32 B ∧
    embed I32 (1 : Op 2) = 1 ∧
    embed I32 (star A) = star (embed I32 A) ∧
    SupportedOn (sites I32) (embed I32 (siteOp (0 : Fin 2) (pauli 0))) ∧
    embed I32 (exp A) = exp (embed I32 A) ∧
    ‖embed I32 A‖ = ‖A‖ ∧
    (∃ A' : Op 2, embed I32 A' = siteOp (⟨2, by norm_num⟩ : Fin 3) (pauli 2)) := by
  refine ⟨embedHom_statement 3 2 I32 A B 1 |>.1, embed_one I32, embed_star I32 A,
    embedSupported_statement 3 2 I32 _, embedExp_statement 3 2 I32 A,
    embedNorm_statement 3 2 I32 A, ?_⟩
  refine embedSurjective_statement 3 2 I32 _ ?_
  rw [witness_sites]
  exact ImbrieModel.IntervalAverage.supportedOn_siteOp (by simp) _

end ImbrieModel.LLAStep
