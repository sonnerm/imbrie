import imbrie.ext.anderson.weak_box.ReciprocalIsometry

/-! Spatial concentration under nearly invariant translations, used in a
Fourier-free two-step contraction for the one-dimensional box average. -/
open MeasureTheory Set Filter
open scoped ENNReal

namespace AndersonTransfer.Spatial

noncomputable def cut (S : Set ℝ) (hS : MeasurableSet S) (f : ComplexL2) : ComplexL2 :=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator (⇑f))

theorem cut_ae (S : Set ℝ) (hS : MeasurableSet S) (f : ComplexL2) :
    ⇑(cut S hS f) =ᵐ[volume] S.indicator (⇑f) := MemLp.coeFn_toLp _

theorem cut_norm_le (S : Set ℝ) (hS : MeasurableSet S) (f : ComplexL2) :
    ‖cut S hS f‖ ≤ ‖f‖ := by
  rw [cut, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le _ hS.nullMeasurableSet)

theorem cut_sub (S : Set ℝ) (hS : MeasurableSet S) (f g : ComplexL2) :
    cut S hS (f-g) = cut S hS f - cut S hS g := by
  classical
  apply Lp.ext
  filter_upwards [cut_ae S hS (f-g), cut_ae S hS f, cut_ae S hS g,
    Lp.coeFn_sub f g, Lp.coeFn_sub (cut S hS f) (cut S hS g)] with s h₁ h₂ h₃ h₄ h₅
  by_cases hs : s ∈ S <;> simp_all

theorem norm_sq_integral (f : ComplexL2) : ‖f‖^2 = ∫ s, ‖f s‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem cut_energy (S : Set ℝ) (hS : MeasurableSet S) (f : ComplexL2) :
    ‖cut S hS f‖^2 = ∫ s in S, ‖f s‖^2 := by
  classical
  rw [norm_sq_integral, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [cut_ae S hS f] with s h
  by_cases hs : s ∈ S <;> simp [h, hs]

theorem cut_complement_energy (S : Set ℝ) (hS : MeasurableSet S) (f : ComplexL2) :
    ‖cut S hS f‖^2 + ‖cut Sᶜ hS.compl f‖^2 = ‖f‖^2 := by
  rw [cut_energy, cut_energy, norm_sq_integral]
  exact integral_add_compl hS ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp
    (Lp.memLp f))

/-- Inversion sends the exterior energy of f to the interior energy of Jf. -/
theorem reciprocal_energy_split (f : ComplexL2) :
    ‖f‖^2 = ‖cut (Ioo (-1) 1) measurableSet_Ioo f‖^2 +
      ‖cut (Ioo (-1) 1) measurableSet_Ioo (reciprocalIsometry f)‖^2 := by
  have hR := reciprocal_tail_norm 1 zero_lt_one (reciprocalIsometry f)
  have hJ : reciprocalIsometry (reciprocalIsometry f) = f := reciprocalLp_involutive f
  rw [hJ, inv_one] at hR
  have hI : {s : ℝ | |s| < 1} = Ioo (-1) 1 := by ext s; simp only [mem_ofPred_eq, mem_Ioo, abs_lt]
  rw [hI] at hR
  rw [← cut_complement_energy (Ioo (-1:ℝ) 1) measurableSet_Ioo f]
  congr 2
  rw [cut, cut, Lp.norm_toLp, Lp.norm_toLp, ← hR]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [(countable_singleton (-1 : ℝ)).ae_notMem volume,
    (countable_singleton (1 : ℝ)).ae_notMem volume] with s hm hp
  change s ≠ -1 at hm
  change s ≠ 1 at hp
  have hh : s ∈ (Ioo (-1:ℝ) 1)ᶜ ↔ 1 < |s| := by
    change ¬(-1 < s ∧ s < 1) ↔ 1 < |s|
    rw [← abs_lt, not_lt]
    have hn : |s| ≠ 1 := by
      by_cases hs : 0 ≤ s
      · rwa [abs_of_nonneg hs]
      · rw [abs_of_neg (lt_of_not_ge hs)]
        exact fun h => hm (by linarith)
    exact ⟨fun h => lt_of_le_of_ne h hn.symm, le_of_lt⟩
  simp only [indicator_apply, mem_ofPred_eq, hh]

/-- Square mass over four disjoint translates of the length-two interval. -/
theorem four_cut_energy (f : ComplexL2) :
    (∑ j : Fin 4, ‖cut (Ioo (2 * (j : ℝ) - 1) (2 * (j : ℝ) + 1)) measurableSet_Ioo f‖^2)
      ≤ ‖f‖^2 := by
  let S := fun j : Fin 4 => Ioo (2 * (j : ℝ) - 1) (2 * (j : ℝ) + 1)
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hj (j k : Fin 4) (h : j < k) : Disjoint (S j) (S k) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hdiff : ((j.val : ℕ) : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast h
    have h₁ := hx.2
    have h₂ := hy.1
    linarith
  have hd : Pairwise (fun j k => Disjoint (S j) (S k)) := by
    intro j k h
    rcases lt_or_gt_of_ne h with h'|h'
    · exact hj _ _ h'
    · exact (hj _ _ h').symm
  simp only [cut_energy, norm_sq_integral f]
  change (∑ j, ∫ x in S j, ‖f x‖^2) ≤ _
  rw [← integral_iUnion_fintype (fun _ => measurableSet_Ioo) hd (fun _ => hi.integrableOn)]
  exact setIntegral_le_integral hi (ae_of_all _ (fun _ => sq_nonneg _))

private theorem translated_cut_norm {t : ℝ} {g f : ComplexL2}
    (hg : ⇑g =ᵐ[volume] fun x => f (x+t)) :
    ‖cut (Ioo (-1) 1) measurableSet_Ioo g‖ =
      ‖cut (Ioo (t-1) (t+1)) measurableSet_Ioo f‖ := by
  have hs : (fun x : ℝ => x+t) ⁻¹' Ioo (t-1) (t+1) = Ioo (-1) 1 := by
    ext x
    simp only [Set.mem_preimage, mem_Ioo]
    constructor <;> intro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have ht := (measurePreserving_add_right (volume : Measure ℝ) t).setIntegral_preimage_emb
    (MeasurableEquiv.addRight t).measurableEmbedding (fun x => ‖f x‖^2) (Ioo (t-1) (t+1))
  rw [hs] at ht
  have he : ‖cut (Ioo (-1) 1) measurableSet_Ioo g‖^2 =
      ‖cut (Ioo (t-1) (t+1)) measurableSet_Ioo f‖^2 := by
    rw [cut_energy, cut_energy, ← ht]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hg] with x hx
    rw [hx]
  nlinarith [norm_nonneg (cut (Ioo (-1) 1) measurableSet_Ioo g),
    norm_nonneg (cut (Ioo (t-1) (t+1)) measurableSet_Ioo f)]

/-- If a unit-ball vector moves by at most 1/16 under translation by two,
its norm inside the central interval is at most 19/32. -/
theorem local_norm_of_near_translation (T : ComplexL2 →ₗᵢ[ℂ] ComplexL2)
    (hT : ∀ f, ⇑(T f) =ᵐ[volume] fun s => f (s+2)) (f : ComplexL2)
    (hf : ‖f‖ ≤ 1) (hmove : ‖T f - f‖ ≤ 1/16) :
    ‖cut (Ioo (-1) 1) measurableSet_Ioo f‖ ≤ 19/32 := by
  let k := fun n : ℕ => (⇑T)^[n] f
  let a := fun j : Fin 4 => ‖cut (Ioo (2*(j : ℝ)-1) (2*(j : ℝ)+1)) measurableSet_Ioo f‖
  have hk (n : ℕ) : ⇑(k n) =ᵐ[volume] fun s => f (s+2*(n : ℝ)) := by
    induction n with
    | zero => simp [k]
    | succ n ih =>
      have h' := (measurePreserving_add_right (volume : Measure ℝ) 2).quasiMeasurePreserving.ae_eq_comp ih
      have he := hT (k n)
      filter_upwards [he, h'] with x h₁ h₂
      change k n (x+2) = f (x+2+2*(n:ℝ)) at h₂
      simpa [k, Function.iterate_succ_apply', Nat.cast_succ, mul_add, add_assoc, add_comm,
        add_left_comm] using h₁.trans h₂
  have hdist (n : ℕ) : ‖k n - f‖ ≤ (n : ℝ)/16 := by
    induction n with
    | zero => simp [k]
    | succ n ih =>
      have ht : ‖T (k n) - T f‖ = ‖k n - f‖ := by rw [← map_sub, T.norm_map]
      have hd := dist_triangle (T (k n)) (T f) f
      simp only [dist_eq_norm] at hd
      change ‖(⇑T)^[n+1] f - f‖ ≤ _
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      change ‖T (k n) - f‖ ≤ _
      linarith
  let c := ‖cut (Ioo (-1) 1) measurableSet_Ioo f‖
  have diff (j : Fin 4) : c ≤ a j + (j:ℝ)/16 := by
    have eq := translated_cut_norm (hk j.val)
    have hc := cut_norm_le (Ioo (-1:ℝ) 1) measurableSet_Ioo (k j.val-f)
    rw [cut_sub] at hc
    have ht := norm_sub_norm_le (cut (Ioo (-1) 1) measurableSet_Ioo f)
      (cut (Ioo (-1) 1) measurableSet_Ioo (k j.val))
    rw [norm_sub_rev] at ht
    change ‖cut (Ioo (-1) 1) measurableSet_Ioo (k j.val)‖ = a j at eq
    dsimp [c]
    linarith [hdist j.val]
  have total : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 ≤ 1 := by
    have ht := four_cut_energy f
    change ∑ j, a j ^ 2 ≤ ‖f‖ ^ 2 at ht
    rw [Fin.sum_univ_four] at ht
    nlinarith [norm_nonneg f]
  have sum_le : a 0 + a 1 + a 2 + a 3 ≤ 2 := by
    nlinarith [sq_nonneg (a 0-a 1), sq_nonneg (a 0-a 2), sq_nonneg (a 0-a 3),
      sq_nonneg (a 1-a 2), sq_nonneg (a 1-a 3), sq_nonneg (a 2-a 3),
      sq_nonneg (a 0+a 1+a 2+a 3-2)]
  have d₀ := diff 0
  have d₁ := diff 1
  have d₂ := diff 2
  have d₃ := diff 3
  change c ≤ a 3 + ((3 : ℕ) : ℝ)/16 at d₃
  norm_num at d₀ d₁ d₂ d₃
  change c ≤ _
  linarith

end AndersonTransfer.Spatial
