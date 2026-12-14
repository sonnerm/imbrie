import imbrie.TerminalLocality
import imbrie.CorrectedStartup
import imbrie.ext.bounded_mbl.ExteriorPull
import imbrie.ext.bounded_mbl.OrbitalPassingStep
import imbrie.ClearStep

/-! # Exterior tails of an additional physical clear sweep -/

noncomputable section

open MBL MBL.Imbrie MBL.LightCone Matrix NormedSpace MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FiniteSweepTail

variable {L : ℕ}

private abbrev increment := @BoundedMBL.ScaleClass.increment

/-- Radius-independent contribution of the incoming tail and the
generator's own weighted Lie expansion. -/
def farConstant (b ν μ c : ℝ) : ℝ :=
  16 * c * (1 + 4/b)/(1 - Real.exp (-b)) + 8 * Real.exp (μ + ν/2)

private theorem polynomial_decay (b : ℝ) (hb : 0 < b) (r : ℕ) :
    (1 + (r : ℝ)) * Real.exp (-(b/2)*r) ≤ (1 + 4/b) * Real.exp (-(b/4)*r) := by
  have ex := Real.add_one_le_exp ((b/4)*(r:ℝ))
  have non : 0 ≤ (b/4)*(r:ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg _)
  have one : 1 ≤ Real.exp ((b/4)*(r:ℝ)) := by linarith
  have lin : (r:ℝ) ≤ (4/b) * Real.exp ((b/4)*(r:ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    linarith
  have sum : 1 + (r:ℝ) ≤ (1+4/b)*Real.exp ((b/4)*(r:ℝ)) := by
    rw [add_mul, one_mul]
    exact add_le_add one lin
  calc
    _ ≤ ((1+4/b)*Real.exp ((b/4)*(r:ℝ))) * Real.exp (-(b/2)*r) :=
      mul_le_mul_of_nonneg_right sum (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem pull_difference (U V : Frame L) (i : Fin L) (s : Fin 3) :
    lbit (V*U) i s - lbit U i s =
      inEigenbasis (star U) (lbit V i s - siteOp i (pauli s)) := by
  simp only [lbit, inEigenbasis, Unitary.coe_star, star_star, Submonoid.coe_mul, star_mul,
    mul_sub, sub_mul, Matrix.mul_assoc]

private theorem truncate_pulled_sub_le (U : Frame L) (W : Region L) (X X₀ : Op L) :
    ‖inEigenbasis (star U) X - localize W (inEigenbasis (star U) X)‖ ≤
      ‖inEigenbasis (star U) X₀ - localize W (inEigenbasis (star U) X₀)‖ + 2*‖X-X₀‖ := by
  let P := inEigenbasis (star U) X
  let Q := inEigenbasis (star U) X₀
  let R := P - Q
  have lifted : R = inEigenbasis (star U) (X-X₀) := (inEigenbasis_sub _ _ _).symm
  have normR : ‖R‖ = ‖X-X₀‖ := lifted ▸ norm_inEigenbasis (star U) _
  have bound : ‖R - localize W R‖ ≤ 2*‖X-X₀‖ :=
    (WeakLink.norm_sub_localize_le W R).trans_eq (congrArg (2 * ·) normR)
  have sum : P-localize W P = (Q-localize W Q) + (R-localize W R) := by
    dsimp only [R]
    rw [Anderson.localize_sub]
    abel
  change ‖P-localize W P‖ ≤ ‖Q-localize W Q‖ + 2*‖X-X₀‖
  rw [sum]
  exact (norm_add_le (Q-localize W Q) (R-localize W R)).trans
    (add_le_add (le_refl ‖Q-localize W Q‖) bound)

set_option maxHeartbeats 1000000 in
/-- Pull the change in one Pauli through the incoming frame. The old
exterior bound is needed only at labels in the intermediate ball. -/
theorem increment_bound {ι : Type*} [Fintype ι] (A : Interaction L ι) (U V : Frame L)
    (frame : (V : Op L) = exp A.total) (skew : star A.total = -A.total) (ints : A.Intervals)
    {a b ν μ c : ℝ} (ha : 0 ≤ a) (a1 : a ≤ 1) (hb : 0 < b) (hν : 0 < ν) (hνμ : ν < μ)
    (hc : 0 ≤ c) (bank : A.Bounded μ a) (small : 4 * Real.exp 1 * a/(μ-ν) ≤ 1/2)
    (i : Fin L) (s : Fin 3) (r : ℕ)
    (incoming : ∀ l ∈ ball i (r/2), ∀ j ∉ ball i r, ∀ a,
      tail U l a (depth l j 0) ≤ c * Real.exp (-b * depth l j 0)) :
    increment U (V * U) i s r ≤
      Real.sqrt (4*a*farConstant b ν μ c) * Real.exp (-(min b ν/8)*r) := by
  let w := r/2
  let X := lbit V i s - siteOp i (pauli s)
  let X₀ := localize (ball i w) X
  let Y (T : Op L) := inEigenbasis (star U) T
  let result := increment U (V * U) i s r
  have wle : w ≤ r := by dsimp [w]; omega
  have μ0 : 0 ≤ μ := hν.le.trans hνμ.le
  have motion : ‖X‖ ≤ 2*a := FreeRotation.pauli_motion A V frame skew μ0 ha bank i s
  have rewrite : result = ‖Y X - localize (ball i r) (Y X)‖ := by
    unfold result increment BoundedMBL.ScaleClass.increment
    rw [pull_difference]
  have near : result ≤ 4*a := by
    rw [rewrite]
    apply (WeakLink.norm_sub_localize_le _ _).trans
    rw [norm_inEigenbasis]
    linarith only [motion]
  have eq : ‖X-X₀‖ = tail V i s w := by
    unfold X X₀ tail
    rw [MFI.opNorm_eq, Anderson.localize_sub, localize_ball_siteOp]
    congr 1
    abel
  have generatorTail : tail V i s w ≤ 4*Real.exp μ * Real.exp (-ν*w) := by
    have m := lbit_tail_of_generator A ints V frame skew hν hνμ ha bank
      (by linarith only [small]) i s w
    apply m.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply (div_le_iff₀ (by linarith only [small])).mpr
    have h := mul_le_mul_of_nonneg_left small (show 0 ≤ 4*Real.exp μ by positivity)
    linarith only [h]
  have qlt : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
  have dp : 0 < 1 - Real.exp (-b) := sub_pos.mpr qlt
  have pull := pull_window_of_tails U i w r wle X₀ (MFI.supportedOn_localize _ _)
    hc (Real.exp_pos _).le qlt (by
      intro l hl j hj a
      rw [← Real.exp_nat_mul]
      simpa only [mul_comm (depth l j 0 : ℝ) (-b)] using incoming l hl j hj a)
  have split : result ≤ ‖Y X₀ - localize (ball i r) (Y X₀)‖ + 2*‖X-X₀‖ :=
    rewrite.symm ▸ truncate_pulled_sub_le U (ball i r) X X₀
  have card : ((ball i w).card : ℝ) ≤ 1 + r := by
    have n : (ball i w).card ≤ 1 + r := (MFI.card_ball_le i w).trans (by dsimp [w]; omega)
    exact_mod_cast n
  have half : (r:ℝ)/2 ≤ ((r-w:ℕ):ℝ) := by
    have n : r ≤ 2 * (r-w) := by dsimp [w]; omega
    have h : (r:ℝ) ≤ 2 * ((r-w:ℕ):ℝ) := by exact_mod_cast n
    linarith
  have wlo : (r:ℝ)/2 - 1/2 ≤ (w:ℝ) := by
    have n : r ≤ 2 * w + 1 := by dsimp [w]; omega
    have h : (r:ℝ) ≤ 2 * (w:ℝ)+1 := by exact_mod_cast n
    linarith
  have powhalf : Real.exp (-b)^(r-w) ≤ Real.exp (-(b/2)*r) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left half hb.le]
  have wDecay : Real.exp (-ν*w) ≤ Real.exp (ν/2) * Real.exp (-(ν/2)*r) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left wlo hν.le]
  have ps : ‖Y X₀ - localize (ball i r) (Y X₀)‖ ≤
      (16*c*(1+4/b)/(1-Real.exp (-b))) * Real.exp (-(b/4)*r) := calc
      _ ≤ 8*‖X₀‖*c*((ball i w).card:ℝ)*(Real.exp (-b)^(r-w)/(1-Real.exp (-b))) := pull
      _ ≤ 8*2*c*(1+(r:ℝ))*(Real.exp (-(b/2)*r)/(1-Real.exp (-b))) := by
        gcongr
        change ‖localize (ball i w) X‖ ≤ 2
        exact (WeakLink.norm_localize_le _ _).trans (motion.trans (by linarith))
      _ = (16*c/(1-Real.exp (-b))) * ((1+(r:ℝ))*Real.exp (-(b/2)*r)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (polynomial_decay b hb r) (by positivity)).trans_eq (by ring)
  have es : 2*‖X-X₀‖ ≤ 8 * Real.exp (μ + ν/2) * Real.exp (-(ν/2)*r) := calc
    _ ≤ 2*(4*Real.exp μ*Real.exp (-ν*w)) := by rw [eq]; gcongr
    _ ≤ 2*(4*Real.exp μ*(Real.exp (ν/2)*Real.exp (-(ν/2)*r))) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring
  let d := min b ν/4
  have db : d ≤ b/4 := by dsimp [d]; linarith [min_le_left b ν]
  have dn : d ≤ ν/2 := by dsimp [d]; linarith [min_le_right b ν]
  have decay (z : ℝ) (h : d ≤ z) : Real.exp (-z*r) ≤ Real.exp (-d*r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
  have far : result ≤ farConstant b ν μ c * Real.exp (-d*r) := by
    apply split.trans
    apply (add_le_add (ps.trans (mul_le_mul_of_nonneg_left (decay (b/4) db) (by positivity)))
      (es.trans (mul_le_mul_of_nonneg_left (decay (ν/2) dn) (by positivity)))).trans_eq
    unfold farConstant
    ring
  have res0 : 0 ≤ result := norm_nonneg _
  have square : result^2 ≤ (4*a*farConstant b ν μ c)*Real.exp (-d*r) := by
    have h := mul_le_mul near far res0 (by positivity : 0 ≤ 4*a)
    simpa only [pow_two, mul_assoc] using h
  have sqrt_sq : (Real.sqrt (4*a*farConstant b ν μ c))^2 = 4*a*farConstant b ν μ c :=
    Real.sq_sqrt (by unfold farConstant; positivity)
  apply (sq_le_sq₀ res0 (by positivity)).mp
  rw [mul_pow, sqrt_sq, ← Real.exp_nat_mul]
  convert square using 2
  dsimp [d]
  congr 1
  ring

/-- At finite range one can raise the interaction weight, paying the
exponential of the weight difference times the largest support size. -/
theorem raise_weight_at_finite_range {ι : Type*} [Fintype ι] (A : Interaction L ι) (d : ℕ)
    {μ₀ μ a : ℝ} (hm : μ₀ ≤ μ) (bank : A.Bounded μ₀ a)
    (truncated : ∀ j, A.term j ≠ 0 → (A.region j).card ≤ d) :
    A.Bounded μ (Real.exp ((μ - μ₀)*d) * a) := by
  let C := Real.exp ((μ-μ₀)*d)
  intro i
  apply le_trans _ (mul_le_mul_of_nonneg_left (bank i) (Real.exp_pos _).le)
  rw [show Real.exp ((μ-μ₀)*d) = C from rfl, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hit : i ∈ A.region j
  · simp only [hit, ite_true]
    by_cases zero : A.term j = 0
    · simp [Interaction.weight, zero]
    · unfold Interaction.weight
      rw [← mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have width : ((A.region j).card : ℝ) ≤ d := by exact_mod_cast truncated j zero
      nlinarith only [mul_le_mul_of_nonneg_left width (sub_nonneg.mpr hm)]
  · simp [hit]

/-- A genuine clear trial pays its next observable increment from the
explicit spare exterior allowance. The input need only control the old
frame at the labels and radii used by the ball pullback. -/
theorem tailRoomOn_of_weighted
    {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {k : ℕ}
    {x : ScaleClass P γ t p o L k} {ι : Type} [Fintype ι] (v : ClearTrial x ι)
    (H : Disorder → Hulls L) {a b ν μ c : ℝ}
    (ha : 0 ≤ a) (a1 : a ≤ 1) (hb : 0 < b) (hν : 0 < ν) (hνμ : ν < μ) (hc : 0 ≤ c)
    (small : 4 * Real.exp 1 * a/(μ-ν) ≤ 1/2)
    (rate : p.exteriorRate*t ≤ min b ν/8)
    (margin : c + Real.sqrt (4*a*farConstant b ν μ c) ≤ p.exteriorFactor)
    (bank : ∀ᵐ ω ∂law P, (v.generator ω).Intervals ∧ (v.generator ω).Bounded μ a)
    (old : ∀ᵐ ω ∂law P, ∀ i r, ClearAt (H ω) i r →
      (∀ s, tail (x.U ω) i s r ≤ c * Real.exp (-b*r)) ∧
      ∀ l ∈ ball i (r/2), ∀ j ∉ ball i r, ∀ s,
        tail (x.U ω) l s (depth l j 0) ≤ c * Real.exp (-b * depth l j 0)) :
    v.TailRoomOn H := by
  filter_upwards [bank, old] with ω bound ext i s r clear
  obtain ⟨prior, pull⟩ := ext i r clear
  have inc := increment_bound (v.generator ω) (x.U ω) (v.rotation ω) rfl (v.skew ω) bound.1
    ha a1 hb hν hνμ hc bound.2 small i s r pull
  let z := Real.exp (-p.exteriorRate*t*r)
  have use_rate (d : ℝ) (h : p.exteriorRate*t ≤ d) : Real.exp (-d*r) ≤ z := by
    unfold z
    apply Real.exp_le_exp.mpr
    have cmp := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r)
    linarith only [cmp]
  have prev : p.exteriorRate*t ≤ b := by linarith [min_le_left b ν]
  have tOld := (prior s).trans (mul_le_mul_of_nonneg_left (use_rate b prev) hc)
  have tInc := inc.trans (mul_le_mul_of_nonneg_left (use_rate (min b ν/8) rate) (Real.sqrt_nonneg _))
  apply le_sub_iff_add_le.mpr
  exact (add_le_add tInc tOld).trans (by
    rw [← add_mul, add_comm _ c]
    exact mul_le_mul_of_nonneg_right margin (Real.exp_pos _).le)

/-- A supplied Lie budget already provides the weighted generator bank
needed by the tail estimate. The additional spatial inputs concern only
the incoming frame and the numerical margin. -/
theorem tailRoomOn_of_lieBudget
    {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {k : ℕ}
    {x : ScaleClass P γ t p o L k} {ι : Type} [Fintype ι] (v : ClearTrial x ι)
    (H : Disorder → Hulls L) {a b ν μ c f h e : ℝ}
    (lie : v.LieBudget μ a f h e)
    (a1 : a ≤ 1) (hb : 0 < b) (hν : 0 < ν) (hνμ : ν < μ) (hc : 0 ≤ c)
    (small : 4 * Real.exp 1 * a/(μ-ν) ≤ 1/2)
    (rate : p.exteriorRate*t ≤ min b ν/8)
    (margin : c + Real.sqrt (4*a*farConstant b ν μ c) ≤ p.exteriorFactor)
    (old : ∀ᵐ ω ∂law P, ∀ i r, ClearAt (H ω) i r →
      (∀ s, tail (x.U ω) i s r ≤ c * Real.exp (-b*r)) ∧
      ∀ l ∈ ball i (r/2), ∀ j ∉ ball i r, ∀ s,
        tail (x.U ω) l s (depth l j 0) ≤ c * Real.exp (-b * depth l j 0)) :
    v.TailRoomOn H :=
  tailRoomOn_of_weighted v H lie.a_nn a1 hb hν hνμ hc small rate margin
    (lie.terms.mono fun _ terms => ⟨terms.1, terms.2.2.2.2.1⟩) old

private theorem card_ball_lower (i : Fin L) (r : ℕ) : min (r+1) L ≤ (ball i r).card := by
  let lo : Fin L := ⟨i.val-r, by have := i.isLt; omega⟩
  let hi : Fin L := ⟨min (i.val+r) (L-1), by have := i.isLt; omega⟩
  have eq : ball i r = Finset.Icc lo hi := by
    ext j
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
      Fin.le_iff_val_le_val, lo, hi]
    have := j.isLt
    omega
  rw [eq, Fin.card_Icc]
  dsimp [lo, hi]
  have := i.isLt
  omega

/-- A proportional enlargement of the incoming hulls suffices for every
old-frame exterior test used by the intermediate half-radius ball. -/
theorem clearAt_pull_of_padded_hulls {B H : Hulls L}
    (cover : ∀ I ∈ B, ∃ J ∈ H, pad (8*I.card) I ⊆ J)
    {i l j : Fin L} {r : ℕ}
    (clear : ClearAt H i r) (hl : l ∈ ball i (r/2)) (hj : j ∉ ball i r) :
    ClearAt B l (depth l j 0) := by
  intro I hI near
  by_contra! too_large
  obtain ⟨J, hJ, padded⟩ := cover I hI
  obtain ⟨y, hy, close⟩ := near
  have low : r-r/2 ≤ depth l j 0 := by
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hl hj
    unfold depth Nat.dist
    omega
  have size : r < 8*I.card := by omega
  have contained : ball i (2*I.card) ⊆ J := by
    intro z hz
    apply padded
    refine Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hl close hz ⊢
    omega
  have hi : i ∈ J := contained (by simp [ball])
  have allowed := clear J hJ ⟨i, hi, by simp [ball]⟩
  have lower := (card_ball_lower i (2*I.card)).trans (Finset.card_le_card contained)
  have box : r < L := by
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have := i.isLt
    have := j.isLt
    omega
  omega

/-- With proportionally padded outgoing hulls, the incoming clear-site
exterior law gives all required old-frame tails for the genuine generator. -/
theorem tailRoomOn_of_lieBudget_of_padded_hulls
    {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {k : ℕ}
    {x : ScaleClass P γ t p o L k} {ι : Type} [Fintype ι] (v : ClearTrial x ι)
    (H : Disorder → Hulls L) {a b ν μ c f h e : ℝ}
    (lie : v.LieBudget μ a f h e)
    (a1 : a ≤ 1) (hb : 0 < b) (hν : 0 < ν) (hνμ : ν < μ) (hc : 0 ≤ c)
    (small : 4 * Real.exp 1 * a/(μ-ν) ≤ 1/2)
    (rate : p.exteriorRate*t ≤ min b ν/8)
    (margin : c + Real.sqrt (4*a*farConstant b ν μ c) ≤ p.exteriorFactor)
    (cover : ∀ᵐ ω ∂law P, ∀ I ∈ x.paid ω, ∃ J ∈ H ω, pad (8*I.card) I ⊆ J)
    (old : ∀ᵐ ω ∂law P, ∀ i s r, ClearAt (x.paid ω) i r →
      tail (x.U ω) i s r ≤ c * Real.exp (-b*r)) :
    v.TailRoomOn H := by
  apply tailRoomOn_of_lieBudget v H lie a1 hb hν hνμ hc small rate margin
  filter_upwards [cover, old] with ω packed exterior i r clear
  have includes (I) (hI : I ∈ x.paid ω) : ∃ J ∈ H ω, I ⊆ J := by
    obtain ⟨J, hJ, sub⟩ := packed I hI
    exact ⟨J, hJ, fun j hj => sub (Finset.mem_biUnion.mpr ⟨j, hj, by simp [ball]⟩)⟩
  exact ⟨fun s => exterior i s r (clearAt_of_hull_cover includes clear),
    fun l hl j hj s => exterior l s _ (clearAt_pull_of_padded_hulls packed clear hl hj)⟩

/-- The actual first repaired frame has its Pauli tail globally, including
at labels in or next to the first paid collars. -/
theorem physical_first_tail_ae (P : DisorderLaw) (γ t : ℝ) (ht : 1000 ≤ t)
    (size : |γ| = Real.exp (-t)) (o : ℤ) (L : ℕ) :
    ∀ᵐ ω ∂law P, ∀ i a r,
      tail (FirstField.physicalFrame (L := L) γ (Real.exp (-t/20)) o ω) i a r ≤
        firstFrameFactor t * Real.exp (-(t/40)*r) := by
  filter_upwards [first_step_observables_with_frame_ae P γ t ht size] with ω cert
  let ε := Real.exp (-t/20)
  let C := ParallelRepair.isolated (firstBad ε o L ω)
  let g := ParallelRepair.bareGate γ o ω (L := L)
  let S := (C.toList.map g).prod
  obtain ⟨W, _, _, _, _, obs, _, hw⟩ := cert o L
  have eq : FirstField.physicalFrame (L := L) γ ε o ω = S * W := by
    apply Subtype.ext
    rw [FirstField.physicalFrame_value, firstRepairFrameValue]
    change _ = S.val * W.val
    rw [hw]
  have ctrl (j : Fin L) : ControlledOn {j} (ball j 1) (g j).val :=
    (ParallelRepair.bareGate_spec γ o ω j).1
  have comm (j) (hj : j ∈ C.toList) (k) (hk : k ∈ C.toList) : Commute (g j) (g k) := by
    by_cases eq : j = k
    · subst k
      exact Commute.refl _
    · have hjc := Finset.mem_toList.mp hj
      have hkc := Finset.mem_toList.mp hk
      exact ParallelRepair.gates_commute (ctrl j) (ctrl k)
        (ParallelRepair.far hkc (Finset.mem_filter.mp hjc).1 eq)
        (ParallelRepair.far hjc (Finset.mem_filter.mp hkc).1 (Ne.symm eq))
  have hF : 0 ≤ firstObservationFactor t :=
    div_nonneg (by positivity) (sub_nonneg.mpr (first_scale_prices t ht).1.le)
  intro i a r
  rw [eq]
  exact ParallelRepair.repaired_tail W C.toList g (fun j _ => ctrl j) comm hF
    (show 0 < t/40 by linarith) (fun j d l => (obs j d l).2) i a r

/-- Short clear windows on the literal first physical frame can spend
the generator's lower-weight bank bound after the finite-range weight raise. -/
theorem first_tailRoomOn_of_short_generator
    {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ}
    {x : ScaleClass P γ t p o L 1} {ι : Type} [Fintype ι] (v : ClearTrial x ι)
    (H : Disorder → Hulls L) (d : ℕ) {a₀ ν μ₀ μ : ℝ}
    (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (incoming : ∀ᵐ ω ∂law P, (x.U ω).val = firstRepairFrameValue γ t o ω L)
    (hμ : μ₀ ≤ μ) (ha₀ : 0 ≤ a₀) (hν : 0 < ν) (hνμ : ν < μ)
    (bank : ∀ᵐ ω ∂law P, (v.generator ω).Intervals ∧ (v.generator ω).Bounded μ₀ a₀ ∧
      ∀ j, (v.generator ω).term j ≠ 0 → ((v.generator ω).region j).card ≤ d)
    (a1 : Real.exp ((μ-μ₀)*d)*a₀ ≤ 1)
    (small : 4*Real.exp 1*(Real.exp ((μ-μ₀)*d)*a₀)/(μ-ν) ≤ 1/2)
    (rate : p.exteriorRate*t ≤ min (t/40) ν/8)
    (margin : firstFrameFactor t + Real.sqrt (4*(Real.exp ((μ-μ₀)*d)*a₀)*
      farConstant (t/40) ν μ (firstFrameFactor t)) ≤ p.exteriorFactor) :
    v.TailRoomOn H := by
  have bpos : 0 < t/40 := by linarith
  have qlt := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr bpos)
  have hc : 0 ≤ firstFrameFactor t := by
    unfold firstFrameFactor
    have hF : 0 ≤ firstObservationFactor t :=
      div_nonneg (by positivity) (sub_nonneg.mpr (first_scale_prices t ht).1.le)
    positivity
  apply tailRoomOn_of_weighted v H (mul_nonneg (Real.exp_pos _).le ha₀) a1 bpos
    hν hνμ hc small rate margin
  · filter_upwards [bank] with ω bound
    exact ⟨bound.1, raise_weight_at_finite_range _ d hμ bound.2.1 bound.2.2⟩
  · filter_upwards [incoming, physical_first_tail_ae P γ t ht size o L] with ω h tail i r _
    have eq : x.U ω = FirstField.physicalFrame γ (Real.exp (-t/20)) o ω :=
      Subtype.ext (h.trans (FirstField.physicalFrame_value γ t o L ω).symm)
    rw [eq]
    exact ⟨fun a => tail i a r, fun l _ j _ a => tail l a (depth l j 0)⟩

end ImbrieModel.Multiscale.FiniteSweepTail
