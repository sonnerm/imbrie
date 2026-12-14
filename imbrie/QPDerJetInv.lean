import imbrie.QPDerJetOne
import imbrie.QPDerInvW
import imbrie.QPDerFam
import imbrie.QUPreLine
import imbrie.QPDerFd

/-! # QPDerJetInv · the jet bound of the prefix inverse along a pivot line

`Jt (invert x) ≤ 2 C₀ Jt x / wt`, using `QPDerFd.deriv_fδ_le`, `|∂ gap| ≤ 2`, `|∂ cut| ≤ ε^κ`, and the
pivot window `cut ≥ τ₀ ε^κ` when the pivot lies in the visit. -/

set_option autoImplicit false
noncomputable section
open MBL
open scoped Classical
namespace QPDerJet
open ImbrieModel ImbrieModel.Prefix ImbrieModel.Prefix.Inventory QPDerInvW QPDerFam QUPreLine
open Birth.Stage (Cutoff Numerics)
open Birth.Geometry (Ival)
variable {L : ℕ}

/-- A pivot line: only the field of the site `D` moves, with unit speed. -/
structure Piv (ω : ℝ → Disorder) (D : ℤ) : Prop where
  line : Line ω
  fd : ∀ v y, field (ω v) y = if y = D then v else field (ω 0) y
  bd : ∀ v y, bond (ω v) y = bond (ω 0) y

variable {ω : ℝ → Disorder} {D : ℤ}

/-! ## the gap -/

def cD (o D : ℤ) {L : ℕ} (s : Config L) : ℝ :=
  ∑ i : Fin L, if o + (i.val : ℤ) = D then spinSign (s i) else 0

theorem hasDerivAt_bare (hP : Piv ω D) (o : ℤ) (s : Config L) (u : ℝ) :
    HasDerivAt (fun v => bareEnergy (ω v) o s) (cD o D s) u := by
  unfold bareEnergy cD
  have h1 : HasDerivAt (fun v => ∑ i : Fin L, field (ω v) (o + (i.val : ℤ)) * spinSign (s i))
      (∑ i : Fin L, if o + (i.val : ℤ) = D then spinSign (s i) else 0) u := by
    refine HasDerivAt.fun_sum (u := Finset.univ) (A := fun i v => field (ω v) (o + (i.val : ℤ)) * spinSign (s i))
      (A' := fun i => if o + (i.val : ℤ) = D then spinSign (s i) else 0) fun i _ => ?_
    by_cases h : o + (i.val : ℤ) = D
    · have e : (fun v => field (ω v) (o + (i.val : ℤ)) * spinSign (s i)) = fun v => v * spinSign (s i) := by
        funext v; rw [hP.fd v]; simp only [h, ite_true]
      rw [e]; simp only [h, ite_true]
      have h' := (hasDerivAt_id u).mul_const (spinSign (s i))
      rwa [one_mul] at h'
    · have e : (fun v => field (ω v) (o + (i.val : ℤ)) * spinSign (s i)) =
          fun _ => field (ω 0) (o + (i.val : ℤ)) * spinSign (s i) := by
        funext v; rw [hP.fd v]; simp only [h, ite_false]
      rw [e]; simp only [h, ite_false]
      exact hasDerivAt_const _ _
  have h2 : HasDerivAt (fun v => ∑ k : Fin (L+1), bond (ω v) (o + (k.val : ℤ) - 1) * leftSpin s k * rightSpin s k)
      0 u := by
    have e : (fun v => ∑ k : Fin (L+1), bond (ω v) (o + (k.val : ℤ) - 1) * leftSpin s k * rightSpin s k) =
        fun _ => ∑ k : Fin (L+1), bond (ω 0) (o + (k.val : ℤ) - 1) * leftSpin s k * rightSpin s k := by
      funext v; simp only [hP.bd v]
    rw [e]; exact hasDerivAt_const _ _
  have h12 := h1.fun_add h2
  rwa [add_zero] at h12

theorem abs_cD_le (o D : ℤ) (s : Config L) : |cD o D s| ≤ 1 := by
  unfold cD
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i : Fin L, |(if o + (i.val : ℤ) = D then spinSign (s i) else 0)| ≤
      if o + (i.val : ℤ) = D then (1 : ℝ) else 0 := by
    intro i
    split_ifs
    · unfold spinSign; split_ifs <;> simp
    · simp
  refine (Finset.sum_le_sum fun i _ => this i).trans ?_
  rw [Finset.sum_boole]
  have : (Finset.univ.filter fun i : Fin L => o + (i.val : ℤ) = D).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  exact_mod_cast this

theorem cD_flip (o D : ℤ) (s fl : Config L) (h : ∀ i : Fin L, o + (i.val : ℤ) = D → fl i = 0) :
    cD o D (s + fl) = cD o D s := by
  unfold cD
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : o + (i.val : ℤ) = D
  · simp only [hi, ite_true, Pi.add_apply, h i hi, add_zero]
  · simp [hi]

theorem hasDerivAt_gap (hP : Piv ω D) (o : ℤ) (s fl : Config L) (u : ℝ) :
    HasDerivAt (fun v => bareEnergy (ω v) o s - bareEnergy (ω v) o (s + fl)) (cD o D s - cD o D (s + fl)) u :=
  (hasDerivAt_bare hP o s u).sub (hasDerivAt_bare hP o (s + fl) u)

/-! ## the window -/

theorem sq_field_le_rad2 (Q : Ival) (ω : Disorder) {x : ℤ} (hx : x ∈ Q.sites) :
    field ω x ^ 2 ≤ rad2 Q ω := by
  unfold rad2
  have h1 : field ω x ^ 2 ≤ field ω x ^ 2 + transverse ω x ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  have h2 : field ω x ^ 2 + transverse ω x ^ 2 ≤
      ∑ y ∈ Q.sites, (field ω y ^ 2 + transverse ω y ^ 2) :=
    Finset.single_le_sum (f := fun y => field ω y ^ 2 + transverse ω y ^ 2)
      (fun y _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hx
  have h3 : 0 ≤ ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith

theorem hasDerivAt_rad2 (hP : Piv ω D) (Q : Ival) (u : ℝ) :
    HasDerivAt (fun v => rad2 Q (ω v)) (if D ∈ Q.sites then 2 * u else 0) u := by
  unfold rad2
  have h1 : HasDerivAt (fun v => ∑ x ∈ Q.sites, (field (ω v) x ^ 2 + transverse (ω v) x ^ 2))
      (∑ x ∈ Q.sites, if x = D then 2 * u else 0) u := by
    refine HasDerivAt.fun_sum (A := fun x v => field (ω v) x ^ 2 + transverse (ω v) x ^ 2)
      (A' := fun x => if x = D then 2 * u else 0) fun x _ => ?_
    have et : (fun v => transverse (ω v) x ^ 2) = fun _ => transverse (ω 0) x ^ 2 := by
      funext v; rw [hP.line.tr]
    by_cases h : x = D
    · subst h
      have e : (fun v => field (ω v) x ^ 2 + transverse (ω v) x ^ 2) = fun v => v * v + transverse (ω 0) x ^ 2 := by
        funext v; rw [hP.fd v]; simp [sq, hP.line.tr]
      rw [e]; simp only [ite_true]
      have := ((hasDerivAt_id u).mul (hasDerivAt_id u)).add_const (transverse (ω 0) x ^ 2)
      have h3 : (2 : ℝ) * u = 1 * id u + id u * 1 := by simp only [id]; ring
      rw [h3]; exact this
    · have e : (fun v => field (ω v) x ^ 2 + transverse (ω v) x ^ 2) =
          fun _ => field (ω 0) x ^ 2 + transverse (ω 0) x ^ 2 := by
        funext v; rw [hP.fd v]; simp [h, hP.line.tr]
      rw [e]; simp only [h, ite_false]
      exact hasDerivAt_const _ _
  have h2 : HasDerivAt (fun v => ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond (ω v) k ^ 2) 0 u := by
    have e : (fun v => ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond (ω v) k ^ 2) =
        fun _ => ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond (ω 0) k ^ 2 := by
      funext v; simp only [hP.bd v]
    rw [e]; exact hasDerivAt_const _ _
  have := h1.fun_add h2
  simp only [Finset.sum_ite_eq', add_zero] at this
  exact this

/-- the window along the line: differentiable, slope at most `ε^κ`, still when the pivot is outside the box -/
theorem cut_deriv (hP : Piv ω D) (n : Numerics) (hε : 0 < n.ε) (o : ℤ) (I : Ival) (u : ℝ)
    (hR : 0 < rad2 ⟨o + I.lo, I.span⟩ (ω u)) :
    DifferentiableAt ℝ (fun v => cutoff n (ω v) o I) u ∧
      |deriv (fun v => cutoff n (ω v) o I) u| ≤ n.ε ^ n.κpre ∧
      (D ∉ (⟨o + I.lo, I.span⟩ : Ival).sites → deriv (fun v => cutoff n (ω v) o I) u = 0) := by
  have e0 : 0 < n.ε ^ n.κpre := Real.rpow_pos_of_pos hε _
  set Q : Ival := ⟨o + I.lo, I.span⟩ with hQ
  have hc : (fun v => cutoff n (ω v) o I) = fun v => Real.sqrt (rad2 Q (ω v)) * n.ε ^ n.κpre := by
    funext v; rfl
  have hd := ((hasDerivAt_rad2 hP Q u).sqrt hR.ne').mul_const (n.ε ^ n.κpre)
  rw [hc]
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [hd.deriv]
    have hs : 0 < Real.sqrt (rad2 Q (ω u)) := Real.sqrt_pos.mpr hR
    split_ifs with hm
    · have h1 : field (ω u) D ^ 2 ≤ rad2 Q (ω u) := sq_field_le_rad2 Q _ hm
      have h2 : field (ω u) D = u := by rw [hP.fd u D]; simp
      rw [h2] at h1
      have h3 : |u| ≤ Real.sqrt (rad2 Q (ω u)) := Real.abs_le_sqrt h1
      have : |2 * u / (2 * Real.sqrt (rad2 Q (ω u)))| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (rad2 Q (ω u))),
          div_le_one (by positivity), abs_mul, abs_two]
        linarith
      rw [abs_mul, abs_of_pos e0]
      calc _ ≤ 1 * n.ε ^ n.κpre := mul_le_mul_of_nonneg_right this e0.le
        _ = _ := one_mul _
    · simp [e0.le]
  · intro hm
    rw [hd.deriv]; simp [hm]

/-! ## the window of a flipped record -/

theorem fδ_abs_le (χ : Cutoff) {C₀ : ℝ} (h0 : ∀ s, |χ.χ s| ≤ C₀) {δ x : ℝ} (hδ : 0 < δ) :
    |χ.fδ δ x| ≤ C₀ / δ := by
  have hC : 0 ≤ C₀ := (abs_nonneg _).trans (h0 0)
  unfold Cutoff.fδ
  by_cases hx : |x| ≤ δ
  · have : |x / δ| ≤ 1 := by rw [abs_div, abs_of_pos hδ, div_le_one hδ]; exact hx
    rw [χ.zero _ this]; simp; positivity
  · have hx := not_le.mp hx
    have hx0 : 0 < |x| := hδ.trans hx
    rw [abs_div]
    calc |χ.χ (x / δ)| / |x| ≤ C₀ / |x| := div_le_div_of_nonneg_right (h0 _) hx0.le
      _ ≤ C₀ / δ := div_le_div_of_nonneg_left hC hδ hx.le

theorem wt_line (n : Numerics) (hω : Line ω) (o : ℤ) (I : Ival) (u : ℝ) :
    wt n (ω u) o I = wt n (ω 0) o I := by
  unfold wt; simp only [hω.tr]

/-- the algebra of the invert step -/
theorem invert_alg {A Dx A' D' α β w C₀ t : ℝ} (w0 : 0 < w) (hA : 0 ≤ A) (hD : 0 ≤ Dx) (hC : 0 ≤ C₀)
    (ht : 0 ≤ t) (h1 : A' ≤ C₀ * A / w) (h2 : D' ≤ α * A + β * Dx)
    (h3 : t * α ≤ C₀ / w) (h4 : β ≤ C₀ / w) :
    A' + t * D' ≤ 2 * C₀ * ((A + t * Dx) / w) := by
  have a : t * D' ≤ t * α * A + t * β * Dx := by
    calc t * D' ≤ t * (α * A + β * Dx) := mul_le_mul_of_nonneg_left h2 ht
      _ = t * α * A + t * β * Dx := by ring
  have b : t * α * A ≤ C₀ / w * A := mul_le_mul_of_nonneg_right h3 hA
  have c : t * β * Dx ≤ t * (C₀ / w) * Dx :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 ht) hD
  have e : C₀ * A / w = C₀ / w * A := by ring
  have f : 2 * C₀ * ((A + t * Dx) / w) = C₀ / w * A + C₀ / w * A + t * (C₀ / w) * Dx + t * (C₀ / w) * Dx := by
    field_simp; ring
  have z : 0 ≤ t * (C₀ / w) * Dx := by positivity
  rw [f]; linarith

theorem Jt_invert (hP : Piv ω D) (χ : Cutoff) (n : Numerics) (hε : 0 < n.ε) (o : ℤ) {μ : ℤ → Bool}
    {C₀ C₁ τ₀ t : ℝ} (h0 : ∀ s, |χ.χ s| ≤ C₀) (h1 : ∀ s, |deriv χ.χ s| ≤ C₁)
    (he1 : n.ε ^ n.κpre ≤ 1) (hτ : τ₀ ≤ |transverse (ω 0) D|) (ht : 0 ≤ t)
    (htK : t * (2 * C₀ + 3 * C₁) ≤ τ₀ * n.ε ^ n.κpre * C₀)
    {x : ℝ → Regular L} (hx : Good ω o μ x) (u : ℝ) :
    Jt t (fInvert χ n ω o x) u ≤ 2 * C₀ * jW n ω o t u x := by
  have hC : 0 ≤ C₀ := (abs_nonneg _).trans (h0 0)
  have hC1 : 0 ≤ C₁ := (abs_nonneg _).trans (h1 0)
  have e0 : 0 < n.ε ^ n.κpre := Real.rpow_pos_of_pos hε _
  have jx0 : 0 ≤ jW n ω o t u x := jW_nonneg n hε.le ω o ht u x
  by_cases hex : ∃ i : ℤ, (x 0).visit.Mem i ∧ transverse (ω 0) (o + i) ≠ 0
  swap
  · have hz : ∀ v s, (x v).row s = 0 := by
      intro v s; by_contra h; exact hex (hx.vanish v s h)
    have : Jt t (fInvert χ n ω o x) u = 0 := by
      refine Jt_zero u fun v s => ?_
      show χ.fδ _ _ * (x v).row s = 0
      rw [hz v s, mul_zero]
    rw [this]; positivity
  obtain ⟨i, hi, hΓi⟩ := hex
  set Q : Ival := ⟨o + (x 0).visit.lo, (x 0).visit.span⟩ with hQ
  have hRpos : ∀ v, 0 < rad2 Q (ω v) := by
    intro v
    have h1 := sq_le_rad2 Q (ω v) (mem_sites_shift hi o)
    rw [hP.line.tr] at h1
    exact lt_of_lt_of_le (pow_pos (abs_pos.mpr hΓi) 2 |>.trans_eq (sq_abs _)) h1
  have wpos : 0 < wt n (ω 0) o (x 0).visit :=
    lt_of_lt_of_le (mul_pos (abs_pos.mpr hΓi) e0) (wt_anchor n hε.le (ω 0) o hi)
  obtain ⟨hδd, hδb, hδz⟩ := cut_deriv hP n hε o (x 0).visit u (hRpos u)
  -- the cutoff at `u`
  have hδpos : 0 < cutoff n (ω u) o (x 0).visit := by
    unfold cutoff; rw [radius_eq]; exact mul_pos (Real.sqrt_pos.mpr (hRpos u)) e0
  have hδw : wt n (ω 0) o (x 0).visit ≤ cutoff n (ω u) o (x 0).visit := by
    rw [← wt_line n hP.line o _ u]; exact wt_le_cutoff n hε.le _ o _
  -- the rows
  have erow (s : Config L) : (fun v => (fInvert χ n ω o x v).row s) = fun v =>
      χ.fδ (cutoff n (ω v) o (x 0).visit)
        (bareEnergy (ω v) o s - bareEnergy (ω v) o (s + (x 0).flip)) * (x v).row s := by
    funext v
    show χ.fδ (cutoff n (ω v) o (x v).visit)
        (bareEnergy (ω v) o s - bareEnergy (ω v) o (s + (x v).flip)) * (x v).row s = _
    rw [hx.visit v, hx.flip v]
  have hxd (s : Config L) : DifferentiableAt ℝ (fun v => (x v).row s) u :=
    ((hx.smooth s).differentiable (by norm_num)).differentiableAt
  -- bound on the derivative of the window factor, case by case
  set A := amp (x u) with hAdef
  set Dx := DD x u with hDx
  have hA0 : 0 ≤ A := amp_nonneg _
  have hD0 : 0 ≤ Dx := DD_nonneg _ _
  -- amplitude
  have hAinv : amp (fInvert χ n ω o x u) ≤ C₀ * A / wt n (ω 0) o (x 0).visit := by
    apply amp_le
    intro s
    show |χ.fδ _ _ * (x u).row s| ≤ _
    rw [abs_mul]
    have a1 := fδ_abs_le χ h0 (x := bareEnergy (ω u) o s - bareEnergy (ω u) o (s + (x u).flip)) hδpos
    have a2 : C₀ / cutoff n (ω u) o (x 0).visit ≤ C₀ / wt n (ω 0) o (x 0).visit :=
      div_le_div_of_nonneg_left hC wpos hδw
    calc _ ≤ (C₀ / wt n (ω 0) o (x 0).visit) * A := by
          refine mul_le_mul ?_ (abs_row_le_amp _ s) (abs_nonneg _) (div_nonneg hC wpos.le)
          rw [hx.visit u]
          exact a1.trans a2
      _ = _ := by ring
  -- derivative bound
  have key : ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β →
      (∀ s, |deriv (fun v => χ.fδ (cutoff n (ω v) o (x 0).visit)
        (bareEnergy (ω v) o s - bareEnergy (ω v) o (s + (x 0).flip))) u| ≤ α) →
      β = C₀ / cutoff n (ω u) o (x 0).visit →
      DD (fInvert χ n ω o x) u ≤ α * A + β * Dx := by
    intro α β hα hβ hfd hβe
    apply DD_le
    intro s
    rw [erow s]
    have hg : DifferentiableAt ℝ (fun v => bareEnergy (ω v) o s - bareEnergy (ω v) o (s + (x 0).flip)) u :=
      (hasDerivAt_gap hP o s (x 0).flip u).differentiableAt
    have hf := QPDerFd.differentiableAt_fδ χ hδd hg hδpos
    have hm := hf.hasDerivAt.mul (hxd s).hasDerivAt
    refine le_of_eq_of_le (congrArg abs hm.deriv) ?_
    have a1 := fδ_abs_le χ h0 (x := bareEnergy (ω u) o s - bareEnergy (ω u) o (s + (x 0).flip)) hδpos
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have b1 : |deriv (fun v => χ.fδ (cutoff n (ω v) o (x 0).visit)
        (bareEnergy (ω v) o s - bareEnergy (ω v) o (s + (x 0).flip))) u| * |(x u).row s| ≤ α * A :=
      mul_le_mul (hfd s) (abs_row_le_amp _ s) (abs_nonneg _) hα
    have b2 : |χ.fδ (cutoff n (ω u) o (x 0).visit)
        (bareEnergy (ω u) o s - bareEnergy (ω u) o (s + (x 0).flip))| *
        |deriv (fun v => (x v).row s) u| ≤ β * Dx := by
      rw [hβe]
      exact mul_le_mul a1 (le_DD x u s) (abs_nonneg _) (div_nonneg hC hδpos.le)
    linarith
  have hfd_bound (s : Config L) := QPDerFd.deriv_fδ_le χ h0 h1 (u := u)
    (δ := fun v => cutoff n (ω v) o (x 0).visit)
    (g := fun v => bareEnergy (ω v) o s - bareEnergy (ω v) o (s + (x 0).flip)) hδd
    (hasDerivAt_gap hP o s (x 0).flip u).differentiableAt hδpos
  have hjx : jW n ω o t u x = (A + t * Dx) / wt n (ω 0) o (x 0).visit := rfl
  have wle : wt n (ω 0) o (x 0).visit ≤ cutoff n (ω u) o (x 0).visit := hδw
  rw [hjx]
  unfold Jt
  by_cases hm : D ∈ Q.sites
  · -- the pivot lies in the visit: the window is at least `τ₀ ε^κ`
    have hlow : τ₀ * n.ε ^ n.κpre ≤ cutoff n (ω u) o (x 0).visit := by
      have h1 := sq_le_rad2 Q (ω u) hm
      rw [hP.line.tr] at h1
      have h2 : |transverse (ω 0) D| ≤ Real.sqrt (rad2 Q (ω u)) := Real.abs_le_sqrt h1
      unfold cutoff; rw [radius_eq]
      exact mul_le_mul_of_nonneg_right (hτ.trans h2) e0.le
    set δ := cutoff n (ω u) o (x 0).visit with hδ
    have K0 : 0 ≤ 2 * C₀ + 3 * C₁ := by positivity
    have hDD := key ((2 * C₀ + 3 * C₁) / δ ^ 2) (C₀ / δ) (by positivity) (by positivity) (fun s => by
      refine (hfd_bound s).trans ?_
      have g2 : |deriv (fun v => bareEnergy (ω v) o s - bareEnergy (ω v) o (s + (x 0).flip)) u| ≤ 2 := by
        rw [(hasDerivAt_gap hP o s (x 0).flip u).deriv]
        exact (abs_sub _ _).trans (by linarith [abs_cD_le o D s, abs_cD_le o D (s + (x 0).flip)])
      rw [div_le_div_iff_of_pos_right (by positivity)]
      linarith [mul_le_mul_of_nonneg_left g2 (show 0 ≤ C₀ + C₁ by positivity),
        mul_le_mul_of_nonneg_left (hδb.trans he1) hC1]) rfl
    have hδ2 : 0 < δ ^ 2 := by positivity
    refine invert_alg wpos hA0 hD0 hC ht hAinv hDD ?_ (div_le_div_of_nonneg_left hC wpos hδw)
    calc t * ((2 * C₀ + 3 * C₁) / δ ^ 2) = (t * (2 * C₀ + 3 * C₁)) / δ ^ 2 := by ring
      _ ≤ (δ * C₀) / δ ^ 2 :=
        div_le_div_of_nonneg_right (htK.trans (mul_le_mul_of_nonneg_right hlow hC)) hδ2.le
      _ = C₀ / δ := by field_simp
      _ ≤ C₀ / wt n (ω 0) o (x 0).visit := div_le_div_of_nonneg_left hC wpos hδw
  · -- the pivot lies outside the visit: neither the gap nor the window moves
    have hδ0 := hδz hm
    have hfl : ∀ i : Fin L, o + (i.val : ℤ) = D → (x 0).flip i = 0 := by
      intro i hi'
      apply (x 0).inside
      intro hmem
      apply hm
      have := mem_sites_shift hmem o
      rwa [show o + (i.val : ℤ) = D from hi'] at this
    set δ := cutoff n (ω u) o (x 0).visit with hδ
    have hDD := key 0 (C₀ / δ) le_rfl (by positivity) (fun s => by
      refine (hfd_bound s).trans ?_
      rw [(hasDerivAt_gap hP o s (x 0).flip u).deriv, cD_flip o D s _ hfl, hδ0]
      simp) rfl
    refine invert_alg wpos hA0 hD0 hC ht hAinv hDD (by simp; positivity)
      (div_le_div_of_nonneg_left hC wpos hδw)

end QPDerJet
