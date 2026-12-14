import imbrie.ConnectorGradedProfile

/-! # Unitarity of the connector-graded rotations, and exactness with a defect

**U. Unitarity.** A row `f` of a label with flip `a` gives the operator
`op a f = ∑_t f(t) |t⟩⟨t+a|`, whose adjoint is `op a (t ↦ f(t+a))` (`op_star`). So
`op a f` is Hermitian iff `f(t+a) = f(t)` (`RowSym`) and skew-Hermitian iff
`f(t+a) = −f(t)` (`RowAnti`). The labelwise statement that is true, at every sample, for
the physical run and for the surrogate with any profile:

* every row of the snapshot is symmetric under its own flip (`csnapshot_sym`, `psnap_sym`);
* every shell row is antisymmetric under its flip, capped or not (`shellRows_anti`,
  `pcappedShell_anti`): the window divisors `dw` and connector changes `dc`, `lch`, `rch`
  are odd under `t ↦ t + a` because the mask of `a` lies inside every window containing
  the principal's interval (`Good.buffer`), and `x⁻¹`, `floorInv r`, `cap s` are odd
  (`floorInv_neg`, `cap_neg`);
* a generator row `b/gap` is antisymmetric when `b` is symmetric, since
  `gap E a (t+a) = −gap E a t` (`gen_anti`);
* keys inherit symmetry from a symmetric seed and antisymmetric colleagues
  (`layerRows_sym`, from `GraphRecursion.row_symm`).

No pass event, floor or cap positivity is needed, and no symmetrization had to be added.
Hence `cgen_skew`, `crotatedBox_unitary` (physical run) and `psurGen_skew` (surrogate).

**E. Exactness with the defect.** For any shell rows `g`, `S = (shells F hi).total g`,
`D = diag X.energy`, `V_low = part (accepted) X.rows` (the principals) and
`E = V_low + ad S D` (`defectOp`; `ad S D = S D − D S`):

    exp S · X.value · exp(−S) = (advanceWith … X g).value + ∑ₙ ad_Sⁿ(E)/(n+1)!

(`advanceWith_exact`; the series is `defectSum`, i.e. `f(ad_S)(E)`, `f(x) = (eˣ−1)/x`). There are
no further terms: the BCH weights recorded by `advanceWith` do not use the cancellation, and
the arity tail is transported exactly as in `cadvance_exact`. Row by row,
`E = ∑_i op(a_i, b_i − gap_i · ∑_σ g⟨i,σ⟩)` over the principals (`defectOp_eq`,
`defectRows`); it vanishes where the colleagues are the physical shells and the window
divisors are nonzero (`defectRows_shell`), so `cadvance_exact` is a corollary
(`cadvance_exact_of_E1`). For the capped surrogate shells a nonzero defect row needs a
nonzero numerator and either a window divisor below half the floor or a physical shell
above its cap (`pdefectRows_ne`).

Run level (`psurRotated`, `preserve`, `pdefect`): the box Hamiltonian conjugated by the
surrogate rotations is a unitary conjugate at every sample (`psurRotated_unitary`), equals
`psnap … k` plus the reserve, and `Res_{k+1} = e^{S_k} Res_k e^{−S_k} + f(ad_{S_k})(E_k)`
(`preserve_succ`); on `ppassing` the reserve is zero and `psurRotated = crotatedBox`
(`preserve_pass`, `psurRotated_pass`, witness `preserve_pass_witness`).
-/

noncomputable section
open MBL Matrix NormedSpace Finset BoundedMBL.Interaction
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.GraphRotation.ConnectorGraded.Exact
open ImbrieModel.GraphRotation.ConnectorGraded.Positive GraphFloorResponse
open ImbrieModel.GraphRotation.ConnectorGraded.Prof GraphPhysicalClasses
open BoundedMBL (pad)
variable {L N : ℕ}

/-! ## Symmetric and antisymmetric rows -/

/-- A row symmetric under its flip. -/
def RowSym (a : Config L) (f : Config L → ℝ) : Prop := ∀ s, f (s + a) = f s

/-- A row antisymmetric under its flip. -/
def RowAnti (a : Config L) (f : Config L → ℝ) : Prop := ∀ s, f (s + a) = -f s

theorem op_eq_flipOp (a : Config L) (f : Config L → ℝ) : op a f = GraphRecursion.flipOp a f := by
  ext s t
  rw [GraphRecursion.flipOp_apply]
  rfl

theorem op_star (a : Config L) (f : Config L → ℝ) :
    star (op a f) = op a (fun s => f (s + a)) := by
  rw [op_eq_flipOp, op_eq_flipOp, GraphRecursion.flipOp_star]

theorem op_neg (a : Config L) (f : Config L → ℝ) : op a (fun s => -f s) = -op a f := by
  ext s t
  simp only [op, Matrix.neg_apply]
  split_ifs <;> simp

theorem total_star (F : Family L) (g : Rows F) :
    star (F.total g) = F.total (fun i s => g i (s + F.flip i)) := by
  unfold Family.total
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => op_star _ _

/-- A family whose rows are antisymmetric under their flips has a skew-Hermitian total. -/
theorem total_skew {F : Family L} {g : Rows F} (h : ∀ i, RowAnti (F.flip i) (g i)) :
    star (F.total g) = -F.total g := by
  rw [total_star, Family.total, Family.total, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun s => g i (s + F.flip i)) = fun s => -g i s from funext (h i), op_neg]

/-- A family whose rows are symmetric under their flips has a Hermitian total. -/
theorem total_herm {F : Family L} {g : Rows F} (h : ∀ i, RowSym (F.flip i) (g i)) :
    star (F.total g) = F.total g := by
  rw [total_star]
  exact congrArg F.total (funext fun i => funext (h i))

/-! ## Oddness of the floored inverse and of the cap -/

theorem floorInv_one_neg (y : ℝ) : floorInv 1 (-y) = -floorInv 1 y := by
  unfold floorInv
  simp only [div_one]
  show (if (-y)^2 ≤ 1 then 2*(-y) - (-y)^3 else (-y)⁻¹) =
    -(if y^2 ≤ 1 then 2*y - y^3 else y⁻¹)
  rw [neg_sq]
  split_ifs <;> ring

theorem floorInv_neg (r x : ℝ) : floorInv r (-x) = -floorInv r x := by
  have e (y : ℝ) : floorInv r y = floorInv 1 (y/r) / r := by
    unfold floorInv
    simp only [div_one]
  rw [e, e, neg_div, floorInv_one_neg, neg_div]

theorem cap_neg (s x : ℝ) : cap s (-x) = -cap s x := by
  have e (y : ℝ) : cap s y = s * (8 * floorInv 1 (y/s/2) - floorInv 1 (y/s)) / 6 := by
    unfold cap floorInv
    simp only [div_one]
  rw [e, e]
  simp only [neg_div, floorInv_one_neg]
  ring

/-! ## Odd window divisors -/

/-- The mask of `a` lies in the window `[l, r]`. -/
def MaskIn (a : Config L) (l r : ℕ) : Prop := ∀ x : Fin L, a x ≠ 0 → l ≤ x.val ∧ x.val ≤ r

theorem MaskIn.mono {a : Config L} {l₀ r₀ l r : ℕ} (h : MaskIn a l₀ r₀) (hl : l ≤ l₀)
    (hr : r₀ ≤ r) : MaskIn a l r := fun x hx => by
  have := h x hx
  omega

theorem reset_add {a : Config L} {l r : ℕ} (h : MaskIn a l r) (t : Config L) :
    reset l r (t + a) = reset l r t + a := by
  funext x
  by_cases hx : l ≤ x.val ∧ x.val ≤ r
  · simp only [reset, hx, and_self, ↓reduceIte, Pi.add_apply]
  · have : a x = 0 := by
      by_contra ne
      exact hx (h x ne)
    simp only [reset, hx, ↓reduceIte, Pi.add_apply, this, add_zero]

theorem gap_add (E : Config L → ℝ) (a s : Config L) : gap E a (s + a) = -gap E a s := by
  unfold gap
  rw [GraphRecursion.add_cancel_right]
  ring

section Odd
variable {C : Type} [Fintype C] (e : C → Config L → ℝ) {a : Config L}

omit [Fintype C] in
theorem dc_add {l r : ℕ} (h : MaskIn a l r) (t : Config L) (c : C) :
    dc e a (t + a) c l r = -dc e a t c l r := by
  unfold dc
  rw [reset_add h, gap_add]

theorem dw_add {l r : ℕ} (h : MaskIn a l r) (t : Config L) :
    dw e a (t + a) l r = -dw e a t l r := by
  unfold dw
  rw [reset_add h, gap_add]

/-- **Shell coefficients are odd** under the flip of the principal, for any odd inverse,
if the mask lies in the principal's interval. -/
theorem coefWith_add {inv : ℝ → ℝ} (hinv : ∀ y, inv (-y) = -inv y) {l₀ r₀ m n : ℕ}
    (hm : m ≤ l₀) (h : MaskIn a l₀ r₀) (t : Config L) (σ : ShellIdx C m n) :
    coefWith inv e a l₀ r₀ (t + a) σ = -coefWith inv e a l₀ r₀ t σ := by
  have hw (l r : ℕ) (hl : l ≤ l₀) (hr : r₀ ≤ r) : dw e a (t + a) l r = -dw e a t l r :=
    dw_add e (h.mono hl hr) t
  have hc (c : C) (l r : ℕ) (hl : l ≤ l₀) (hr : r₀ ≤ r) :
      dc e a (t + a) c l r = -dc e a t c l r :=
    dc_add e (h.mono hl hr) t c
  rcases σ with _ | ⟨x, Y⟩ | ⟨k, Y⟩ | ⟨x, k, Y⟩ | ⟨x, k, Y, Y'⟩ | ⟨x, k, Y, Y'⟩
  · simp only [coefWith, hw l₀ r₀ le_rfl le_rfl, hinv]
  · have := x.isLt
    simp (disch := omega) only [coefWith, lch, hw, hc, hinv]
    ring
  · simp (disch := omega) only [coefWith, rch, hw, hc, hinv]
    ring
  · have := x.isLt
    simp (disch := omega) only [coefWith, rch, hw, hc, hinv]
    ring
  · have := x.isLt
    simp (disch := omega) only [coefWith, lch, rch, hw, hc, hinv]
    ring
  · have := x.isLt
    simp (disch := omega) only [coefWith, lch, rch, hw, hc, hinv]
    ring

end Odd

/-! ## Keys inherit symmetry -/

/-- A key row is symmetric under the key's flip if its seeds are symmetric and its
colleagues antisymmetric. -/
theorem layerRows_sym (G B : Family L) (g : Rows G) (b : Rows B)
    (hg : ∀ q, RowAnti (G.flip q) (g q)) (hb : ∀ j, RowSym (B.flip j) (b j)) (p : ℕ)
    (c : (layer G B p).Label) : RowSym ((layer G B p).flip c) (layerRows G B g b p c) := by
  intro s
  have e := layerRows_eq_ordered G B g b (fun _ => 1) p c
  have hb' : (fun j t => (1:ℝ) * b j t) = b := by
    funext j t
    rw [one_mul]
  rw [hb'] at e
  rw [e, e]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hk : key p w = c.val := (Finset.mem_filter.mp hw).2
  have hflip : (layer G B p).flip c = GraphRecursion.out (B.flip c.val.1)
      ((unpack p w).2.map fun i => (G.flip i, g i)) := by
    change B.flip c.val.1 + (c.val.2.map G.flip).sum = _
    rw [← hk]
    simp [key, GraphRecursion.out, List.map_map, Function.comp_def]
  rw [hflip, GraphRecursion.row_symm _ _ (hb _)]
  intro ag hag s'
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hag
  exact hg q s'

/-! ## The invariant: symmetric rows -/

/-- Every row of the state is symmetric under its own flip. -/
def CSym (F : CFamily L) (X : CState F N) : Prop := ∀ i, RowSym (F.flip i) (X.rows i)

/-- **One step**: a rotation with antisymmetric colleague rows keeps rows symmetric. -/
theorem csym_step (F : CFamily L) (lo hi : ℕ) (pos : 1 ≤ lo) (h : Lower F.toFamily lo)
    (X : CState F N) (g : Rows (shells F hi)) (hX : CSym F X)
    (hg : ∀ q, RowAnti ((shells F hi).flip q) (g q)) :
    CSym (cnext F hi N) (advanceWith F lo hi pos h X g) := by
  rintro (i | ⟨j, c⟩)
  · exact hX i.val
  · exact layerRows_sym (shells F hi) F.toFamily g (weighted F.toFamily hi (j.val+1) X.rows) hg
      (fun i s => by
        change weight _ _ * X.rows i (s + F.flip i) = weight _ _ * X.rows i s
        rw [hX i s]) (j.val+1) c

theorem maskIn_of_buffer {F : CFamily L}
    (hb : ∀ i, pad 1 (maskSites (F.flip i)) ⊆ seg (F.left i) (F.right i)) (i : F.Label) :
    MaskIn (F.flip i) (F.left i) (F.right i) := fun _ hx =>
  mem_seg.mp ((sub_pad _ 1).trans (hb i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))

/-- **Physical shells are antisymmetric** (labelwise, every sample). -/
theorem shellRows_anti {F : CFamily L} {X : CState F N} (hX : CSym F X)
    (hm : ∀ i, MaskIn (F.flip i) (F.left i) (F.right i)) (hi : ℕ) (q : (shells F hi).Label) :
    RowAnti ((shells F hi).flip q) (shellRows F hi X q) := by
  intro t
  change shell _ _ _ _ _ (t + F.flip q.1.val) q.2 = -shell _ _ _ _ _ t q.2
  unfold shell
  rw [hX q.1.val t, coef_eq, coef_eq, coefWith_add _ (fun y => inv_neg) le_rfl (hm q.1.val)]
  ring

/-- **Capped surrogate shells are antisymmetric** (labelwise, every sample, any profile). -/
theorem pcappedShell_anti {F : CFamily L} {X : CState F N} (hX : CSym F X)
    (hm : ∀ i, MaskIn (F.flip i) (F.left i) (F.right i)) (η A : ℝ) (hi : ℕ)
    (q : (shells F hi).Label) :
    RowAnti ((shells F hi).flip q) (pcappedShell η A F hi X q) := by
  intro t
  change cap _ (X.rows q.1.val (t + F.flip q.1.val) * coefWith _ X.con (F.flip q.1.val)
      (F.left q.1.val) (F.right q.1.val) (t + F.flip q.1.val) q.2) =
    -cap _ (X.rows q.1.val t * coefWith _ X.con (F.flip q.1.val) (F.left q.1.val)
      (F.right q.1.val) t q.2)
  rw [hX q.1.val t, coefWith_add _ (floorInv_neg _) le_rfl (hm q.1.val), mul_neg, cap_neg]

/-- A physical generator row `b/gap` is antisymmetric if `b` is symmetric. -/
theorem gen_anti (F : Family L) (hi : ℕ) (E : Config L → ℝ) (b : Rows F)
    (hb : ∀ i, RowSym (F.flip i) (b i)) (i : (generators F hi).Label) :
    RowAnti ((generators F hi).flip i) (genRows F hi physical E b i) := by
  intro s
  change b i.val (s + F.flip i.val) / gap E (F.flip i.val) (s + F.flip i.val) =
    -(b i.val s / gap E (F.flip i.val) s)
  rw [hb i.val s, gap_add, div_neg]

/-- The buffer of the family at rotation `k` (it does not depend on the sample). -/
theorem cfamily_maskIn (L N k : ℕ) (i : (cfamily L N k).Label) :
    MaskIn ((cfamily L N k).flip i) ((cfamily L N k).left i) ((cfamily L N k).right i) :=
  maskIn_of_buffer (good 0 (fun _ => 0, fun _ => 0, fun _ => 0) 0 L N k).buffer i

/-! ## U1: the physical run -/

section Physical
variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- **Rows of the physical snapshot are symmetric**, at every sample. -/
theorem csnapshot_sym (k : ℕ) : CSym (cfamily L N k) (csnapshot γ ω o L N k) := by
  induction k with
  | zero => intro i s; rfl
  | succ k ih =>
    exact csym_step _ _ _ (cut_pos k) (clower L N k) _ _ ih
      (shellRows_anti ih (cfamily_maskIn L N k) _)

/-- The physical generator of rotation `k` (the one used by `crotatedBox`). -/
def cgen (k : ℕ) : Op L :=
  (generators (cfamily L N k).toFamily (cut (k+1))).total
    (genRows (cfamily L N k).toFamily (cut (k+1)) physical (csnapshot γ ω o L N k).energy
      (csnapshot γ ω o L N k).rows)

/-- **U1.** The physical generator is skew-Hermitian at every sample (a zero gap gives a
zero row, `x/0 = 0`). -/
theorem cgen_skew (k : ℕ) : star (cgen γ ω o L N k) = -cgen γ ω o L N k :=
  total_skew (gen_anti _ _ _ _ (csnapshot_sym γ ω o L N k))

end Physical

local instance : NormedAlgebra ℚ (Op L) := NormedAlgebra.restrictScalars ℚ ℂ (Op L)

theorem exp_unitary {S : Op L} (h : star S = -S) : exp S ∈ unitary (Op L) :=
  exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr h)

theorem exp_neg_star {S : Op L} (h : star S = -S) : exp (-S) = star (exp S) := by
  rw [star_exp, h]

/-- Conjugating a unitary conjugate by `exp S`, `S` skew-Hermitian. -/
theorem conj_step {S U H : Op L} (h : star S = -S) (hU : U ∈ unitary (Op L)) :
    exp S * U ∈ unitary (Op L) ∧
      exp S * (U * H * star U) * exp (-S) = (exp S * U) * H * star (exp S * U) := by
  refine ⟨mul_mem (exp_unitary h) hU, ?_⟩
  rw [exp_neg_star h, star_mul]
  simp only [mul_assoc]

/-- **U1.** At every sample, the rotated box Hamiltonian of the physical run is a unitary
conjugate of the box Hamiltonian, `U` the product of the `exp (cgen j)`, `j < k`. -/
theorem crotatedBox_unitary (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) :
    ∃ U : Op L, U ∈ unitary (Op L) ∧
      crotatedBox γ ω o L N k = U * boxHam γ ω o L * star U := by
  induction k with
  | zero => exact ⟨1, one_mem _, by simp [crotatedBox]⟩
  | succ k ih =>
    obtain ⟨U, hU, e⟩ := ih
    obtain ⟨hU', e'⟩ := conj_step (H := boxHam γ ω o L) (cgen_skew γ ω o L N k) hU
    refine ⟨_, hU', ?_⟩
    change crotation _ _ _ (crotatedBox γ ω o L N k) = _
    rw [e, ← e']
    rfl

/-! ## U2: the surrogate -/

section Surrogate
variable (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- **Rows of the surrogate snapshot are symmetric**, at every sample, for any profile. -/
theorem psnap_sym (k : ℕ) : CSym (cfamily L N k) (psnap η A γ ω o L N k) := by
  induction k with
  | zero => intro i s; rfl
  | succ k ih =>
    exact csym_step _ _ _ (cut_pos k) (clower L N k) _ _ ih
      (pcappedShell_anti ih (cfamily_maskIn L N k) _ _ _)

/-- The surrogate generator of rotation `k`: the total of the capped shells. -/
def psurGen (k : ℕ) : Op L :=
  (shells (cfamily L N k) (cut (k+1))).total
    (pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k))

/-- **U2.** The surrogate generator is skew-Hermitian at every sample, for any profile. -/
theorem psurGen_skew (k : ℕ) : star (psurGen η A γ ω o L N k) = -psurGen η A γ ω o L N k :=
  total_skew (pcappedShell_anti (psnap_sym η A γ ω o L N k) (cfamily_maskIn L N k) _ _ _)

theorem psurGen_unitary (k : ℕ) : exp (psurGen η A γ ω o L N k) ∈ unitary (Op L) :=
  exp_unitary (psurGen_skew η A γ ω o L N k)

end Surrogate

/-! ## E1: one rotation with arbitrary colleague rows, and its defect -/

theorem ad_pow_norm (S X : Op L) (n : ℕ) : ‖(ad S ^ n) X‖ ≤ ‖ad S‖ ^ n * ‖X‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change ‖ad S ((ad S ^ n) X)‖ ≤ _
    calc ‖ad S ((ad S ^ n) X)‖ ≤ ‖ad S‖ * ‖(ad S ^ n) X‖ := (ad S).le_opNorm _
      _ ≤ ‖ad S‖ * (‖ad S‖ ^ n * ‖X‖) := by gcongr
      _ = ‖ad S‖ ^ (n+1) * ‖X‖ := by ring

theorem defect_summable (S X : Op L) :
    Summable (fun n : ℕ => ((n+1).factorial : ℂ)⁻¹ • (ad S ^ n) X) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial ‖ad S‖).mul_right ‖X‖)
    (fun n => ?_)
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  have hf : ((n+1).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  calc ((n+1).factorial : ℝ)⁻¹ * ‖(ad S ^ n) X‖
      ≤ (n.factorial : ℝ)⁻¹ * (‖ad S‖ ^ n * ‖X‖) :=
        mul_le_mul hf (ad_pow_norm S X n) (norm_nonneg _) (by positivity)
    _ = ‖ad S‖ ^ n / n.factorial * ‖X‖ := by ring

/-- `f(ad_S)(E)` with `f(x) = (eˣ − 1)/x`: the conjugation-integral `∫₀¹ e^{uS} E e^{−uS} du`
written as its (absolutely convergent) series `∑ₙ ad_Sⁿ(E)/(n+1)!`. -/
def defectSum (S E : Op L) : Op L := ∑' n : ℕ, ((n+1).factorial : ℂ)⁻¹ • (ad S ^ n) E

theorem defectSum_hasSum (S E : Op L) :
    HasSum (fun n : ℕ => ((n+1).factorial : ℂ)⁻¹ • (ad S ^ n) E) (defectSum S E) :=
  (defect_summable S E).hasSum

theorem defectSum_zero (S : Op L) : defectSum S 0 = 0 := by
  simp [defectSum]

/-- **BCH with a defect.** `graph_bch_hasSum` without the cancellation hypothesis: the
defect `E = ad S D + P` (zero in the exact case) is transported by `f(ad_S)`. -/
theorem bch_defect (S D P R : Op L) :
    HasSum (fun n : ℕ =>
        (((n + 1 : ℕ) : ℂ) / ((n + 2).factorial : ℂ)) • ((ad S ^ (n + 1)) P) +
        (((n + 1).factorial : ℂ)⁻¹) • ((ad S ^ (n + 1)) R))
      (exp S * (D + P + R) * exp (-S) - (D + R) - defectSum S (ad S D + P)) := by
  have hδ := defectSum_hasSum S (ad S D + P)
  have hD := (hasSum_nat_add_iff' 1).mpr (hasSum_ad S D)
  have hP := (hasSum_nat_add_iff' 1).mpr (hasSum_ad S P)
  have hR := (hasSum_nat_add_iff' 1).mpr (hasSum_ad S R)
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    pow_zero, one_apply_eq_self] at hD hP hR
  have hQ : HasSum (fun n : ℕ => ((n+1).factorial : ℂ)⁻¹ • (ad S ^ n) P)
      (defectSum S (ad S D + P) - (exp S * D * exp (-S) - D)) := by
    convert hδ.sub hD using 1
    funext n
    rw [show (ad S ^ (n+1)) D = (ad S ^ n) (ad S D) by rw [pow_succ]; rfl, map_add, smul_add]
    abel
  have hQ1 := (hasSum_nat_add_iff' 1).mpr hQ
  simp only [Finset.sum_range_one, zero_add, Nat.factorial_one, Nat.cast_one, inv_one,
    one_smul, pow_zero, one_apply_eq_self] at hQ1
  convert (hP.sub hQ1).add hR using 1
  · funext n
    have coefficient : ((n + 1).factorial : ℂ)⁻¹ - ((n + 2).factorial : ℂ)⁻¹ =
        ((n + 1 : ℕ) : ℂ) / ((n + 2).factorial : ℂ) := by
      rw [show (n + 2).factorial = (n + 2) * (n + 1).factorial from Nat.factorial_succ (n + 1)]
      push_cast
      have hn : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
      have hf : ((n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (n + 1))
      field_simp
      ring
    rw [← coefficient, sub_smul]
  · simp only [mul_add, add_mul]
    abel

/-- The BCH series of one rotation with an arbitrary colleague family `G`, rows `g`. -/
theorem series_defect {F : Family L} {hi : ℕ} (E : Config L → ℝ) (b : Rows F)
    (G : Family L) (g : Rows G) :
    HasSum (fun n => (layer G F (n+1)).total (layerRows G F g (weighted F hi (n+1) b) (n+1)))
      (exp (G.total g) * (diag E + F.total b) * exp (-G.total g) -
        (diag (install F hi E b) + part F (fun i => hi ≤ F.degree i) b) -
        defectSum (G.total g) (ad (G.total g) (diag E) + part F (accepted F hi) b)) := by
  rw [← install_split, split_total F hi b, ← add_assoc]
  apply (bch_defect _ _ _ _).congr_fun
  intro n
  rw [layer_total, weighted_total', map_add, map_smul, map_smul]

/-- **The defect of a rotation** with colleague rows `g`: `E = V_low + [S, D]`, `S` the
total of `g`, `D` the diagonal energy, `V_low` the principals (accepted labels). -/
def defectOp (F : CFamily L) (hi : ℕ) (X : CState F N) (g : Rows (shells F hi)) : Op L :=
  ad ((shells F hi).total g) (diag X.energy) + part F.toFamily (accepted F.toFamily hi) X.rows

/-- **E1. One rotation, exact, for arbitrary shell rows.** With `S` the total of `g`,
`exp S · X.value · exp(−S) = (advanceWith … g).value + f(ad_S)(E)`, `E = defectOp`. The arity
tail is accounted for exactly as in `cadvance_exact`. -/
theorem advanceWith_exact (F : CFamily L) (lo hi : ℕ) (pos : 1 ≤ lo) (h : Lower F.toFamily lo)
    (X : CState F N) (g : Rows (shells F hi)) :
    exp ((shells F hi).total g) * X.value * exp (-(shells F hi).total g) =
      (advanceWith F lo hi pos h X g).value +
        defectSum ((shells F hi).total g) (defectOp F hi X g) := by
  let G := shells F hi
  let S := G.total g
  let a (j : ℕ) := (layer G F.toFamily (j+1)).total
    (layerRows G F.toFamily g (weighted F.toFamily hi (j+1) X.rows) (j+1))
  have series := series_defect (hi := hi) X.energy X.rows G g
  have rest := ((hasSum_nat_add_iff' N).mpr series).tsum_eq
  have en : (advanceWith F lo hi pos h X g).energy = install F.toFamily hi X.energy X.rows :=
    cadvance_energy F lo hi pos h X
  unfold defectOp
  change exp S * (diag X.energy + F.total X.rows + X.tail.value) * exp (-S) =
    diag (advanceWith F lo hi pos h X g).energy +
      (outgoingWith F.toFamily G hi N).total (outgoingRowsWith F.toFamily G hi N g X.rows) +
      ((∑' j, a (j+N)) + exp S * X.tail.value * exp (-S)) +
      defectSum S (ad S (diag X.energy) + part F.toFamily (accepted F.toFamily hi) X.rows)
  rw [en]
  conv_lhs => rw [mul_add, add_mul]
  rw [outgoingWith_total, rest]
  change _ = _ + (_ + ∑ i ∈ Finset.range N, a i) +
    (_ - _ - _ - (∑ i ∈ Finset.range N, a i) + _) + _
  abel

/-! ## E2: the defect row by row -/

/-- The defect row of principal `i`: numerator minus gap times the sum of its colleague
rows. -/
def defectRows (F : CFamily L) (hi : ℕ) (X : CState F N) (g : Rows (shells F hi)) :
    Rows (generators F.toFamily hi) :=
  fun i t => X.rows i.val t - gap X.energy (F.flip i.val) t * ∑ σ, g ⟨i, σ⟩ t

theorem ad_op_diag (a : Config L) (f E : Config L → ℝ) :
    ad (op a f) (diag E) = op a (fun s => -(f s * gap E a s)) := by
  rw [ad_apply]
  ext s t
  simp only [diag, Matrix.sub_apply, mul_diagonal, diagonal_mul, op]
  split_ifs with h
  · subst h
    simp only [gap]
    push_cast
    ring
  · simp

theorem op_add' (a : Config L) (f f' : Config L → ℝ) :
    op a f + op a f' = op a (fun s => f s + f' s) := by
  ext s t
  simp only [op, Matrix.add_apply]
  split_ifs <;> simp

/-- **E2. The defect is a family over the principals** with rows `defectRows`. -/
theorem defectOp_eq (F : CFamily L) (hi : ℕ) (X : CState F N) (g : Rows (shells F hi)) :
    defectOp F hi X g = (generators F.toFamily hi).total (defectRows F hi X g) := by
  unfold defectOp part
  have hS : ad ((shells F hi).total g) (diag X.energy) =
      ∑ q, op ((shells F hi).flip q) (fun s => -(g q s * gap X.energy ((shells F hi).flip q) s)) := by
    rw [Family.total, ad_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [← ad_apply, ad_op_diag]
  rw [hS]
  change (∑ p : (i : Principal F hi) × ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val),
      op (F.flip p.1.val) (fun s => -(g p s * gap X.energy (F.flip p.1.val) s))) +
    (∑ i : Principal F hi, op (F.flip i.val) (X.rows i.val)) =
    ∑ i : Principal F hi, op (F.flip i.val) (defectRows F hi X g i)
  rw [Fintype.sum_sigma, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ σ : ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val),
      op (F.flip i.val) (fun s => -(g ⟨i, σ⟩ s * gap X.energy (F.flip i.val) s))) +
    op (F.flip i.val) (X.rows i.val) = op (F.flip i.val) (defectRows F hi X g i)
  rw [← op_sum, op_add']
  congr 1
  funext t
  have comm (σ : ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val)) :
      gap X.energy (F.flip i.val) t * g ⟨i, σ⟩ t = g ⟨i, σ⟩ t * gap X.energy (F.flip i.val) t :=
    mul_comm _ _
  simp only [defectRows, Finset.mul_sum, Finset.sum_neg_distrib, comm]
  ring

theorem defectOp_zero {F : CFamily L} {hi : ℕ} {X : CState F N} {g : Rows (shells F hi)}
    (h : ∀ i t, defectRows F hi X g i t = 0) : defectOp F hi X g = 0 := by
  rw [defectOp_eq]
  unfold Family.total
  exact Finset.sum_eq_zero fun i _ => by
    rw [show defectRows F hi X g i = fun _ => 0 from funext (h i)]
    ext s t
    simp [op]

/-- A defect row vanishes where the colleague rows of the principal are its physical shells
and every window divisor is nonzero (or the numerator vanishes). -/
theorem defectRows_shell {F : CFamily L} {hi : ℕ} {X : CState F N} {g : Rows (shells F hi)}
    (i : Principal F hi) (t : Config L)
    (hg : ∀ σ, g ⟨i, σ⟩ t = shellRows F hi X ⟨i, σ⟩ t)
    (nz : X.rows i.val t ≠ 0 → ∀ l r, l ≤ F.left i.val → F.right i.val ≤ r →
      dw X.con (F.flip i.val) t l r ≠ 0) :
    defectRows F hi X g i t = 0 := by
  unfold defectRows
  simp only [hg]
  change X.rows i.val t - gap X.energy (F.flip i.val) t * ∑ σ, shell X.con (F.flip i.val)
    (X.rows i.val) (F.left i.val) (F.right i.val) t σ = 0
  rw [shell_identity X.con (F.flip i.val) (X.rows i.val) (F.left i.val) (F.right i.val) t nz]
  change _ - gap X.energy _ t * (X.rows i.val t / gap X.energy _ t) = 0
  by_cases hb : X.rows i.val t = 0
  · rw [hb]
    simp
  have hgap : gap X.energy (F.flip i.val) t ≠ 0 := by
    have := nz hb 0 (F.right i.val + L) (Nat.zero_le _) (Nat.le_add_right _ _)
    rwa [dw, reset_all (by omega)] at this
  rw [mul_div_cancel₀ _ hgap, sub_self]

/-- **E2, surrogate.** The defect row of principal `i` at `t` vanishes if the numerator
vanishes, or if the half-strength floor holds in every window and no shell exceeds its
cap. -/
theorem pdefectRows_zero {η A : ℝ} (hη : 0 < η) (hA : 0 < A) {F : CFamily L} {hi : ℕ}
    {X : CState F N} (i : Principal F hi) (t : Config L)
    (floor : X.rows i.val t ≠ 0 → ∀ l r, l ≤ F.left i.val → F.right i.val ≤ r →
      η ^ F.degree i.val / 2 ≤ |dw X.con (F.flip i.val) t l r|)
    (amp : X.rows i.val t ≠ 0 → ∀ σ,
      |shellRows F hi X ⟨i, σ⟩ t| ≤ A ^ (shells F hi).degree ⟨i, σ⟩) :
    defectRows F hi X (pcappedShell η A F hi X) i t = 0 := by
  have half : 0 < η ^ F.degree i.val / 2 := by positivity
  refine defectRows_shell i t (fun σ => pcappedShell_eq_shell hA X ⟨i, σ⟩ t hη floor
    (fun hn => amp hn σ)) (fun hn l r hl hr => ?_)
  exact abs_pos.mp (half.trans_le (floor hn l r hl hr))

/-- **E2, support of the defect.** A nonzero surrogate defect row has a nonzero numerator
and an active floor (some window divisor below half the floor) or an active cap. -/
theorem pdefectRows_ne {η A : ℝ} (hη : 0 < η) (hA : 0 < A) {F : CFamily L} {hi : ℕ}
    {X : CState F N} (i : Principal F hi) (t : Config L)
    (ne : defectRows F hi X (pcappedShell η A F hi X) i t ≠ 0) :
    X.rows i.val t ≠ 0 ∧
      ((∃ l r, l ≤ F.left i.val ∧ F.right i.val ≤ r ∧
          |dw X.con (F.flip i.val) t l r| < η ^ F.degree i.val / 2) ∨
        ∃ σ, A ^ (shells F hi).degree ⟨i, σ⟩ < |shellRows F hi X ⟨i, σ⟩ t|) := by
  by_cases hb : X.rows i.val t = 0
  · exact absurd (pdefectRows_zero hη hA i t (fun h => absurd hb h) (fun h => absurd hb h)) ne
  refine ⟨hb, ?_⟩
  by_contra none
  apply ne
  refine pdefectRows_zero hη hA i t (fun _ l r hl hr => ?_) (fun _ σ => ?_)
  · by_contra lt
    rw [not_le] at lt
    exact none (Or.inl ⟨l, r, hl, hr, lt⟩)
  · by_contra lt
    rw [not_le] at lt
    exact none (Or.inr ⟨σ, lt⟩)

/-- Size of a defect row. -/
theorem defectRows_abs (F : CFamily L) (hi : ℕ) (X : CState F N) (g : Rows (shells F hi))
    (i : Principal F hi) (t : Config L) :
    |defectRows F hi X g i t| ≤
      |X.rows i.val t| + |gap X.energy (F.flip i.val) t| * ∑ σ, |g ⟨i, σ⟩ t| := by
  unfold defectRows
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  gcongr
  exact Finset.abs_sum_le_sum_abs _ _

/-- **The surrogate defect vanishes on the pass event.** -/
theorem pdefectOp_zero {η A : ℝ} (hη : 0 < η) (hA : 0 < A) {F : CFamily L} {hi : ℕ}
    {X : CState F N} (pass : PPass η A F hi X) :
    defectOp F hi X (pcappedShell η A F hi X) = 0 :=
  defectOp_zero fun i t => pdefectRows_zero hη hA i t
    (fun hn l r hl hr => (half_le_self (pow_pos hη _).le).trans ((pass i t hn).1 l r hl hr))
    (fun hn σ => (pass i t hn).2 σ)

/-- **`cadvance_exact` recovered from E1.** With nonzero window divisors the defect of the
physical shells vanishes and the shells add up to the physical generator. -/
theorem cadvance_exact_of_E1 (F : CFamily L) (lo hi : ℕ) (pos : 1 ≤ lo)
    (h : Lower F.toFamily lo) (X : CState F N)
    (nz : ∀ (i : Principal F hi) t, X.rows i.val t ≠ 0 → ∀ l r, l ≤ F.left i.val →
      F.right i.val ≤ r → dw X.con (F.flip i.val) t l r ≠ 0) :
    (cadvance F lo hi pos h X).value = crotation F hi X X.value := by
  have e := advanceWith_exact F lo hi pos h X (shellRows F hi X)
  rw [defectOp_zero (fun i t => defectRows_shell i t (fun _ => rfl) (nz i t)), defectSum_zero,
    add_zero] at e
  unfold crotation
  rw [← shells_total_of_dw nz, cadvance_eq]
  exact e.symm

/-! ## E3: the surrogate run with a reserve -/

section Reserve
variable (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- The box Hamiltonian conjugated by the surrogate rotations `exp (psurGen j)`, `j < k`. -/
def psurRotated : ℕ → Op L
  | 0 => boxHam γ ω o L
  | k+1 => exp (psurGen η A γ ω o L N k) * psurRotated k * exp (-psurGen η A γ ω o L N k)

/-- The newborn reserve of rotation `k`: `f(ad_S)(E)` of its defect. -/
def pdefect (k : ℕ) : Op L :=
  defectSum (psurGen η A γ ω o L N k)
    (defectOp (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k)
      (pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k)))

/-- The reserve: what the surrogate snapshot misses of the conjugated Hamiltonian. -/
def preserve (k : ℕ) : Op L := psurRotated η A γ ω o L N k - (psnap η A γ ω o L N k).value

theorem preserve_zero : preserve η A γ ω o L N 0 = 0 := by
  unfold preserve psurRotated
  exact sub_eq_zero.mpr (cinitial_value γ ω o L N).symm

/-- **E3. The recursion of the reserve**, at every sample:
`Res_{k+1} = exp S_k · Res_k · exp(−S_k) + f(ad_{S_k})(E_k)`. -/
theorem preserve_succ (k : ℕ) :
    preserve η A γ ω o L N (k+1) =
      exp (psurGen η A γ ω o L N k) * preserve η A γ ω o L N k *
          exp (-psurGen η A γ ω o L N k) + pdefect η A γ ω o L N k := by
  have e := advanceWith_exact (cfamily L N k) (cut k) (cut (k+1)) (cut_pos k) (clower L N k)
    (psnap η A γ ω o L N k)
    (pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (psnap η A γ ω o L N k))
  change exp (psurGen η A γ ω o L N k) * (psnap η A γ ω o L N k).value *
      exp (-psurGen η A γ ω o L N k) =
    (psnap η A γ ω o L N (k+1)).value + pdefect η A γ ω o L N k at e
  unfold preserve
  rw [show psurRotated η A γ ω o L N (k+1) = exp (psurGen η A γ ω o L N k) *
    psurRotated η A γ ω o L N k * exp (-psurGen η A γ ω o L N k) from rfl, mul_sub, sub_mul, e]
  abel

/-- **E3. The conjugated Hamiltonian is the surrogate snapshot plus the reserve**, at every
sample (the definition of `preserve`, stated for emphasis). -/
theorem psurRotated_eq (k : ℕ) :
    psurRotated η A γ ω o L N k = (psnap η A γ ω o L N k).value + preserve η A γ ω o L N k := by
  unfold preserve
  abel

/-- **E3. The surrogate rotations are a unitary conjugation**, at every sample, for any
profile. -/
theorem psurRotated_unitary (k : ℕ) :
    ∃ U : Op L, U ∈ unitary (Op L) ∧
      psurRotated η A γ ω o L N k = U * boxHam γ ω o L * star U := by
  induction k with
  | zero => exact ⟨1, one_mem _, by simp [psurRotated]⟩
  | succ k ih =>
    obtain ⟨U, hU, e⟩ := ih
    obtain ⟨hU', e'⟩ := conj_step (H := boxHam γ ω o L) (psurGen_skew η A γ ω o L N k) hU
    refine ⟨_, hU', ?_⟩
    change exp (psurGen η A γ ω o L N k) * psurRotated η A γ ω o L N k *
      exp (-psurGen η A γ ω o L N k) = _
    rw [e, e']

/-- **E3. No reserve on the pass event.** -/
theorem preserve_pass (k : ℕ) (hη : ∀ j < k, 0 < η j) (hA : ∀ j < k, 0 < A j)
    (pass : ppassing γ ω o L N η A k) : preserve η A γ ω o L N k = 0 := by
  induction k with
  | zero => exact preserve_zero η A γ ω o L N
  | succ k ih =>
    rw [preserve_succ, ih (fun j hj => hη j (by omega)) (fun j hj => hA j (by omega)) pass.1,
      mul_zero, zero_mul, zero_add]
    unfold pdefect
    rw [psnap_agrees γ ω o L N k (fun j hj => hη j (by omega)) (fun j hj => hA j (by omega))
      pass.1, pdefectOp_zero (hη k (by omega)) (hA k (by omega)) pass.2, defectSum_zero]

/-- **E3, consistency.** On the pass event the surrogate-rotated Hamiltonian is the physical
rotated box Hamiltonian (`pexact_run`, `psnap_agrees`). -/
theorem psurRotated_pass (k : ℕ) (hη : ∀ j < k, 0 < η j) (hA : ∀ j < k, 0 < A j)
    (pass : ppassing γ ω o L N η A k) :
    psurRotated η A γ ω o L N k = crotatedBox γ ω o L N k := by
  rw [psurRotated_eq, preserve_pass η A γ ω o L N k hη hA pass, add_zero,
    psnap_agrees γ ω o L N k hη hA pass, pexact_run γ ω o L N k hη pass]

end Reserve

/-! ## Witness -/

/-- The pass-event hypotheses of `preserve_pass` are met: for constant profiles `ε^κ`, `ε^α`
(`κ > 0`) and small `ε`, every box has a sample passing `K` rotations, and there the reserve
vanishes and the surrogate-rotated Hamiltonian is the physical one. -/
theorem preserve_pass_witness (K : ℕ) {κ : ℝ} (hκ : 0 < κ) (α : ℝ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (γ : ℝ) (o : ℤ) (L N : ℕ), ∃ ω : Disorder,
      ppassing γ ω o L N (fun _ => ε ^ κ) (fun _ => ε ^ α) K ∧
      preserve (fun _ => ε ^ κ) (fun _ => ε ^ α) γ ω o L N K = 0 ∧
      psurRotated (fun _ => ε ^ κ) (fun _ => ε ^ α) γ ω o L N K = crotatedBox γ ω o L N K := by
  obtain ⟨ε₀, pos, law⟩ := uniformLaw_cpassing_pos K hκ α
  refine ⟨ε₀, pos, fun ε he lt γ o L N => ?_⟩
  obtain ⟨ω, hω⟩ := MeasureTheory.nonempty_of_measure_ne_zero (law ε he lt γ o L N).ne'
  have pass := (ppassing_const γ ω o L N he.le K).mpr hω
  have hη : ∀ j < K, 0 < (fun _ => ε ^ κ : ℕ → ℝ) j := fun _ _ => Real.rpow_pos_of_pos he _
  have hA : ∀ j < K, 0 < (fun _ => ε ^ α : ℕ → ℝ) j := fun _ _ => Real.rpow_pos_of_pos he _
  exact ⟨ω, pass, preserve_pass _ _ γ ω o L N K hη hA pass,
    psurRotated_pass _ _ γ ω o L N K hη hA pass⟩

end ImbrieModel.GraphRotation.ConnectorGraded.Exact
