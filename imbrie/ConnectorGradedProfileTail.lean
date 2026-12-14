import imbrie.ConnectorGradedProfile
import imbrie.ConnectorGradedCountSharper

/-! # The arity tail of the connector-graded run: operator-norm bounds

See `arity_tail.md` for the discussion. Summary of what is proved here.

* `layer_norm` (generic, any seed family `F`, colleague family `G`, any rows that are
  `Pieces`): if `τ` bounds, for every site `x`, the sum of `2·γ q·exp(|window q|)` over
  the colleagues `q` whose window contains `x` (`γ q` a bound for the row of `q`), then
  the layer of arity `p` has operator norm at most
  `τ^p · ∑_i M i · exp(|interval i|)`. No count of the labels of the layer is used:
  the sum over ordered chained words is bounded directly (`cw_sum`), the BCH weight
  `1/p!` pays `(p/e)^p`.
* `series_norm`: the series of all arities above `N` is at most `τ^(N+1)/(1-τ)` times
  the same seed sum.
* `conj_norm_of_skew`, `conj_norm_crude`: the transport is a conjugation by `exp S`
  with `S` the total of the colleague rows; it preserves the norm if `S` is
  anti-Hermitian, and costs at most `exp(2‖S‖)` in general.
* `advance_tail_value`, `psnap_tail_succ`: the tail after one rotation is the new series
  plus the old tail conjugated by `exp (pgen k)`, `pgen k` the total of the capped
  shells of rotation `k` (the same rows that enter the series).
* Surrogate run (`Prof.psnap`), at every sample with `|transverse| ≤ 1`:
  `thru_card` (at most `shellBase^n` shells of grade `n` with nonzero row through a
  site), `tau_bound` (through-site sum `≤ 2·(tailC·A k)^(cut k)`), `seed_sum` (`≤ 2L`),
  `pseries_norm`: `‖series of rotation k‖ ≤ pb A L N k = 4·L·(2·tailC·A k)^((N+1)·cut k)`.
  `psnap_tail_norm`: `‖tail_k‖ ≤ tb κ (pb A L N) k` for any bounds `κ j` on the
  conjugations (`tb κ b (k+1) = b k + κ k · tb κ b k`); `psnap_tail_norm_skew` (`κ = 1`
  for anti-Hermitian generators, the bound is `∑_{j<k} pb j`); `psnap_tail_norm_crude`
  (no hypothesis, `κ j = exp(4·L·(tailC·A j)^(cut j))`); `csnapshot_tail_norm` (physical
  run on `ppassing`); `tail_witness` (constants).

Constants: `tailC = 6·e³·1613472·e^62`, `shellBase = 1613472·e^62`; hypotheses
`e³·e^62·θ ≤ 1/2`, `tailC·A j ≤ 1/4`. Nothing depends on `k`, `L`, `N` except through the
displayed factor `L` and the exponent `(N+1)·cut k`. The count of the labels of a layer
of arity above `N` is never needed.
-/

noncomputable section
open MBL Matrix NormedSpace Finset BoundedMBL.Interaction
open BoundedMBL (pad)
open BoundedMBL.Multiscale (Region)
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.GraphRotation.ConnectorGraded.TailBound
open IntervalGraded (Reads row_far)
open GraphPhysicalClasses
open GraphRecursion (row out)
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-! ## Operator norm of a family -/

private theorem cfg_add_self (a : Config L) : a + a = 0 := by
  funext j
  have h : ∀ x : Fin 2, x + x = 0 := by decide
  exact h (a j)

theorem op_one_norm (a : Config L) : ‖op a (fun _ => (1:ℝ))‖ ≤ 1 := by
  set P := op a (fun _ => (1:ℝ)) with hP
  have iff (s t : Config L) : s = t + a ↔ t = s + a := by
    constructor
    · rintro rfl
      rw [add_assoc, cfg_add_self, add_zero]
    · rintro rfl
      rw [add_assoc, cfg_add_self, add_zero]
  have hs : star P = P := by
    ext s t
    rw [Matrix.star_apply]
    change star (if s = t + a then ((1:ℝ):ℂ) else 0) = if t = s + a then ((1:ℝ):ℂ) else 0
    by_cases h : t = s + a
    · rw [ite_eq_left ((iff s t).mpr h), ite_eq_left h]
      simp
    · rw [ite_eq_right (mt (iff s t).mp h), ite_eq_right h]
      simp
  have sq : star P * P = 1 := by
    rw [hs, hP, op_mul, cfg_add_self]
    ext s t
    by_cases h : s = t
    · simp [op, Matrix.one_apply, h]
    · simp [op, h, Ne.symm h]
  have one : ‖(1 : Op L)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  have h := CStarRing.norm_star_mul_self (x := P)
  rw [sq] at h
  nlinarith [norm_nonneg P]

/-- A flip operator with bounded row is bounded in operator norm. -/
theorem op_norm_le (a : Config L) (f : Config L → ℝ) {M : ℝ} (hf : ∀ s, |f s| ≤ M) :
    ‖op a f‖ ≤ M := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hf (fun _ => 0))
  have eq : op a f = Matrix.diagonal (fun s => (f s : ℂ)) * op a (fun _ => (1:ℝ)) := by
    ext s t
    simp [op, Matrix.diagonal_mul]
  rw [eq]
  refine (norm_mul_le _ _).trans ?_
  have d : ‖Matrix.diagonal (fun s : Config L => (f s : ℂ))‖ ≤ M := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg M0).mpr fun s => by
      rw [Complex.norm_real]
      exact hf s
  calc _ ≤ M * 1 := mul_le_mul d (op_one_norm a) (norm_nonneg _) M0
    _ = M := mul_one M

theorem total_norm_le (F : Family L) (f : Rows F) (M : F.Label → ℝ)
    (hf : ∀ i s, |f i s| ≤ M i) : ‖F.total f‖ ≤ ∑ i, M i :=
  (norm_sum_le _ _).trans (sum_le_sum fun i _ => op_norm_le _ _ (hf i))

/-! ## Chained words -/

section Words
variable (F G : Family L) (fl fr : F.Label → ℕ) (gl gr : G.Label → ℕ)
  (M : F.Label → ℝ) (c : G.Label → ℝ)

/-- The union of the seed interval and the colleague windows of a word. -/
def reach : (p : ℕ) → Word G.Label F.Label p → Region L
  | 0, i => seg (fl i) (fr i)
  | p+1, (q, w) => seg (gl q) (gr q) ∪ reach p w

/-- Chain weight of a word: the seed bound times the colleague factors, and zero as
soon as one colleague window misses everything inside it in the bracket. -/
def cw : (p : ℕ) → Word G.Label F.Label p → ℝ
  | 0, i => M i
  | p+1, (q, w) =>
    if Disjoint (seg (gl q) (gr q) : Region L) (reach F G fl fr gl gr p w) then 0
    else c q * cw p w

variable {F G fl fr gl gr M c}

theorem cw_nonneg (hM : ∀ i, 0 ≤ M i) (hc : ∀ q, 0 ≤ c q) :
    ∀ (p : ℕ) (w : Word G.Label F.Label p), 0 ≤ cw F G fl fr gl gr M c p w
  | 0, i => hM i
  | p+1, (q, w) => by
    simp only [cw]
    split
    · exact le_rfl
    · exact mul_nonneg (hc q) (cw_nonneg hM hc p w)

theorem reach_seed : ∀ (p : ℕ) (w : Word G.Label F.Label p),
    (seg (fl (unpack p w).1) (fr (unpack p w).1) : Region L) ⊆ reach F G fl fr gl gr p w
  | 0, _ => Subset.rfl
  | p+1, (_, w) => (reach_seed p w).trans subset_union_right

theorem reach_child : ∀ (p : ℕ) (w : Word G.Label F.Label p), ∀ q ∈ (unpack p w).2,
    (seg (gl q) (gr q) : Region L) ⊆ reach F G fl fr gl gr p w
  | 0, _ => fun q hq => by simp [unpack] at hq
  | p+1, (q', w) => fun q hq => by
    rcases List.mem_cons.mp hq with rfl | h
    · exact subset_union_left
    · exact (reach_child p w q h).trans subset_union_right

/-- **One ordered commutator row is bounded by its chain weight.** -/
theorem row_cw {b : Rows F} {g : Rows G} (P : Pieces F G fl fr gl gr b g)
    (γ : G.Label → ℝ) (hg : ∀ q s, |g q s| ≤ γ q) (hb : ∀ i s, |b i s| ≤ M i) :
    ∀ (p : ℕ) (w : Word G.Label F.Label p) (s : Config L),
      |row (F.flip (unpack p w).1) (b (unpack p w).1)
        ((unpack p w).2.map fun i => (G.flip i, g i)) s| ≤
        cw F G fl fr gl gr M (fun q => 2 * γ q) p w
  | 0, i => fun s => hb i s
  | p+1, (q, w) => fun s => by
    have ih := row_cw P γ hg hb p w
    set l := (unpack p w).2 with hl
    set j := (unpack p w).1 with hj
    let f : G.Label → Config L × (Config L → ℝ) := fun i => (G.flip i, g i)
    change |row (F.flip j) (b j) ((G.flip q, g q) :: l.map f) s| ≤
      if Disjoint (seg (gl q) (gr q) : Region L) (reach F G fl fr gl gr p w) then 0
      else 2 * γ q * cw F G fl fr gl gr M (fun q => 2 * γ q) p w
    split
    · rename_i dis
      have zero : row (F.flip j) (b j) ([] ++ (G.flip q, g q) :: l.map f) s = 0 := by
        refine row_far (P := seg (gl q) (gr q)) (Q := reach F G fl fr gl gr p w)
          (M := reach F G fl fr gl gr p w) _ _ _ _ _ _ (P.greads q)
          ((P.freads j).mono (reach_seed p w)) ?_
          (((sub_pad _ 1).trans (P.fmask j)).trans (reach_seed p w)) ?_ dis
          (dis.symm.mono_right ((sub_pad _ 1).trans (P.gmask q))) s
        · intro x hx
          obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hx
          exact (P.greads q').mono (reach_child p w q' hq')
        · intro x hx
          obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hx
          exact ((sub_pad _ 1).trans (P.gmask q')).trans (reach_child p w q' hq')
      rw [List.nil_append] at zero
      rw [zero, abs_zero]
    · simp only [GraphRecursion.row]
      have h1 := ih (s + G.flip q)
      have h2 := ih s
      have g1 := hg q s
      have g2 := hg q (s + out (F.flip j) (l.map f))
      have γ0 : 0 ≤ γ q := (abs_nonneg _).trans g1
      have c0 := (abs_nonneg _).trans h2
      calc _ ≤ |g q s * row (F.flip j) (b j) (l.map f) (s + G.flip q)| +
            |row (F.flip j) (b j) (l.map f) s * g q (s + out (F.flip j) (l.map f))| :=
            abs_sub _ _
        _ = |g q s| * |row (F.flip j) (b j) (l.map f) (s + G.flip q)| +
            |row (F.flip j) (b j) (l.map f) s| * |g q (s + out (F.flip j) (l.map f))| := by
            rw [abs_mul, abs_mul]
        _ ≤ γ q * cw F G fl fr gl gr M (fun q => 2 * γ q) p w +
            cw F G fl fr gl gr M (fun q => 2 * γ q) p w * γ q :=
            add_le_add (mul_le_mul g1 h1 (abs_nonneg _) γ0)
              (mul_le_mul h2 g2 (abs_nonneg _) c0)
        _ = _ := by ring

/-- One step of the sum over chained words: the outermost colleague must meet the
reach of the rest, which costs the size of that reach times the through-site sum `τ`;
the size is paid by raising the exponential rate by `1/P`. -/
theorem cw_sum_step (hM : ∀ i, 0 ≤ M i) (hc : ∀ q, 0 ≤ c q) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ x : Fin L, ∑ q ∈ univ.filter (fun q : G.Label => x ∈ (seg (gl q) (gr q) : Region L)),
      c q * Real.exp ((seg (gl q) (gr q) : Region L).card) ≤ τ)
    (P : ℕ) (hP : 0 < P) (p : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∑ w : Word G.Label F.Label (p+1), cw F G fl fr gl gr M c (p+1) w *
        Real.exp (lam * (reach F G fl fr gl gr (p+1) w).card) ≤
      τ * (P / Real.exp 1) * ∑ w : Word G.Label F.Label p, cw F G fl fr gl gr M c p w *
        Real.exp ((lam + 1/P) * (reach F G fl fr gl gr p w).card) := by
  have Ppos : (0:ℝ) < P := by exact_mod_cast hP
  let S (q : G.Label) : Region L := seg (gl q) (gr q)
  have inner (w : Word G.Label F.Label p) :
      ∑ q : G.Label, cw F G fl fr gl gr M c (p+1) (q, w) *
          Real.exp (lam * (reach F G fl fr gl gr (p+1) (q, w)).card) ≤
        τ * (P / Real.exp 1) * (cw F G fl fr gl gr M c p w *
          Real.exp ((lam + 1/P) * (reach F G fl fr gl gr p w).card)) := by
    set R := reach F G fl fr gl gr p w with hR
    set W := cw F G fl fr gl gr M c p w with hW
    have W0 : 0 ≤ W := cw_nonneg hM hc p w
    have each (q : G.Label) :
        cw F G fl fr gl gr M c (p+1) (q, w) *
            Real.exp (lam * (reach F G fl fr gl gr (p+1) (q, w)).card) ≤
          (W * Real.exp (lam * R.card)) *
            ∑ x ∈ R, if x ∈ S q then c q * Real.exp ((S q).card) else 0 := by
      have sum0 : 0 ≤ ∑ x ∈ R, if x ∈ S q then c q * Real.exp ((S q).card) else 0 :=
        sum_nonneg fun x _ => by
          split
          · exact mul_nonneg (hc q) (Real.exp_pos _).le
          · exact le_rfl
      change (if Disjoint (S q) R then 0 else c q * W) *
        Real.exp (lam * ((S q ∪ R).card : ℝ)) ≤ _
      split
      · rw [zero_mul]
        exact mul_nonneg (mul_nonneg W0 (Real.exp_pos _).le) sum0
      · rename_i nd
        obtain ⟨x, hxS, hxR⟩ := not_disjoint_iff.mp nd
        have single := single_le_sum (f := fun x => if x ∈ S q then
          c q * Real.exp ((S q).card) else 0) (fun x _ => by
            split
            · exact mul_nonneg (hc q) (Real.exp_pos _).le
            · exact le_rfl) hxR
        simp only [hxS, ↓reduceIte] at single
        have card : ((S q ∪ R).card : ℝ) ≤ (S q).card + R.card := by
          exact_mod_cast card_union_le _ _
        have e1 : Real.exp (lam * ((S q ∪ R).card : ℝ)) ≤
            Real.exp (lam * R.card) * Real.exp ((S q).card) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : lam * ((S q).card : ℝ) ≤ (S q).card :=
            mul_le_of_le_one_left (Nat.cast_nonneg _) h1
          nlinarith [mul_le_mul_of_nonneg_left card h0]
        calc c q * W * Real.exp (lam * ((S q ∪ R).card : ℝ))
            ≤ c q * W * (Real.exp (lam * R.card) * Real.exp ((S q).card)) :=
              mul_le_mul_of_nonneg_left e1 (mul_nonneg (hc q) W0)
          _ = (W * Real.exp (lam * R.card)) * (c q * Real.exp ((S q).card)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left single (mul_nonneg W0 (Real.exp_pos _).le)
    have through : ∑ q : G.Label, ∑ x ∈ R,
        (if x ∈ S q then c q * Real.exp ((S q).card) else 0) ≤ R.card * τ := by
      rw [sum_comm]
      calc _ ≤ ∑ _x ∈ R, τ := sum_le_sum fun x _ => by
            rw [← sum_filter]
            exact hτ x
        _ = R.card * τ := by rw [sum_const, nsmul_eq_mul]
    have size : (R.card : ℝ) ≤ (P / Real.exp 1) * Real.exp ((R.card : ℝ) / P) := by
      have h := Real.add_one_le_exp ((R.card : ℝ) / P - 1)
      rw [sub_add_cancel, Real.exp_sub] at h
      have := mul_le_mul_of_nonneg_left h Ppos.le
      rw [mul_div_cancel₀ _ Ppos.ne'] at this
      calc (R.card : ℝ) ≤ P * (Real.exp ((R.card : ℝ) / P) / Real.exp 1) := this
        _ = _ := by ring
    have E0 : 0 ≤ W * Real.exp (lam * R.card) := mul_nonneg W0 (Real.exp_pos _).le
    calc _ ≤ ∑ q : G.Label, (W * Real.exp (lam * R.card)) *
          ∑ x ∈ R, if x ∈ S q then c q * Real.exp ((S q).card) else 0 :=
          sum_le_sum fun q _ => each q
      _ = (W * Real.exp (lam * R.card)) * ∑ q : G.Label, ∑ x ∈ R,
          (if x ∈ S q then c q * Real.exp ((S q).card) else 0) := by rw [mul_sum]
      _ ≤ (W * Real.exp (lam * R.card)) * (R.card * τ) :=
          mul_le_mul_of_nonneg_left through E0
      _ = τ * ((W * Real.exp (lam * R.card)) * R.card) := by ring
      _ ≤ τ * ((W * Real.exp (lam * R.card)) *
          ((P / Real.exp 1) * Real.exp ((R.card : ℝ) / P))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left size E0) hτ0
      _ = τ * (P / Real.exp 1) * (W * (Real.exp (lam * R.card) *
          Real.exp ((R.card : ℝ) / P))) := by ring
      _ = _ := by
          rw [← Real.exp_add]
          congr 3
          field_simp
  calc _ = ∑ w : Word G.Label F.Label p, ∑ q : G.Label,
        cw F G fl fr gl gr M c (p+1) (q, w) *
          Real.exp (lam * (reach F G fl fr gl gr (p+1) (q, w)).card) := by
        rw [sum_comm]
        exact Fintype.sum_prod_type _
    _ ≤ ∑ w : Word G.Label F.Label p, τ * (P / Real.exp 1) *
        (cw F G fl fr gl gr M c p w *
          Real.exp ((lam + 1/P) * (reach F G fl fr gl gr p w).card)) :=
        sum_le_sum fun w _ => inner w
    _ = _ := by rw [mul_sum]

/-- **The sum of the chain weights over all words of length `P`.** -/
theorem cw_sum (hM : ∀ i, 0 ≤ M i) (hc : ∀ q, 0 ≤ c q) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ x : Fin L, ∑ q ∈ univ.filter (fun q : G.Label => x ∈ (seg (gl q) (gr q) : Region L)),
      c q * Real.exp ((seg (gl q) (gr q) : Region L).card) ≤ τ) (P : ℕ) :
    ∑ w : Word G.Label F.Label P, cw F G fl fr gl gr M c P w ≤
      (τ * (P / Real.exp 1)) ^ P *
        ∑ i, M i * Real.exp ((seg (fl i) (fr i) : Region L).card) := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · rw [pow_zero, one_mul]
    exact sum_le_sum fun i _ => le_mul_of_one_le_right (hM i) (Real.one_le_exp (Nat.cast_nonneg _))
  have Ppos : (0:ℝ) < P := by exact_mod_cast hP
  have key : ∀ (p : ℕ) (lam : ℝ), 0 ≤ lam → lam + p / P ≤ 1 →
      ∑ w : Word G.Label F.Label p, cw F G fl fr gl gr M c p w *
          Real.exp (lam * (reach F G fl fr gl gr p w).card) ≤
        (τ * (P / Real.exp 1)) ^ p *
          ∑ i, M i * Real.exp ((lam + p / P) * (seg (fl i) (fr i) : Region L).card) := by
    intro p
    induction p with
    | zero =>
      intro lam _ _
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, add_zero]
      exact le_rfl
    | succ p ih =>
      intro lam h0 h1
      have frac : (0:ℝ) ≤ p / P := by positivity
      have split : lam + ((p+1 : ℕ) : ℝ) / P = (lam + 1/P) + p / P := by
        push_cast
        ring
      rw [split] at h1 ⊢
      have lam1 : lam ≤ 1 := by
        have : (0:ℝ) ≤ 1 / P := by positivity
        linarith
      have step := cw_sum_step (fl := fl) (fr := fr) hM hc hτ0 hτ P hP p h0 lam1
      have prev := ih (lam + 1/P) (by positivity) h1
      have fac : 0 ≤ τ * (P / Real.exp 1) := by positivity
      calc _ ≤ _ := step
        _ ≤ τ * (P / Real.exp 1) * ((τ * (P / Real.exp 1)) ^ p *
            ∑ i, M i * Real.exp ((lam + 1/P + p / P) * (seg (fl i) (fr i) : Region L).card)) :=
            mul_le_mul_of_nonneg_left prev fac
        _ = _ := by rw [pow_succ]; ring
  have h := key P 0 le_rfl (by rw [zero_add, div_self Ppos.ne'])
  simp only [zero_mul, Real.exp_zero, mul_one, zero_add, div_self Ppos.ne', one_mul] at h
  exact h

end Words

/-! ## The norm of one layer and of the series above the cutoff -/

private theorem pow_div_exp_le_factorial (p : ℕ) :
    ((p : ℝ) / Real.exp 1) ^ p ≤ p.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (p : ℝ)) (Nat.cast_nonneg p) p
  have f : (0:ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  rw [div_le_iff₀ f] at h
  rw [div_pow, div_le_iff₀ (by positivity), ← Real.exp_nat_mul, mul_one]
  linarith [mul_comm (Real.exp (p:ℝ)) (p.factorial : ℝ)]

section Layer
variable {F G : Family L} {fl fr : F.Label → ℕ} {gl gr : G.Label → ℕ}

/-- **Operator norm of one layer.** `γ q` bounds the row of the colleague `q`, `M i`
the row of the seed `i`, and `τ` bounds at every site the sum of
`2·γ q·exp(|window q|)` over the colleagues whose window contains the site. Then the
layer of arity `p` (any `p`, with seed weights at most `1/p!`) has norm at most
`τ^p · ∑_i M i·exp(|interval i|)`. -/
theorem layer_norm {b : Rows F} {g : Rows G} (P : Pieces F G fl fr gl gr b g)
    (γ : G.Label → ℝ) (M : F.Label → ℝ) (hg : ∀ q s, |g q s| ≤ γ q)
    (hb : ∀ i s, |b i s| ≤ M i) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : ∀ x : Fin L, ∑ q ∈ univ.filter (fun q : G.Label => x ∈ (seg (gl q) (gr q) : Region L)),
      2 * γ q * Real.exp ((seg (gl q) (gr q) : Region L).card) ≤ τ)
    (α : F.Label → ℝ) (p : ℕ) (hα : ∀ j, (p.factorial : ℝ) * |α j| ≤ 1) :
    ‖(layer G F p).total (layerRows G F g (fun j t => α j * b j t) p)‖ ≤
      τ ^ p * ∑ i, M i * Real.exp ((seg (fl i) (fr i) : Region L).card) := by
  have f : (0:ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have hM : ∀ i, 0 ≤ M i := fun i => (abs_nonneg _).trans (hb i (fun _ => 0))
  have hγ : ∀ q, 0 ≤ 2 * γ q := fun q =>
    mul_nonneg zero_le_two ((abs_nonneg _).trans (hg q (fun _ => 0)))
  let h (w : Word G.Label F.Label p) : ℝ :=
    (p.factorial : ℝ)⁻¹ * cw F G fl fr gl gr M (fun q => 2 * γ q) p w
  have rows (c : (layer G F p).Label) (s : Config L) :
      |layerRows G F g (fun j t => α j * b j t) p c s| ≤ ∑ w ∈ orderings p c.val, h w := by
    rw [layerRows_eq_ordered]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w hw => ?_)
    have seed : (unpack p w).1 = c.val.1 := congrArg Prod.fst (mem_filter.mp hw).2
    have r := row_cw P γ hg hb p w s
    rw [seed] at r
    have a : |α c.val.1| ≤ (p.factorial : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀ f, mul_comm]
      exact hα _
    rw [abs_mul]
    exact mul_le_mul a r (abs_nonneg _) (inv_nonneg.mpr f.le)
  have total := total_norm_le (layer G F p) _ _ rows
  have fiber : ∑ c : (layer G F p).Label, ∑ w ∈ orderings p c.val, h w =
      ∑ w : Word G.Label F.Label p, h w := by
    change ∑ c : ↥(keys G F p), ∑ w ∈ orderings p c.val, h w = _
    rw [Finset.sum_coe_sort (keys G F p) (fun c => ∑ w ∈ orderings p c, h w)]
    exact sum_fiberwise_of_maps_to (fun w _ => mem_image_of_mem _ (mem_univ w)) h
  rw [fiber] at total
  have sum := cw_sum (fl := fl) (fr := fr) hM hγ hτ0 hτ p
  set W := ∑ i, M i * Real.exp ((seg (fl i) (fr i) : Region L).card) with hW
  have W0 : 0 ≤ W := sum_nonneg fun i _ => mul_nonneg (hM i) (Real.exp_pos _).le
  calc _ ≤ ∑ w : Word G.Label F.Label p, h w := total
    _ = (p.factorial : ℝ)⁻¹ * ∑ w : Word G.Label F.Label p,
        cw F G fl fr gl gr M (fun q => 2 * γ q) p w := by rw [mul_sum]
    _ ≤ (p.factorial : ℝ)⁻¹ * ((τ * (p / Real.exp 1)) ^ p * W) :=
        mul_le_mul_of_nonneg_left sum (inv_nonneg.mpr f.le)
    _ = τ ^ p * W * ((p.factorial : ℝ)⁻¹ * ((p : ℝ) / Real.exp 1) ^ p) := by
        rw [mul_pow]; ring
    _ ≤ τ ^ p * W * 1 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hτ0 _) W0)
        rw [inv_mul_le_iff₀ f, mul_one]
        exact pow_div_exp_le_factorial p
    _ = _ := mul_one _

/-- **The series of all arities above `N`.** With the BCH weights `weighted`, and
`τ < 1`, the norm is at most `τ^(N+1)/(1-τ) · ∑_i M i·exp(|interval i|)`. -/
theorem series_norm {b : Rows F} {g : Rows G} (P : Pieces F G fl fr gl gr b g)
    (γ : G.Label → ℝ) (M : F.Label → ℝ) (hg : ∀ q s, |g q s| ≤ γ q)
    (hb : ∀ i s, |b i s| ≤ M i) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : ∀ x : Fin L, ∑ q ∈ univ.filter (fun q : G.Label => x ∈ (seg (gl q) (gr q) : Region L)),
      2 * γ q * Real.exp ((seg (gl q) (gr q) : Region L).card) ≤ τ) (hi N : ℕ) :
    ‖∑' j, (layer G F (j+N+1)).total
        (layerRows G F g (weighted F hi (j+N+1) b) (j+N+1))‖ ≤
      τ ^ (N+1) / (1-τ) * ∑ i, M i * Real.exp ((seg (fl i) (fr i) : Region L).card) := by
  set W := ∑ i, M i * Real.exp ((seg (fl i) (fr i) : Region L).card) with hW
  have geo := (hasSum_geometric_of_lt_one hτ0 hτ1).mul_left (τ ^ (N+1) * W)
  have eq : τ ^ (N+1) / (1-τ) * W = τ ^ (N+1) * W * (1-τ)⁻¹ := by
    rw [div_eq_mul_inv]; ring
  rw [eq]
  refine tsum_of_norm_bounded geo fun j => ?_
  have h := layer_norm P γ M hg hb hτ0 hτ
    (fun i => weight (accepted F hi i) (j+N+1)) (j+N+1) (fun i => Bounds.weight_le _ _)
  refine (h.trans_eq ?_)
  rw [← hW, pow_add]
  ring

end Layer

/-! ## Transport -/

/-- Conjugation by the exponential of an anti-Hermitian matrix preserves the norm. -/
theorem conj_norm_of_skew {S : Op L} (hS : star S = -S) (T : Op L) :
    ‖exp S * T * exp (-S)‖ = ‖T‖ := by
  have e : exp (-S) = star (exp S) := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
      ← Matrix.star_eq_conjTranspose, hS]
  have U : exp S ∈ unitary (Op L) := by
    rw [Unitary.mem_iff, ← e, ← Matrix.exp_add_of_commute _ _ (Commute.refl S).neg_left,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl S).neg_right, neg_add_cancel,
      add_neg_cancel, exp_zero]
    exact ⟨rfl, rfl⟩
  rw [e, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem U),
    CStarRing.norm_mem_unitary_mul _ U]

theorem norm_exp_le (S : Op L) : ‖exp S‖ ≤ Real.exp ‖S‖ := by
  have hs : HasSum (fun n : ℕ => ‖S‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖S‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖S‖
  rw [congrFun (exp_eq_tsum ℂ) S]
  refine tsum_of_norm_bounded hs fun n => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact norm_pow_le' S hn

/-- Without any structure the conjugation costs at most `exp(2‖S‖)`. -/
theorem conj_norm_crude (S T : Op L) : ‖exp S * T * exp (-S)‖ ≤ Real.exp (2 * ‖S‖) * ‖T‖ := by
  have h1 := norm_exp_le S
  have h2 := norm_exp_le (-S)
  rw [norm_neg] at h2
  calc _ ≤ ‖exp S * T‖ * ‖exp (-S)‖ := norm_mul_le _ _
    _ ≤ ‖exp S‖ * ‖T‖ * ‖exp (-S)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ Real.exp ‖S‖ * ‖T‖ * Real.exp ‖S‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    _ = _ := by rw [two_mul, Real.exp_add]; ring

/-- One rotation of the tail of `advanceWith`: the new series plus the conjugated old
tail. The conjugation is by `exp` of the total of the same shell rows `g` that enter
the series. -/
theorem advance_tail_value (F : CFamily L) (lo hi : ℕ) (pos : 1 ≤ lo)
    (h : Lower F.toFamily lo) (X : CState F N) (g : Rows (shells F hi)) :
    (Positive.advanceWith F lo hi pos h X g).tail.value =
      (∑' j, (layer (shells F hi) F.toFamily (j+N+1)).total
        (layerRows (shells F hi) F.toFamily g
          (weighted F.toFamily hi (j+N+1) X.rows) (j+N+1))) +
      exp ((shells F hi).total g) * X.tail.value * exp (-(shells F hi).total g) := rfl

/-! ## Geometric sums by degree -/

private theorem geo_le_two (T : Finset ℕ) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1/2) :
    ∑ d ∈ T, r ^ d ≤ 2 := by
  have lt : r < 1 := by linarith
  have s := summable_geometric_of_lt_one r0 lt
  have half : (2:ℝ)⁻¹ = 1/2 := by norm_num
  calc _ ≤ ∑' d, r ^ d := s.sum_le_tsum T (fun d _ => pow_nonneg r0 d)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one r0 lt
    _ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num), half]
      linarith

/-- A sum of `y^degree` over a set with at most `c·K^d` elements of degree `d`, all of
degree at least `m`, when `K·y ≤ 1/2`. -/
theorem sum_by_degree {ι : Type*} [DecidableEq ι] (T : Finset ι) (deg : ι → ℕ) {y K c : ℝ}
    (m : ℕ) (y0 : 0 ≤ y) (K0 : 0 ≤ K) (c0 : 0 ≤ c) (hm : ∀ i ∈ T, m ≤ deg i)
    (count : ∀ d, ((T.filter fun i => deg i = d).card : ℝ) ≤ c * K ^ d)
    (small : K * y ≤ 1/2) :
    ∑ i ∈ T, y ^ deg i ≤ c * (2 * (K * y) ^ m) := by
  have r0 : 0 ≤ K * y := mul_nonneg K0 y0
  calc ∑ i ∈ T, y ^ deg i = ∑ d ∈ T.image deg, ∑ i ∈ T with deg i = d, y ^ deg i :=
        (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem deg hi) _).symm
    _ ≤ ∑ d ∈ T.image deg, c * (K * y) ^ d := sum_le_sum fun d _ => by
        calc ∑ i ∈ T with deg i = d, y ^ deg i = ∑ i ∈ T with deg i = d, y ^ d :=
              sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
          _ = (T.filter fun i => deg i = d).card * y ^ d := by rw [sum_const, nsmul_eq_mul]
          _ ≤ c * K ^ d * y ^ d := mul_le_mul_of_nonneg_right (count d) (pow_nonneg y0 d)
          _ = _ := by rw [mul_pow]; ring
    _ = c * ((K * y) ^ m * ∑ e ∈ (T.image deg).image (fun d => d - m), (K * y) ^ e) := by
        have shift : ∑ e ∈ (T.image deg).image (fun d => d - m), (K * y) ^ e =
            ∑ d ∈ T.image deg, (K * y) ^ (d - m) :=
          sum_image (fun a ha b hb h => by
            obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_coe.mp ha)
            obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_coe.mp hb)
            have := hm i hi
            have := hm j hj
            have h' : deg i - m = deg j - m := h
            omega)
        rw [shift, mul_sum, mul_sum]
        refine sum_congr rfl fun d hd => ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
        rw [← pow_add, Nat.add_sub_cancel' (hm i hi)]
    _ ≤ c * ((K * y) ^ m * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (geo_le_two _ r0 small)
          (pow_nonneg r0 m)) c0
    _ = _ := by ring

private theorem near_count {ι : Type*} [DecidableEq ι] (y r : ℕ) (S : Fin L → Finset ι) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ z, ((S z).card : ℝ) ≤ b) :
    ((((Count.nearSites L y r).biUnion S).card : ℕ) : ℝ) ≤ (2*r+1)*b := by
  calc
    _ ≤ ∑ z ∈ Count.nearSites L y r, ((S z).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := Count.nearSites L y r) (t := S))
    _ ≤ ∑ _z ∈ Count.nearSites L y r, b := sum_le_sum fun z _ => h z
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Count.nearSites_card (L := L) y r) hb

private theorem lin_le_pow (a b : ℝ) (a0 : 0 ≤ a) (b1 : 1 ≤ b) (n : ℕ) (hn : 1 ≤ n) :
    a * n + b ≤ (a + b) ^ n := by
  have bern := one_add_mul_le_pow (a := a + b - 1) (by linarith) n
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e : 1 + (a + b - 1) = a + b := by ring
  rw [e] at bern
  nlinarith [mul_nonneg (sub_nonneg.mpr n1) (sub_nonneg.mpr b1)]

private theorem shellPoly_mono {a b : ℕ} (h : a ≤ b) : Count.shellPoly a ≤ Count.shellPoly b := by
  unfold Count.shellPoly
  have : (a:ℝ) ≤ b := by exact_mod_cast h
  gcongr

private theorem poly_le (n : ℕ) (hn : 1 ≤ n) :
    ((n:ℝ)+1) * ((6*n+1) * Count.shellPoly (n+1)) ≤ 1613472 ^ n := by
  have h1 : (n:ℝ) + 1 ≤ 2 ^ n := by
    have h := lin_le_pow 1 1 zero_le_one le_rfl n hn
    rwa [one_mul, one_add_one_eq_two] at h
  have h2 : 6 * (n:ℝ) + 1 ≤ 7 ^ n := by
    have h := lin_le_pow 6 1 (by norm_num) le_rfl n hn
    rwa [show (6:ℝ) + 1 = 7 by norm_num] at h
  have h3 : 3 * (n:ℝ) + 4 ≤ 7 ^ n := by
    have h := lin_le_pow 3 4 (by norm_num) (by norm_num) n hn
    rwa [show (3:ℝ) + 4 = 7 by norm_num] at h
  have h4 : 6 * (n:ℝ) + 8 ≤ 14 ^ n := by
    have h := lin_le_pow 6 8 (by norm_num) (by norm_num) n hn
    rwa [show (6:ℝ) + 8 = 14 by norm_num] at h
  have six : (6:ℝ) ≤ 6 ^ n := le_self_pow₀ (by norm_num) (by omega)
  unfold Count.shellPoly
  push_cast
  calc ((n:ℝ)+1) * ((6*n+1) * (6*(3*((n:ℝ)+1)+1)^2*(((n:ℝ)+1)*(6*((n:ℝ)+1)+2)^2)))
      = 6 * (((n:ℝ)+1) * (6*n+1) * (3*n+4)^2 * ((n:ℝ)+1) * (6*n+8)^2) := by ring
    _ ≤ 6 ^ n * (2 ^ n * 7 ^ n * (7 ^ n)^2 * 2 ^ n * (14 ^ n)^2) := by gcongr
    _ = 6 ^ n * (2 ^ n * 7 ^ n * 49 ^ n * 2 ^ n * 196 ^ n) := by
        rw [show ((7:ℝ) ^ n) ^ 2 = 49 ^ n by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
          show ((14:ℝ) ^ n) ^ 2 = 196 ^ n by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    _ = (6 * (2 * 7 * 49 * 2 * 196)) ^ n := by simp only [mul_pow]
    _ = _ := by norm_num

/-! ## The surrogate run -/

/-- Base of the count of live shells of a given grade through a site. -/
def shellBase : ℝ := 1613472 * CountSharper.sharperBase

/-- The constant of the tail bound: the tail of rotation `k` is governed by
`tailC · A k`. `tailC = 6·e³·1613472·e^62`. -/
def tailC : ℝ := 6 * Real.exp 3 * shellBase

theorem shellBase_pos : 0 < shellBase :=
  mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one CountSharper.one_le_sharperBase)

theorem tailC_pos : 0 < tailC := mul_pos (mul_pos (by norm_num) (Real.exp_pos 3)) shellBase_pos

section Run
variable (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- The capped shell rows of rotation `k` of the surrogate. -/
def prowsG (k : ℕ) : Rows (shells (cfamily L N k) (cut (k+1))) :=
  Prof.pcappedShell (η k) (A k) (cfamily L N k) (cut (k+1)) (Prof.psnap η A γ ω o L N k)

/-- The generator of rotation `k` of the surrogate: the total of its capped shells. -/
def pgen (k : ℕ) : Op L := (shells (cfamily L N k) (cut (k+1))).total (prowsG η A γ ω o L N k)

/-- The new series of rotation `k`. -/
def pseries (k : ℕ) : Op L :=
  ∑' j, (layer (shells (cfamily L N k) (cut (k+1))) (cfamily L N k).toFamily (j+N+1)).total
    (layerRows (shells (cfamily L N k) (cut (k+1))) (cfamily L N k).toFamily
      (prowsG η A γ ω o L N k)
      (weighted (cfamily L N k).toFamily (cut (k+1)) (j+N+1) (Prof.psnap η A γ ω o L N k).rows)
      (j+N+1))

/-- **The tail of the surrogate, one rotation.** -/
theorem psnap_tail_succ (k : ℕ) :
    (Prof.psnap η A γ ω o L N (k+1)).tail.value =
      pseries η A γ ω o L N k +
        exp (pgen η A γ ω o L N k) * (Prof.psnap η A γ ω o L N k).tail.value *
          exp (-pgen η A γ ω o L N k) := rfl

theorem psnap_tail_zero : (Prof.psnap η A γ ω o L N 0).tail.value = 0 := rfl

/-- Shells of rotation `k` whose window contains `x` and whose surrogate row is not
identically zero. -/
def thru (k : ℕ) (x : Fin L) : Finset (shells (cfamily L N k) (cut (k+1))).Label :=
  univ.filter fun q =>
    x ∈ (seg (shellLeft (cfamily L N k) (cut (k+1)) q)
      (shellRight (cfamily L N k) (cut (k+1)) q) : Region L) ∧
    ∃ t, prowsG η A γ ω o L N k q t ≠ 0

variable {η A γ ω o L N}

/-- **Shells through a site.** At most `shellBase^n` shells of grade `n` have a
nonzero surrogate row and a window containing a given site. -/
theorem thru_card (hA : ∀ j, 0 < A j) (k n : ℕ) (x : Fin L) :
    (((thru η A γ ω o L N k x).filter fun q =>
      (shells (cfamily L N k) (cut (k+1))).degree q = n).card : ℝ) ≤ shellBase ^ n := by
  let F := cfamily L N k
  let hi := cut (k+1)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have empty : ((thru η A γ ω o L N k x).filter fun q => (shells F hi).degree q = 0) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro q _ h
      have := (cut_pos k).trans (shells_lower F (cut k) hi (clower L N k) q)
      omega
    change ((((thru η A γ ω o L N k x).filter fun q => (shells F hi).degree q = 0).card : ℕ) : ℝ)
      ≤ _
    rw [empty]
    simp
  have hG := Prof.psnap_good hA γ ω o L N k (η := η)
  have live := Prof.psnap_live hA γ ω o L N k (η := η)
  have S1 := CountSharper.one_le_sharperBase
  have S0 : 0 ≤ CountSharper.sharperBase := by linarith
  let PS (m : ℕ) : Finset (Principal F hi) :=
    univ.filter fun i => Count.Live L N k i.val ∧
      Count.anchor L N k i.val ∈ Count.nearSites L x.val (3*n) ∧ F.degree i.val + m = n
  let IS (m : ℕ) (i : Principal F hi) := Count.liveShellIdx L N k i.val m
  have sub : ((thru η A γ ω o L N k x).filter fun q => (shells F hi).degree q = n) ⊆
      ((range (n+1)).biUnion fun m => (PS m).sigma (IS m) : Finset (shells F hi).Label) := by
    intro q hq
    obtain ⟨hq1, deg⟩ := mem_filter.mp hq
    obtain ⟨-, hx, t, ht⟩ := mem_filter.mp hq1
    have phys := Prof.pphysical_ne (hA k) hi q t ht
    obtain ⟨lv, li⟩ := Count.shell_live hG hi (Count.livePair L N k) live.1 live.2 q ⟨t, phys⟩
    have span : shellRight F hi q + 1 ≤ shellLeft F hi q + 3 * (shells F hi).degree q :=
      shells_span hG hi q ⟨t, phys⟩
    have w := window_in (r₀ := F.right q.1.val) q.2 (le_refl (F.left q.1.val))
    have w1 : shellLeft F hi q ≤ F.left q.1.val := w.1
    have w2 : F.right q.1.val ≤ shellRight F hi q := w.2
    have an : F.left q.1.val ≤ (Count.anchor L N k q.1.val).val ∧
        (Count.anchor L N k q.1.val).val ≤ F.right q.1.val := Count.anchor_mem k q.1.val
    have xx : shellLeft F hi q ≤ x.val ∧ x.val ≤ shellRight F hi q := mem_seg.mp hx
    have deg' : F.degree q.1.val + q.2.conDeg (conDeg F) = n := deg
    have span' : shellRight F hi q + 1 ≤ shellLeft F hi q + 3 * n := by
      rw [← deg]; exact span
    clear span w
    refine mem_biUnion.mpr ⟨q.2.conDeg (conDeg F), mem_range.mpr (by omega),
      mem_sigma.mpr ⟨?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_univ _, lv, Count.mem_nearSites.mpr (by omega), deg'⟩
    · exact mem_filter.mpr ⟨mem_univ _, li, rfl⟩
  have psCard (m : ℕ) : ((PS m).card : ℝ) ≤ (6*n+1) * CountSharper.sharperBase ^ (n-m) := by
    have inj' := card_le_card_of_injOn (s := PS m)
      (t := (Count.nearSites L x.val (3*n)).biUnion (Count.liveRooted L N k (n-m)))
      (fun i => i.val)
      (fun i hi => by
        obtain ⟨lv, near, deg⟩ := (mem_filter.mp hi).2
        have deg' : (cfamily L N k).degree i.val + m = n := deg
        have dg : (cfamily L N k).degree i.val = n - m := by omega
        exact mem_biUnion.mpr ⟨_, near, Count.mem_liveRooted.mpr ⟨dg, rfl, lv⟩⟩)
      (fun _ _ _ _ eq => Subtype.ext eq)
    have h := ((Nat.cast_le (α := ℝ)).mpr inj').trans
      (near_count x.val (3*n) _ (pow_nonneg S0 _)
        (fun z => CountSharper.live_card_sharper L N k (n-m) z))
    refine h.trans_eq ?_
    push_cast
    ring
  have each (m : ℕ) (hm : m ∈ range (n+1)) :
      ((((PS m).sigma (IS m)).card : ℕ) : ℝ) ≤
        (6*n+1) * Count.shellPoly (n+1) * CountSharper.sharperBase ^ n := by
    have le : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _i ∈ PS m, Count.shellPoly (n+1) * CountSharper.sharperBase ^ m :=
        sum_le_sum fun i _ => (CountSharper.live_shell_card_sharper L N k i.val m).trans
          (mul_le_mul_of_nonneg_right (shellPoly_mono (by omega)) (pow_nonneg S0 _))
      _ = (PS m).card * (Count.shellPoly (n+1) * CountSharper.sharperBase ^ m) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ((6*n+1) * CountSharper.sharperBase ^ (n-m)) *
          (Count.shellPoly (n+1) * CountSharper.sharperBase ^ m) :=
        mul_le_mul_of_nonneg_right (psCard m)
          (mul_nonneg (Count.shellPoly_nonneg _) (pow_nonneg S0 _))
      _ = (6*n+1) * Count.shellPoly (n+1) *
          (CountSharper.sharperBase ^ (n-m) * CountSharper.sharperBase ^ m) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel le]
  calc
    _ ≤ ((((range (n+1)).biUnion fun m => (PS m).sigma (IS m) :
        Finset (shells F hi).Label).card : ℕ) : ℝ) := by exact_mod_cast card_le_card sub
    _ ≤ ∑ m ∈ range (n+1), ((((PS m).sigma (IS m)).card : ℕ) : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _m ∈ range (n+1), (6*n+1) * Count.shellPoly (n+1) * CountSharper.sharperBase ^ n :=
      sum_le_sum each
    _ = ((n:ℝ)+1) * ((6*n+1) * Count.shellPoly (n+1)) * CountSharper.sharperBase ^ n := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ 1613472 ^ n * CountSharper.sharperBase ^ n :=
      mul_le_mul_of_nonneg_right (poly_le n hn) (pow_nonneg S0 _)
    _ = _ := by rw [shellBase, mul_pow]

variable (η A γ ω o L N) in
/-- Bound for the surrogate shell row of `q`: zero if the row vanishes identically. -/
def pγ (k : ℕ) (q : (shells (cfamily L N k) (cut (k+1))).Label) : ℝ :=
  if ∃ t, prowsG η A γ ω o L N k q t ≠ 0 then
    (3 * A k) ^ (shells (cfamily L N k) (cut (k+1))).degree q else 0

theorem pγ_bound (hA : ∀ j, 0 < A j) (k : ℕ)
    (q : (shells (cfamily L N k) (cut (k+1))).Label) (s : Config L) :
    |prowsG η A γ ω o L N k q s| ≤ pγ η A γ ω o L N k q := by
  unfold pγ
  split
  · exact Prof.pshell_value (hA k) _ _ q s
      ((cut_pos k).trans (shells_lower _ (cut k) _ (clower L N k) q))
  · rename_i h
    have z : prowsG η A γ ω o L N k q s = 0 := by
      by_contra ne
      exact h ⟨s, ne⟩
    rw [z, abs_zero]

/-- **The through-site sum of rotation `k`.** -/
theorem tau_bound (hA : ∀ j, 0 < A j) (k : ℕ) (small : tailC * A k ≤ 1/2) (x : Fin L) :
    ∑ q ∈ univ.filter (fun q : (shells (cfamily L N k) (cut (k+1))).Label =>
        x ∈ (seg (shellLeft (cfamily L N k) (cut (k+1)) q)
          (shellRight (cfamily L N k) (cut (k+1)) q) : Region L)),
      2 * pγ η A γ ω o L N k q * Real.exp ((seg (shellLeft (cfamily L N k) (cut (k+1)) q)
          (shellRight (cfamily L N k) (cut (k+1)) q) : Region L).card) ≤
      2 * (tailC * A k) ^ cut k := by
  let F := cfamily L N k
  let hi := cut (k+1)
  have hG := Prof.psnap_good hA γ ω o L N k (η := η)
  have Ak := (hA k).le
  set y : ℝ := 6 * Real.exp 3 * A k with hy
  have y0 : 0 ≤ y := by positivity
  have term (q : (shells F hi).Label) :
      2 * pγ η A γ ω o L N k q * Real.exp ((seg (shellLeft F hi q)
        (shellRight F hi q) : Region L).card) ≤
      if ∃ t, prowsG η A γ ω o L N k q t ≠ 0 then y ^ (shells F hi).degree q else 0 := by
    unfold pγ
    split
    · rename_i ne
      obtain ⟨t, ht⟩ := ne
      have span : shellRight F hi q + 1 ≤ shellLeft F hi q + 3 * (shells F hi).degree q :=
        shells_span hG hi q ⟨t, Prof.pphysical_ne (hA k) hi q t ht⟩
      have card := seg_card_le (L := L) (shellLeft F hi q) (shellRight F hi q)
      have d1 : 1 ≤ (shells F hi).degree q :=
        (cut_pos k).trans (shells_lower F (cut k) hi (clower L N k) q)
      have c3 : (((seg (shellLeft F hi q) (shellRight F hi q) : Region L).card : ℕ) : ℝ) ≤
          (((shells F hi).degree q : ℕ) : ℝ) * 3 := by
        exact_mod_cast (by omega : (seg (shellLeft F hi q) (shellRight F hi q) : Region L).card ≤
          (shells F hi).degree q * 3)
      have e : Real.exp ((seg (shellLeft F hi q) (shellRight F hi q) : Region L).card) ≤
          Real.exp 3 ^ (shells F hi).degree q := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr c3
      have two : (2:ℝ) ≤ 2 ^ (shells F hi).degree q := le_self_pow₀ (by norm_num) (by omega)
      calc 2 * (3 * A k) ^ (shells F hi).degree q * Real.exp _
          ≤ 2 ^ (shells F hi).degree q * (3 * A k) ^ (shells F hi).degree q *
            Real.exp 3 ^ (shells F hi).degree q := by gcongr
        _ = y ^ (shells F hi).degree q := by rw [hy, ← mul_pow, ← mul_pow]; ring_nf
    · simp
  have small' : shellBase * y ≤ 1/2 := by
    have e : shellBase * y = tailC * A k := by rw [hy, tailC]; ring
    rw [e]; exact small
  have e : tailC * A k = shellBase * y := by rw [hy, tailC]; ring
  calc _ ≤ ∑ q ∈ univ.filter (fun q : (shells F hi).Label =>
        x ∈ (seg (shellLeft F hi q) (shellRight F hi q) : Region L)),
        if ∃ t, prowsG η A γ ω o L N k q t ≠ 0 then y ^ (shells F hi).degree q else 0 :=
        sum_le_sum fun q _ => term q
    _ = ∑ q ∈ thru η A γ ω o L N k x, y ^ (shells F hi).degree q := by
        rw [← sum_filter, filter_filter]
        rfl
    _ ≤ 1 * (2 * (shellBase * y) ^ cut k) :=
        sum_by_degree _ _ (cut k) y0 shellBase_pos.le zero_le_one
          (fun q _ => shells_lower F (cut k) hi (clower L N k) q)
          (fun d => by rw [one_mul]; exact thru_card hA k d x) small'
    _ = _ := by rw [one_mul, e]

variable (η A γ ω o L N) in
/-- Bound for the row of the seed `i`: zero if the row vanishes identically. -/
def pM (θ : ℝ) (k : ℕ) (i : (cfamily L N k).Label) : ℝ :=
  if ∃ t, (Prof.psnap η A γ ω o L N k).rows i t ≠ 0 then θ ^ (cfamily L N k).degree i else 0

theorem pM_bound {θ : ℝ} (hγ : |γ| ≤ θ) (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ)
    (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ) (hA : ∀ j, 0 < A j)
    (i : (cfamily L N k).Label) (s : Config L) :
    |(Prof.psnap η A γ ω o L N k).rows i s| ≤ pM η A γ ω o L N θ k i := by
  unfold pM
  split
  · exact (Prof.prows_value ω o L N hγ hω k hθ (fun j _ => hA j)).1 i s
  · rename_i h
    have z : (Prof.psnap η A γ ω o L N k).rows i s = 0 := by
      by_contra ne
      exact h ⟨s, ne⟩
    rw [z, abs_zero]

/-- **The seed sum of rotation `k`.** -/
theorem seed_sum {θ : ℝ} (hγ : |γ| ≤ θ) (hA : ∀ j, 0 < A j) (k : ℕ)
    (small : Real.exp 3 * CountSharper.sharperBase * θ ≤ 1/2) :
    ∑ i, pM η A γ ω o L N θ k i * Real.exp ((seg ((cfamily L N k).left i)
      ((cfamily L N k).right i) : Region L).card) ≤ 2 * L := by
  let F := cfamily L N k
  have hG := Prof.psnap_good hA γ ω o L N k (η := η)
  have live := Prof.psnap_live hA γ ω o L N k (η := η)
  have θ0 : 0 ≤ θ := (abs_nonneg γ).trans hγ
  set y : ℝ := Real.exp 3 * θ with hy
  have y0 : 0 ≤ y := by positivity
  have term (i : F.Label) :
      pM η A γ ω o L N θ k i * Real.exp ((seg (F.left i) (F.right i) : Region L).card) ≤
      if Count.Live L N k i then y ^ F.degree i else 0 := by
    unfold pM
    split
    · rename_i ne
      have span : F.right i + 1 ≤ F.left i + 3 * F.degree i := hG.span i ne
      have card := seg_card_le (L := L) (F.left i) (F.right i)
      have c3 : (((seg (F.left i) (F.right i) : Region L).card : ℕ) : ℝ) ≤
          ((F.degree i : ℕ) : ℝ) * 3 := by
        exact_mod_cast (by omega : (seg (F.left i) (F.right i) : Region L).card ≤
          F.degree i * 3)
      have e : Real.exp ((seg (F.left i) (F.right i) : Region L).card) ≤
          Real.exp 3 ^ F.degree i := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr c3
      rw [ite_eq_left (live.1 i ne), hy, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right e (pow_nonneg θ0 _)
    · rw [zero_mul]
      split
      · exact pow_nonneg y0 _
      · exact le_rfl
  have small' : CountSharper.sharperBase * y ≤ 1/2 := by
    have e : CountSharper.sharperBase * y = Real.exp 3 * CountSharper.sharperBase * θ := by
      rw [hy]; ring
    rw [e]; exact small
  have S0 : 0 ≤ CountSharper.sharperBase := by linarith [CountSharper.one_le_sharperBase]
  have perSite (z : Fin L) :
      ∑ i ∈ (univ.filter fun i : F.Label => Count.Live L N k i) with Count.anchor L N k i = z,
        y ^ F.degree i ≤ 2 := by
    have h := sum_by_degree ((univ.filter fun i : F.Label => Count.Live L N k i).filter
      fun i => Count.anchor L N k i = z) F.degree 0 y0 S0 zero_le_one
      (fun _ _ => Nat.zero_le _)
      (fun d => by
        rw [one_mul]
        refine le_trans ?_ (CountSharper.live_card_sharper L N k d z)
        exact_mod_cast card_le_card fun i hi => by
          obtain ⟨h1, deg⟩ := mem_filter.mp hi
          obtain ⟨h2, an⟩ := mem_filter.mp h1
          exact Count.mem_liveRooted.mpr ⟨deg, an, (mem_filter.mp h2).2⟩) small'
    simpa using h
  calc _ ≤ ∑ i : F.Label, if Count.Live L N k i then y ^ F.degree i else 0 :=
        sum_le_sum fun i _ => term i
    _ = ∑ i ∈ univ.filter fun i : F.Label => Count.Live L N k i, y ^ F.degree i := by
        rw [sum_filter]
    _ = ∑ z : Fin L, ∑ i ∈ (univ.filter fun i : F.Label => Count.Live L N k i) with
          Count.anchor L N k i = z, y ^ F.degree i := (sum_fiberwise _ _ _).symm
    _ ≤ ∑ _z : Fin L, (2:ℝ) := sum_le_sum fun z _ => perSite z
    _ = 2 * L := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

variable (A L N) in
/-- The bound on the new series of rotation `j`. -/
def pb (j : ℕ) : ℝ := 4 * L * (2 * tailC * A j) ^ ((N+1) * cut j)

/-- **Q1 for the surrogate: the new tail series of rotation `k`.** At every sample
with `|transverse| ≤ 1`: `‖series_k‖ ≤ 4·L·(2·tailC·A k)^((N+1)·cut k)`. -/
theorem pseries_norm {θ : ℝ} (hγ : |γ| ≤ θ) (hω : ∀ z, |transverse ω z| ≤ 1)
    (hA : ∀ j, 0 < A j) (k : ℕ) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ)
    (hθs : Real.exp 3 * CountSharper.sharperBase * θ ≤ 1/2) (hAs : tailC * A k ≤ 1/4) :
    ‖pseries η A γ ω o L N k‖ ≤ pb A L N k := by
  let F := cfamily L N k
  let hi := cut (k+1)
  have hG := Prof.psnap_good hA γ ω o L N k (η := η)
  set r := tailC * A k with hr
  have r0 : 0 ≤ r := mul_nonneg tailC_pos.le (hA k).le
  set τ := 2 * r ^ cut k with hτ
  have τ0 : 0 ≤ τ := by positivity
  have rpow : r ^ cut k ≤ r := pow_le_of_le_one r0 (by linarith) (by have := cut_pos k; omega)
  have τhalf : τ ≤ 1/2 := by rw [hτ]; linarith
  have W := seed_sum (η := η) (ω := ω) (o := o) (L := L) (N := N) hγ hA k hθs
  have h := series_norm (Prof.ppieces (η := η k) (A := A k) hG hi)
    (pγ η A γ ω o L N k) (pM η A γ ω o L N θ k) (pγ_bound hA k)
    (pM_bound hγ hω k hθ hA) τ0 (by linarith)
    (tau_bound hA k (by linarith)) hi N
  refine h.trans ?_
  have L0 : (0:ℝ) ≤ 2 * L := by positivity
  have frac : τ ^ (N+1) / (1-τ) ≤ 2 * τ ^ (N+1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg τ0 (N+1)]
  have two : (2:ℝ) ≤ 2 ^ cut k := le_self_pow₀ (by norm_num) (by have := cut_pos k; omega)
  have τle : τ ≤ (2 * r) ^ cut k := by
    rw [hτ, mul_pow 2 r]
    exact mul_le_mul_of_nonneg_right two (pow_nonneg r0 _)
  calc _ ≤ 2 * τ ^ (N+1) * (2 * L) :=
        mul_le_mul frac W (sum_nonneg fun i _ => mul_nonneg
          ((abs_nonneg _).trans (pM_bound hγ hω k hθ hA i (fun _ => 0))) (Real.exp_pos _).le)
          (by positivity)
    _ ≤ 2 * ((2 * r) ^ cut k) ^ (N+1) * (2 * L) := by gcongr
    _ = _ := by
        rw [pb, ← pow_mul, hr, mul_comm (cut k) (N+1)]
        ring

/-- The recursion of the bound: the new series plus the transported old tail. -/
def tb (κ b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => b k + κ k * tb κ b k

theorem tb_one (b : ℕ → ℝ) (k : ℕ) : tb (fun _ => 1) b k = ∑ j ∈ range k, b j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tb, ih, one_mul, sum_range_succ, add_comm]

/-- **Q3: the arity tail of the surrogate.** `κ j` is any bound for the conjugation by
the generator of rotation `j`. -/
theorem psnap_tail_norm {θ : ℝ} (hγ : |γ| ≤ θ) (hω : ∀ z, |transverse ω z| ≤ 1)
    (hA : ∀ j, 0 < A j) (k : ℕ) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ)
    (hθs : Real.exp 3 * CountSharper.sharperBase * θ ≤ 1/2) (hAs : ∀ j < k, tailC * A j ≤ 1/4)
    (κ : ℕ → ℝ) (hκ0 : ∀ j < k, 0 ≤ κ j)
    (hκ : ∀ j < k, ∀ T : Op L,
      ‖exp (pgen η A γ ω o L N j) * T * exp (-pgen η A γ ω o L N j)‖ ≤ κ j * ‖T‖) :
    ‖(Prof.psnap η A γ ω o L N k).tail.value‖ ≤ tb κ (pb A L N) k := by
  induction k with
  | zero => rw [psnap_tail_zero, norm_zero]; exact le_rfl
  | succ k ih =>
    have prev := ih (fun j hj => hθ j (by omega)) (fun j hj => hAs j (by omega))
      (fun j hj => hκ0 j (by omega)) (fun j hj => hκ j (by omega))
    have ser := pseries_norm (η := η) (o := o) (L := L) (N := N) hγ hω hA k (fun j hj => hθ j (by omega)) hθs
      (hAs k (by omega))
    rw [psnap_tail_succ, tb]
    exact (norm_add_le _ _).trans (add_le_add ser ((hκ k (by omega) _).trans
      (mul_le_mul_of_nonneg_left prev (hκ0 k (by omega)))))

/-- **Q2 + Q3 with anti-Hermitian generators**: the transport costs nothing. -/
theorem psnap_tail_norm_skew {θ : ℝ} (hγ : |γ| ≤ θ) (hω : ∀ z, |transverse ω z| ≤ 1)
    (hA : ∀ j, 0 < A j) (k : ℕ) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ)
    (hθs : Real.exp 3 * CountSharper.sharperBase * θ ≤ 1/2) (hAs : ∀ j < k, tailC * A j ≤ 1/4)
    (skew : ∀ j < k, star (pgen η A γ ω o L N j) = -pgen η A γ ω o L N j) :
    ‖(Prof.psnap η A γ ω o L N k).tail.value‖ ≤ ∑ j ∈ range k, pb A L N j := by
  rw [← tb_one]
  exact psnap_tail_norm hγ hω hA k hθ hθs hAs _ (fun _ _ => zero_le_one)
    (fun j hj T => by rw [conj_norm_of_skew (skew j hj), one_mul])

/-- **Unconditional form**: the transport factor is the condition number of the
rotation. -/
theorem psnap_tail_norm_cond {θ : ℝ} (hγ : |γ| ≤ θ) (hω : ∀ z, |transverse ω z| ≤ 1)
    (hA : ∀ j, 0 < A j) (k : ℕ) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ)
    (hθs : Real.exp 3 * CountSharper.sharperBase * θ ≤ 1/2) (hAs : ∀ j < k, tailC * A j ≤ 1/4) :
    ‖(Prof.psnap η A γ ω o L N k).tail.value‖ ≤
      tb (fun j => ‖exp (pgen η A γ ω o L N j)‖ * ‖exp (-pgen η A γ ω o L N j)‖)
        (pb A L N) k :=
  psnap_tail_norm hγ hω hA k hθ hθs hAs _ (fun _ _ => by positivity)
    (fun j _ T => by
      calc _ ≤ ‖exp (pgen η A γ ω o L N j) * T‖ * ‖exp (-pgen η A γ ω o L N j)‖ :=
            norm_mul_le _ _
        _ ≤ ‖exp (pgen η A γ ω o L N j)‖ * ‖T‖ * ‖exp (-pgen η A γ ω o L N j)‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = _ := by ring)

/-- **Q4: the physical run on its pass event.** -/
theorem csnapshot_tail_norm {θ : ℝ} (hγ : |γ| ≤ θ) (hω : ∀ z, |transverse ω z| ≤ 1)
    (hA : ∀ j, 0 < A j) (k : ℕ) (hη : ∀ j < k, 0 < η j)
    (pass : Prof.ppassing γ ω o L N η A k) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ)
    (hθs : Real.exp 3 * CountSharper.sharperBase * θ ≤ 1/2) (hAs : ∀ j < k, tailC * A j ≤ 1/4)
    (κ : ℕ → ℝ) (hκ0 : ∀ j < k, 0 ≤ κ j)
    (hκ : ∀ j < k, ∀ T : Op L,
      ‖exp (pgen η A γ ω o L N j) * T * exp (-pgen η A γ ω o L N j)‖ ≤ κ j * ‖T‖) :
    ‖(csnapshot γ ω o L N k).tail.value‖ ≤ tb κ (pb A L N) k := by
  rw [← Prof.psnap_agrees γ ω o L N k hη (fun j _ => hA j) pass]
  exact psnap_tail_norm hγ hω hA k hθ hθs hAs κ hκ0 hκ

/-- The generator of rotation `k` has norm at most `L` times the through-site sum. -/
theorem pgen_norm (hA : ∀ j, 0 < A j) (k : ℕ) (small : tailC * A k ≤ 1/2) :
    ‖pgen η A γ ω o L N k‖ ≤ L * (2 * (tailC * A k) ^ cut k) := by
  let F := cfamily L N k
  let hi := cut (k+1)
  have hG := Prof.psnap_good hA γ ω o L N k (η := η)
  have P := Prof.ppieces (η := η k) (A := A k) hG hi
  have γ0 (q : (shells F hi).Label) : 0 ≤ pγ η A γ ω o L N k q :=
    (abs_nonneg _).trans (pγ_bound hA k q (fun _ => 0))
  let f (q : (shells F hi).Label) (x : Fin L) : ℝ :=
    if x ∈ (seg (shellLeft F hi q) (shellRight F hi q) : Region L) then
      2 * pγ η A γ ω o L N k q *
        Real.exp ((seg (shellLeft F hi q) (shellRight F hi q) : Region L).card) else 0
  have f0 (q : (shells F hi).Label) (x : Fin L) : 0 ≤ f q x := by
    dsimp only [f]
    split
    · exact mul_nonneg (mul_nonneg zero_le_two (γ0 q)) (Real.exp_pos _).le
    · exact le_rfl
  have each (q : (shells F hi).Label) : pγ η A γ ω o L N k q ≤ ∑ x : Fin L, f q x := by
    have ord : shellLeft F hi q ≤ shellRight F hi q ∧ shellRight F hi q < L := P.gorder q
    obtain ⟨o1, o2⟩ := ord
    have mem : (⟨shellLeft F hi q, by omega⟩ : Fin L) ∈
        (seg (shellLeft F hi q) (shellRight F hi q) : Region L) := mem_seg.mpr ⟨le_rfl, o1⟩
    refine le_trans ?_ (single_le_sum (fun x _ => f0 q x) (mem_univ ⟨shellLeft F hi q, by omega⟩))
    dsimp only [f]
    rw [ite_eq_left mem]
    nlinarith [γ0 q, Real.one_le_exp (Nat.cast_nonneg
      (seg (shellLeft F hi q) (shellRight F hi q) : Region L).card : (0:ℝ) ≤ _)]
  calc _ ≤ ∑ q, pγ η A γ ω o L N k q := total_norm_le _ _ _ (pγ_bound hA k)
    _ ≤ ∑ q, ∑ x : Fin L, f q x := sum_le_sum fun q _ => each q
    _ = ∑ x : Fin L, ∑ q, f q x := sum_comm
    _ ≤ ∑ _x : Fin L, 2 * (tailC * A k) ^ cut k := sum_le_sum fun x _ => by
        rw [← sum_filter]
        exact tau_bound hA k small x
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Unconditional explicit form.** No unitarity: the transport of rotation `j` costs
at most `exp(4·L·(tailC·A j)^(cut j))`. -/
theorem psnap_tail_norm_crude {θ : ℝ} (hγ : |γ| ≤ θ) (hω : ∀ z, |transverse ω z| ≤ 1)
    (hA : ∀ j, 0 < A j) (k : ℕ) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ)
    (hθs : Real.exp 3 * CountSharper.sharperBase * θ ≤ 1/2) (hAs : ∀ j < k, tailC * A j ≤ 1/4) :
    ‖(Prof.psnap η A γ ω o L N k).tail.value‖ ≤
      tb (fun j => Real.exp (4 * L * (tailC * A j) ^ cut j)) (pb A L N) k :=
  psnap_tail_norm hγ hω hA k hθ hθs hAs _ (fun _ _ => (Real.exp_pos _).le)
    (fun j hj T => by
      refine (conj_norm_crude _ T).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
      have := pgen_norm (η := η) (γ := γ) (ω := ω) (o := o) (L := L) (N := N) hA j
        (by linarith [hAs j hj])
      linarith)

end Run

/-! ## Witness -/

/-- The smallness hypotheses are satisfiable by constants independent of everything. -/
theorem witness_constants : ∃ a θ : ℝ, 0 < a ∧ 0 < θ ∧ 2 * (3 * a) ≤ θ ∧
    Real.exp 3 * CountSharper.sharperBase * θ ≤ 1/2 ∧ tailC * a ≤ 1/4 := by
  have E0 : 0 < Real.exp 3 * CountSharper.sharperBase :=
    mul_pos (Real.exp_pos 3) (lt_of_lt_of_le zero_lt_one CountSharper.one_le_sharperBase)
  have T0 := tailC_pos
  have TE : tailC = 9680832 * (Real.exp 3 * CountSharper.sharperBase) := by
    rw [tailC, shellBase]; ring
  refine ⟨1 / (4 * tailC), 1 / (2 * (Real.exp 3 * CountSharper.sharperBase)), by positivity,
    by positivity, ?_, ?_, ?_⟩
  · rw [show 2 * (3 * (1 / (4 * tailC))) = 6 / (4 * tailC) by ring,
      div_le_div_iff₀ (by positivity) (by positivity), TE]
    nlinarith
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- **Non-vacuity.** For one constant cap `a` and one `θ`, at every coupling
`|γ| ≤ θ`, every sample with `|transverse| ≤ 1`, every floor profile, box, arity cutoff
and rotation, the tail of the surrogate is bounded with no further hypothesis; the
series of rotation `j` contributes `4·L·(1/2)^((N+1)·cut j)` at most. -/
theorem tail_witness : ∃ a θ : ℝ, 0 < a ∧ 0 < θ ∧ 2 * tailC * a ≤ 1/2 ∧
    ∀ (η : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ), |γ| ≤ θ →
      (∀ z, |transverse ω z| ≤ 1) →
      ‖(Prof.psnap η (fun _ => a) γ ω o L N k).tail.value‖ ≤
        tb (fun j => Real.exp (4 * L * (tailC * a) ^ cut j)) (pb (fun _ => a) L N) k := by
  obtain ⟨a, θ, a0, θ0, h1, h2, h3⟩ := witness_constants
  refine ⟨a, θ, a0, θ0, by linarith, fun η γ ω o L N k hγ hω => ?_⟩
  exact psnap_tail_norm_crude hγ hω (fun _ => a0) k (fun _ _ => h1) h2 (fun _ _ => h3)

end ImbrieModel.GraphRotation.ConnectorGraded.TailBound
