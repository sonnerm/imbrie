import imbrie.ConnectorGradedAmplitude
import imbrie.ConnectorGradedSurrogate

/-! # The deficit recursion for the surrogate run, at every sample

`ConnectorGradedAmplitude.lean` bounds the rows of the physical snapshot
`csnapshot` under the floors of the earlier rotations. There the pass event
`cpassing k` is used for **more** than identifying physical and surrogate
rows: it supplies those floors, which are an input of the estimate.

For the surrogate `Surrogate.snap` (capped and floored, defined at every
sample) no floor is needed: the floored inverse `floorInv (η^n/2)` is at most
`4/η^n` at **every** argument (`floorInv_bounds`), and the cap satisfies
`|cap s x| ≤ 3|x|` (`cap_le`). So the same recursion runs with no hypothesis
on the sample beyond `|transverse| ≤ 1`:

* `surr_bound`: every label row and atom row of `snap … k` is at most
  `(srate k)^degree`, `srate k = |γ| ∏_{j<k} 6144^(1/cut j)/(ε^κ)³
  ≤ 6144^(15/7) |γ| / (ε^κ)^(3k)` (`srate_le`). No pass event, no floor.
* `surr_shell_bound`: the uncapped floored shell `ushell` of rotation `k`
  (the quantity that `cappedShell` caps) is at most `(srate (k+1))^grade`.
* `surr_amplitude`: if `6144^(15/7) |γ| ≤ ε^α (ε^κ)^(3(k+1))`, then at every
  sample `|ushell| ≤ (ε^α)^grade`: the surrogate's amplitude test of rotation
  `k` cannot fail, and the cap does nothing (`cappedShell_eq_ushell`).
* `law_surr_amp_fail_zero`: the surrogate-form amplitude failure of the
  rotations `k < K` has probability zero under every disorder law, with no
  pass event in the statement.

The range of rotations is the same as in the physical statement, and for the
same reason: each rotation costs `(ε^κ)^(-3)` per unit of degree.
-/

noncomputable section
open MBL Finset MeasureTheory
namespace ImbrieModel.GraphRotation.ConnectorGraded.Amplitude
open Surrogate GraphFloorResponse Bounds GraphPhysicalClasses
open _root_.ImbrieModel.GraphRotation.ConnectorGraded.Positive
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-! ## Coefficients with a bounded inverse -/

section Coef
variable {C : Type} [Fintype C]

theorem prod2 {a i₁ i₂ A u : ℝ} (ha : |a| ≤ A) (h₁ : |i₁| ≤ u) (h₂ : |i₂| ≤ u) :
    |a * i₁ * i₂| ≤ A * (u * u) := by
  have A0 : 0 ≤ A := (abs_nonneg a).trans ha
  have u0 : 0 ≤ u := (abs_nonneg i₁).trans h₁
  rw [abs_mul, abs_mul, mul_assoc]
  exact mul_le_mul ha (mul_le_mul h₁ h₂ (abs_nonneg _) u0) (by positivity) A0

theorem prod3 {a i₁ i₂ i₃ A u : ℝ} (ha : |a| ≤ A) (h₁ : |i₁| ≤ u) (h₂ : |i₂| ≤ u)
    (h₃ : |i₃| ≤ u) : |a * i₁ * i₂ * i₃| ≤ A * (u * u * u) := by
  have u0 : 0 ≤ u := (abs_nonneg i₁).trans h₁
  have A0 : 0 ≤ A := (abs_nonneg a).trans ha
  have h := prod2 ha h₁ h₂
  rw [abs_mul]
  calc |a * i₁ * i₂| * |i₃| ≤ A * (u * u) * u :=
        mul_le_mul h h₃ (abs_nonneg _) (by positivity)
    _ = A * (u * u * u) := by ring

/-- `coef_bound` for `coefWith` with an inverse function bounded by `u ≥ 1`
everywhere. No floor on the divisors is needed. -/
theorem coefWith_bound (inv : ℝ → ℝ) (e : C → Config L → ℝ) (a : Config L) (l₀ r₀ : ℕ)
    (t : Config L) {u : ℝ} (u1 : 1 ≤ u) (hinv : ∀ x, |inv x| ≤ u) (w : C → ℝ)
    (hw : ∀ c, 0 ≤ w c)
    (hl : ∀ c x r, x < l₀ → r₀ ≤ r → |lch e a t c x r| ≤ 4 * w c)
    (hr : ∀ c l r, l ≤ l₀ → r₀ ≤ r → |rch e a t c l r| ≤ 4 * w c)
    (hb : ∀ c x R, x < l₀ → r₀ ≤ R → |rch e a t c x R - rch e a t c (x+1) R| ≤ 8 * w c)
    {m n : ℕ} (σ : ShellIdx C m n) (hm : m ≤ l₀) :
    |coefWith inv e a l₀ r₀ t σ| ≤ 16 * conProd w σ * u ^ 3 := by
  have u0 : 0 ≤ u := by linarith
  have uu : u * u ≤ u ^ 3 := by nlinarith [mul_nonneg u0 u0]
  have u3 : u ≤ u ^ 3 := by nlinarith [mul_nonneg u0 u0]
  have u3' : u * u * u = u ^ 3 := by ring
  rcases σ with _ | ⟨x, Y⟩ | ⟨k, Y⟩ | ⟨x, k, Y⟩ | ⟨x, k, Y, Y'⟩ | ⟨x, k, Y, Y'⟩
  · have := hinv (dw e a t l₀ r₀)
    simp only [coefWith, conProd]
    linarith
  · have hx : x.val < l₀ := by have := x.isLt; omega
    have h := prod2 ((abs_neg _).le.trans (hl Y x.val r₀ hx le_rfl))
      (hinv (dw e a t x.val r₀)) (hinv (dw e a t (x.val+1) r₀))
    simp only [coefWith, conProd]
    refine h.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left uu (hw Y), mul_nonneg (hw Y) (pow_nonneg u0 3)]
  · have h := prod2 ((abs_neg _).le.trans (hr Y l₀ (r₀+k.val) le_rfl (by omega)))
      (hinv (dw e a t l₀ (r₀+k.val+1))) (hinv (dw e a t l₀ (r₀+k.val)))
    simp only [coefWith, conProd]
    refine h.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left uu (hw Y), mul_nonneg (hw Y) (pow_nonneg u0 3)]
  · have hx : x.val < l₀ := by have := x.isLt; omega
    have h := prod2 ((abs_neg _).le.trans (hb Y x.val (r₀+k.val) hx (by omega)))
      (hinv (dw e a t x.val (r₀+k.val+1))) (hinv (dw e a t x.val (r₀+k.val)))
    simp only [coefWith, conProd]
    refine h.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left uu (hw Y), mul_nonneg (hw Y) (pow_nonneg u0 3)]
  · have hx : x.val < l₀ := by have := x.isLt; omega
    have h1 := hl Y x.val (r₀+k.val+1) hx (by omega)
    have h2 := hr Y' (x.val+1) (r₀+k.val) (by omega) (by omega)
    have prod : |lch e a t Y x.val (r₀+k.val+1) * rch e a t Y' (x.val+1) (r₀+k.val)| ≤
        4 * w Y * (4 * w Y') := by
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by have := hw Y; positivity)
    have h := prod3 prod (hinv (dw e a t x.val (r₀+k.val+1)))
      (hinv (dw e a t (x.val+1) (r₀+k.val+1))) (hinv (dw e a t x.val (r₀+k.val)))
    simp only [coefWith, conProd]
    refine h.trans (le_of_eq ?_)
    rw [u3']
    ring
  · have hx : x.val < l₀ := by have := x.isLt; omega
    have h1 := hl Y x.val (r₀+k.val) hx (by omega)
    have h2 := hr Y' (x.val+1) (r₀+k.val) (by omega) (by omega)
    have prod : |lch e a t Y x.val (r₀+k.val) * rch e a t Y' (x.val+1) (r₀+k.val)| ≤
        4 * w Y * (4 * w Y') := by
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by have := hw Y; positivity)
    have h := prod3 prod (hinv (dw e a t (x.val+1) (r₀+k.val+1)))
      (hinv (dw e a t x.val (r₀+k.val))) (hinv (dw e a t (x.val+1) (r₀+k.val)))
    simp only [coefWith, conProd]
    refine h.trans (le_of_eq ?_)
    rw [u3']
    ring

end Coef

/-- The cap never increases a value by more than a factor three. -/
theorem cap_le {s : ℝ} (hs : 0 < s) (x : ℝ) : |cap s x| ≤ 3 * |x| := by
  by_cases h : |x| ≤ s
  · rw [cap_eq hs h]
    linarith [abs_nonneg x]
  · rw [not_le] at h
    exact (cap_bounds hs x).1.trans (by linarith)

/-! ## One surrogate shell -/

/-- The floored, uncapped shell of the surrogate: the quantity that
`cappedShell` caps at `(ε^α)^grade`. -/
def ushell (ε κ : ℝ) (F : CFamily L) (hi : ℕ) (X : CState F N) : Rows (shells F hi) :=
  fun q t => X.rows q.1.val t *
    coefWith (floorInv ((ε ^ κ) ^ F.degree q.1.val / 2)) X.con
      (F.flip q.1.val) (F.left q.1.val) (F.right q.1.val) t q.2

theorem cappedShell_ushell (ε κ α : ℝ) (F : CFamily L) (hi : ℕ) (X : CState F N)
    (q : (shells F hi).Label) (t : Config L) :
    cappedShell ε κ α F hi X q t =
      cap ((ε ^ α) ^ (shells F hi).degree q) (ushell ε κ F hi X q t) := rfl

/-- **One surrogate shell, with no floor.** In a good state with label rows
and atom rows bounded by `b^degree`, the uncapped floored shell is at most
`16 · b^grade · (4/η^n)³`, `η = ε^κ`, `n` the degree of the principal. -/
theorem ushell_det {ω : Disorder} {o : ℤ} {F : CFamily L} {hi : ℕ} {X : CState F N}
    (hG : Good ω o F X) {ε κ b : ℝ} (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hrow : ∀ i t, |X.rows i t| ≤ b ^ F.degree i)
    (hatom : ∀ Y s, |X.atomRows Y s| ≤ b ^ F.atoms.degree Y)
    (q : (shells F hi).Label) (t : Config L) :
    |ushell ε κ F hi X q t| ≤
      16 * b ^ (shells F hi).degree q * (4 * ((ε ^ κ) ^ F.degree q.1.val)⁻¹) ^ 3 := by
  obtain ⟨i, σ⟩ := q
  have η0 : 0 < ε ^ κ := Real.rpow_pos_of_pos he κ
  have η1 : ε ^ κ ≤ 1 := Real.rpow_le_one he.le hε hκ
  set p := (ε ^ κ) ^ F.degree i.val
  have p0 : 0 < p := pow_pos η0 _
  have p1 : p ≤ 1 := pow_le_one₀ η0.le η1
  have pi : 1 ≤ p⁻¹ := (one_le_inv₀ p0).mpr p1
  have hinv : ∀ x, |floorInv (p / 2) x| ≤ 4 * p⁻¹ := by
    intro x
    have e : 2 / (p / 2) = 4 * p⁻¹ := by
      rw [div_div_eq_mul_div, div_eq_mul_inv]
      ring
    exact e ▸ (floorInv_bounds (by positivity) x).1
  have hw : ∀ c, 0 ≤ b ^ conDeg F c := fun c => pow_nonneg hb _
  have hM : ∀ Y s, |X.con (some Y) s| ≤ b ^ conDeg F (some Y) := fun Y s => hatom Y s
  have ok := con_ok hG hi i
  have hl : ∀ c x r, x < F.left i.val → F.right i.val ≤ r →
      |lch X.con (F.flip i.val) t c x r| ≤ 4 * b ^ conDeg F c := by
    intro c x r hx hr
    rcases c with _ | Y
    · have z : lch X.con (F.flip i.val) t none x r = 0 := by
        by_contra ne
        have sp := (lch_geo (ok none) hx hr ne).2.2.2
        change 0 + 1 ≤ 0 + 3 * 0 at sp
        omega
      rw [z, abs_zero]
      exact mul_nonneg (by norm_num) (hw none)
    · exact lch_bound X.con _ t (some Y) (hM Y) x r
  have hr : ∀ c l r, l ≤ F.left i.val → F.right i.val ≤ r →
      |rch X.con (F.flip i.val) t c l r| ≤ 4 * b ^ conDeg F c := by
    intro c l r hl' hr'
    rcases c with _ | Y
    · have z : rch X.con (F.flip i.val) t none l r = 0 := by
        by_contra ne
        have sp := (rch_geo (ok none) hl' hr' ne).2.2.2
        change 0 + 1 ≤ 0 + 3 * 0 at sp
        omega
      rw [z, abs_zero]
      exact mul_nonneg (by norm_num) (hw none)
    · exact rch_bound X.con _ t (some Y) (hM Y) l r
  have hbr : ∀ c x R, x < F.left i.val → F.right i.val ≤ R →
      |rch X.con (F.flip i.val) t c x R - rch X.con (F.flip i.val) t c (x+1) R| ≤
        8 * b ^ conDeg F c := by
    intro c x R hx hR
    rcases c with _ | Y
    · have z : rch X.con (F.flip i.val) t none x R -
          rch X.con (F.flip i.val) t none (x+1) R = 0 := by
        by_contra ne
        have sp := (bridge_geo (ok none) hx hR ne).2.2.2
        change 0 + 1 ≤ 0 + 3 * 0 at sp
        omega
      rw [z, abs_zero]
      exact mul_nonneg (by norm_num) (hw none)
    · exact bridge_bound X.con _ t (some Y) (hM Y) x R
  have key := coefWith_bound (floorInv (p / 2)) X.con (F.flip i.val) (F.left i.val)
    (F.right i.val) t (u := 4 * p⁻¹) (by linarith) hinv (fun c => b ^ conDeg F c) hw
    hl hr hbr σ le_rfl
  change |X.rows i.val t * coefWith (floorInv (p / 2)) X.con (F.flip i.val) (F.left i.val)
    (F.right i.val) t σ| ≤ 16 * b ^ (F.degree i.val + σ.conDeg (conDeg F)) * (4 * p⁻¹) ^ 3
  rw [abs_mul, pow_add, ← conProd_pow]
  calc _ ≤ b ^ F.degree i.val * (16 * conProd (fun c => b ^ conDeg F c) σ * (4 * p⁻¹) ^ 3) :=
        mul_le_mul (hrow i.val t) key (abs_nonneg _) (pow_nonneg hb _)
    _ = _ := by ring

/-- The arithmetic of one shell with a general constant:
`2 · A · b^g / η^(3n) ≤ (c b/η³)^g` if `lo ≤ n ≤ g` and `2A ≤ c^lo`. -/
theorem shell_arith2 {η b c A : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hb : 0 ≤ b) (hc : 1 ≤ c)
    {lo n g : ℕ} (hA : 2 * A ≤ c ^ lo) (hlo : lo ≤ n) (hn : n ≤ g) :
    2 * (A * b ^ g * ((η ^ n)⁻¹) ^ 3) ≤ (c * b / η ^ 3) ^ g := by
  set v := η⁻¹
  have v1 : 1 ≤ v := (one_le_inv₀ hη).mpr hη1
  have hA' : ((η ^ n)⁻¹) ^ 3 = v ^ (3 * n) := by rw [← inv_pow, ← pow_mul, mul_comm]
  have hB : (c * b / η ^ 3) ^ g = c ^ g * b ^ g * v ^ (3 * g) := by
    rw [div_eq_mul_inv, ← inv_pow, mul_pow, mul_pow, ← pow_mul]
  have cA : 2 * A ≤ c ^ g := hA.trans (pow_le_pow_right₀ hc (hlo.trans hn))
  have vv : v ^ (3 * n) ≤ v ^ (3 * g) := pow_le_pow_right₀ v1 (by omega)
  rw [hA', hB]
  calc 2 * (A * b ^ g * v ^ (3 * n)) = (2 * A) * b ^ g * v ^ (3 * n) := by ring
    _ ≤ c ^ g * b ^ g * v ^ (3 * g) :=
        mul_le_mul (mul_le_mul_of_nonneg_right cA (pow_nonneg hb _)) vv
          (by positivity) (by positivity)

/-! ## The surrogate run -/

/-- The surrogate rate: `|γ| ∏_{j<k} 6144^(1/cut j)/(ε^κ)³`. The constant is
`2` (commutator) `· 3` (cap) `· 16` (connector changes) `· 4³` (floored
inverse), once per shell. -/
def srate (ε κ γ : ℝ) (k : ℕ) : ℝ := rate (shellConst 6144) (fun _ => ε ^ κ) γ k

theorem sprofile {ε κ : ℝ} (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ) :
    Profile (shellConst 6144) (fun _ => ε ^ κ) :=
  profile_const (by norm_num) (Real.rpow_pos_of_pos he κ) (Real.rpow_le_one he.le hε hκ)

theorem srate_le {ε κ : ℝ} (he : 0 < ε) (γ : ℝ) (k : ℕ) :
    srate ε κ γ k ≤ (6144 : ℝ) ^ (15/7 : ℝ) * |γ| * ((ε ^ κ)⁻¹) ^ (3 * k) :=
  rate_const_le (by norm_num) (Real.rpow_pos_of_pos he κ) γ k

section Run
variable {ε κ : ℝ} (α γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- The capped shell of rotation `k`, doubled, against the next rate. -/
theorem surr_step (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ) (k : ℕ)
    (hrow : ∀ i t, |(snap ε κ α γ ω o L N k).rows i t| ≤
      srate ε κ γ k ^ (cfamily L N k).degree i)
    (hatom : ∀ Y t, |(snap ε κ α γ ω o L N k).atomRows Y t| ≤
      srate ε κ γ k ^ (cfamily L N k).atoms.degree Y)
    (q : (shells (cfamily L N k) (cut (k+1))).Label) (t : Config L) :
    2 * (3 * |ushell ε κ (cfamily L N k) (cut (k+1)) (snap ε κ α γ ω o L N k) q t|) ≤
      srate ε κ γ (k+1) ^ (shells (cfamily L N k) (cut (k+1))).degree q := by
  have hP := sprofile he hε hκ
  have r0 : 0 ≤ srate ε κ γ k := rate_nonneg hP γ k
  have sd := ushell_det (snap_good he κ α γ ω o L N k) he hε hκ r0 hrow hatom q t
  have ar : 2 * (3072 * srate ε κ γ k ^ (shells (cfamily L N k) (cut (k+1))).degree q *
      (((ε ^ κ) ^ (cfamily L N k).degree q.1.val)⁻¹) ^ 3) ≤
      srate ε κ γ (k+1) ^ (shells (cfamily L N k) (cut (k+1))).degree q :=
    shell_arith2 (A := 3072) (hP.pos k) (hP.le k) r0 (hP.one k)
      (by rw [shellConst_pow (by norm_num)]; norm_num)
      (clower L N k q.1.val)
      (Nat.le_add_right ((cfamily L N k).degree q.1.val)
        (q.2.conDeg (conDeg (cfamily L N k))))
  refine le_trans ?_ ar
  calc 2 * (3 * |ushell ε κ (cfamily L N k) (cut (k+1)) (snap ε κ α γ ω o L N k) q t|) ≤
        2 * (3 * (16 * srate ε κ γ k ^ (shells (cfamily L N k) (cut (k+1))).degree q *
          (4 * ((ε ^ κ) ^ (cfamily L N k).degree q.1.val)⁻¹) ^ 3)) := by linarith
    _ = _ := by ring

/-- **The deficit recursion for the surrogate, at every sample.** No pass
event and no floor: every label row and atom row of `snap … k` is at most
`(srate k)^degree`. -/
theorem surr_bound (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) :
    (∀ (i : (cfamily L N k).Label) t, |(snap ε κ α γ ω o L N k).rows i t| ≤
      srate ε κ γ k ^ (cfamily L N k).degree i) ∧
    (∀ (Y : (cfamily L N k).atoms.Label) t, |(snap ε κ α γ ω o L N k).atomRows Y t| ≤
      srate ε κ γ k ^ (cfamily L N k).atoms.degree Y) := by
  have hP := sprofile he hε hκ
  induction k with
  | zero =>
    refine ⟨fun i t => ?_, fun Y => Empty.elim Y⟩
    change |γ * transverse ω (o + i.val)| ≤ |γ| ^ 1
    rw [abs_mul, pow_one]
    calc |γ| * |transverse ω (o + i.val)| ≤ |γ| * 1 := by
          gcongr
          exact hω _
      _ = |γ| := mul_one _
  | succ k ih =>
    obtain ⟨hrow, hatom⟩ := ih
    have r0 : 0 ≤ srate ε κ γ k := rate_nonneg hP γ k
    have r1 : 0 ≤ srate ε κ γ (k+1) := rate_nonneg hP γ (k+1)
    have mono : srate ε κ γ k ≤ srate ε κ γ (k+1) := rate_succ_ge hP γ k
    let F := cfamily L N k
    let X := snap ε κ α γ ω o L N k
    let hi := cut (k+1)
    have hshell : ∀ q s, 2 * |cappedShell ε κ α F hi X q s| ≤
        srate ε κ γ (k+1) ^ (shells F hi).degree q := by
      intro q s
      have c := cap_le (pow_pos (Real.rpow_pos_of_pos he α) ((shells F hi).degree q))
        (ushell ε κ F hi X q s)
      rw [cappedShell_ushell]
      have st := surr_step α γ ω o L N he hε hκ k hrow hatom q s
      linarith
    have rows : ∀ (i : (cfamily L N (k+1)).Label) t,
        |(snap ε κ α γ ω o L N (k+1)).rows i t| ≤
          srate ε κ γ (k+1) ^ (cfamily L N (k+1)).degree i := by
      intro i t
      rcases i with i | ⟨j, cc⟩
      · exact (hrow i.val t).trans (pow_le_pow_left₀ r0 mono _)
      · have b := layer_bound2 (shells F hi) F.toFamily (cappedShell ε κ α F hi X) X.rows
          (fun i => weight (accepted F.toFamily hi i) (j.val+1))
          (fun i => srate ε κ γ k ^ F.degree i) r1 hshell hrow (j.val+1)
          (fun i => weight_le _ _) cc t
        refine b.trans ?_
        change _ ≤ srate ε κ γ (k+1) ^
          (F.degree cc.val.1 + (cc.val.2.map (shells F hi).degree).sum)
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0 mono _) (pow_nonneg r1 _)
    refine ⟨rows, fun Y t => ?_⟩
    rcases Y with Y | i
    · exact (hatom Y t).trans (pow_le_pow_left₀ r0 mono _)
    · exact (hrow i.val t).trans (pow_le_pow_left₀ r0 mono _)

/-- **The uncapped surrogate shell at every sample.** -/
theorem surr_shell_bound (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ)
    (q : (shells (cfamily L N k) (cut (k+1))).Label) (t : Config L) :
    |ushell ε κ (cfamily L N k) (cut (k+1)) (snap ε κ α γ ω o L N k) q t| ≤
      srate ε κ γ (k+1) ^ (shells (cfamily L N k) (cut (k+1))).degree q := by
  obtain ⟨hrow, hatom⟩ := surr_bound α γ ω o L N he hε hκ hω k
  have st := surr_step α γ ω o L N he hε hκ k hrow hatom q t
  have a0 := abs_nonneg
    (ushell ε κ (cfamily L N k) (cut (k+1)) (snap ε κ α γ ω o L N k) q t)
  linarith

/-- **The surrogate amplitude test cannot fail** at rotation `k`, at any
sample, if `6144^(15/7) |γ| ≤ ε^α (ε^κ)^(3(k+1))`. -/
theorem surr_amplitude (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ)
    (hγ : (6144 : ℝ) ^ (15/7 : ℝ) * |γ| ≤ ε ^ α * (ε ^ κ) ^ (3 * (k+1)))
    (q : (shells (cfamily L N k) (cut (k+1))).Label) (t : Config L) :
    |ushell ε κ (cfamily L N k) (cut (k+1)) (snap ε κ α γ ω o L N k) q t| ≤
      (ε ^ α) ^ (shells (cfamily L N k) (cut (k+1))).degree q :=
  (surr_shell_bound α γ ω o L N he hε hκ hω k q t).trans
    (pow_le_pow_left₀ (rate_nonneg (sprofile he hε hκ) γ (k+1))
      (rate_small γ (by norm_num) he hγ) _)

/-- In that range the cap does nothing. -/
theorem cappedShell_eq_ushell (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ)
    (hγ : (6144 : ℝ) ^ (15/7 : ℝ) * |γ| ≤ ε ^ α * (ε ^ κ) ^ (3 * (k+1)))
    (q : (shells (cfamily L N k) (cut (k+1))).Label) (t : Config L) :
    cappedShell ε κ α (cfamily L N k) (cut (k+1)) (snap ε κ α γ ω o L N k) q t =
      ushell ε κ (cfamily L N k) (cut (k+1)) (snap ε κ α γ ω o L N k) q t := by
  rw [cappedShell_ushell]
  exact cap_eq (pow_pos (Real.rpow_pos_of_pos he α) _)
    (surr_amplitude α γ ω o L N he hε hκ hω k hγ q t)

/-- The surrogate-form amplitude failure of rotation `k`: some uncapped
floored shell of the surrogate exceeds its threshold (so the cap acts). No
pass event. -/
def SurrAmpFail (ε κ α γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) : Prop :=
  ∃ (q : (shells (cfamily L N k) (cut (k+1))).Label) (t : Config L),
    (ε ^ α) ^ (shells (cfamily L N k) (cut (k+1))).degree q <
      |ushell ε κ (cfamily L N k) (cut (k+1)) (snap ε κ α γ ω o L N k) q t|

theorem surr_amp_fail_empty (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (K : ℕ)
    (hγ : (6144 : ℝ) ^ (15/7 : ℝ) * |γ| ≤ ε ^ α * (ε ^ κ) ^ (3 * K)) (k : ℕ) (hk : k < K) :
    ¬SurrAmpFail ε κ α γ ω o L N k := by
  rintro ⟨q, t, lt⟩
  exact absurd (surr_amplitude α γ ω o L N he hε hκ hω k
    (coupling_mono γ he hε hκ hk hγ) q t) (not_le.mpr lt)

end Run

/-- **The surrogate-form amplitude failure has probability zero in the first
`K` rotations**, for every disorder law, box, arity cutoff and origin; no
pass event appears. -/
theorem law_surr_amp_fail_zero (P : DisorderLaw) {ε κ α γ : ℝ} (he : 0 < ε) (hε : ε ≤ 1)
    (hκ : 0 ≤ κ) (K : ℕ)
    (hγ : (6144 : ℝ) ^ (15/7 : ℝ) * |γ| ≤ ε ^ α * (ε ^ κ) ^ (3 * K))
    (o : ℤ) (L N k : ℕ) (hk : k < K) :
    law P {ω | (∀ z, |transverse ω z| ≤ 1) ∧ SurrAmpFail ε κ α γ ω o L N k} = 0 := by
  have sub : {ω : Disorder | (∀ z, |transverse ω z| ≤ 1) ∧ SurrAmpFail ε κ α γ ω o L N k} ⊆
      ∅ := fun ω h => (surr_amp_fail_empty α γ ω o L N he hε hκ h.1 K hγ k hk h.2).elim
  exact le_antisymm ((measure_mono sub).trans measure_empty.le) zero_le

end ImbrieModel.GraphRotation.ConnectorGraded.Amplitude
