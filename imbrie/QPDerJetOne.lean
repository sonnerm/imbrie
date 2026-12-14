import imbrie.QPDerInvW
import imbrie.QPDerFam
import imbrie.QUPreLine

/-! # QPDerJetOne · the jet amplitude of a family at a point, and its one-step bounds (scale, bracket,
leaf, vanishing). The invert step is in `QPDerJetInv`. -/

set_option autoImplicit false
noncomputable section
open MBL
open scoped Classical
namespace QPDerJet
open ImbrieModel ImbrieModel.Prefix ImbrieModel.Prefix.Inventory QPDerInvW QPDerFam QUPreLine
open Birth.Stage (Numerics)
open Birth.Geometry (Ival)
variable {L : ℕ}

/-- the largest absolute derivative of a row of a family at `u` -/
def DD {b : Bool} (f : ℝ → Term L b) (u : ℝ) : ℝ := ⨆ s, |deriv (fun v => (f v).row s) u|

theorem DD_nonneg {b : Bool} (f : ℝ → Term L b) (u : ℝ) : 0 ≤ DD f u :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem le_DD {b : Bool} (f : ℝ → Term L b) (u : ℝ) (s : Config L) :
    |deriv (fun v => (f v).row s) u| ≤ DD f u :=
  le_ciSup (f := fun s => |deriv (fun v => (f v).row s) u|) (Set.finite_range _).bddAbove s

theorem DD_le {b : Bool} (f : ℝ → Term L b) (u : ℝ) {a : ℝ}
    (h : ∀ s, |deriv (fun v => (f v).row s) u| ≤ a) : DD f u ≤ a := ciSup_le h

/-- the jet amplitude -/
def Jt {b : Bool} (t : ℝ) (f : ℝ → Term L b) (u : ℝ) : ℝ := amp (f u) + t * DD f u

theorem Jt_nonneg {b : Bool} {t : ℝ} (ht : 0 ≤ t) (f : ℝ → Term L b) (u : ℝ) : 0 ≤ Jt t f u :=
  add_nonneg (amp_nonneg _) (mul_nonneg ht (DD_nonneg _ _))

/-- the weighted jet amplitude -/
def jW {b : Bool} (n : Numerics) (ω : ℝ → Disorder) (o : ℤ) (t : ℝ) (u : ℝ) (f : ℝ → Term L b) : ℝ :=
  Jt t f u / wt n (ω 0) o (f 0).visit

theorem jW_nonneg {b : Bool} (n : Numerics) (hε : 0 ≤ n.ε) (ω : ℝ → Disorder) (o : ℤ) {t : ℝ} (ht : 0 ≤ t)
    (u : ℝ) (f : ℝ → Term L b) : 0 ≤ jW n ω o t u f :=
  div_nonneg (Jt_nonneg ht f u) (wt_nonneg n hε _ _ _)

theorem amp_zero' {b : Bool} (x : Term L b) (h : ∀ s, x.row s = 0) : amp x = 0 :=
  le_antisymm (amp_le x fun t => by simp [h t]) (amp_nonneg x)

theorem amp_congr {b : Bool} (x y : Term L b) (h : ∀ s, x.row s = y.row s) : amp x = amp y := by
  unfold amp; congr; funext s; rw [h]

/-- a family all of whose rows vanish has zero jet -/
theorem Jt_zero {b : Bool} {t : ℝ} {f : ℝ → Term L b} (u : ℝ) (h : ∀ v s, (f v).row s = 0) :
    Jt t f u = 0 := by
  have h1 : amp (f u) = 0 := amp_zero' _ (h u)
  have h2 : DD f u = 0 := by
    apply le_antisymm (DD_le _ _ fun s => ?_) (DD_nonneg _ _)
    have : (fun v => (f v).row s) = fun _ => (0 : ℝ) := funext fun v => h v s
    rw [this, deriv_const]; simp
  simp [Jt, h1, h2]

variable {ω : ℝ → Disorder} {o : ℤ} {μ : ℤ → Bool}

/-- a family whose weight vanishes has all rows zero and zero jet -/
theorem rows_zero_of_wt {b : Bool} (n : Numerics) (hε : 0 < n.ε) {f : ℝ → Term L b}
    (hf : Good ω o μ f) (hw : wt n (ω 0) o (f 0).visit = 0) : ∀ v s, (f v).row s = 0 := by
  intro v s
  by_contra h
  obtain ⟨i, hi, hΓ⟩ := hf.vanish v s h
  exact hΓ (wt_zero_van n hε (ω 0) o _ hw i hi)

theorem Jt_zero_of_wt {b : Bool} (n : Numerics) (hε : 0 < n.ε) {t : ℝ} {f : ℝ → Term L b}
    (hf : Good ω o μ f) (hw : wt n (ω 0) o (f 0).visit = 0) (u : ℝ) : Jt t f u = 0 :=
  Jt_zero u (rows_zero_of_wt n hε hf hw)

/-! ## scale, diagonal part, off part -/

theorem Jt_rows {b : Bool} {t : ℝ} (ht : 0 ≤ t) {x y : ℝ → Term L b} (c : ℝ)
    (hr : ∀ v s, (y v).row s = c * (x v).row s) (u : ℝ) : Jt t y u ≤ |c| * Jt t x u := by
  have h1 : amp (y u) ≤ |c| * amp (x u) :=
    amp_le _ fun s => by
      rw [hr, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_row_le_amp _ s) (abs_nonneg _)
  have h2 : DD y u ≤ |c| * DD x u := by
    apply DD_le
    intro s
    have : (fun v => (y v).row s) = fun v => c * (x v).row s := funext fun v => hr v s
    rw [this, deriv_const_mul_field', abs_mul]
    exact mul_le_mul_of_nonneg_left (le_DD _ _ s) (abs_nonneg _)
  unfold Jt
  have hE : |c| * (amp (x u) + t * DD x u) = |c| * amp (x u) + t * (|c| * DD x u) := by ring
  linarith [mul_le_mul_of_nonneg_left h2 ht]

theorem Jt_scale {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (x : ℝ → Regular L) (u : ℝ) :
    Jt t (fScale c x) u ≤ |c| * Jt t x u :=
  Jt_rows ht c (fun _ _ => rfl) u

theorem Jt_diag {t : ℝ} (ht : 0 ≤ t) {x : ℝ → Regular L} (hx : Good ω o μ x) (u : ℝ) :
    Jt t (fDiag x) u ≤ Jt t x u := by
  have := Jt_rows ht (x := x) (y := fDiag x) (if (x 0).flip = 0 then 1 else 0)
    (fun v s => by show (if (x v).flip = 0 then (1 : ℝ) else 0) * _ = _; rw [hx.flip v]) u
  refine this.trans ?_
  have h0 := Jt_nonneg ht x u
  split_ifs <;> simp [h0]

theorem Jt_off {t : ℝ} (ht : 0 ≤ t) {x : ℝ → Regular L} (hx : Good ω o μ x) (u : ℝ) :
    Jt t (fOff x) u ≤ Jt t x u := by
  have := Jt_rows ht (x := x) (y := fOff x) (if (x 0).flip = 0 then 0 else 1)
    (fun v s => by show (if (x v).flip = 0 then (0 : ℝ) else 1) * _ = _; rw [hx.flip v]) u
  refine this.trans ?_
  have h0 := Jt_nonneg ht x u
  split_ifs <;> simp [h0]

/-! ## bracket -/

theorem Jt_bracket {t : ℝ} (ht : 0 ≤ t) {g : ℝ → Generator L} {x : ℝ → Regular L}
    (hg : Good ω o μ g) (hx : Good ω o μ x) (u : ℝ) :
    Jt t (fBracket g x) u ≤ 2 * Jt t g u * Jt t x u := by
  have hA : amp (fBracket g x u) ≤ 2 * amp (g u) * amp (x u) := amp_bracket (g u) (x u)
  have hD : DD (fBracket g x) u ≤ 2 * (DD g u * amp (x u) + amp (g u) * DD x u) := by
    apply DD_le
    intro s
    have e : (fun v => (fBracket g x v).row s) = fun v =>
        (g v).row s * (x v).row (s + (g 0).flip) - (x v).row s * (g v).row (s + (x 0).flip) := by
      funext v
      show (g v).row s * (x v).row (s + (g v).flip) - (x v).row s * (g v).row (s + (x v).flip) = _
      rw [hg.flip v, hx.flip v]
    have dg (s' : Config L) : DifferentiableAt ℝ (fun v => (g v).row s') u :=
      ((hg.smooth s').differentiable (by norm_num)).differentiableAt
    have dx (s' : Config L) : DifferentiableAt ℝ (fun v => (x v).row s') u :=
      ((hx.smooth s').differentiable (by norm_num)).differentiableAt
    have hd := (((dg s).hasDerivAt.mul (dx (s + (g 0).flip)).hasDerivAt).sub
      ((dx s).hasDerivAt.mul (dg (s + (x 0).flip)).hasDerivAt))
    rw [e]
    refine le_of_eq_of_le (congrArg abs hd.deriv) ?_
    have a1 := le_DD g u s
    have a2 := le_DD x u (s + (g 0).flip)
    have a3 := le_DD x u s
    have a4 := le_DD g u (s + (x 0).flip)
    have b1 : |(g u).row s| ≤ amp (g u) := abs_row_le_amp _ s
    have b2 : |(x u).row (s + (g 0).flip)| ≤ amp (x u) := abs_row_le_amp _ _
    have b3 : |(x u).row s| ≤ amp (x u) := abs_row_le_amp _ s
    have b4 : |(g u).row (s + (x 0).flip)| ≤ amp (g u) := abs_row_le_amp _ _
    set p1 := deriv (fun v => (g v).row s) u
    set p2 := deriv (fun v => (x v).row (s + (g 0).flip)) u
    set p3 := deriv (fun v => (x v).row s) u
    set p4 := deriv (fun v => (g v).row (s + (x 0).flip)) u
    set q1 := (g u).row s
    set q2 := (x u).row (s + (g 0).flip)
    set q3 := (x u).row s
    set q4 := (g u).row (s + (x 0).flip)
    have m1 : |p1 * q2| ≤ DD g u * amp (x u) := by
      rw [abs_mul]; exact mul_le_mul a1 b2 (abs_nonneg _) (DD_nonneg _ _)
    have m2 : |q1 * p2| ≤ amp (g u) * DD x u := by
      rw [abs_mul]; exact mul_le_mul b1 a2 (abs_nonneg _) (amp_nonneg _)
    have m3 : |p3 * q4| ≤ amp (g u) * DD x u := by
      rw [abs_mul, mul_comm]; exact mul_le_mul b4 a3 (abs_nonneg _) (amp_nonneg _)
    have m4 : |q3 * p4| ≤ DD g u * amp (x u) := by
      rw [abs_mul, mul_comm]; exact mul_le_mul a4 b3 (abs_nonneg _) (DD_nonneg _ _)
    have : |p1 * q2 + q1 * p2 - (p3 * q4 + q3 * p4)| ≤
        |p1 * q2| + |q1 * p2| + (|p3 * q4| + |q3 * p4|) :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    linarith
  unfold Jt
  have g0 := DD_nonneg g u
  have x0 := DD_nonneg x u
  have hE : 2 * (amp (g u) + t * DD g u) * (amp (x u) + t * DD x u) =
      2 * amp (g u) * amp (x u) + t * (2 * (DD g u * amp (x u) + amp (g u) * DD x u)) +
      2 * (t * t * (DD g u * DD x u)) := by ring
  linarith [mul_le_mul_of_nonneg_left hD ht, mul_nonneg (mul_nonneg ht ht) (mul_nonneg g0 x0)]

theorem jW_bracket {n : Numerics} (hε : 0 < n.ε) {t : ℝ} (ht : 0 ≤ t) {g : ℝ → Generator L}
    {x : ℝ → Regular L} (hg : Good ω o μ g) (hx : Good ω o μ x) (u : ℝ) :
    jW n ω o t u (fBracket g x) ≤ 2 * Jt t g u * jW n ω o t u x := by
  have mono : wt n (ω 0) o (x 0).visit ≤ wt n (ω 0) o (fBracket g x 0).visit :=
    wt_mono n hε.le (ω 0) o (Ival.right_le_hull (g 0).visit (x 0).visit)
  have hb := Jt_bracket ht hg hx u
  have b0 := Jt_nonneg ht (fBracket g x) u
  rcases (wt_nonneg n hε.le (ω 0) o (x 0).visit).lt_or_eq with hp | hz
  · unfold jW
    calc Jt t (fBracket g x) u / wt n (ω 0) o (fBracket g x 0).visit
        ≤ Jt t (fBracket g x) u / wt n (ω 0) o (x 0).visit :=
          div_le_div_of_nonneg_left b0 hp mono
      _ ≤ (2 * Jt t g u * Jt t x u) / wt n (ω 0) o (x 0).visit :=
          div_le_div_of_nonneg_right hb hp.le
      _ = 2 * Jt t g u * (Jt t x u / wt n (ω 0) o (x 0).visit) := by rw [mul_div_assoc]
  · have h0 := Jt_zero_of_wt (t := t) n hε hx hz.symm u
    have : Jt t (fBracket g x) u ≤ 0 := by rw [h0] at hb; simpa using hb
    have e : jW n ω o t u x = 0 := by unfold jW; rw [← hz, div_zero]
    rw [e, mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg this (wt_nonneg n hε.le _ _ _)

/-! ## leaf -/

theorem jW_leaf {n : Numerics} (hε : 0 < n.ε) {t : ℝ} (hω : Line ω) (γ : ℝ) (i : Fin L) (u : ℝ) :
    jW n ω o t u (fun v => leaf γ (ω v) o i) ≤ |γ| / n.ε ^ n.κpre := by
  have hrow : ∀ v s, (leaf γ (ω v) o i).row s = (leaf γ (ω 0) o i).row s := fun v s => by
    show γ * transverse (ω v) (o + i.val) = γ * transverse (ω 0) (o + i.val)
    rw [hω.tr]
  have hD : DD (fun v => leaf γ (ω v) o i) u = 0 := by
    apply le_antisymm (DD_le _ _ fun s => ?_) (DD_nonneg _ _)
    have : (fun v => (leaf γ (ω v) o i).row s) = fun _ => (leaf γ (ω 0) o i).row s :=
      funext fun v => hrow v s
    rw [this, deriv_const]; simp
  have hA : amp (leaf γ (ω u) o i) = amp (leaf γ (ω 0) o i) := amp_congr _ _ (hrow u)
  have := ampW_leaf n hε γ (ω 0) o i
  unfold jW Jt
  rw [hD, hA, mul_zero, add_zero]
  exact this

end QPDerJet
