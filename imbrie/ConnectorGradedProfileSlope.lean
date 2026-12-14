import imbrie.ConnectorGradedProfile
import imbrie.ConnectorGradedSlope
import imbrie.ConnectorGradedCountSharper

/-! # Field slopes of the profile surrogate at every sample

This is `Surrogate.run_field_slope` (`ConnectorGradedSurrogateSlope.lean`) for `psnap`,
with floor base `η j` and cap `A j` at rotation `j`, and the count constant
`CountSharper.sharperBase`.

**Result** (`prun_field_slope`). Fix `σ` with

* `3422552064 · A j / η_j^8 ≤ σ` for every rotation `j < k`
  (`3422552064 = 192 · pshellCost`; the old `slopeRate ε κ α` is this with
  `A = ε^α`, `η = ε^κ`),
* `7 · sharperBase · σ ≤ 1/2`, `0 ≤ σ`,

and assume `0 < η j ≤ 1`, `0 < A j`, `A` nondecreasing, `|γ| ≤ 6·A 0`,
`|transverse| ≤ 1`. Then every row and atom of `psnap … k`, as a function of one
longitudinal field, has a derivative at every value bounded by `σ^degree`.
No pass event; nothing depends on `k, L, N, o, y` except through these hypotheses.

**How the single `σ` survives.** At rotation `j` the step is the old one with
`u = 3·A j` (shell values, `pshell_value`), `θ = 2u = 6·A j` (seed values),
`Q = 2·η_j^(-4)` (one differentiated floored shell, `pcapped_shell_slope`).
`key_closure` needs `8·shellCost·Q²·θ ≤ σ`, which is the per-rotation hypothesis, and seed
values `≤ (6·A j)^degree`. The seeds of rotation `j` are rows of `psnap j`, created at
rotations `i < j` with caps `A i`: `prows_value` bounds them by `(6·A j)^degree` exactly
when `6·A i ≤ 6·A j` for `i < j` and `|γ| ≤ 6·A j`. This is where monotone caps enter.
The slope bound of the earlier rows (`σ^degree`) and the count step
(`7·sharperBase·σ ≤ 1/2`) do not see the rotation. No relation between the `η j` of
different rotations is used.
-/

noncomputable section
open MBL Finset Filter
namespace ImbrieModel.GraphRotation.ConnectorGraded.Prof
open ImbrieModel.GraphRotation.ConnectorGraded.Positive
open ImbrieModel.GraphRotation.ConnectorGraded.Count
open ImbrieModel.GraphRotation.ConnectorGraded.CountSharper
  (sharperBase one_le_sharperBase liveAtom_reading_card_sharper)
open Slope Bounds GraphFloorResponse GraphPhysicalClasses
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-- A value bound and a slope bound with a common scale `B`. -/
structure PJet (x B : ℝ) (f : ℝ → ℝ) (M : ℝ) : Prop where
  value : |f x| ≤ M
  slope : ∃ v, HasDerivAt f v x ∧ |v| ≤ B * M

theorem PJet.mono {x B M P : ℝ} {f : ℝ → ℝ} (a : PJet x B f M)
    (h : M ≤ P) (hB : 0 ≤ B) : PJet x B f P := by
  obtain ⟨v,hv,bv⟩ := a.slope
  exact ⟨a.value.trans h, v, hv, bv.trans (mul_le_mul_of_nonneg_left h hB)⟩

theorem PJet.mul {x B M P : ℝ} {f g : ℝ → ℝ} (a : PJet x B f M)
    (b : PJet x B g P) (hB : 0 ≤ B) : PJet x B (fun z => f z * g z) (2*M*P) := by
  have M0 := (abs_nonneg _).trans a.value
  have P0 := (abs_nonneg _).trans b.value
  obtain ⟨v,hv,bv⟩ := a.slope
  obtain ⟨w,hw,bw⟩ := b.slope
  have prod := mul_le_mul a.value b.value (abs_nonneg _) M0
  refine ⟨by rw [abs_mul]; linarith [mul_nonneg M0 P0], _, hv.fun_mul hw, ?_⟩
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul]
  nlinarith [mul_le_mul bv b.value (abs_nonneg _) (mul_nonneg hB M0),
    mul_le_mul a.value bw (abs_nonneg _) M0]

theorem PJet.neg {x B M : ℝ} {f : ℝ → ℝ} (a : PJet x B f M) :
    PJet x B (fun z => -f z) M := by
  obtain ⟨v,hv,bv⟩ := a.slope
  exact ⟨by simpa using a.value, -v, hv.neg, by simpa using bv⟩

section Coefficient
variable {C : Type} [Fintype C] (e : ℝ → C → Config L → ℝ) (e' : C → Config L → ℝ)
    (x : ℝ) (he : ∀ c s, HasDerivAt (fun z => e z c s) (e' c s) x)
    (a t : Config L) (l₀ r₀ : ℕ) (d : C → ℕ)

include he

theorem pcoefficient_jet {σ r Δ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hΔ : 0 ≤ Δ)
    (hV : ConBound (e x) a t l₀ r₀ d σ) (hT : ConBound e' a t l₀ r₀ d σ)
    (hdw : ∀ l R, l ≤ l₀ → r₀ ≤ R → |dw e' a t l R| ≤ Δ)
    {n : ℕ} (idx : ShellIdx C l₀ n) :
    PJet x (1 + Δ/r) (fun z => coefWith (floorInv r) (e z) a l₀ r₀ t idx)
      (4096 * (2/r)^3 * σ ^ idx.conDeg d) := by
  let B := 1 + Δ/r
  let b := 2/r
  have B1 : 1 ≤ B := by dsimp [B]; linarith [div_nonneg hΔ hr.le]
  have B0 : 0 ≤ B := by linarith
  have b1 : 1 ≤ b := (le_div_iff₀ hr).mpr (by linarith)
  have I (l R : ℕ) (hl : l ≤ l₀) (hR : r₀ ≤ R) :
      PJet x B (fun z => floorInv r (dw (e z) a t l R)) b := by
    let v := dw (e x) a t l R
    have hv := ((floorInv_smooth r).differentiable (by norm_num) v).hasDerivAt.comp x
      (dw_hasDerivAt e e' x he a t l R)
    refine ⟨(floorInv_bounds hr v).1, _, hv, ?_⟩
    rw [abs_mul]
    have h := mul_le_mul (floorInv_bounds hr v).2 (hdw l R hl hR)
      (abs_nonneg _) (by positivity)
    refine h.trans ?_
    dsimp [B,b]
    field_simp
    nlinarith
  have mk {f : ℝ → ℝ} {v M : ℝ} (hv : HasDerivAt f v x) (vf : |f x| ≤ M) (sv : |v| ≤ M) :
      PJet x B f M := ⟨vf, v, hv, sv.trans (le_mul_of_one_le_left ((abs_nonneg _).trans vf) B1)⟩
  have left (Y : C) (l R : ℕ) (hl : l+1 ≤ l₀) (hR : r₀ ≤ R) :=
    mk (lch_hasDerivAt e e' x he a t Y l R) (((hV Y l R hR).1 hl).1)
      (((hT Y l R hR).1 hl).1)
  have right (Y : C) (l R : ℕ) (hl : l ≤ l₀) (hR : r₀ ≤ R) :=
    mk (rch_hasDerivAt e e' x he a t Y l R) ((hV Y l R hR).2 hl) ((hT Y l R hR).2 hl)
  have bridge (Y : C) (l R : ℕ) (hl : l+1 ≤ l₀) (hR : r₀ ≤ R) :=
    mk ((rch_hasDerivAt e e' x he a t Y l R).fun_sub (rch_hasDerivAt e e' x he a t Y (l+1) R))
      (((hV Y l R hR).1 hl).2) (((hT Y l R hR).1 hl).2)
  have b3 : b ≤ b^3 := by simpa using pow_le_pow_right₀ b1 (show 1 ≤ 3 by decide)
  have b2 : b^2 ≤ b^3 := pow_le_pow_right₀ b1 (by decide)
  have b0 : 0 ≤ b := by linarith
  rcases idx with _ | ⟨u,Y⟩ | ⟨v,Y⟩ | ⟨u,v,Y⟩ | ⟨u,v,Y,Z⟩ | ⟨u,v,Y,Z⟩
  · apply (I l₀ r₀ le_rfl le_rfl).mono _ B0
    simp only [ShellIdx.conDeg,pow_zero,mul_one,← show b = 2/r from rfl]
    linarith
  · have hu := u.isLt
    apply ((((left Y u.val r₀ (by omega) le_rfl).neg.mul (I _ _ (by omega) le_rfl) B0).mul
      (I _ _ (by omega) le_rfl) B0)).mono _ B0
    simp only [ShellIdx.conDeg, ← show b = 2/r from rfl]
    have nn := (abs_nonneg _).trans (left Y u.val r₀ (by omega) le_rfl).value
    nlinarith [mul_nonneg (show 0 ≤ σ ^ d Y by linarith) (sub_nonneg.mpr b2),
      mul_nonneg (show 0 ≤ σ ^ d Y by linarith) (pow_nonneg b0 3)]
  · apply ((((right Y l₀ (r₀+v.val) le_rfl (by omega)).neg.mul
      (I _ _ le_rfl (by omega)) B0).mul (I _ _ le_rfl (by omega)) B0)).mono _ B0
    simp only [ShellIdx.conDeg, ← show b = 2/r from rfl]
    have nn := (abs_nonneg _).trans (right Y l₀ (r₀+v.val) le_rfl (by omega)).value
    nlinarith [mul_nonneg (show 0 ≤ σ ^ d Y by linarith) (sub_nonneg.mpr b2),
      mul_nonneg (show 0 ≤ σ ^ d Y by linarith) (pow_nonneg b0 3)]
  · have hu := u.isLt
    apply ((((bridge Y u.val (r₀+v.val) (by omega) (by omega)).neg.mul
      (I _ _ (by omega) (by omega)) B0).mul (I _ _ (by omega) (by omega)) B0)).mono _ B0
    simp only [ShellIdx.conDeg, ← show b = 2/r from rfl]
    have nn := (abs_nonneg _).trans (bridge Y u.val (r₀+v.val) (by omega) (by omega)).value
    nlinarith [mul_nonneg (show 0 ≤ σ ^ d Y by linarith) (sub_nonneg.mpr b2),
      mul_nonneg (show 0 ≤ σ ^ d Y by linarith) (pow_nonneg b0 3)]
  all_goals
    have hu := u.isLt
    apply (((((left Y _ _ (by omega) (by omega)).mul (right Z _ _ (by omega) (by omega)) B0).mul
      (I _ _ (by omega) (by omega)) B0).mul (I _ _ (by omega) (by omega)) B0).mul
        (I _ _ (by omega) (by omega)) B0 |>.mono _ B0)
    simp only [ShellIdx.conDeg,pow_add,← show b = 2/r from rfl]
    have nY := (abs_nonneg _).trans (left Y u.val r₀ (by omega) le_rfl).value
    have nZ := (abs_nonneg _).trans (right Z l₀ r₀ le_rfl le_rfl).value
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ σ ^ d Y by linarith)
      (show 0 ≤ σ ^ d Z by linarith)) (pow_nonneg b0 3)]

end Coefficient

/-- The numerical cost of one differentiated shell (as `shellCost` of
`ConnectorGradedSurrogateSlope.lean`, which is private there). -/
def pshellCost : ℝ := 4 * 4096 * 64 * 17

theorem pshellCost_eq : 192 * pshellCost = 3422552064 := by norm_num [pshellCost]

/-- One differentiated floored and capped shell with floor base `η` and cap `A`. -/
theorem pcapped_shell_slope {F : CFamily L} (X : ℝ → CState F N)
    (e' : Con F → Config L → ℝ) (x : ℝ) (hi : ℕ) (q : (shells F hi).Label) (t : Config L)
    {η A σ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hA : 0 < A) (hσ : 0 ≤ σ)
    (hE : ∀ c s, HasDerivAt (fun z => (X z).con c s) (e' c s) x)
    {v : ℝ} (hv : HasDerivAt (fun z => (X z).rows q.1.val t) v x)
    (bv : |v| ≤ σ ^ F.degree q.1.val) (bn : |(X x).rows q.1.val t| ≤ σ ^ F.degree q.1.val)
    (hV : ConBound (X x).con (F.flip q.1.val) t (F.left q.1.val) (F.right q.1.val) (conDeg F) σ)
    (hT : ConBound e' (F.flip q.1.val) t (F.left q.1.val) (F.right q.1.val) (conDeg F) σ)
    (hdw : ∀ l r, l ≤ F.left q.1.val → F.right q.1.val ≤ r →
      |dw e' (F.flip q.1.val) t l r| ≤ 8 * 2 ^ F.degree q.1.val) :
    ∃ g', HasDerivAt (fun z => pcappedShell η A F hi (X z) q t) g' x ∧
      |g'| ≤ (pshellCost * (2 * (η⁻¹)^4)^hi) * σ ^ (shells F hi).degree q := by
  let m := F.degree q.1.val
  let f := η^m
  let r := f/2
  let Δ := 8 * (2:ℝ)^m
  have f0 : 0 < f := pow_pos hη _
  have f1 : f ≤ 1 := pow_le_one₀ hη.le hη1
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hΔ : 0 ≤ Δ := by positivity
  have B1 : 1 ≤ 1 + Δ/r := by linarith [div_nonneg hΔ hr.le]
  have c := pcoefficient_jet (fun z => (X z).con) e' x hE _ t _ _ _ hr hr1 hΔ hV hT hdw q.2
  have n : PJet x (1+Δ/r) (fun z => (X z).rows q.1.val t) (σ^m) :=
    ⟨bn, v, hv, bv.trans (le_mul_of_one_le_left (pow_nonneg hσ _) B1)⟩
  obtain ⟨w,hw,bw⟩ := (n.mul c (by linarith)).slope
  let s := A ^ (shells F hi).degree q
  have hs : 0 < s := pow_pos hA _
  have hc := ((cap_smooth s).differentiable (by norm_num) _).hasDerivAt.comp x hw
  refine ⟨_, hc, ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (cap_bounds hs _).2 bw (abs_nonneg _) (by norm_num)).trans ?_
  have tt : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have fac : 1 + Δ/r ≤ 17 * 2^m / f := by
    dsimp [Δ,r]
    field_simp
    nlinarith
  let Q := 2 * (η⁻¹)^4
  have Q1 : 1 ≤ Q := by
    have := one_le_pow₀ (n := 4) ((one_le_inv₀ hη).mpr hη1)
    dsimp [Q]; linarith
  have eq : 2 * (17 * 2^m / f * (2 * σ^m *
        (4096 * (2/r)^3 * σ^q.2.conDeg (conDeg F)))) =
      (pshellCost * Q^m) * σ^(shells F hi).degree q := by
    change _ = (pshellCost * Q^m) * σ^(m + q.2.conDeg (conDeg F))
    rw [pow_add]
    simp only [Q, pshellCost, r, f, mul_pow, ← pow_mul, inv_pow]
    field_simp
    ring
  refine le_trans ?_ (eq.le.trans ?_)
  · gcongr
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ Q1 q.1.property.1.le) (by norm_num [pshellCost])) (pow_nonneg hσ _)

section Run
variable {η A : ℕ → ℝ} {γ : ℝ} (ω : Disorder) (o y : ℤ) (L N k : ℕ) (x : ℝ)

/-- The profile surrogate as a function of the longitudinal field at `y`. -/
abbrev pfiber (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o y : ℤ) (L N k : ℕ) (z : ℝ) :=
  psnap η A γ (Slope.setField ω y z) o L N k

/-- The slope of a window divisor against the bare slope, with the count `7·sharperBase`. -/
theorem pgap_remainder_slope (hA : ∀ j, 0 < A j) {Atm : Rows (cfamily L N k).atoms} {σ : ℝ}
    (hAt : ∀ Y s, HasDerivAt (fun z => (pfiber η A γ ω o y L N k z).atomRows Y s) (Atm Y s) x)
    (bA : ∀ Y s, |Atm Y s| ≤ σ ^ (cfamily L N k).atoms.degree Y)
    (hσ : 0 ≤ σ) (small : 7 * sharperBase * σ ≤ 1/2) (a t : Config L) (l r : ℕ) :
    |dw (conSlope (cfamily L N k) (bareSlope o y) Atm) a t l r -
      gap (bareSlope o y) a (reset l r t)| ≤ 4 * (maskSites a).card * (7 * sharperBase * σ) := by
  refine dw_slope_le _ _ _ _ _ _ _ ?_ bA (atoms_pos L N k) hσ
    (by have := one_le_sharperBase; linarith) small ?_
  · intro Y s t agree
    have eq : (fun z => (pfiber η A γ ω o y L N k z).atomRows Y s) =
        fun z => (pfiber η A γ ω o y L N k z).atomRows Y t := funext fun z =>
      (psnap_good hA γ (setField ω y z) o L N k (η := η)).atomReads Y s t agree
    exact (hAt Y s).unique (eq.symm ▸ hAt Y t)
  · intro d j
    refine le_trans ?_ (liveAtom_reading_card_sharper L N k d j.val)
    exact_mod_cast card_le_card fun Y hY => by
      obtain ⟨hd, ⟨s, hs⟩, hl, hr⟩ := (mem_filter.mp hY).2
      refine mem_filter.mpr ⟨mem_univ _, hd, ?_, hl, hr⟩
      by_contra dead
      have eq : (fun z => (pfiber η A γ ω o y L N k z).atomRows Y s) = fun _ => 0 := by
        funext z
        by_contra ne
        exact dead ((psnap_live hA γ (setField ω y z) o L N k (η := η)).2 Y ⟨s,ne⟩)
      exact hs ((hAt Y s).unique (eq.symm ▸ hasDerivAt_const x (0:ℝ)))

/-- **Field slopes of the profile surrogate, at every sample.** With per-rotation floor
bases `0 < η j ≤ 1`, positive nondecreasing caps `A j`, `|γ| ≤ 6·A 0`, and one `σ ≥ 0`
with `3422552064·A j/η_j^8 ≤ σ` for all `j < k` and `7·sharperBase·σ ≤ 1/2`: every row and
every atom of `psnap … k` has, as a function of the field at `y`, a derivative at every
value bounded by `σ^degree`. -/
theorem prun_field_slope (hη : ∀ j, 0 < η j) (hη1 : ∀ j, η j ≤ 1) (hA : ∀ j, 0 < A j)
    (hAm : Monotone A) (hγ : |γ| ≤ 2 * (3 * A 0)) (hω : ∀ z, |transverse ω z| ≤ 1)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ j < k, 3422552064 * A j / η j ^ 8 ≤ σ)
    (small : 7 * sharperBase * σ ≤ 1/2) :
    (∀ (i : (cfamily L N k).Label) (s : Config L), ∃ v,
      HasDerivAt (fun z => (pfiber η A γ ω o y L N k z).rows i s) v x ∧
      |v| ≤ σ ^ (cfamily L N k).degree i) ∧
    (∀ (Y : (cfamily L N k).atoms.Label) (s : Config L), ∃ v,
      HasDerivAt (fun z => (pfiber η A γ ω o y L N k z).atomRows Y s) v x ∧
      |v| ≤ σ ^ (cfamily L N k).atoms.degree Y) := by
  have K1 : 1 ≤ pshellCost := by norm_num [pshellCost]
  induction k with
  | zero =>
    refine ⟨fun i s => ⟨0, hasDerivAt_const x (γ * transverse ω (o + ((i : Fin L).val : ℤ))),
      ?_⟩, fun Y _ => Empty.elim Y⟩
    rw [abs_zero]
    exact pow_nonneg hσ0 _
  | succ k ih =>
    obtain ⟨ihr, iha⟩ := ih (fun j hj => hσ j (by omega))
    let F := cfamily L N k
    let X := pfiber η A γ ω o y L N k
    let hi := cut (k+1)
    let u := 3 * A k
    let Q := 2 * ((η k)⁻¹)^4
    have u0 : 0 ≤ u := by have := hA k; dsimp [u]; positivity
    have ηk := hη k
    have Q1 : 1 ≤ Q := by
      have := one_le_pow₀ (n := 4) ((one_le_inv₀ ηk).mpr (hη1 k))
      dsimp [Q]; linarith
    have rate : 8 * pshellCost * Q^2 * (2*u) ≤ σ := by
      refine le_of_eq_of_le ?_ (hσ k (by omega))
      simp only [Q, u, pshellCost]
      field_simp
      ring
    have base : 8 * (2*u) ≤ σ := by
      have kq := one_le_mul_of_one_le_of_one_le K1 (one_le_pow₀ (n := 2) Q1)
      nlinarith [mul_nonneg (sub_nonneg.mpr kq) u0]
    choose R hR bR using ihr
    choose Atm hAt bA using iha
    let E := conSlope F (bareSlope o y) Atm
    have hG := psnap_good hA γ (setField ω y x) o L N k (η := η)
    have hE : ∀ c s, HasDerivAt (fun z => (X z).con c s) (E c s) x := by
      rintro (_ | Y) s
      · exact (bare_hasDerivAt ω o y s x).congr_of_eventuallyEq (Eventually.of_forall fun z =>
          congrFun (psnap_good hA γ (setField ω y z) o L N k (η := η)).bare s)
      · exact hAt Y s
    -- seed values: the caps of the earlier rotations are at most `A k`
    have vals := prows_value (η := η) (A := A) (θ := 2*u) (setField ω y x) o L N
      (hγ.trans (by have := hAm (Nat.zero_le k); dsimp [u]; linarith)) (fun z => hω z) k
      (fun j hj => by have := hAm hj.le; dsimp [u]; linarith) (fun j _ => hA j)
    have vr := vals.1
    have va := vals.2
    have sa (n : ℕ) : (2*u)^n ≤ σ^n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have shellS (q : (shells F hi).Label) (t : Config L) : ∃ v,
        HasDerivAt (fun z => pcappedShell (η k) (A k) F hi (X z) q t) v x ∧
        |v| ≤ (pshellCost * Q^hi) * σ^(shells F hi).degree q := by
      by_cases live : Live L N k q.1.val
      · apply pcapped_shell_slope X E x hi q t ηk (hη1 k) (hA k) hσ0 hE (hR _ _) (bR _ _)
          ((vr _ _).trans (sa _)) (conBound_good hG _ t (fun Y s => (va Y s).trans (sa _)))
        · apply conBound_of_rows
          rintro (_ | Y) s
          · simpa [E,conSlope,conDeg] using (bareSlope_le (L := L) o y s)
          · exact bA Y s
        · intro l r _ _
          have span := live_span L N k q.1.val live
          have card := (card_le_card ((sub_pad _ 1).trans (hG.buffer q.1.val))).trans
            (seg_card_le _ _)
          have mc : ((maskSites (F.flip q.1.val)).card : ℝ) ≤ 3 * (F.degree q.1.val : ℝ) := by
            exact_mod_cast (show (maskSites (F.flip q.1.val)).card ≤ 3 * F.degree q.1.val by
              dsimp [F] at *; omega)
          have rem := pgap_remainder_slope ω o y L N k x hA hAt bA hσ0 small
            (F.flip q.1.val) t l r
          let g := gap (bareSlope o y) (F.flip q.1.val) (reset l r t)
          have g2 : |g| ≤ 2 := by
            unfold g gap
            have h1 := bareSlope_le o y (reset l r t)
            have h2 := bareSlope_le o y (reset l r t + F.flip q.1.val)
            exact (abs_sub _ _).trans (by linarith)
          have tri := abs_sub_abs_le_abs_sub (dw E (F.flip q.1.val) t l r) g
          have m2 : (F.degree q.1.val : ℝ) ≤ (2:ℝ)^F.degree q.1.val :=
            by exact_mod_cast (Nat.lt_two_pow_self).le
          have t1 := one_le_pow₀ (n := F.degree q.1.val) (by norm_num : (1:ℝ) ≤ 2)
          change |dw E (F.flip q.1.val) t l r - g| ≤ _ at rem
          nlinarith [mul_le_mul_of_nonneg_left small
            (show 0 ≤ 4*((maskSites (F.flip q.1.val)).card : ℝ) by positivity)]
      · have zero (z : ℝ) : (X z).rows q.1.val t = 0 := by
          by_contra ne
          exact live ((psnap_live hA γ (setField ω y z) o L N k (η := η)).1 _ ⟨t,ne⟩)
        refine ⟨0, (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun z => ?_), ?_⟩
        · simp only [pcappedShell,zero,zero_mul]
          exact cap_eq (pow_pos (hA k) _) (by rw [abs_zero]; exact (pow_pos (hA k) _).le)
        · rw [abs_zero]
          have : 0 ≤ Q := by linarith
          have : 0 ≤ pshellCost := by linarith
          positivity
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨j,c⟩) s
      · exact ⟨_, hR i.val s, bR i.val s⟩
      · choose V hV bV using shellS
        have hd := fun q => (cut_pos k).trans (shells_lower F _ hi (clower L N k) q)
        obtain ⟨v,hv,bv⟩ := layer_slope (shells F hi) F.toFamily
          (fun z => pcappedShell (η k) (A k) F hi (X z)) V (fun z => (X z).rows) R
          (fun i => weight (accepted F.toFamily hi i) (j.val+1))
          (fun i => (2*u)^F.degree i) (fun i => σ^F.degree i) x (u := u) (σ := σ)
          (Λ := pshellCost * Q^hi) u0 (by linarith)
          (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) hd hV
          (fun q t => pshell_value (hA k) hi (X x) q t (hd q)) bV hR vr bR (j.val+1)
          (fun i => weight_le _ _) c s
        exact ⟨v,hv,key_closure u0 rfl K1 Q1 rate ((cut_pos k).trans (clower L N k _))
          (grade_pos _ _ hd _ c) ((cut_double k).trans (Nat.mul_le_mul_left 2 (clower L N k _)))
          bv⟩
    · rintro (Y | i) s
      · exact ⟨_, hAt Y s, bA Y s⟩
      · exact ⟨_, hR i.val s, bR i.val s⟩

end Run

/-! ## Witness -/

/-- **The hypotheses of `prun_field_slope` are satisfiable, with non-constant profiles.**
Floor bases `η j = 1/2`, caps `A j = a·(1 + j/(j+1))` nondecreasing (between `a` and
`2a`), `σ = 1/(14·sharperBase)` and `a = σ/(2·3422552064·2^8)`, any `γ` with `|γ| ≤ 6a`. -/
theorem prun_field_slope_witness :
    let σ : ℝ := 1 / (14 * sharperBase)
    let a : ℝ := σ / (2 * 3422552064 * 2 ^ 8)
    let η : ℕ → ℝ := fun _ => 1/2
    let A : ℕ → ℝ := fun j => a * (1 + (j : ℝ) / (j + 1))
    (∀ j, 0 < η j) ∧ (∀ j, η j ≤ 1) ∧ (∀ j, 0 < A j) ∧ Monotone A ∧ 0 ≤ σ ∧
      (∀ j, 3422552064 * A j / η j ^ 8 ≤ σ) ∧ 7 * sharperBase * σ ≤ 1/2 := by
  intro σ a η A
  have S1 := one_le_sharperBase
  have σ0 : 0 < σ := by dsimp [σ]; positivity
  have a0 : 0 < a := by dsimp [a]; positivity
  have frac (j : ℕ) : 0 ≤ (j : ℝ) / (j + 1) ∧ (j : ℝ) / (j + 1) ≤ 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  refine ⟨fun _ => by norm_num, fun _ => by norm_num [η], fun j => ?_, ?_, σ0.le, fun j => ?_, ?_⟩
  · have := (frac j).1
    dsimp [A]; positivity
  · intro i j hij
    have hi : (0:ℝ) < (i:ℝ) + 1 := by positivity
    have hj : (0:ℝ) < (j:ℝ) + 1 := by positivity
    have hf : (i:ℝ) / (i + 1) ≤ (j:ℝ) / (j + 1) := by
      rw [div_le_div_iff₀ hi hj]
      have : (i:ℝ) ≤ j := by exact_mod_cast hij
      nlinarith
    dsimp [A]
    nlinarith
  · have hA2 : A j ≤ 2 * a := by
      have := (frac j).2
      dsimp [A]; nlinarith
    dsimp [η]
    rw [div_le_iff₀ (by norm_num)]
    have e : 3422552064 * (2 * a) = σ * (1/2)^8 := by
      dsimp [a]; field_simp
    nlinarith
  · dsimp [σ]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith

end ImbrieModel.GraphRotation.ConnectorGraded.Prof
