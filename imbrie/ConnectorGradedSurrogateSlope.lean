import imbrie.ConnectorGradedSurrogate
import imbrie.ConnectorGradedSlope
import imbrie.ConnectorGradedCountSharper

/-! # Field derivatives of capped connector shells and snapshots -/
noncomputable section
open MBL Finset Filter
namespace ImbrieModel.GraphRotation.ConnectorGraded.Surrogate
open ImbrieModel.GraphRotation.ConnectorGraded.Positive
open ImbrieModel.GraphRotation.ConnectorGraded.Count
open ImbrieModel.GraphRotation.ConnectorGraded.CountSharper (sharperBase one_le_sharperBase liveAtom_reading_card_sharper)
open Slope Bounds GraphFloorResponse GraphPhysicalClasses
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-- The scale B is shared by all factors. A product pays for one differentiated
factor, even if three floored reciprocals occur in the shell. -/
private structure Jet (x B : ℝ) (f : ℝ → ℝ) (M : ℝ) : Prop where
  value : |f x| ≤ M
  slope : ∃ v, HasDerivAt f v x ∧ |v| ≤ B * M

private theorem Jet.mono {x B M P : ℝ} {f : ℝ → ℝ} (a : Jet x B f M)
    (h : M ≤ P) (hB : 0 ≤ B) : Jet x B f P :=
  by
    obtain ⟨v,hv,bv⟩ := a.slope
    exact ⟨a.value.trans h, v, hv, bv.trans (mul_le_mul_of_nonneg_left h hB)⟩

private theorem Jet.mul {x B M P : ℝ} {f g : ℝ → ℝ} (a : Jet x B f M)
    (b : Jet x B g P) (hB : 0 ≤ B) : Jet x B (fun z => f z * g z) (2*M*P) := by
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

private theorem Jet.neg {x B M : ℝ} {f : ℝ → ℝ} (a : Jet x B f M) :
    Jet x B (fun z => -f z) M := by
  obtain ⟨v,hv,bv⟩ := a.slope
  exact ⟨by simpa using a.value, -v, hv.neg, by simpa using bv⟩

section Coefficient
variable {C : Type} [Fintype C] (e : ℝ → C → Config L → ℝ) (e' : C → Config L → ℝ)
    (x : ℝ) (he : ∀ c s, HasDerivAt (fun z => e z c s) (e' c s) x)
    (a t : Config L) (l₀ r₀ : ℕ) (d : C → ℕ)

include he

private theorem coefficient_jet {σ r Δ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hΔ : 0 ≤ Δ)
    (hV : ConBound (e x) a t l₀ r₀ d σ) (hT : ConBound e' a t l₀ r₀ d σ)
    (hdw : ∀ l R, l ≤ l₀ → r₀ ≤ R → |dw e' a t l R| ≤ Δ)
    {n : ℕ} (idx : ShellIdx C l₀ n) :
    Jet x (1 + Δ/r) (fun z => coefWith (floorInv r) (e z) a l₀ r₀ t idx)
      (4096 * (2/r)^3 * σ ^ idx.conDeg d) := by
  let B := 1 + Δ/r
  let b := 2/r
  have B1 : 1 ≤ B := by dsimp [B]; linarith [div_nonneg hΔ hr.le]
  have B0 : 0 ≤ B := by linarith
  have b1 : 1 ≤ b := (le_div_iff₀ hr).mpr (by linarith)
  have I (l R : ℕ) (hl : l ≤ l₀) (hR : r₀ ≤ R) :
      Jet x B (fun z => floorInv r (dw (e z) a t l R)) b := by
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
      Jet x B f M := ⟨vf, v, hv, sv.trans (le_mul_of_one_le_left ((abs_nonneg _).trans vf) B1)⟩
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

/-- The numerical cost of one differentiated shell, before its seed pays the
floor loss. The degree-dependent factor is (2 φ⁻⁴)^m. -/
private def shellCost : ℝ := 4 * 4096 * 64 * 17

private theorem capped_shell_slope {F : CFamily L} (X : ℝ → CState F N)
    (e' : Con F → Config L → ℝ) (x : ℝ) (hi : ℕ) (q : (shells F hi).Label) (t : Config L)
    {ε κ α σ : ℝ} (he : 0 < ε) (hφ : ε ^ κ ≤ 1) (hσ : 0 ≤ σ)
    (hE : ∀ c s, HasDerivAt (fun z => (X z).con c s) (e' c s) x)
    {v : ℝ} (hv : HasDerivAt (fun z => (X z).rows q.1.val t) v x)
    (bv : |v| ≤ σ ^ F.degree q.1.val) (bn : |(X x).rows q.1.val t| ≤ σ ^ F.degree q.1.val)
    (hV : ConBound (X x).con (F.flip q.1.val) t (F.left q.1.val) (F.right q.1.val) (conDeg F) σ)
    (hT : ConBound e' (F.flip q.1.val) t (F.left q.1.val) (F.right q.1.val) (conDeg F) σ)
    (hdw : ∀ l r, l ≤ F.left q.1.val → F.right q.1.val ≤ r →
      |dw e' (F.flip q.1.val) t l r| ≤ 8 * 2 ^ F.degree q.1.val) :
    ∃ g', HasDerivAt (fun z => cappedShell ε κ α F hi (X z) q t) g' x ∧
      |g'| ≤ (shellCost * (2 * ((ε ^ κ)⁻¹)^4)^hi) * σ ^ (shells F hi).degree q := by
  let m := F.degree q.1.val
  let f := (ε ^ κ)^m
  let r := f/2
  let Δ := 8 * (2:ℝ)^m
  have f0 : 0 < f := pow_pos (Real.rpow_pos_of_pos he _) _
  have f1 : f ≤ 1 := pow_le_one₀ (Real.rpow_nonneg he.le _) hφ
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hΔ : 0 ≤ Δ := by positivity
  have B1 : 1 ≤ 1 + Δ/r := by linarith [div_nonneg hΔ hr.le]
  have c := coefficient_jet (fun z => (X z).con) e' x hE _ t _ _ _ hr hr1 hΔ hV hT hdw q.2
  have n : Jet x (1+Δ/r) (fun z => (X z).rows q.1.val t) (σ^m) :=
    ⟨bn, v, hv, bv.trans (le_mul_of_one_le_left (pow_nonneg hσ _) B1)⟩
  obtain ⟨w,hw,bw⟩ := (n.mul c (by linarith)).slope
  let s := (ε ^ α) ^ (shells F hi).degree q
  have hs : 0 < s := pow_pos (Real.rpow_pos_of_pos he _) _
  have hc := ((cap_smooth s).differentiable (by norm_num) _).hasDerivAt.comp x hw
  refine ⟨_, hc, ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (cap_bounds hs _).2 bw (abs_nonneg _) (by norm_num)).trans ?_
  have tt : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have fac : 1 + Δ/r ≤ 17 * 2^m / f := by
    dsimp [Δ,r]
    field_simp
    nlinarith
  let Q := 2 * ((ε ^ κ)⁻¹)^4
  have Q1 : 1 ≤ Q := by
    have := one_le_pow₀ (n := 4) ((one_le_inv₀ (Real.rpow_pos_of_pos he κ)).mpr hφ)
    dsimp [Q]; linarith
  have eq : 2 * (17 * 2^m / f * (2 * σ^m *
        (4096 * (2/r)^3 * σ^q.2.conDeg (conDeg F)))) =
      (shellCost * Q^m) * σ^(shells F hi).degree q := by
    change _ = (shellCost * Q^m) * σ^(m + q.2.conDeg (conDeg F))
    rw [pow_add]
    simp only [Q, shellCost, r, f, mul_pow, ← pow_mul, inv_pow]
    field_simp
    ring
  refine le_trans ?_ (eq.le.trans ?_)
  · gcongr
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ Q1 q.1.property.1.le) (by norm_num [shellCost])) (pow_nonneg hσ _)

section Run
variable {ε κ α γ : ℝ} (he : 0 < ε) (ω : Disorder) (o y : ℤ) (L N k : ℕ) (x : ℝ)

abbrev fieldFiber (ε κ α γ : ℝ) (ω : Disorder) (o y : ℤ) (L N k : ℕ) (z : ℝ) :=
  snap ε κ α γ (setField ω y z) o L N k

include he in
/-- The counting step uses locality in the spin argument. Differentiating
identical spin rows preserves that equality, for any varied field. -/
theorem gap_remainder_slope {A : Rows (cfamily L N k).atoms} {σ : ℝ}
    (hA : ∀ Y s, HasDerivAt (fun z => (fieldFiber ε κ α γ ω o y L N k z).atomRows Y s) (A Y s) x)
    (bA : ∀ Y s, |A Y s| ≤ σ ^ (cfamily L N k).atoms.degree Y)
    (hσ : 0 ≤ σ) (small : 7 * sharperBase * σ ≤ 1/2) (a t : Config L) (l r : ℕ) :
    |dw (conSlope (cfamily L N k) (bareSlope o y) A) a t l r -
      gap (bareSlope o y) a (reset l r t)| ≤ 4 * (maskSites a).card * (7 * sharperBase * σ) := by
  refine dw_slope_le _ _ _ _ _ _ _ ?_ bA (atoms_pos L N k) hσ (by have := one_le_sharperBase; linarith) small ?_
  · intro Y s t agree
    have eq : (fun z => (fieldFiber ε κ α γ ω o y L N k z).atomRows Y s) =
        fun z => (fieldFiber ε κ α γ ω o y L N k z).atomRows Y t := funext fun z =>
      (snap_good he κ α γ (setField ω y z) o L N k).atomReads Y s t agree
    exact (hA Y s).unique (eq.symm ▸ hA Y t)
  · intro d j
    refine le_trans ?_ (liveAtom_reading_card_sharper L N k d j.val)
    exact_mod_cast card_le_card fun Y hY => by
      obtain ⟨hd, ⟨s, hs⟩, hl, hr⟩ := (mem_filter.mp hY).2
      refine mem_filter.mpr ⟨mem_univ _, hd, ?_, hl, hr⟩
      by_contra dead
      have eq : (fun z => (fieldFiber ε κ α γ ω o y L N k z).atomRows Y s) = fun _ => 0 := by
        funext z
        by_contra ne
        exact dead ((snap_live he κ α γ (setField ω y z) o L N k).2 Y ⟨s,ne⟩)
      exact hs ((hA Y s).unique (eq.symm ▸ hasDerivAt_const x (0:ℝ)))

/-- Uniform field-slope base. The exponent eight pays four floors twice
because the principal degree can be twice its BCH seed degree. -/
def slopeRate (ε κ α : ℝ) : ℝ := 192 * shellCost * ε ^ (α - 8*κ)

theorem slopeRate_eq (ε κ α : ℝ) :
    slopeRate ε κ α = 3422552064 * ε ^ (α - 8*κ) := by norm_num [slopeRate,shellCost]

include he in
/-- At every value of a longitudinal field, each surrogate row and installed
atom has a derivative bounded by slopeRate to its degree. -/
theorem run_field_slope (hε : ε ≤ 1) (hκ : 0 ≤ κ)
    (hγ : |γ| ≤ 2 * (3 * ε^α)) (hω : ∀ z, |transverse ω z| ≤ 1)
    (small : 7 * sharperBase * slopeRate ε κ α ≤ 1/2) :
    (∀ (i : (cfamily L N k).Label) (s : Config L), ∃ v,
      HasDerivAt (fun z => (fieldFiber ε κ α γ ω o y L N k z).rows i s) v x ∧
      |v| ≤ slopeRate ε κ α ^ (cfamily L N k).degree i) ∧
    (∀ (Y : (cfamily L N k).atoms.Label) (s : Config L), ∃ v,
      HasDerivAt (fun z => (fieldFiber ε κ α γ ω o y L N k z).atomRows Y s) v x ∧
      |v| ≤ slopeRate ε κ α ^ (cfamily L N k).atoms.degree Y) := by
  let σ := slopeRate ε κ α
  let u := 3 * ε^α
  let Q := 2 * ((ε ^ κ)⁻¹)^4
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  have φ1 : ε ^ κ ≤ 1 := Real.rpow_le_one he.le hε hκ
  have Q1 : 1 ≤ Q := by
    have := one_le_pow₀ (n := 4) ((one_le_inv₀ (Real.rpow_pos_of_pos he κ)).mpr φ1)
    dsimp [Q]; linarith
  have K1 : 1 ≤ shellCost := by norm_num [shellCost]
  have rate : 8 * shellCost * Q^2 * (2*u) = σ := by
    have e8 : (8:ℝ)*κ = κ * ((8:ℕ):ℝ) := by push_cast; ring
    simp only [σ,slopeRate,Q,u,Real.rpow_sub he,e8,rpow_nat he.le, inv_pow]
    ring
  have base : 8 * (2*u) ≤ σ := by
    rw [← rate]
    have kq := one_le_mul_of_one_le_of_one_le K1 (one_le_pow₀ (n := 2) Q1)
    nlinarith [mul_nonneg (sub_nonneg.mpr kq) u0]
  have σ0 : 0 ≤ σ := by linarith
  induction k with
  | zero =>
    refine ⟨fun i s => ⟨0, hasDerivAt_const x (γ * transverse ω (o + ((i : Fin L).val : ℤ))), ?_⟩, fun Y _ => Empty.elim Y⟩
    rw [abs_zero]
    exact pow_nonneg σ0 _
  | succ k ih =>
    let F := cfamily L N k
    let X := fieldFiber ε κ α γ ω o y L N k
    let hi := cut (k+1)
    choose R hR bR using ih.1
    choose A hA bA using ih.2
    let E := conSlope F (bareSlope o y) A
    have hG := snap_good he κ α γ (setField ω y x) o L N k
    have hE : ∀ c s, HasDerivAt (fun z => (X z).con c s) (E c s) x := by
      rintro (_ | Y) s
      · exact (bare_hasDerivAt ω o y s x).congr_of_eventuallyEq (Eventually.of_forall fun z =>
          congrFun (snap_good he κ α γ (setField ω y z) o L N k).bare s)
      · exact hA Y s
    have va := atoms_value (κ := κ) (setField ω y x) o L N he (θ := 2*u) le_rfl hγ (fun z => hω z) k
    have vr := rows_value (κ := κ) (setField ω y x) o L N he (θ := 2*u) le_rfl hγ (fun z => hω z) k
    have sa (n : ℕ) : (2*u)^n ≤ σ^n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have shellS (q : (shells F hi).Label) (t : Config L) : ∃ v,
        HasDerivAt (fun z => cappedShell ε κ α F hi (X z) q t) v x ∧
        |v| ≤ (shellCost * Q^hi) * σ^(shells F hi).degree q := by
      by_cases live : Live L N k q.1.val
      · have span := live_span L N k q.1.val live
        have card := (card_le_card ((sub_pad _ 1).trans (hG.buffer q.1.val))).trans
          (seg_card_le _ _)
        have mc : ((maskSites (F.flip q.1.val)).card : ℝ) ≤ 3 * (F.degree q.1.val : ℝ) := by
          exact_mod_cast (show (maskSites (F.flip q.1.val)).card ≤ 3 * F.degree q.1.val by
            dsimp [F] at *; omega)
        apply capped_shell_slope X E x hi q t he φ1 σ0 hE (hR _ _) (bR _ _)
          ((vr _ _).trans (sa _)) (conBound_good hG _ t (fun Y s => (va Y s).trans (sa _)))
        · apply conBound_of_rows
          rintro (_ | Y) s
          · simpa [E,conSlope,conDeg] using (bareSlope_le (L := L) o y s)
          · exact bA Y s
        · intro l r _ _
          have rem := gap_remainder_slope he ω o y L N k x hA bA σ0 small (F.flip q.1.val) t l r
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
          have hsmall : 7 * sharperBase * σ ≤ 1/2 := small
          nlinarith [mul_le_mul_of_nonneg_left hsmall
            (show 0 ≤ 4*((maskSites (F.flip q.1.val)).card : ℝ) by positivity)]
      · have zero (z : ℝ) : (X z).rows q.1.val t = 0 := by
          by_contra ne
          exact live ((snap_live he κ α γ (setField ω y z) o L N k).1 _ ⟨t,ne⟩)
        refine ⟨0, (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_), ?_⟩
        · simp only [cappedShell,zero,zero_mul]
          exact cap_eq (by positivity) (by rw [abs_zero]; positivity)
        · rw [abs_zero]
          have : 0 ≤ Q := by linarith
          have : 0 ≤ shellCost := by linarith
          positivity
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨j,c⟩) s
      · exact ⟨_, hR i.val s, bR i.val s⟩
      · choose V hV bV using shellS
        have hd := fun q => (cut_pos k).trans (shells_lower F _ hi (clower L N k) q)
        obtain ⟨v,hv,bv⟩ := layer_slope (shells F hi) F.toFamily
          (fun z => cappedShell ε κ α F hi (X z)) V (fun z => (X z).rows) R
          (fun i => weight (accepted F.toFamily hi i) (j.val+1))
          (fun i => (2*u)^F.degree i) (fun i => σ^F.degree i) x (u := u) (σ := σ)
          (Λ := shellCost * Q^hi) u0 (by linarith)
          (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) hd hV
          (fun q t => shell_value he κ α hi (X x) q t (hd q)) bV hR vr bR (j.val+1)
          (fun i => weight_le _ _) c s
        exact ⟨v,hv,key_closure u0 rfl K1 Q1 rate.le ((cut_pos k).trans (clower L N k _))
          (grade_pos _ _ hd _ c) ((cut_double k).trans (Nat.mul_le_mul_left 2 (clower L N k _))) bv⟩
    · rintro (Y | i) s
      · exact ⟨_, hA Y s, bA Y s⟩
      · exact ⟨_, hR i.val s, bR i.val s⟩

end Run
end ImbrieModel.GraphRotation.ConnectorGraded.Surrogate
