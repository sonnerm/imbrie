import imbrie.ConnectorGradedProfileGap
import imbrie.ConnectorGradedNearWindows

/-! # Floor failures of the profile surrogate, one rotation at a time

`ConnectorGradedFloorLaw.lean` for `psnap`, rotation `k` tested with its own floor base
`η k`, in **surrogate form**: no pass event appears anywhere. The count constant is
`CountSharper.sharperBase`. Only generic lemmas of `ConnectorGradedNearWindows.lean`
(`dw_window_margin`, `hR_linear`) are reused; `ConnectorGradedFloorLaw.lean` is not imported
(its window-counting lemmas are restated).

* `pfloor_fail_near` (deterministic, every sample with `|transverse| ≤ 1`): a failure
  `|dw (psnap … k).con …| < η_k^n` of a label with nonzero surrogate row, in any context
  window, gives `|dw| < (3/2)·η_k^n` in a window within `3·m·n` of the label interval,
  provided `|γ| ≤ θ`, `6·A j ≤ θ` (`j < k`), `7·sharperBase·θ ≤ 1/2` and
  `96·(7·sharperBase·θ)^m ≤ η_k` (condition (N) of `t1_depth_check.md`, per rotation).
* `plaw_floor_fail_principal`: one principal of degree `n`:
  `law ≤ dressedK P (4q)·ofReal(pwindowCount m n·(3/2)·η_k^n)`, `q = 7·sharperBase·σ`.
* `plaw_floor_fail_root`, `plaw_floor_fail_reading`: principals anchored at a site
  (`sharperBase^n` per degree) or whose interval contains a site (`(7·sharperBase)^n`).
* `plaw_floor_fail_root_closed`, `plaw_floor_fail_reading_closed`:
  `≤ dressedK P (4q)·ofReal(3·ρ_k^(cut k))`, `ρ_k = prate B (η k) m ≤ 1/2`; for `m = 1`,
  `prate sharperBase η 1 = 2^13·sharperBase·η` (`prate_one`).

Every smallness hypothesis is an explicit per-rotation inequality. The hypotheses of the
window law (`plaw_window_surr`) enter for the rotations `j < k`.
-/

noncomputable section
open MBL Finset MeasureTheory
open scoped ENNReal
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.ConnectorGraded.Prof
open ImbrieModel.GraphRotation.ConnectorGraded.Count
open ImbrieModel.GraphRotation.ConnectorGraded.CountSharper
  (sharperBase one_le_sharperBase liveAtom_reading_card_sharper live_card_sharper
    live_reading_card_sharper)
open GraphPhysicalClasses
open EndpointPivot.Dressed (dressedK)
attribute [local instance] Classical.propDecidable

/-! ## Window configurations -/

section Configs
variable {L : ℕ}

theorem preset_reset (l r : ℕ) (t : Config L) : reset l r (reset l r t) = reset l r t := by
  funext x
  by_cases h : l ≤ x.val ∧ x.val ≤ r
  · simp only [reset, h, and_self, ↓reduceIte]
  · simp only [reset, h, ↓reduceIte]

theorem pdw_reset {C : Type} [Fintype C] (e : C → Config L → ℝ) (a t : Config L) (l r : ℕ) :
    dw e a (reset l r t) l r = dw e a t l r := by
  simp only [dw, preset_reset]

theorem pimage_reset_card (l r : ℕ) :
    ((univ : Finset (Config L)).image (reset l r)).card ≤ 2 ^ (r + 1 - l) := by
  let T : Fin L → Finset (Fin 2) := fun x => if l ≤ x.val ∧ x.val ≤ r then univ else {0}
  have sub : (univ : Finset (Config L)).image (reset l r) ⊆ Fintype.piFinset T := by
    intro s hs
    obtain ⟨t, _, rfl⟩ := mem_image.mp hs
    refine Fintype.mem_piFinset.mpr fun x => ?_
    by_cases h : l ≤ x.val ∧ x.val ≤ r
    · simp only [T, h, and_self, ↓reduceIte, mem_univ]
    · simp only [T, reset, h, ↓reduceIte, mem_singleton]
  have hT : ∀ x, (T x).card = if x ∈ (seg l r : Region L) then 2 else 1 := by
    intro x
    by_cases h : l ≤ x.val ∧ x.val ≤ r
    · have hm : x ∈ (seg l r : Region L) := mem_filter.mpr ⟨mem_univ _, h⟩
      simp only [T, h, and_self, ↓reduceIte, hm, card_univ, Fintype.card_fin]
    · have hm : x ∉ (seg l r : Region L) := fun hm => h (mem_filter.mp hm).2
      simp only [T, h, ↓reduceIte, hm, card_singleton]
  calc _ ≤ (Fintype.piFinset T).card := card_le_card sub
    _ = ∏ x, (T x).card := Fintype.card_piFinset T
    _ = ∏ x, (if x ∈ (seg l r : Region L) then 2 else 1) := prod_congr rfl fun x _ => hT x
    _ = 2 ^ (seg l r : Region L).card := by rw [prod_ite_mem, univ_inter, prod_const]
    _ ≤ 2 ^ (r + 1 - l) := Nat.pow_le_pow_right (by norm_num) (seg_card_le l r)

end Configs

/-! ## Counts and rates -/

/-- Near windows times window configurations for a principal of degree `n`. -/
def pwindowCount (m n : ℕ) : ℕ := (3 * (m * n) + 1) ^ 2 * 2 ^ (3 * n + 6 * (m * n))

/-- The bound for one principal of degree `n` and floor base `η`, without `dressedK`. -/
def pfloorTerm (η : ℝ) (m n : ℕ) : ℝ := (pwindowCount m n : ℝ) * (3/2 * η ^ n)

/-- The geometric rate for `B` principals per unit degree and floor base `η`. -/
def prate (B η : ℝ) (m : ℕ) : ℝ := B * (3 * m + 1) ^ 2 * 2 ^ (3 + 6 * m) * η

theorem prate_one (B η : ℝ) : prate B η 1 = 2 ^ 13 * B * η := by
  simp only [prate, Nat.cast_one]; ring

theorem pfloorTerm_nonneg {η : ℝ} (hη : 0 ≤ η) (m n : ℕ) : 0 ≤ pfloorTerm η m n := by
  unfold pfloorTerm
  positivity

theorem pfloorTerm_le {η : ℝ} (hη : 0 ≤ η) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    B ^ n * pfloorTerm η m n ≤ 3/2 * prate B η m ^ n := by
  have b1 : (1 : ℝ) + n * (3 * m) ≤ (1 + 3 * m) ^ n :=
    one_add_mul_le_pow (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) n
  have wc : (pwindowCount m n : ℝ) ≤ ((3 * (m : ℝ) + 1) ^ 2 * 2 ^ (3 + 6 * m)) ^ n := by
    unfold pwindowCount
    push_cast
    have p2 : (2 : ℝ) ^ (3 * n + 6 * (m * n)) = (2 ^ (3 + 6 * m)) ^ n := by
      rw [← pow_mul]
      congr 1
      ring
    have p1 : ((3 * (m : ℝ) + 1) ^ 2) ^ n = ((3 * m + 1) ^ n) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [mul_pow, p1, ← p2]
    gcongr
    calc 3 * ((m : ℝ) * n) + 1 = 1 + n * (3 * m) := by ring
      _ ≤ (1 + 3 * m) ^ n := b1
      _ = (3 * m + 1) ^ n := by ring
  have k0 : 0 ≤ η ^ n := pow_nonneg hη n
  unfold pfloorTerm prate
  calc B ^ n * (↑(pwindowCount m n) * (3 / 2 * η ^ n)) ≤
        B ^ n * (((3 * (m : ℝ) + 1) ^ 2 * 2 ^ (3 + 6 * m)) ^ n * (3 / 2 * η ^ n)) := by
        gcongr
    _ = _ := by rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring

theorem prate_nonneg {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (m : ℕ) : 0 ≤ prate B η m := by
  unfold prate
  positivity

/-- **Geometric summation** over the degrees of one rotation. -/
theorem psum_floor_le {η : ℝ} (hη : 0 ≤ η) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hρ : prate B η m ≤ 1/2) (a b : ℕ) :
    ∑ n ∈ Ico a b, B ^ n * pfloorTerm η m n ≤ 3 * prate B η m ^ a := by
  have ρ0 := prate_nonneg hB hη m
  have x0 := pow_nonneg ρ0 a
  calc _ ≤ ∑ n ∈ Ico a b, 3/2 * prate B η m ^ n :=
        sum_le_sum fun n _ => pfloorTerm_le hη m n hB
    _ = 3/2 * ∑ n ∈ Ico a b, prate B η m ^ n := (mul_sum ..).symm
    _ ≤ 3/2 * (prate B η m ^ a / (1 - prate B η m)) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one ρ0 (by linarith)
    _ ≤ 3 * prate B η m ^ a := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith

/-! ## Near windows, surrogate form -/

section Near
variable {η A : ℕ → ℝ} {γ θ : ℝ} (o : ℤ) (L N : ℕ)

theorem pmask_card_le (hA : ∀ j, 0 < A j) (ω : Disorder) (k : ℕ) (i : (cfamily L N k).Label)
    (ne : ∃ s, (psnap η A γ ω o L N k).rows i s ≠ 0) :
    (maskSites ((cfamily L N k).flip i)).card ≤ 3 * (cfamily L N k).degree i := by
  have hG := psnap_good hA γ ω o L N k (η := η)
  have sub : maskSites ((cfamily L N k).flip i) ⊆
      seg ((cfamily L N k).left i) ((cfamily L N k).right i) :=
    (sub_pad _ 1).trans (hG.buffer i)
  have span := hG.span i ne
  have := (card_le_card sub).trans (seg_card_le (L := L) _ _)
  omega

theorem phcount (hA : ∀ j, 0 < A j) (ω : Disorder) (k d : ℕ) (x : Fin L) :
    ((univ.filter fun Y =>
      (cfamily L N k).atoms.degree Y = d ∧ (∃ s, (psnap η A γ ω o L N k).atomRows Y s ≠ 0) ∧
      (cfamily L N k).atomLeft Y ≤ x.val ∧ x.val ≤ (cfamily L N k).atomRight Y).card : ℝ) ≤
        (7 * sharperBase) ^ d := by
  refine le_trans ?_ (liveAtom_reading_card_sharper L N k d x.val)
  exact_mod_cast card_le_card fun Y hY => by
    obtain ⟨h1, ne, h3, h4⟩ := (mem_filter.mp hY).2
    exact mem_filter.mpr ⟨mem_univ _, h1, (psnap_live hA γ ω o L N k).2 Y ne, h3, h4⟩

/-- **Near windows for the surrogate (deterministic).** -/
theorem pfloor_fail_near (hA : ∀ j, 0 < A j) (ω : Disorder) (hω : ∀ z, |transverse ω z| ≤ 1)
    (hγθ : |γ| ≤ θ) (k : ℕ) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ)
    (small : 7 * sharperBase * θ ≤ 1/2) (m : ℕ) (hηk : 0 ≤ η k)
    (hm : 96 * (7 * sharperBase * θ) ^ m ≤ η k)
    (i : (cfamily L N k).Label) (t : Config L) (hn : (psnap η A γ ω o L N k).rows i t ≠ 0)
    {l r : ℕ} (hl : l ≤ (cfamily L N k).left i) (hr : (cfamily L N k).right i ≤ r)
    (fail : |dw (psnap η A γ ω o L N k).con ((cfamily L N k).flip i) t l r| <
      η k ^ (cfamily L N k).degree i) :
    ∃ l₁ r₁, (cfamily L N k).left i - 3 * (m * (cfamily L N k).degree i) ≤ l₁ ∧
      l₁ ≤ (cfamily L N k).left i ∧ (cfamily L N k).right i ≤ r₁ ∧
      r₁ ≤ (cfamily L N k).right i + 3 * (m * (cfamily L N k).degree i) ∧
      |dw (psnap η A γ ω o L N k).con ((cfamily L N k).flip i) t l₁ r₁| <
        3/2 * η k ^ (cfamily L N k).degree i := by
  set R := 3 * (m * (cfamily L N k).degree i) with hR
  obtain ⟨l₁, el⟩ : ∃ l₁, l₁ = max l ((cfamily L N k).left i - R) := ⟨_, rfl⟩
  obtain ⟨r₁, er⟩ : ∃ r₁, r₁ = min r ((cfamily L N k).right i + R) := ⟨_, rfl⟩
  have hl₁ : l ≤ l₁ := el ▸ le_max_left _ _
  have hr₁ : r₁ ≤ r := er ▸ min_le_left _ _
  have hl₁' : l₁ ≤ (cfamily L N k).left i := el ▸ max_le hl (Nat.sub_le _ _)
  have hr₁' : (cfamily L N k).right i ≤ r₁ := er ▸ le_min hr (Nat.le_add_right _ _)
  have nl : (cfamily L N k).left i - R ≤ l₁ := el ▸ le_max_right _ _
  have nr : r₁ ≤ (cfamily L N k).right i + R := er ▸ min_le_right _ _
  have ml : l < l₁ → l₁ + R ≤ (cfamily L N k).left i := by
    intro h
    rcases le_total l ((cfamily L N k).left i - R) with h' | h'
    · rw [max_eq_right h'] at el
      omega
    · rw [max_eq_left h'] at el
      omega
  have mr : r₁ < r → (cfamily L N k).right i + R ≤ r₁ := by
    intro h
    rcases le_total r ((cfamily L N k).right i + R) with h' | h'
    · rw [min_eq_left h'] at er
      omega
    · rw [min_eq_right h'] at er
      omega
  have K0 : 0 ≤ 7 * sharperBase := by have := one_le_sharperBase; linarith
  have θ0 : 0 ≤ θ := (abs_nonneg γ).trans hγθ
  have vals := prows_value (η := η) (A := A) ω o L N hγθ hω k hθ (fun j _ => hA j)
  have diff := NearWindows.dw_window_margin (psnap_good hA γ ω o L N k) i t hl₁ hl₁' hr₁' hr₁
    ml mr θ0 K0 small vals.2 (phcount o L N hA ω k)
  have mc : ((maskSites ((cfamily L N k).flip i)).card : ℝ) ≤
      3 * ((cfamily L N k).degree i : ℝ) := by
    exact_mod_cast pmask_card_le o L N hA ω k i ⟨t, hn⟩
  have q0 : 0 ≤ 7 * sharperBase * θ := by positivity
  have qR : 0 ≤ (7 * sharperBase * θ) ^ ((R + 2) / 3) := pow_nonneg q0 _
  have n1 : 1 ≤ (cfamily L N k).degree i := (cut_pos k).trans (clower L N k i)
  have hRl := NearWindows.hR_linear (κ := 1) hηk q0 m (by rwa [Real.rpow_one]) _ n1
  rw [one_mul, Real.rpow_natCast] at hRl
  have bound : |dw (psnap η A γ ω o L N k).con ((cfamily L N k).flip i) t l r -
      dw (psnap η A γ ω o L N k).con ((cfamily L N k).flip i) t l₁ r₁| ≤
      η k ^ (cfamily L N k).degree i / 2 :=
    calc _ ≤ _ := diff
      _ ≤ 8 * (3 * ((cfamily L N k).degree i : ℝ)) * (7 * sharperBase * θ) ^ ((R + 2) / 3) := by
          gcongr
      _ = 24 * ((cfamily L N k).degree i : ℝ) * (7 * sharperBase * θ) ^ ((R + 2) / 3) := by ring
      _ ≤ _ := hRl
  refine ⟨l₁, r₁, nl, hl₁', hr₁', nr, ?_⟩
  have tri := abs_sub_abs_le_abs_sub
    (dw (psnap η A γ ω o L N k).con ((cfamily L N k).flip i) t l₁ r₁)
    (dw (psnap η A γ ω o L N k).con ((cfamily L N k).flip i) t l r)
  rw [abs_sub_comm] at tri
  linarith

end Near

/-! ## Events -/

section Run
variable (η A : ℕ → ℝ) (γ : ℝ) (o : ℤ) (L N : ℕ)

/-- **Floor failure of one principal of rotation `k`, surrogate form**: some row with
nonzero surrogate numerator and some context window with `|dw (psnap …)| < η_k^deg`.
No pass event. -/
def PFail (k : ℕ) (i : Principal (cfamily L N k) (cut (k+1))) : Set Disorder :=
  {ω | ∃ t, (psnap η A γ ω o L N k).rows i.val t ≠ 0 ∧
    ∃ l r, l ≤ (cfamily L N k).left i.val ∧ (cfamily L N k).right i.val ≤ r ∧
      |dw (psnap η A γ ω o L N k).con ((cfamily L N k).flip i.val) t l r| <
        η k ^ (cfamily L N k).degree i.val}

/-- Floor failure of a principal anchored at `z`. -/
def PRootFail (k : ℕ) (z : Fin L) : Set Disorder :=
  {ω | ∃ i : Principal (cfamily L N k) (cut (k+1)), Count.anchor L N k i.val = z ∧
    ω ∈ PFail η A γ o L N k i}

/-- Floor failure of a principal whose interval contains the site `x`. -/
def PReadingFail (k x : ℕ) : Set Disorder :=
  {ω | ∃ i : Principal (cfamily L N k) (cut (k+1)), (cfamily L N k).left i.val ≤ x ∧
    x ≤ (cfamily L N k).right i.val ∧ ω ∈ PFail η A γ o L N k i}

theorem pFail_dead (hA : ∀ j, 0 < A j) (k : ℕ) (i : Principal (cfamily L N k) (cut (k+1)))
    (lv : ¬ Live L N k i.val) : PFail η A γ o L N k i = ∅ := by
  ext ω
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨t, hn, _⟩
  exact lv ((psnap_live hA γ ω o L N k).1 i.val ⟨t, hn⟩)

/-- The hypotheses of the per-rotation floor law at rotation `k`: those of
`plaw_window_surr` and the near-window conditions, all per rotation. -/
structure FloorHyp (σ θ : ℝ) (m k : ℕ) : Prop where
  pos : ∀ j, 0 < η j
  le1 : ∀ j, η j ≤ 1
  capPos : ∀ j, 0 < A j
  capMono : Monotone A
  coupling : |γ| ≤ 2 * (3 * A 0)
  σ0 : 0 ≤ σ
  slope : ∀ j < k, 5013504 * A j / η j ^ 6 ≤ σ
  slopeSmall : 7 * sharperBase * σ < 1/2
  θγ : |γ| ≤ θ
  θcap : ∀ j < k, 2 * (3 * A j) ≤ θ
  valueSmall : 7 * sharperBase * θ ≤ 1/2
  near : 96 * (7 * sharperBase * θ) ^ m ≤ η k

/-- **One principal.** -/
theorem plaw_floor_fail_principal (P : DisorderLaw) {σ θ : ℝ} {m k : ℕ}
    (H : FloorHyp η A γ σ θ m k) (i : Principal (cfamily L N k) (cut (k+1))) :
    law P (PFail η A γ o L N k i) ≤
      dressedK P (4 * (7 * sharperBase * σ)) *
        ENNReal.ofReal (pfloorTerm (η k) m ((cfamily L N k).degree i.val)) := by
  by_cases lv : Live L N k i.val
  swap
  · rw [pFail_dead η A γ o L N H.capPos k i lv, measure_empty]
    exact zero_le
  set n := (cfamily L N k).degree i.val with hn
  set R := 3 * (m * n) with hR
  have span := live_span L N k i.val lv
  rw [← hn] at span
  obtain ⟨p, hp⟩ : ∃ p, p ∈ maskSites ((cfamily L N k).flip i.val) := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp i.property.2
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  have ηk := (H.pos k).le
  let Wl := Icc ((cfamily L N k).left i.val - R) ((cfamily L N k).left i.val)
  let Wr := Icc ((cfamily L N k).right i.val) ((cfamily L N k).right i.val + R)
  let S : ℕ → ℕ → Finset (Config L) := fun l r => univ.image (reset l r)
  let rad := 3/2 * η k ^ n
  have hrad : 0 ≤ rad := by positivity
  let B : ℕ → ℕ → Config L → Set Disorder := fun l r s =>
    {ω | |dw (psnap η A γ ω o L N k).con ((cfamily L N k).flip i.val) s l r| ≤ rad}
  let c := dressedK P (4 * (7 * sharperBase * σ)) * ENNReal.ofReal rad
  have cover : PFail η A γ o L N k i ≤ᵐ[law P]
      ⋃ l ∈ Wl, ⋃ r ∈ Wr, ⋃ s ∈ S l r, B l r s := by
    filter_upwards [ae_transverse_bound P] with ω hω
    rintro ⟨t, hn0, l, r, hl, hr, fail⟩
    obtain ⟨l₁, r₁, a1, a2, a3, a4, h⟩ :=
      pfloor_fail_near o L N H.capPos ω hω H.θγ k H.θcap H.valueSmall m ηk H.near i.val t hn0
        hl hr fail
    have hB : ω ∈ B l₁ r₁ (reset l₁ r₁ t) := by
      change |dw _ _ _ _ _| ≤ rad
      rw [pdw_reset]
      exact h.le
    simp only [Set.mem_iUnion]
    exact ⟨l₁, mem_Icc.mpr ⟨a1, a2⟩, r₁, mem_Icc.mpr ⟨a3, a4⟩, reset l₁ r₁ t,
      mem_image_of_mem _ (mem_univ _), hB⟩
  have bound : ∀ l r s, law P (B l r s) ≤ c := fun l r s =>
    plaw_window_surr P H.pos H.le1 H.capPos H.capMono H.coupling H.σ0 H.slopeSmall o N k
      H.slope _ s l r p hp rad hrad
  have cS : ∀ l ∈ Wl, ∀ r ∈ Wr, ((S l r).card : ℝ≥0∞) ≤ (2 ^ (3 * n + 6 * (m * n)) : ℕ) := by
    intro l hl r hr
    have a := mem_Icc.mp hl
    have b := mem_Icc.mp hr
    have lr : r + 1 - l ≤ 3 * n + 6 * (m * n) := by omega
    exact_mod_cast (pimage_reset_card l r).trans (Nat.pow_le_pow_right (by norm_num) lr)
  have cl : (Wl.card : ℝ≥0∞) ≤ ((R + 1 : ℕ) : ℝ≥0∞) := by
    have : Wl.card ≤ R + 1 := by
      simp only [Wl, Nat.card_Icc]
      omega
    exact_mod_cast this
  have cr : (Wr.card : ℝ≥0∞) ≤ ((R + 1 : ℕ) : ℝ≥0∞) := by
    have : Wr.card ≤ R + 1 := by
      simp only [Wr, Nat.card_Icc]
      omega
    exact_mod_cast this
  calc law P (PFail η A γ o L N k i)
      ≤ law P (⋃ l ∈ Wl, ⋃ r ∈ Wr, ⋃ s ∈ S l r, B l r s) := measure_mono_ae cover
    _ ≤ ∑ l ∈ Wl, law P (⋃ r ∈ Wr, ⋃ s ∈ S l r, B l r s) := measure_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ Wl, ∑ r ∈ Wr, law P (⋃ s ∈ S l r, B l r s) :=
        sum_le_sum fun l _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ Wl, ∑ r ∈ Wr, ∑ s ∈ S l r, law P (B l r s) :=
        sum_le_sum fun l _ => sum_le_sum fun r _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ Wl, ∑ r ∈ Wr, ∑ _s ∈ S l r, c :=
        sum_le_sum fun l _ => sum_le_sum fun r _ => sum_le_sum fun s _ => bound l r s
    _ ≤ ∑ _l ∈ Wl, ∑ _r ∈ Wr, ((2 ^ (3 * n + 6 * (m * n)) : ℕ) : ℝ≥0∞) * c := by
        refine sum_le_sum fun l hl => sum_le_sum fun r hr => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (cS l hl r hr) c
    _ = (Wl.card : ℝ≥0∞) * ((Wr.card : ℝ≥0∞) *
          (((2 ^ (3 * n + 6 * (m * n)) : ℕ) : ℝ≥0∞) * c)) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ ((R + 1 : ℕ) : ℝ≥0∞) * (((R + 1 : ℕ) : ℝ≥0∞) *
          (((2 ^ (3 * n + 6 * (m * n)) : ℕ) : ℝ≥0∞) * c)) := by
        gcongr
    _ = _ := by
        simp only [c, rad, pfloorTerm, hR]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, pwindowCount]
        push_cast
        ring

/-- **Any finite set of principals.** -/
theorem plaw_floor_fail_finset (P : DisorderLaw) {σ θ : ℝ} {m k : ℕ}
    (H : FloorHyp η A γ σ θ m k)
    (S : Finset (Principal (cfamily L N k) (cut (k+1)))) (B : ℝ)
    (count : ∀ n, ((S.filter fun i => Live L N k i.val ∧
      (cfamily L N k).degree i.val = n).card : ℝ) ≤ B ^ n) :
    law P (⋃ i ∈ S, PFail η A γ o L N k i) ≤
      dressedK P (4 * (7 * sharperBase * σ)) *
        ENNReal.ofReal (∑ n ∈ Ico (cut k) (cut (k+1)), B ^ n * pfloorTerm (η k) m n) := by
  set T := S.filter fun i => Live L N k i.val
  set K := dressedK P (4 * (7 * sharperBase * σ))
  let f : ℕ → ℝ := pfloorTerm (η k) m
  have f0 : ∀ n, 0 ≤ f n := pfloorTerm_nonneg (H.pos k).le m
  have maps : ∀ i ∈ T, (cfamily L N k).degree i.val ∈ Ico (cut k) (cut (k+1)) :=
    fun i _ => mem_Ico.mpr ⟨clower L N k i.val, i.property.1⟩
  have real : ∑ i ∈ T, f ((cfamily L N k).degree i.val) ≤
      ∑ n ∈ Ico (cut k) (cut (k+1)), B ^ n * f n := by
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_le_sum fun n _ => ?_
    have eq : ∑ i ∈ T with (cfamily L N k).degree i.val = n,
        f ((cfamily L N k).degree i.val) =
        ((T.filter fun i => (cfamily L N k).degree i.val = n).card : ℝ) * f n := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [eq]
    have c := count n
    rw [← filter_filter] at c
    exact mul_le_mul_of_nonneg_right c (f0 n)
  calc law P (⋃ i ∈ S, PFail η A γ o L N k i)
      ≤ ∑ i ∈ S, law P (PFail η A γ o L N k i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ S, if Live L N k i.val then
          K * ENNReal.ofReal (f ((cfamily L N k).degree i.val)) else 0 := by
        refine sum_le_sum fun i _ => ?_
        by_cases lv : Live L N k i.val
        · simp only [lv, ↓reduceIte]
          exact plaw_floor_fail_principal η A γ o L N P H i
        · simp only [lv, ↓reduceIte]
          rw [pFail_dead η A γ o L N H.capPos k i lv, measure_empty]
    _ = ∑ i ∈ T, K * ENNReal.ofReal (f ((cfamily L N k).degree i.val)) := (sum_filter _ _).symm
    _ = K * ENNReal.ofReal (∑ i ∈ T, f ((cfamily L N k).degree i.val)) := by
        rw [← mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => f0 _]
    _ ≤ K * ENNReal.ofReal (∑ n ∈ Ico (cut k) (cut (k+1)), B ^ n * f n) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal real) K

/-- **Principals anchored at a site.** -/
theorem plaw_floor_fail_root (P : DisorderLaw) {σ θ : ℝ} {m k : ℕ}
    (H : FloorHyp η A γ σ θ m k) (z : Fin L) :
    law P (PRootFail η A γ o L N k z) ≤
      dressedK P (4 * (7 * sharperBase * σ)) *
        ENNReal.ofReal (∑ n ∈ Ico (cut k) (cut (k+1)), sharperBase ^ n * pfloorTerm (η k) m n) := by
  let S := univ.filter fun i : Principal (cfamily L N k) (cut (k+1)) =>
    Count.anchor L N k i.val = z
  have sub : PRootFail η A γ o L N k z ⊆ ⋃ i ∈ S, PFail η A γ o L N k i := by
    rintro ω ⟨i, hz, hi⟩
    exact Set.mem_biUnion (mem_filter.mpr ⟨mem_univ _, hz⟩) hi
  refine (measure_mono sub).trans
    (plaw_floor_fail_finset η A γ o L N P H S _ fun n => ?_)
  refine le_trans ?_ (live_card_sharper L N k n z)
  have hc : (S.filter fun i => Live L N k i.val ∧ (cfamily L N k).degree i.val = n).card ≤
      (liveRooted L N k n z).card :=
    card_le_card_of_injOn (fun i : Principal (cfamily L N k) (cut (k+1)) => i.val)
      (fun i hi => by
        obtain ⟨h1, h2, h3⟩ := mem_filter.mp hi
        exact mem_liveRooted.mpr ⟨h3, (mem_filter.mp h1).2, h2⟩)
      (fun a _ b _ h => Subtype.ext h)
  exact_mod_cast hc

/-- **Principals whose interval contains a site.** -/
theorem plaw_floor_fail_reading (P : DisorderLaw) {σ θ : ℝ} {m k : ℕ}
    (H : FloorHyp η A γ σ θ m k) (x : ℕ) :
    law P (PReadingFail η A γ o L N k x) ≤
      dressedK P (4 * (7 * sharperBase * σ)) *
        ENNReal.ofReal (∑ n ∈ Ico (cut k) (cut (k+1)),
          (7 * sharperBase) ^ n * pfloorTerm (η k) m n) := by
  let S := univ.filter fun i : Principal (cfamily L N k) (cut (k+1)) =>
    (cfamily L N k).left i.val ≤ x ∧ x ≤ (cfamily L N k).right i.val
  have sub : PReadingFail η A γ o L N k x ⊆ ⋃ i ∈ S, PFail η A γ o L N k i := by
    rintro ω ⟨i, h1, h2, hi⟩
    exact Set.mem_biUnion (mem_filter.mpr ⟨mem_univ _, h1, h2⟩) hi
  refine (measure_mono sub).trans
    (plaw_floor_fail_finset η A γ o L N P H S _ fun n => ?_)
  refine le_trans ?_ (live_reading_card_sharper L N k n x)
  have hc : (S.filter fun i => Live L N k i.val ∧ (cfamily L N k).degree i.val = n).card ≤
      (liveReading L N k n x).card :=
    card_le_card_of_injOn (fun i : Principal (cfamily L N k) (cut (k+1)) => i.val)
      (fun i hi => by
        obtain ⟨h1, h2, h3⟩ := mem_filter.mp hi
        obtain ⟨_, a, b⟩ := mem_filter.mp h1
        exact mem_filter.mpr ⟨mem_univ _, h3, h2, a, b⟩)
      (fun a _ b _ h => Subtype.ext h)
  exact_mod_cast hc

/-- **Closed form, anchored.** With `ρ_k = prate sharperBase (η k) m ≤ 1/2`
(for `m = 1`: `2^13·sharperBase·η_k ≤ 1/2`). -/
theorem plaw_floor_fail_root_closed (P : DisorderLaw) {σ θ : ℝ} {m k : ℕ}
    (H : FloorHyp η A γ σ θ m k) (hρ : prate sharperBase (η k) m ≤ 1/2) (z : Fin L) :
    law P (PRootFail η A γ o L N k z) ≤
      dressedK P (4 * (7 * sharperBase * σ)) *
        ENNReal.ofReal (3 * prate sharperBase (η k) m ^ cut k) :=
  (plaw_floor_fail_root η A γ o L N P H z).trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (psum_floor_le (H.pos k).le m (zero_le_one.trans one_le_sharperBase) hρ _ _)) _)

/-- **Closed form, through a site.** With `ρ_k = prate (7·sharperBase) (η k) m ≤ 1/2`. -/
theorem plaw_floor_fail_reading_closed (P : DisorderLaw) {σ θ : ℝ} {m k : ℕ}
    (H : FloorHyp η A γ σ θ m k) (hρ : prate (7 * sharperBase) (η k) m ≤ 1/2) (x : ℕ) :
    law P (PReadingFail η A γ o L N k x) ≤
      dressedK P (4 * (7 * sharperBase * σ)) *
        ENNReal.ofReal (3 * prate (7 * sharperBase) (η k) m ^ cut k) :=
  (plaw_floor_fail_reading η A γ o L N P H x).trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (psum_floor_le (H.pos k).le m (by have := one_le_sharperBase; linarith) hρ _ _)) _)

end Run

/-! ## Witness -/

/-- **`FloorHyp` and `ρ ≤ 1/2` are satisfiable for every rotation**, with `m = 1`:
`η j = 1/(2^18·sharperBase)`, constant caps `A j = a`, `θ = 6a`, `σ = 5013504·a/η^6`,
`a = η^6/(2^40·sharperBase)`, `γ = 6a ≠ 0`. -/
theorem floorHyp_witness (k : ℕ) :
    let e : ℝ := 1 / (2 ^ 18 * sharperBase)
    let a : ℝ := e ^ 6 / (2 ^ 40 * sharperBase)
    FloorHyp (fun _ => e) (fun _ => a) (2 * (3 * a)) (5013504 * a / e ^ 6) (2 * (3 * a)) 1 k ∧
      prate sharperBase e 1 ≤ 1/2 ∧ prate (7 * sharperBase) e 1 ≤ 1/2 := by
  intro e a
  have S1 := one_le_sharperBase
  have e0 : 0 < e := by positivity
  have e1 : e ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have a0 : 0 < a := by positivity
  have σe : 5013504 * a / e ^ 6 = 5013504 / (2 ^ 40 * sharperBase) := by
    dsimp [a]; field_simp
  have eS : sharperBase * e = 1 / 2 ^ 18 := by dsimp [e]; field_simp
  have e8 : e ^ 6 ≤ e := by
    calc e ^ 6 ≤ e ^ 1 := pow_le_pow_of_le_one e0.le e1 (by norm_num)
      _ = e := pow_one e
  have aS : sharperBase * a ≤ e / 2 ^ 40 := by
    dsimp [a]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos e0 6]
  have g : |2 * (3 * a)| = 2 * (3 * a) := abs_of_pos (by positivity)
  refine ⟨⟨fun _ => e0, fun _ => e1, fun _ => a0, fun _ _ _ => le_rfl, g.le,
    by positivity, fun _ _ => le_rfl, ?_, g.le, fun _ _ => le_rfl, ?_, ?_⟩, ?_, ?_⟩
  · rw [σe, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  · nlinarith
  · simp only [pow_one]
    nlinarith
  · rw [prate_one]; nlinarith
  · rw [prate_one]; nlinarith

end ImbrieModel.GraphRotation.ConnectorGraded.Prof
