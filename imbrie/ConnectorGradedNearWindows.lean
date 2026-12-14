import imbrie.ConnectorGradedBounds
import imbrie.ConnectorGradedCount
import imbrie.ConnectorGradedCountSharper

/-! # Near windows suffice for the floor of the connector-graded run

The floor test of `CPass` (`ConnectorGradedRun.lean`) asks
`ε^(κ·deg i) ≤ |dw … l r|` for **every** context window `[l, r]` around the
principal interval. This file joins the far-window estimate of
`ConnectorGradedBounds.lean` with the uniform count of
`ConnectorGradedCount.lean` to show that windows within a distance `R(deg i)`
of the interval suffice, at the price of a factor two.

* `hcount_holds`: the counting hypothesis of `Bounds.snapshot_window_far`
  holds for every snapshot with `Kc = 7·sharperBase` (no hypothesis).
* `mask_card_le`: a label with a nonzero row has at most `3·degree` mask
  sites (buffer + linear reach).
* `window_far_unconditional`: `snapshot_window_far` with both inserted:
  `|dw l' r' − dw l r| ≤ 24·deg i·q^((δ+2)/3)`, `q = 7·sharperBase·2ε^α`.
* `dw_window_margin`: a one-sided version of `Bounds.dw_window_far`. The
  margin `δ` is only required on a side where the outer window is strictly
  larger than the inner one. This is what clipping produces: a window
  clipped on the left only has no new sites on the right.
* `near_floor_suffices` (main): on `cpassing … k`, if the floor holds at
  rotation `k` in all windows within `R(deg i)` of the interval
  (`NearFloor`), and `24·n·q^((R n+2)/3) ≤ ε^(κ n)/2` for `n ≥ 1` (`hR`),
  then `ε^(κ·deg i)/2 ≤ |dw … l r|` in every context window.
* `hR_linear`, `hR_exists`: `R n = 3·m·n` satisfies `hR` as soon as
  `96·q^m ≤ ε^κ`; such an `m` exists for `0 < ε`, `q < 1`. The radius
  is linear in the degree with a constant depending only on `ε, κ, q`.
-/

noncomputable section
open MBL Finset
open BoundedMBL (pad)
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.ConnectorGraded.NearWindows
open IntervalGraded (Reads)
open GraphPhysicalClasses
attribute [local instance] Classical.propDecidable

/-! ## The count and the mask -/

section Run
variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- **The counting hypothesis holds** with `Kc = 7·sharperBase`, for every
snapshot. -/
theorem hcount_holds (k d : ℕ) (x : Fin L) :
    ((univ.filter fun Y =>
      (cfamily L N k).atoms.degree Y = d ∧ (∃ s, (csnapshot γ ω o L N k).atomRows Y s ≠ 0) ∧
      (cfamily L N k).atomLeft Y ≤ x.val ∧ x.val ≤ (cfamily L N k).atomRight Y).card : ℝ) ≤
        (7 * CountSharper.sharperBase) ^ d := by
  refine le_trans ?_ (CountSharper.liveAtom_reading_card_sharper L N k d x.val)
  exact_mod_cast card_le_card fun Y hY => by
    obtain ⟨h1, ⟨s, hs⟩, h3, h4⟩ := (mem_filter.mp hY).2
    exact mem_filter.mpr ⟨mem_univ _, h1, Count.liveAtom_of_nonzero γ ω o L N k Y s hs, h3, h4⟩

theorem seg_card_le (l r : ℕ) : (seg l r : Region L).card ≤ r + 1 - l := by
  calc (seg l r : Region L).card = ((seg l r : Region L).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (Icc l r).card := card_le_card fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
        exact mem_Icc.mpr (mem_seg.mp hj)
    _ = r + 1 - l := Nat.card_Icc l r

/-- **Mask bound.** A label with a nonzero row has at most `3·degree` mask
sites: the mask lies in the interval (buffer), whose length is at most
`3·degree` (linear reach). -/
theorem mask_card_le (k : ℕ) (i : (cfamily L N k).Label)
    (ne : ∃ s, (csnapshot γ ω o L N k).rows i s ≠ 0) :
    (maskSites ((cfamily L N k).flip i)).card ≤ 3 * (cfamily L N k).degree i := by
  have hG := good γ ω o L N k
  have sub : maskSites ((cfamily L N k).flip i) ⊆
      seg ((cfamily L N k).left i) ((cfamily L N k).right i) :=
    (sub_pad _ 1).trans (hG.buffer i)
  have span := hG.span i ne
  have := (card_le_card sub).trans (seg_card_le L _ _)
  omega

/-- **Far windows, unconditional.** `snapshot_window_far` with the count
`Kc = 7·sharperBase` and the mask bound inserted. -/
theorem window_far_unconditional {ε κ α : ℝ} (he : 0 ≤ ε) (hγ : |γ| ≤ 2 * ε ^ α)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) (hp : cpassing γ ω o L N ε κ α k)
    (small : 7 * CountSharper.sharperBase * (2 * ε ^ α) ≤ 1/2)
    (i : (cfamily L N k).Label) (ne : ∃ s, (csnapshot γ ω o L N k).rows i s ≠ 0)
    (t : Config L) {l r l' r' δ : ℕ}
    (hl' : l' ≤ l) (hl : l + δ ≤ (cfamily L N k).left i) (hr : (cfamily L N k).right i + δ ≤ r)
    (hr' : r ≤ r') :
    |dw (csnapshot γ ω o L N k).con ((cfamily L N k).flip i) t l' r' -
        dw (csnapshot γ ω o L N k).con ((cfamily L N k).flip i) t l r| ≤
      24 * ((cfamily L N k).degree i : ℝ) *
        (7 * CountSharper.sharperBase * (2 * ε ^ α)) ^ ((δ + 2) / 3) := by
  have K0 : 0 ≤ 7 * CountSharper.sharperBase := by have := CountSharper.one_le_sharperBase; linarith
  have far := Bounds.snapshot_window_far γ ω o L N he hγ hω k hp K0 small
    (hcount_holds γ ω o L N k) i t hl' hl hr hr'
  have mc : ((maskSites ((cfamily L N k).flip i)).card : ℝ) ≤
      3 * ((cfamily L N k).degree i : ℝ) := by
    exact_mod_cast mask_card_le γ ω o L N k i ne
  have q0 : 0 ≤ (7 * CountSharper.sharperBase * (2 * ε ^ α)) ^ ((δ + 2) / 3) := by
    have := Real.rpow_nonneg he α
    positivity
  calc _ ≤ _ := far
    _ ≤ 8 * (3 * ((cfamily L N k).degree i : ℝ)) *
          (7 * CountSharper.sharperBase * (2 * ε ^ α)) ^ ((δ + 2) / 3) := by gcongr
    _ = _ := by ring

end Run

/-! ## One-sided margins -/

section Margin
variable {L N : ℕ}

/-- **Window comparison with one-sided margins.** As `Bounds.dw_window_far`,
but the margin `δ` is only required on a side where the outer window is
strictly larger: `l' < l → l + δ ≤ left i` and `r < r' → right i + δ ≤ r`.
A reaching atom contains a newly restored site, which lies on a side that
moved, hence at distance `> δ` from the interval, and a mask site inside the
interval; by linear reach its degree is at least `(δ+2)/3`. -/
theorem dw_window_margin {ω : Disorder} {o : ℤ} {F : CFamily L} {X : CState F N}
    (hG : Good ω o F X) (i : F.Label) (t : Config L) {l r l' r' δ : ℕ}
    (hl' : l' ≤ l) (hl : l ≤ F.left i) (hr : F.right i ≤ r) (hr' : r ≤ r')
    (ml : l' < l → l + δ ≤ F.left i) (mr : r < r' → F.right i + δ ≤ r)
    {θ Kc : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ Kc) (small : Kc * θ ≤ 1/2)
    (hM : ∀ Y s, |X.atomRows Y s| ≤ θ ^ F.atoms.degree Y)
    (hcount : ∀ (d : ℕ) (x : Fin L), ((univ.filter fun Y => F.atoms.degree Y = d ∧
      (∃ s, X.atomRows Y s ≠ 0) ∧ F.atomLeft Y ≤ x.val ∧ x.val ≤ F.atomRight Y).card : ℝ) ≤
        Kc ^ d) :
    |dw X.con (F.flip i) t l' r' - dw X.con (F.flip i) t l r| ≤
      8 * (maskSites (F.flip i)).card * (Kc * θ) ^ ((δ + 2) / 3) := by
  set a := F.flip i
  set d₀ := (δ + 2) / 3
  have base := Bounds.dw_window_diff hG i t hl' hl hr hr' _ hM
  set S := univ.filter (Bounds.Reaching F X a l r l' r')
  let pred : Fin L → F.atoms.Label → Prop := fun m Y => d₀ ≤ F.atoms.degree Y ∧
    (∃ s, X.atomRows Y s ≠ 0) ∧ F.atomLeft Y ≤ m.val ∧ m.val ≤ F.atomRight Y
  have f0 : ∀ Y, 0 ≤ θ ^ F.atoms.degree Y := fun Y => pow_nonneg hθ _
  have cover : ∀ Y ∈ S, θ ^ F.atoms.degree Y ≤
      ∑ m ∈ maskSites a, if pred m Y then θ ^ F.atoms.degree Y else 0 := by
    intro Y hY
    obtain ⟨hz, ⟨x, hx', hx, xl, xr⟩, ⟨m, hm, ml', mr'⟩⟩ := (mem_filter.mp hY).2
    have span := hG.atomSpan Y hz
    have inP := mem_seg.mp (hG.buffer i ((sub_pad _ 1) hm))
    have xin := mem_seg.mp hx'
    rw [mem_seg] at hx
    have deg : d₀ ≤ F.atoms.degree Y := by
      simp only [d₀]
      rcases Nat.lt_or_ge x.val l with h | h
      · have := ml (by omega)
        omega
      · have h2 : r < x.val := by omega
        have := mr (by omega)
        omega
    have : pred m Y := ⟨deg, hz, ml', mr'⟩
    calc θ ^ F.atoms.degree Y = if pred m Y then θ ^ F.atoms.degree Y else 0 := by
          simp only [this, ↓reduceIte]
      _ ≤ _ := single_le_sum (f := fun m => if pred m Y then θ ^ F.atoms.degree Y else 0)
          (fun m _ => by positivity) hm
  have tail : ∀ m : Fin L,
      ∑ Y ∈ univ.filter (pred m), θ ^ F.atoms.degree Y ≤ 2 * (Kc * θ) ^ d₀ := by
    intro m
    refine Bounds.degree_tail F.atoms.degree _ d₀ hθ hK small
      (fun Y hY => (mem_filter.mp hY).2.1) fun d => ?_
    refine le_trans ?_ (hcount d m)
    exact_mod_cast card_le_card fun Y hY => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hY
      obtain ⟨_, h3, h4, h5⟩ := (mem_filter.mp h1).2
      exact mem_filter.mpr ⟨mem_univ _, h2, h3, h4, h5⟩
  have sumS : ∑ Y ∈ S, θ ^ F.atoms.degree Y ≤
      (maskSites a).card * (2 * (Kc * θ) ^ d₀) := by
    calc _ ≤ ∑ Y ∈ S, ∑ m ∈ maskSites a, if pred m Y then θ ^ F.atoms.degree Y else 0 :=
          sum_le_sum cover
      _ ≤ ∑ Y, ∑ m ∈ maskSites a, if pred m Y then θ ^ F.atoms.degree Y else 0 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Y _ _ =>
            sum_nonneg fun m _ => by positivity
      _ = ∑ m ∈ maskSites a, ∑ Y, if pred m Y then θ ^ F.atoms.degree Y else 0 := sum_comm
      _ = ∑ m ∈ maskSites a, ∑ Y ∈ univ.filter (pred m), θ ^ F.atoms.degree Y := by
          refine sum_congr rfl fun m _ => ?_
          rw [sum_filter]
      _ ≤ ∑ _m ∈ maskSites a, 2 * (Kc * θ) ^ d₀ := sum_le_sum fun m _ => tail m
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  calc _ ≤ ∑ Y ∈ S, 4 * θ ^ F.atoms.degree Y := base
    _ = 4 * ∑ Y ∈ S, θ ^ F.atoms.degree Y := by rw [mul_sum]
    _ ≤ 4 * ((maskSites a).card * (2 * (Kc * θ) ^ d₀)) := by gcongr
    _ = 8 * (maskSites a).card * (Kc * θ) ^ d₀ := by ring

end Margin

/-! ## The reduction to near windows -/

section Near
variable {L N : ℕ}

/-- **Near floor test.** The floor of `CPass`, but only in the windows
within `R(deg i)` of the principal interval (truncated subtraction on the
left). -/
def NearFloor (ε κ : ℝ) (R : ℕ → ℕ) (F : CFamily L) (hi : ℕ) (X : CState F N) : Prop :=
  ∀ (i : Principal F hi) t, X.rows i.val t ≠ 0 →
    ∀ l r, F.left i.val - R (F.degree i.val) ≤ l → l ≤ F.left i.val →
      F.right i.val ≤ r → r ≤ F.right i.val + R (F.degree i.val) →
      ε ^ (κ * (F.degree i.val : ℝ)) ≤ |dw X.con (F.flip i.val) t l r|

end Near

section RunNear
variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- **Near windows suffice (main).** On the pass event of the earlier
rotations, if the floor holds at rotation `k` in the windows within `R(deg i)`
of the principal interval, and `24·n·q^((R n+2)/3) ≤ ε^(κ n)/2` for every
degree `n ≥ 1` (`q = 7·sharperBase·2ε^α ≤ 1/2`), then the floor holds at half
strength in **every** context window. Proof: clip the window to
`[max l (left − R), min r (right + R)]`; a side that was clipped has margin
`R`, a side that was not has no new sites (`dw_window_margin`). -/
theorem near_floor_suffices {ε κ α : ℝ} (he : 0 ≤ ε) (hγ : |γ| ≤ 2 * ε ^ α)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) (hp : cpassing γ ω o L N ε κ α k)
    (small : 7 * CountSharper.sharperBase * (2 * ε ^ α) ≤ 1/2) (R : ℕ → ℕ)
    (hR : ∀ n : ℕ, 1 ≤ n → 24 * (n : ℝ) * (7 * CountSharper.sharperBase * (2 * ε ^ α)) ^ ((R n + 2) / 3) ≤
      ε ^ (κ * (n : ℝ)) / 2)
    (near : NearFloor ε κ R (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k)) :
    ∀ (i : Principal (cfamily L N k) (cut (k+1))) t,
      (csnapshot γ ω o L N k).rows i.val t ≠ 0 →
      ∀ l r, l ≤ (cfamily L N k).left i.val → (cfamily L N k).right i.val ≤ r →
        ε ^ (κ * ((cfamily L N k).degree i.val : ℝ)) / 2 ≤
          |dw (csnapshot γ ω o L N k).con ((cfamily L N k).flip i.val) t l r| := by
  intro i t hn l r hl hr
  obtain ⟨l₁, el⟩ : ∃ l₁, l₁ = max l ((cfamily L N k).left i.val -
      R ((cfamily L N k).degree i.val)) := ⟨_, rfl⟩
  obtain ⟨r₁, er⟩ : ∃ r₁, r₁ = min r ((cfamily L N k).right i.val +
      R ((cfamily L N k).degree i.val)) := ⟨_, rfl⟩
  have hl₁ : l ≤ l₁ := el ▸ le_max_left _ _
  have hr₁ : r₁ ≤ r := er ▸ min_le_left _ _
  have hl₁' : l₁ ≤ (cfamily L N k).left i.val := el ▸ max_le hl (Nat.sub_le _ _)
  have hr₁' : (cfamily L N k).right i.val ≤ r₁ := er ▸ le_min hr (Nat.le_add_right _ _)
  have nl : (cfamily L N k).left i.val - R ((cfamily L N k).degree i.val) ≤ l₁ :=
    el ▸ le_max_right _ _
  have nr : r₁ ≤ (cfamily L N k).right i.val + R ((cfamily L N k).degree i.val) :=
    er ▸ min_le_right _ _
  have ml : l < l₁ → l₁ + R ((cfamily L N k).degree i.val) ≤ (cfamily L N k).left i.val := by
    intro h
    rcases le_total l ((cfamily L N k).left i.val - R ((cfamily L N k).degree i.val))
      with h' | h'
    · rw [max_eq_right h'] at el
      omega
    · rw [max_eq_left h'] at el
      omega
  have mr : r₁ < r → (cfamily L N k).right i.val + R ((cfamily L N k).degree i.val) ≤ r₁ := by
    intro h
    rcases le_total r ((cfamily L N k).right i.val + R ((cfamily L N k).degree i.val))
      with h' | h'
    · rw [min_eq_left h'] at er
      omega
    · rw [min_eq_right h'] at er
      omega
  have floor := near i t hn l₁ r₁ nl hl₁' hr₁' nr
  have K0 : 0 ≤ 7 * CountSharper.sharperBase := by have := CountSharper.one_le_sharperBase; linarith
  have e0 := Real.rpow_nonneg he α
  have diff := dw_window_margin (good γ ω o L N k) i.val t hl₁ hl₁' hr₁' hr₁ ml mr
    (by positivity) K0 small (Bounds.atoms_bound_two γ ω o L N he hγ hω k hp)
    (hcount_holds γ ω o L N k)
  have mc : ((maskSites ((cfamily L N k).flip i.val)).card : ℝ) ≤
      3 * ((cfamily L N k).degree i.val : ℝ) := by
    exact_mod_cast mask_card_le γ ω o L N k i.val ⟨t, hn⟩
  have q0 : 0 ≤ (7 * CountSharper.sharperBase * (2 * ε ^ α)) ^
      ((R ((cfamily L N k).degree i.val) + 2) / 3) := by positivity
  have n1 : 1 ≤ (cfamily L N k).degree i.val := (cut_pos k).trans (clower L N k i.val)
  have bound : |dw (csnapshot γ ω o L N k).con ((cfamily L N k).flip i.val) t l r -
      dw (csnapshot γ ω o L N k).con ((cfamily L N k).flip i.val) t l₁ r₁| ≤
      ε ^ (κ * ((cfamily L N k).degree i.val : ℝ)) / 2 :=
    calc _ ≤ _ := diff
      _ ≤ 8 * (3 * ((cfamily L N k).degree i.val : ℝ)) * (7 * CountSharper.sharperBase * (2 * ε ^ α)) ^
          ((R ((cfamily L N k).degree i.val) + 2) / 3) := by gcongr
      _ = 24 * ((cfamily L N k).degree i.val : ℝ) * (7 * CountSharper.sharperBase * (2 * ε ^ α)) ^
          ((R ((cfamily L N k).degree i.val) + 2) / 3) := by ring
      _ ≤ _ := hR _ n1
  have tri := abs_sub_abs_le_abs_sub
    (dw (csnapshot γ ω o L N k).con ((cfamily L N k).flip i.val) t l₁ r₁)
    (dw (csnapshot γ ω o L N k).con ((cfamily L N k).flip i.val) t l r)
  rw [abs_sub_comm] at tri
  linarith

/-! ## A linear radius -/

/-- **A linear radius satisfies `hR`.** With `R n = 3·m·n`, the condition
`hR` holds as soon as `96·q^m ≤ ε^κ` (any `q ≥ 0`, `ε ≥ 0`). -/
theorem hR_linear {ε κ q : ℝ} (he : 0 ≤ ε) (hq : 0 ≤ q) (m : ℕ) (hm : 96 * q ^ m ≤ ε ^ κ) :
    ∀ n : ℕ, 1 ≤ n → 24 * (n : ℝ) * q ^ ((3 * (m * n) + 2) / 3) ≤ ε ^ (κ * (n : ℝ)) / 2 := by
  intro n n1
  have e : (3 * (m * n) + 2) / 3 = m * n := by omega
  rw [e, pow_mul, Real.rpow_mul he, Real.rpow_natCast]
  set b := q ^ m
  set A := ε ^ κ
  have b0 : 0 ≤ b := pow_nonneg hq _
  have two : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h48 : (48 : ℝ) ≤ 48 ^ n := by
    calc (48 : ℝ) = 48 ^ 1 := (pow_one _).symm
      _ ≤ 48 ^ n := pow_le_pow_right₀ (by norm_num) n1
  have hb : (2 * b) ^ n ≤ (A / 48) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  have A0 : 0 ≤ A := by linarith
  have An : 0 ≤ A ^ n := pow_nonneg A0 n
  have last : 48 * (A / 48) ^ n ≤ A ^ n := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    calc 48 * A ^ n = A ^ n * 48 := by ring
      _ ≤ A ^ n * 48 ^ n := by gcongr
  have bn : 0 ≤ b ^ n := pow_nonneg b0 n
  calc 24 * (n : ℝ) * b ^ n = (48 * (n : ℝ) * b ^ n) / 2 := by ring
    _ ≤ (48 * 2 ^ n * b ^ n) / 2 := by gcongr
    _ = (48 * (2 * b) ^ n) / 2 := by rw [mul_pow, mul_assoc]
    _ ≤ (48 * (A / 48) ^ n) / 2 := by gcongr
    _ ≤ A ^ n / 2 := by gcongr

/-- **Such a radius exists.** For `0 < ε` and `q < 1` there is `m` with
`96·q^m ≤ ε^κ`; `m` depends only on `ε`, `κ`, `q`. -/
theorem hR_exists {ε κ q : ℝ} (he : 0 < ε) (hq1 : q < 1) :
    ∃ m : ℕ, 96 * q ^ m ≤ ε ^ κ := by
  have pos : 0 < ε ^ κ / 96 := by have := Real.rpow_pos_of_pos he κ; positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one pos hq1
  exact ⟨m, by linarith⟩

/-- **Near windows suffice, linear radius.** `near_floor_suffices` with
`R n = 3·m·n` and the explicit condition `96·q^m ≤ ε^κ`,
`q = 7·sharperBase·2ε^α ≤ 1/2`. -/
theorem near_floor_suffices_linear {ε κ α : ℝ} (he : 0 ≤ ε) (hγ : |γ| ≤ 2 * ε ^ α)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ) (hp : cpassing γ ω o L N ε κ α k)
    (small : 7 * CountSharper.sharperBase * (2 * ε ^ α) ≤ 1/2) (m : ℕ)
    (hm : 96 * (7 * CountSharper.sharperBase * (2 * ε ^ α)) ^ m ≤ ε ^ κ)
    (near : NearFloor ε κ (fun n => 3 * (m * n)) (cfamily L N k) (cut (k+1))
      (csnapshot γ ω o L N k)) :
    ∀ (i : Principal (cfamily L N k) (cut (k+1))) t,
      (csnapshot γ ω o L N k).rows i.val t ≠ 0 →
      ∀ l r, l ≤ (cfamily L N k).left i.val → (cfamily L N k).right i.val ≤ r →
        ε ^ (κ * ((cfamily L N k).degree i.val : ℝ)) / 2 ≤
          |dw (csnapshot γ ω o L N k).con ((cfamily L N k).flip i.val) t l r| := by
  have q0 : 0 ≤ 7 * CountSharper.sharperBase * (2 * ε ^ α) := by
    have := CountSharper.one_le_sharperBase
    have := Real.rpow_nonneg he α
    positivity
  exact near_floor_suffices γ ω o L N he hγ hω k hp small _ (hR_linear he q0 m hm) near

end RunNear

end ImbrieModel.GraphRotation.ConnectorGraded.NearWindows
