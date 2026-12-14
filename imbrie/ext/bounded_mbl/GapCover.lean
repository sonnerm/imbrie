import imbrie.ext.bounded_mbl.GapHistory

/-! # Collar histories with failed physical gap tests at arbitrary lengths -/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

/-- The sites of `S` are tiled by disjoint positive-length physical intervals.
Every tile fails its own length-dependent many-body gap test. -/
def gapCover (J Δ : ℝ) (δ : ℕ → ℝ) (S : Finset ℕ) : Set Disorder :=
  {ω | ∃ A ⊆ S, ∃ m : ℕ → ℕ, (∀ a ∈ A, 0 < m a) ∧
    (∀ a ∈ A, ∀ b ∈ A, a < b → a + m a ≤ b) ∧
    S = A.biUnion (fun a => Finset.Ico a (a+m a)) ∧
    ∀ a ∈ A, ¬ BoxSep J Δ ω a (m a) (δ (m a))}

/-- Once the starts are chosen, every covered site belongs to the most recent start. -/
private def tileSites (S A : Finset ℕ) (a : ℕ) : Finset ℕ :=
  S.filter fun x => a ≤ x ∧ ∀ b ∈ A, a < b → x < b

private theorem tileSites_eq {S A : Finset ℕ} {m : ℕ → ℕ}
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a < b → a + m a ≤ b)
    (hcov : S = A.biUnion (fun a => Finset.Ico a (a+m a))) {a : ℕ} (ha : a ∈ A) :
    tileSites S A a = Finset.Ico a (a+m a) := by
  ext x
  simp only [tileSites, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨hx, hax, hnext⟩
    rw [hcov, Finset.mem_biUnion] at hx
    obtain ⟨b, hb, hbx⟩ := hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hbx
    rcases lt_trichotomy b a with h | rfl | h
    · have := hsep b hb a ha h; omega
    · exact ⟨hax, hhi⟩
    · have := hnext b hb h; omega
  · rintro ⟨hax,hx⟩
    refine ⟨hcov ▸ Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_Ico.mpr ⟨hax,hx⟩⟩, hax, ?_⟩
    exact fun b hb hab => hx.trans_le (hsep a ha b hb hab)

/-- Every proposed tiling of `S` costs a factor `q` per site under LLA.
There are at most two choices per site for the set of interval starts. -/
theorem LLA.law_gapCover_le {J Δ ν C : ℝ} (h : LLA J Δ ν C) (δ : ℕ → ℝ) {q : ℝ≥0∞}
    (hδ : ∀ n, 0 < n → 0 < δ n)
    (hrate : ∀ n, 0 < n → ENNReal.ofReal ((δ n)^ν * C^n) ≤ q^n) (S : Finset ℕ) :
    law (gapCover J Δ δ S) ≤ (2*q)^S.card := by
  classical
  let E (A : Finset ℕ) : Set Disorder := {ω | ∃ m : ℕ → ℕ, (∀ a ∈ A, 0 < m a) ∧
    (∀ a ∈ A, ∀ b ∈ A, a < b → a + m a ≤ b) ∧
    S = A.biUnion (fun a => Finset.Ico a (a+m a)) ∧
    ∀ a ∈ A, ¬ BoxSep J Δ ω a (m a) (δ (m a))}
  have hE (A : Finset ℕ) : law (E A) ≤ q^S.card := by
    rcases (E A).eq_empty_or_nonempty with hempty | ⟨ω₀, m, hpos, hsep, hcov, _⟩
    · simp [hempty]
    let o : A → ℕ := fun a => a.val
    let len : A → ℕ := fun a => m a
    have disj : Function.Injective (fun p : (i : A) × Fin (len i) => o p.1 + p.2.val) := by
      rintro ⟨a,x⟩ ⟨b,y⟩ he
      change a.val + x.val = b.val + y.val at he
      have hx : x.val < m a := x.isLt
      have hy : y.val < m b := y.isLt
      have hab : a = b := by
        apply Subtype.ext
        rcases lt_trichotomy a.val b.val with hlt | heq | hgt
        · have := hsep a a.2 b b.2 hlt; omega
        · exact heq
        · have := hsep b b.2 a a.2 hgt; omega
      subst b
      have hxy : x = y := Fin.ext (Nat.add_left_cancel he)
      subst y
      rfl
    have hsub : E A ⊆ {ω | ∀ a ∈ (Finset.univ : Finset A), ¬ BoxSep J Δ ω (o a) (len a) (δ (len a))} := by
      rintro ω ⟨m', _, hsep', hcov', hb⟩ a _
      have heq := (tileSites_eq hsep hcov a.property).symm.trans (tileSites_eq hsep' hcov' a.property)
      have hm : m a = m' a := by simpa using congrArg Finset.card heq
      change ¬ BoxSep J Δ ω a (m a) (δ (m a))
      simpa only [hm] using hb a a.2
    have hs : S.card = ∑ a : A, len a := by
      rw [hcov, Finset.card_biUnion]
      · simp [len, A.sum_attach m]
      · intro a ha b hb hab
        apply Finset.disjoint_left.mpr
        intro x hx hy
        obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hx
        obtain ⟨h3,h4⟩ := Finset.mem_Ico.mp hy
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have := hsep a ha b hb hlt; omega
        · have := hsep b hb a ha hgt; omega
    calc
      _ ≤ _ := (measure_mono hsub).trans (h.law_disjoint_box_failures_le o len disj
        (fun a => δ (len a)) Finset.univ (fun a _ => hδ _ (hpos a a.2)))
      _ ≤ ∏ a : A, q^(len a) := Finset.prod_le_prod fun a _ => hrate _ (hpos a a.2)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, hs]
  have hsub : gapCover J Δ δ S ⊆ ⋃ A ∈ S.powerset, E A := by
    rintro ω ⟨A,hA,m,hm⟩
    exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_powerset.mpr hA, m, hm⟩
  calc
    _ ≤ _ := (measure_mono hsub).trans (measure_biUnion_finset_le ..)
    _ ≤ ∑ _A ∈ S.powerset, q^S.card := Finset.sum_le_sum fun A _ => hE A
    _ = _ := by simp [nsmul_eq_mul, mul_pow]

/-- All interval lengths, offsets and tree histories are included. At each scale
the LLA threshold costs at most `(1/128)^n` for a failed physical `n`-site box. -/
theorem LLA.law_largeGapCoverHull_le {J Δ ν C κ : ℝ} (h : LLA J Δ ν C)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < n → 0 < δ n)
    (hrate : ∀ n, 0 < n → ENNReal.ofReal ((δ n)^ν * C^n) ≤ (ENNReal.ofReal (1/128))^n)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (i s : ℕ) :
    law (BondHistory.largeHull (gapCover J Δ δ) κ i s) ≤
      (2 : ℝ≥0∞)⁻¹ ^ ⌈(s : ℝ)^collarExponent κ⌉₊ := by
  apply BondHistory.law_largeHull_le (h.law_gapCover_le δ hδ hrate) _ hκ hκ1
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- An explicit exponential gap scale that works for every positive LLA exponent. -/
def historyGap (ν C : ℝ) (n : ℕ) : ℝ := ((1 / (128*(1+|C|)))^n : ℝ) ^ (1/ν)

/-- An interval clipped at a chain boundary can still be tested at the
threshold for its entire proposed length. -/
theorem historyGap_rate_of_le {ν : ℝ} (hν : 0 < ν) (C : ℝ) {m n : ℕ} (hm : m ≤ n) :
    ENNReal.ofReal ((historyGap ν C n)^ν*C^m) ≤ (ENNReal.ofReal (1/128))^n := by
  unfold historyGap
  rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hν.ne',Real.rpow_one,
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/128)]
  apply ENNReal.ofReal_le_ofReal
  have hc : C^m ≤ (1+|C|)^n := calc
    _ ≤ |C|^m := by simpa only [abs_pow] using le_abs_self (C^m)
    _ ≤ (1+|C|)^m := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
    _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg C]) hm
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; field_simp

/-- Under LLA alone, a physical hull built from disjoint failed boxes at the
specified thresholds satisfies the stretched-exponential estimate. -/
theorem LLA.law_historyGapHull_le {J Δ ν C κ : ℝ} (h : LLA J Δ ν C) (hν : 0 < ν)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (i s : ℕ) :
    law (BondHistory.largeHull (gapCover J Δ (historyGap ν C)) κ i s) ≤
      (2 : ℝ≥0∞)⁻¹ ^ ⌈(s : ℝ)^collarExponent κ⌉₊ := by
  exact h.law_largeGapCoverHull_le _ (fun n _ => Real.rpow_pos_of_pos (by positivity) _)
    (fun n _ => historyGap_rate_of_le hν C (le_refl n)) hκ hκ1 i s

/-- The physical LLA history bound with a site collar and the padded span. -/
theorem LLA.law_collaredHistoryGapHull_le {J Δ ν C κ : ℝ} (h : LLA J Δ ν C) (hν : 0 < ν)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (i s : ℕ) :
    law (BondHistory.collaredHull (gapCover J Δ (historyGap ν C)) κ i s) ≤
      (2 : ℝ≥0∞)⁻¹ ^ ⌈((s : ℝ)/3)^collarExponent κ⌉₊ := by
  apply BondHistory.law_collaredHull_le (h.law_gapCover_le _ (fun n _ => Real.rpow_pos_of_pos (by positivity) _)
    (fun n _ => historyGap_rate_of_le hν C (le_refl n))) _ hκ hκ1
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
  norm_num

end BoundedMBL
