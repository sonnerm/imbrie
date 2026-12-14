import imbrie.QFEgTh

/-! # QFEgCnt · the per-tag counts `hcnt` of `QFEgTh.wProdOff_of_theta`

QA workflow, round five, track `enggeo`, task `T1-cnt`. New file; no existing file edited.

(A) `card_eq_dist_le`: pairwise disjoint supports each containing a site at distance `d i` from `k`: at most one
index at distance `0`, at most two at distance `n ≥ 1` (witnesses lie in `{k+n, k-n}`; disjointness makes the
choice of witness injective). (B) `sum_pow_le`: `∑ q ^ d i ≤ (1+q)/(1-q)`. (C) the real-exponent form.
(D) `hcnt_of_disjoint`: the shape of `hcnt` of `wProdOff_of_theta`, from disjointness of the supports of the
births of one tag. -/

noncomputable section
open scoped BigOperators Classical

namespace QFEgCnt

/-- (A) -/
theorem card_eq_dist_le {ι : Type*} [DecidableEq ι] (I : Finset ι) (Sg : ι → Finset ℤ)
    (hdis : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (Sg i) (Sg i')) (k : ℤ) (d : ι → ℕ)
    (hd : ∀ i ∈ I, ∃ s ∈ Sg i, (s - k).natAbs = d i) (n : ℕ) :
    (I.filter (fun i => d i = n)).card ≤ if n = 0 then 1 else 2 := by
  choose! w hwS hwd using hd
  have hmaps : ∀ i ∈ I.filter (fun i => d i = n),
      w i ∈ (if n = 0 then ({k} : Finset ℤ) else {k + n, k - n}) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have h1 := hwd i hi.1
    have h2 := hi.2
    rw [h2] at h1
    split_ifs with hn
    · subst hn
      simp only [Finset.mem_singleton]
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  have hinj : Set.InjOn w ↑(I.filter (fun i => d i = n)) := by
    intro i hi i' hi' h
    by_contra hne
    have hi1 : i ∈ I := (Finset.mem_filter.1 hi).1
    have hi2 : i' ∈ I := (Finset.mem_filter.1 hi').1
    exact Finset.disjoint_left.mp (hdis i hi1 i' hi2 hne) (hwS i hi1) (h ▸ hwS i' hi2)
  calc (I.filter (fun i => d i = n)).card
      ≤ (if n = 0 then ({k} : Finset ℤ) else {k + n, k - n}).card :=
        Finset.card_le_card_of_injOn w hmaps hinj
    _ ≤ if n = 0 then 1 else 2 := by
        split_ifs
        · simp
        · exact Finset.card_le_two

/-- geometric partial sums -/
theorem geo_aux (q : ℝ) (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1), (if n = 0 then (1 : ℝ) else 2) * q ^ n) * (1 - q)
      ≤ (1 + q) - 2 * q ^ (m + 1) := by
  induction m with
  | zero => simp; linarith
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul]
    have h : (if m + 1 = 0 then (1 : ℝ) else 2) = 2 := by simp
    rw [h]
    have : (2 : ℝ) * q ^ (m + 1) * (1 - q) = 2 * q ^ (m + 1) - 2 * q ^ (m + 1 + 1) := by ring
    linarith

/-- (B) -/
theorem sum_pow_le {ι : Type*} [DecidableEq ι] (I : Finset ι) (Sg : ι → Finset ℤ)
    (hdis : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (Sg i) (Sg i')) (k : ℤ) (d : ι → ℕ)
    (hd : ∀ i ∈ I, ∃ s ∈ Sg i, (s - k).natAbs = d i) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ i ∈ I, q ^ d i ≤ (1 + q) / (1 - q) := by
  have hq : 0 < 1 - q := by linarith
  have hmaps : ∀ i ∈ I, d i ∈ Finset.range (I.sup d + 1) := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := d) hi))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ n ∈ Finset.range (I.sup d + 1),
      ∑ i ∈ I.filter (fun i => d i = n), q ^ d i ≤ (if n = 0 then (1 : ℝ) else 2) * q ^ n := by
    intro n _
    have e : ∑ i ∈ I.filter (fun i => d i = n), q ^ d i
        = ((I.filter (fun i => d i = n)).card : ℝ) * q ^ n := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.sum_const,
        nsmul_eq_mul]
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0 n)
    have := card_eq_dist_le I Sg hdis k d hd n
    split_ifs at this ⊢ <;> exact_mod_cast this
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [le_div_iff₀ hq]
  have := geo_aux q (I.sup d)
  have h2 : 0 ≤ q ^ (I.sup d + 1) := pow_nonneg hq0 _
  linarith

/-- (C) -/
theorem sum_rpow_le {ι : Type*} [DecidableEq ι] (I : Finset ι) (Sg : ι → Finset ℤ)
    (hdis : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (Sg i) (Sg i')) (k : ℤ) (dq : ι → ℝ)
    (hd : ∀ i ∈ I, ∃ s ∈ Sg i, (((s - k).natAbs : ℕ) : ℝ) ≤ dq i) {ε δ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (hδ : 0 < δ) :
    ∑ i ∈ I, ε ^ (δ * dq i) ≤ (1 + ε ^ δ) / (1 - ε ^ δ) := by
  have hq0 : 0 < ε ^ δ := Real.rpow_pos_of_pos hε0 δ
  have hq1 : ε ^ δ < 1 := Real.rpow_lt_one hε0.le hε1 hδ
  have hex : ∀ i : ι, ∃ s : ℤ, i ∈ I → s ∈ Sg i ∧ (((s - k).natAbs : ℕ) : ℝ) ≤ dq i := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨s, hs, h⟩ := hd i hi
      exact ⟨s, fun _ => ⟨hs, h⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose w hw using hex
  have hd' : ∀ i ∈ I, ∃ s ∈ Sg i, (s - k).natAbs = (fun i => (w i - k).natAbs) i :=
    fun i hi => ⟨w i, (hw i hi).1, rfl⟩
  have key := sum_pow_le I Sg hdis k (fun i => (w i - k).natAbs) hd' hq0.le hq1
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) key
  have hle : (((w i - k).natAbs : ℕ) : ℝ) ≤ dq i := (hw i hi).2
  rw [Real.rpow_mul hε0.le, ← Real.rpow_natCast (ε ^ δ)]
  exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hle

open QUO2aRun QPFRow in
/-- (D) the shape of `hcnt` of `QFEgTh.wProdOff_of_theta`. -/
theorem hcnt_of_disjoint (ρ : FormalRow) (rt : RouteG ρ) (S : Finset ρ.κ) (Hom : Bix → Prop)
    (Ld : QPGeoFz.Ledg) {δ : ℝ} (hδ : 0 < δ) (h0 : 0 < Ld.ε) (h1 : Ld.ε < 1)
    (dq : Bix → ρ.κ → ℝ) (Sg : Bix → Finset ℤ) (site : ρ.κ → ℤ)
    (hdis : ∀ i, ∀ b ∈ (IxG rt).filter (fun b => QPGeoFz.tagB ρ b = i ∧ ¬ Hom b),
      ∀ b' ∈ (IxG rt).filter (fun b => QPGeoFz.tagB ρ b = i ∧ ¬ Hom b), b ≠ b' →
        Disjoint (Sg b) (Sg b'))
    (hd : ∀ k ∈ S, ∀ b ∈ IxG rt, ¬ Hom b →
      ∃ s ∈ Sg b, (((s - site k).natAbs : ℕ) : ℝ) ≤ dq b k)
    (hD : (1 + Ld.ε ^ δ) / (1 - Ld.ε ^ δ) ≤ Ld.Dbar) :
    ∀ k ∈ S, ∀ i, ∑ b ∈ (IxG rt).filter (fun b => QPGeoFz.tagB ρ b = i ∧ ¬ Hom b),
      Ld.ε ^ (δ * dq b k) ≤ Ld.Dbar := by
  intro k hk i
  refine le_trans (sum_rpow_le _ Sg (hdis i) (site k) (fun b => dq b k) ?_ h0 h1 hδ) hD
  intro b hb
  have := Finset.mem_filter.1 hb
  exact hd k hk b this.1 this.2.2

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun QUO2aRun QUO2a QPFRow QPFRowGen
  QPRun QPDRA2 in
/-- Consumer check: `QFEgTh.wProdOff_of_theta` accepts `hcnt_of_disjoint` as its `hcnt`; every other hypothesis
is a variable. -/
example (ρ : FormalRow) (rt : RouteG ρ) (D : Set (ρ.κ → ℝ)) (S : Finset ρ.κ)
    (J : Bix → (ρ.κ → ℝ) → ℝ) (θ : Bix → ρ.κ → ℝ) (Ld : QPGeoFz.Ledg) (φ : ρ.κ → ℝ) (Hom : Bix → Prop)
    {A1 A2 a t s w δ κ : ℝ} (dq : Bix → ρ.κ → ℝ) (e j : Bix → ℝ)
    (h0 : 0 < Ld.ε) (h1 : Ld.ε < 1) (hA0 : 0 ≤ Ld.A) (hlam : 0 ≤ Ld.lam) (hA2 : 0 ≤ A2)
    (hA : A1 * (2 * A2) ≤ Ld.A * Ld.ε ^ (-a))
    (hκ : 0 < κ) (hr : 0 ≤ Ld.r) (hrκ : Ld.r ≤ 320 * κ) (hw : Ld.r / 2 + δ ≤ w)
    (hη : 0 ≤ 160 - Ld.r / (2 * κ) - 108 * Ld.r - (Ld.us - Ld.r) - (t + s))
    (hnum : (Ld.us - Ld.r) + a ≤
      (160 - Ld.r / (2 * κ) - 108 * Ld.r - (Ld.us - Ld.r) - (t + s)) * 40)
    (hJ0 : ∀ b ∈ IxG rt, ¬ Hom b → ∀ y ∈ D, 0 ≤ J b y)
    (hJ : ∀ b ∈ IxG rt, ¬ Hom b → ∀ y ∈ D,
      J b y ≤ A1 * Ld.ε ^ (160 * max ((QPGeoFz.tagB ρ b : ℕ) : ℝ) (κ * e b)))
    (hθ : ∀ b ∈ IxG rt, ¬ Hom b → ∀ k ∈ S,
      θ b k ≤ A2 * Ld.ε ^ (-(t * ((QPGeoFz.tagB ρ b : ℕ) : ℝ))) * Ld.ε ^ (w * dq b k))
    (hcard : ∀ b ∈ IxG rt, ¬ Hom b →
      Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) ≤
        Ld.ε ^ (-(s * ((QPGeoFz.tagB ρ b : ℕ) : ℝ))))
    (hP : ∀ b ∈ IxG rt, ¬ Hom b → (40 : ℝ) ≤ ((QPGeoFz.tagB ρ b : ℕ) : ℝ))
    (hdq : ∀ b ∈ IxG rt, ¬ Hom b → ∀ k ∈ S, 0 ≤ dq b k)
    (hj : ∀ b ∈ IxG rt, ¬ Hom b → j b ≤ 216 * ((QPGeoFz.tagB ρ b : ℕ) : ℝ))
    (hd : ∀ b ∈ IxG rt, ¬ Hom b → ∀ k ∈ S, 2 * φ k ≤ dq b k + j b + e b)
    (Sg : Bix → Finset ℤ) (site : ρ.κ → ℤ) (hδ : 0 < δ)
    (hdis : ∀ i, ∀ b ∈ (IxG rt).filter (fun b => QPGeoFz.tagB ρ b = i ∧ ¬ Hom b),
      ∀ b' ∈ (IxG rt).filter (fun b => QPGeoFz.tagB ρ b = i ∧ ¬ Hom b), b ≠ b' →
        Disjoint (Sg b) (Sg b'))
    (hdist : ∀ k ∈ S, ∀ b ∈ IxG rt, ¬ Hom b →
      ∃ s ∈ Sg b, (((s - site k).natAbs : ℕ) : ℝ) ≤ dq b k)
    (hD : (1 + Ld.ε ^ δ) / (1 - Ld.ε ^ δ) ≤ Ld.Dbar) :
    QFGeoLedP.WProdOff rt D S J (QRM12.Mθ ρ 2 θ) Ld φ Hom :=
  QFEgTh.wProdOff_of_theta ρ rt D S J θ Ld φ Hom dq e j h0 h1.le hA0 hlam hA2 hA hκ hr hrκ hw hη hnum
    hJ0 hJ hθ hcard hP hdq hj hd
    (hcnt_of_disjoint ρ rt S Hom Ld hδ h0 h1 dq Sg site hdis hdist hD)

end QFEgCnt
