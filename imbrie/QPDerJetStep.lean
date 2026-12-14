import imbrie.QPDerJetCalc
import imbrie.QPDerFam

/-! # QPDerJetStep · layers, series, fresh words, the input bound and one step of the prefix, for the
weighted jet inventory of families (copy of `QPDerInvW` §§ layers..advance). -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QPDerJet
open ImbrieModel ImbrieModel.Prefix ImbrieModel.Prefix.Inventory QPDerFam
open Birth.Stage (Numerics)
variable {L N : ℕ}

section step
variable {n : Numerics} {ω : ℝ → Disorder} {o : ℤ} {μ : ℤ → Bool} {t u : ℝ}

theorem mem_ev {b : Bool} {F : List (ℝ → Term L b)} {f : ℝ → Term L b} (h : f ∈ F) (v : ℝ) :
    f v ∈ ev F v := List.mem_map_of_mem h

theorem short_fLayer {gs : List (ℝ → Generator L)} {xs : List (ℝ → Regular L)}
    (hg : ∀ g ∈ gs, QUPreLine.Good ω o μ g) (hx : ∀ x ∈ xs, QUPreLine.Good ω o μ x)
    (sg : ∀ g ∈ gs, Short (g 0)) (sx : ∀ x ∈ xs, Short (x 0)) (k : ℕ) :
    ∀ f ∈ fLayer gs xs k, Short (f 0) := by
  intro f hf
  have := mem_ev hf 0
  rw [ev_fLayer hg hx k 0] at this
  refine short_layer (ev gs 0) (ev xs 0) ?_ ?_ k _ this
  · intro g hg'
    obtain ⟨g', hg'', rfl⟩ := List.mem_map.mp hg'
    exact sg g' hg''
  · intro x hx'
    obtain ⟨x', hx'', rfl⟩ := List.mem_map.mp hx'
    exact sx x' hx''

theorem floor_fLayer {gs : List (ℝ → Generator L)} {xs : List (ℝ → Regular L)}
    (hg : ∀ g ∈ gs, QUPreLine.Good ω o μ g) (hx : ∀ x ∈ xs, QUPreLine.Good ω o μ x) (j : ℕ)
    (hj : ∀ g ∈ gs, j ≤ (g 0).degree) (p : ℕ) : ∀ f ∈ fLayer gs xs p, p * j + 1 ≤ (f 0).degree := by
  intro f hf
  have := mem_ev hf 0
  rw [ev_fLayer hg hx p 0] at this
  refine layer_floor (ev gs 0) (ev xs 0) j ?_ p _ this
  intro g hg'
  obtain ⟨g', hg'', rfl⟩ := List.mem_map.mp hg'
  exact hj g' hg''

theorem layer_inventoryJ (hε : 0 < n.ε) (ht : 0 ≤ t) (gs : List (ℝ → Generator L))
    (xs : List (ℝ → Regular L)) (j : ℕ) {C B X : ℝ} (c0 : 0 ≤ C) (b0 : 0 ≤ B) (x0 : 0 ≤ X)
    (hg : ∀ g ∈ gs, QUPreLine.Good ω o μ g) (hx : ∀ x ∈ xs, QUPreLine.Good ω o μ x)
    (gd : ∀ g ∈ gs, (g 0).degree = j) (sg : ∀ g ∈ gs, Short (g 0)) (sx : ∀ x ∈ xs, Short (x 0))
    (G : ∀ i, invG t u gs j i ≤ C * B ^ j) (V : ∀ d i, invJ n ω o t u xs d i ≤ X * B ^ d)
    (k d : ℕ) (i : ℤ) :
    invJ n ω o t u (fLayer gs xs k) d i ≤ (rate C d) ^ k * (X * B ^ d) := by
  induction k generalizing d i with
  | zero => simpa [fLayer] using V d i
  | succ k ih =>
    have r0 (q : ℕ) : 0 ≤ rate C q := by unfold rate; positivity
    by_cases low : d < j
    · rw [invJ_vanish]
      · positivity [r0 d]
      · intro x hx' eq
        have h := floor_fLayer hg hx j (fun g hg => (gd g hg).ge) (k + 1) x hx'
        rw [Nat.succ_mul] at h
        omega
    · have h := attach_boundJ hε ht gs (fLayer gs xs k) j d i hg (good_fLayer hg hx k) gd sg
          (short_fLayer hg hx sg sx k) G (ih (d - j))
      apply h.trans
      have step : rate C (d - j) ≤ rate C d := by
        unfold rate
        apply mul_le_mul_of_nonneg_right _ c0
        have ht' : ((d - j : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d j
        linarith
      have p := pow_le_pow_left₀ (r0 _) step k
      have factor : B ^ j * B ^ (d - j) = B ^ d := by rw [← pow_add]; congr 1; omega
      calc _ ≤ (4 * (2 * (d : ℝ) + 1)) * (C * B ^ j) * ((rate C d) ^ k * (X * B ^ (d - j))) := by gcongr
           _ = (rate C d) ^ (k + 1) * (X * B ^ d) := by rw [pow_succ, ← factor]; unfold rate; ring

theorem series_inventoryJ (hε : 0 < n.ε) (ht : 0 ≤ t) (gs : List (ℝ → Generator L))
    (xs : List (ℝ → Regular L)) (j : ℕ) {C B X : ℝ} (c0 : 0 ≤ C) (b0 : 0 ≤ B) (x0 : 0 ≤ X)
    (hg : ∀ g ∈ gs, QUPreLine.Good ω o μ g) (hx : ∀ x ∈ xs, QUPreLine.Good ω o μ x)
    (gd : ∀ g ∈ gs, (g 0).degree = j) (sg : ∀ g ∈ gs, Short (g 0)) (sx : ∀ x ∈ xs, Short (x 0))
    (G : ∀ i, invG t u gs j i ≤ C * B ^ j) (V : ∀ d i, invJ n ω o t u xs d i ≤ X * B ^ d)
    (c : ℕ → ℝ) (hc : ∀ m, |c m| ≤ (m.factorial : ℝ)⁻¹) (M d : ℕ) (i : ℤ) :
    (∑ k ∈ Finset.range M, invJ n ω o t u ((fLayer gs xs (k + 1)).map (fScale (c (k + 1)))) d i) ≤
      Real.exp (rate C d) * (X * B ^ d) := by
  let r := rate C d
  have r0 : 0 ≤ r := by dsimp [r, rate]; positivity
  have point (k : ℕ) :
      invJ n ω o t u ((fLayer gs xs (k + 1)).map (fScale (c (k + 1)))) d i ≤
        (r ^ (k + 1) / ((k + 1).factorial : ℝ)) * (X * B ^ d) := by
    apply (invJ_scaled hε.le ht ..).trans
    have h := mul_le_mul (hc (k + 1)) (layer_inventoryJ hε ht gs xs j c0 b0 x0 hg hx gd sg sx G V (k + 1) d i)
      (invJ_nonneg hε.le ht ..) (by positivity)
    apply h.trans_eq
    dsimp [r]
    ring
  apply (Finset.sum_le_sum fun k (_ : k ∈ Finset.range M) => point k).trans
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg x0 (pow_nonneg b0 _))
  apply le_trans _ (Real.sum_le_exp_of_nonneg r0 (M + 1))
  rw [Finset.sum_range_succ']
  simp

structure InputBoundJ (n : Numerics) (ω : ℝ → Disorder) (o : ℤ) (μ : ℤ → Bool) (t u : ℝ)
    (gs : List (ℝ → Generator L)) (off ordinary : List (ℝ → Regular L)) (j : ℕ) (C δ B : ℝ) : Prop where
  grade : ∀ g ∈ gs, (g 0).degree = j
  genShort : ∀ g ∈ gs, Short (g 0)
  offShort : ∀ x ∈ off, Short (x 0)
  ordinaryShort : ∀ x ∈ ordinary, Short (x 0)
  genGood : ∀ g ∈ gs, QUPreLine.Good ω o μ g
  offGood : ∀ x ∈ off, QUPreLine.Good ω o μ x
  ordinaryGood : ∀ x ∈ ordinary, QUPreLine.Good ω o μ x
  genInv : ∀ i, invG t u gs j i ≤ C * B ^ j
  offInv : ∀ d i, invJ n ω o t u off d i ≤ δ * B ^ d
  ordinaryInv : ∀ d i, invJ n ω o t u ordinary d i ≤ (3 * δ) * B ^ d

theorem fresh_inventoryJ (hε : 0 < n.ε) (ht : 0 ≤ t) {gs : List (ℝ → Generator L)}
    {off ordinary : List (ℝ → Regular L)} {j : ℕ} {C δ B : ℝ}
    (h : InputBoundJ n ω o μ t u gs off ordinary j C δ B) (c0 : 0 ≤ C) (δ0 : 0 ≤ δ) (b0 : 0 ≤ B)
    (M d : ℕ) (i : ℤ) : invJ n ω o t u (fFiniteWords M (fCorrection gs off ordinary)) d i ≤
      Real.exp (rate C d) * (4 * δ * B ^ d) := by
  let p (m : ℕ) := (m : ℝ) / (m + 1).factorial
  let f (m : ℕ) := (m.factorial : ℝ)⁻¹
  have hp (m : ℕ) : |p m| ≤ (m.factorial : ℝ)⁻¹ := by
    dsimp [p]
    rw [abs_of_nonneg (by positivity), Nat.factorial_succ, Nat.cast_mul, inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have P := series_inventoryJ hε ht gs off j c0 b0 δ0 h.genGood h.offGood h.grade h.genShort h.offShort
    h.genInv h.offInv p hp M d i
  have F := series_inventoryJ hε ht gs ordinary j c0 b0 (mul_nonneg (by norm_num) δ0) h.genGood
    h.ordinaryGood h.grade h.genShort h.ordinaryShort h.genInv h.ordinaryInv f
    (fun _ => (abs_of_nonneg (by positivity)).le) M d i
  rw [invJ_finiteWords]
  simp only [fCorrection, invJ_append, Finset.sum_add_distrib]
  apply (add_le_add P F).trans_eq
  ring

end step

end QPDerJet
