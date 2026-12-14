import imbrie.ReserveFunction

/-! # PR: reserve preservation (`fixgeom:certificate-reserve`, 2247–2283) and the replayed nodes
(`fixgeom:certificate-replay`, item 4, 2630–2656)

`F = ReserveFunction.F p Arec Cs` is the reserve function of `fixgeom:certificate-arithmetic`.
A waiting certificate of weight `u` and mass `x` has reserve `K x ≤ F u`; a processed one has
`y ≤ F v`. A geometric merger has `m ≤ x + y + Ag min(x,y)^p`.

* `reserve_ww`, `reserve_wp`: the merge clauses of the lemma, for `K ≥ 1`, `G ≥ 1`,
  `Arec ≥ K Ag + G (K-1)`;
* `reserve_fresh`: the fresh waiting leaf;
* `replayed_gap`: enlarged children of no smaller mass keep the old merger bound.
-/

noncomputable section

namespace PR

open ImbrieModel.ReserveFunction

variable {p Arec Cs : ℝ}

/-- `min(x,y)^p ≤ min(F u, F v)^p` once `x ≤ F u`, `y ≤ F v`, `x, y ≥ 1`. -/
lemma min_rpow_le {x y X Y : ℝ} (hp : 1 < p) (hx : 1 ≤ x) (hy : 1 ≤ y) (hX : x ≤ X)
    (hY : y ≤ Y) : min x y ^ p ≤ min X Y ^ p :=
  Real.rpow_le_rpow (le_trans zero_le_one (le_min hx hy)) (min_le_min hX hY) (by linarith)

/-- Waiting–waiting merger (2263–2265). -/
theorem reserve_ww (hp1 : 1 < p) (hp2 : p < 2) (hA : 0 ≤ Arec)
    (hC : 1 - alpha p ≤ Cs * alpha p) {K Ag u v x y m : ℝ} (hK : 1 ≤ K)
    (hArec : K * Ag ≤ Arec) (hu : 1 ≤ u) (hv : 1 ≤ v) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hFu : K * x ≤ F p Arec Cs u) (hFv : K * y ≤ F p Arec Cs v)
    (hm : m ≤ x + y + Ag * min x y ^ p) :
    K * m ≤ F p Arec Cs (u + v) := by
  have hFu1 : 1 ≤ F p Arec Cs u := (one_le_mul_of_one_le_of_one_le hK hx).trans hFu
  have hFv1 : 1 ≤ F p Arec Cs v := (one_le_mul_of_one_le_of_one_le hK hy).trans hFv
  have sup := F_superadditive_min hp1 hp2 hA hC hu hv hFu1 hFv1
  have hmin := min_rpow_le (p := p) hp1 hx hy (X := F p Arec Cs u) (Y := F p Arec Cs v)
    ((le_mul_of_one_le_left (by linarith) hK).trans hFu)
    ((le_mul_of_one_le_left (by linarith) hK).trans hFv)
  have hM : 0 ≤ min x y ^ p := Real.rpow_nonneg (by positivity) _
  have : K * Ag * min x y ^ p ≤ Arec * min (F p Arec Cs u) (F p Arec Cs v) ^ p := by
    calc K * Ag * min x y ^ p ≤ Arec * min x y ^ p := mul_le_mul_of_nonneg_right hArec hM
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin hA
  have hKm := mul_le_mul_of_nonneg_left hm (show 0 ≤ K by linarith)
  linarith

/-- `y ≤ G min(x,y)^p` when `1 ≤ x, y`, `y ≤ G x`, `G ≥ 1` (2272–2273). -/
lemma le_G_min_rpow {G x y : ℝ} (hp : 1 < p) (hG : 1 ≤ G) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hyx : y ≤ G * x) : y ≤ G * min x y ^ p := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    have : x ≤ x ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx hp.le
    exact hyx.trans (mul_le_mul_of_nonneg_left this (by linarith))
  · rw [min_eq_right h]
    have : y ≤ y ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hy hp.le
    exact this.trans (le_mul_of_one_le_left (by linarith) hG)

/-- Waiting–processed merger (2265–2274): waiting child `(u, x)`, processed child `(v, y)` with
`y ≤ G x`. The parent is waiting. -/
theorem reserve_wp (hp1 : 1 < p) (hp2 : p < 2) (hA : 0 ≤ Arec)
    (hC : 1 - alpha p ≤ Cs * alpha p) {K G Ag u v x y m : ℝ} (hK : 1 ≤ K) (hG : 1 ≤ G)
    (hArec : K * Ag + G * (K - 1) ≤ Arec) (hu : 1 ≤ u) (hv : 1 ≤ v) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hFu : K * x ≤ F p Arec Cs u) (hFv : y ≤ F p Arec Cs v) (hyx : y ≤ G * x)
    (hm : m ≤ x + y + Ag * min x y ^ p) :
    K * m ≤ F p Arec Cs (u + v) := by
  have hFu1 : 1 ≤ F p Arec Cs u := (one_le_mul_of_one_le_of_one_le hK hx).trans hFu
  have hFv1 : 1 ≤ F p Arec Cs v := by linarith
  have sup := F_superadditive_min hp1 hp2 hA hC hu hv hFu1 hFv1
  have hmin := min_rpow_le (p := p) hp1 hx hy (X := F p Arec Cs u) (Y := F p Arec Cs v)
    ((le_mul_of_one_le_left (by linarith) hK).trans hFu) hFv
  have hM : 0 ≤ min x y ^ p := Real.rpow_nonneg (by positivity) _
  have hyM := le_G_min_rpow hp1 hG hx hy hyx
  have h1 : Arec * min x y ^ p ≤ Arec * min (F p Arec Cs u) (F p Arec Cs v) ^ p :=
    mul_le_mul_of_nonneg_left hmin hA
  have h2 : (K * Ag + G * (K - 1)) * min x y ^ p ≤ Arec * min x y ^ p :=
    mul_le_mul_of_nonneg_right hArec hM
  have h3 : (K - 1) * y ≤ (K - 1) * (G * min x y ^ p) :=
    mul_le_mul_of_nonneg_left hyM (by linarith)
  have hKm := mul_le_mul_of_nonneg_left hm (show 0 ≤ K by linarith)
  linarith

/-- A fresh waiting leaf of weight `a ≥ 1` and mass at most `κ a` has the waiting reserve, when
`Cs ≥ cs + log(K κ) + 1/(α e)` (2279–2280). -/
theorem reserve_fresh (hp1 : 1 < p) (hA : 0 ≤ Arec) {K κ a m : ℝ} (hK : 1 ≤ K) (hκ : 1 ≤ κ)
    (hC : cs Arec p + Real.log (K * κ) + 1 / (alpha p * Real.exp 1) ≤ Cs) (ha : 1 ≤ a)
    (hm : m ≤ κ * a) : K * m ≤ F p Arec Cs a := by
  have h1 := linear_le_F hp1 hA (one_le_mul_of_one_le_of_one_le hK hκ) hC ha
  have h2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ K by linarith)
  linarith

/-- Replayed node: enlarged children of no smaller mass and a gap no larger than the old one
keep the old merger bound (2632–2636). -/
theorem replayed_gap (hp : 1 < p) {Ag x₀ y₀ x y g₀ g : ℝ} (hAg : 0 ≤ Ag) (hx₀ : 1 ≤ x₀)
    (hy₀ : 1 ≤ y₀) (hx : x₀ ≤ x) (hy : y₀ ≤ y) (hg : g ≤ g₀)
    (hold : g₀ ≤ Ag * min x₀ y₀ ^ p) : g ≤ Ag * min x y ^ p :=
  hg.trans (hold.trans (mul_le_mul_of_nonneg_left (min_rpow_le (p := p) hp hx₀ hy₀ hx hy) hAg))

end PR
