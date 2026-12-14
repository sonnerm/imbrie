import imbrie.SMTypeII
import imbrie.StretchedBoxCoords
import imbrie.QPCyl
import imbrie.ext.bounded_mbl.DressedWindowMoment

/-! # QPT2Moment · the per-class Type II price for an abstract certified class (package T2B)

Round QA, wave 1, package T2B of `QP_workorder.md`. Paper source: `CP2_Event_Prices.md` (CP2-P)
§§6.1–6.5, (6.1)–(6.8); review `CP2_Judge_Prices.md`, addendum on §§6.1–6.5.

A **certified class** (`CertClass`) is the data CP2-P §6.1 attaches to one member `c` of the
Type II catalogue: a finite set `coords` of disorder coordinates (the local input `x_Q`), the
domain `D_c` (unit/hard domain with the angular tests), the kept rows `F_h`, the integer `q_c`,
the Hölder groups with their pivot blocks, the slopes and the radial tags. Its envelope is CP2-P
§6.5's

  `Z_c = ε^{−(ρ+κC_E)n} τ₀^{−q_c} ∏_h max(1, |F_h|^{−1})`     (`|0|^{−1} = ∞`),

and its bad event is `{D_c, Z_c > e^{−Cn} ε^{−n}}` (`CertClass.event`).

The **Y checks** of CP2-P §6.1 that the analysis consumes are the fields of `Cert` (a `Prop`):
row count `≤ Vn`, at most `G_H` groups with disjoint pivot blocks (a block map is a function, so
blocks of one group are disjoint automatically), the radial tag budget `Σ m ≤ C_Σ n`, `q_c ≤ Vn`,
pivot dimensions `≤ C_R max(1,m)`, slopes `≥ g₀ ε^{κ_B m}` (ordinary rows: tag `0`), the
coordinate budget `|coords| ≤ C_κ n` (CP2-P §6.6: `|Q| ≤ C_seed n`), measurability, and the
weighted row dominance of each group in increment form along joint dilations of its pivot blocks
(`SMRows.RowsExpandOn`; this is what the separation/upper-entry checks give through CP2-P §6.3).

**Headline** `CertClass.law_event_le`:

  `law P (c.event K ε n) ≤ e^{E_* n} ε^{η n}`,  `η = (1 − ρ − κC_E − κ_B C_Σ)/(2G_H)`,

with the explicit `E_* = Consts.Estar` (independent of `ε`, `n`, the class, the volume).

Route (each step proved in the repository, no open hypothesis):
* weighted Jacobian lemma (6.1)–(6.3) in increment form: `SLExpand.volume_le_of_rows` (expansion
  in weighted sup norms ⇒ volume bound through Hausdorff measure, no area formula needed), its
  principal subsystems `SMRows.rectangle`;
* cube-polar decomposition in all blocks: `SMMulti.multiPolar`;
* group moments and Hölder over the groups (6.5)–(6.6): `SLTypeII.typeII_price`,
  assembled with Markov in `SMTypeII.price`;
* here: the passage from `law P` to the coordinates of the class (`law_sample`), the raw bound
  `CertClass.law_event_le_raw`, and the arithmetic of (6.7)–(6.8) (`pivot_factor_le`,
  `holder_factor_le`, `density_le`, `one_add_cost_le`).

Also here: `CertClass.event_depOn` (locality) and the witness `Witness.cert` (the checks hold for
a one-row class; its event contains `{field 0 = 0}`).

Differences from the paper's constant (6.7), none affecting `η`: the density factor is charged on
all coordinates of the class (`(2ρ₀)^{|coords|}`, `|coords| ≤ C_κ n`) instead of the pivot
coordinates only; the Hölder/dyadic factor is `(2 + 6K_J)` per row instead of `K_m^{s}…`; the
pivot factor is `K_m e^{m} ε^{−κ_B m}` per row with power `s`. The group domain is `D_c` itself:
`SLExpand` needs no product structure of the fibers, so the paper's step of dropping the other
groups' angular tests (`D_T ⊇ D_c`) is not needed.
-/

noncomputable section
open MeasureTheory Finset
open BoundedMBL.DressedWindowMoment
open scoped ENNReal

namespace ImbrieModel.QPT2Moment

/-! ## Reading a coordinate of the disorder -/

/-- The value of the disorder at the coordinate `p = (site, channel)`. -/
def rd (ω : Disorder) (p : ℤ × Fin 3) : ℝ :=
  if p.2 = 0 then field ω p.1 else if p.2 = 1 then transverse ω p.1 else bond ω p.1

/-- The local input on a finite set of coordinates. -/
def sample (S : Finset (ℤ × Fin 3)) (ω : Disorder) : S → ℝ := fun k => rd ω k.1

/-- The local input on a finite set of coordinates has the product law of the marginals. -/
theorem law_sample (P : DisorderLaw) (S : Finset (ℤ × Fin 3)) :
    MeasurePreserving (sample S) (law P) (Measure.pi fun k : S => P.marginal k.1) :=
  StretchedBoxCoords.measurePreserving_addresses P (fun k : S => k.1) Subtype.val_injective

/-! ## Constants and classes -/

/-- The constants of the per-class price (CP2-P §§6.4–6.5). -/
structure Consts where
  /-- row budget: at most `V n` kept rows, `q_c ≤ V n` -/
  V : ℝ
  /-- coordinate budget: at most `Cκ n` coordinates -/
  Cκ : ℝ
  /-- radial tag budget `Σ m ≤ C_Σ n` -/
  Csig : ℝ
  /-- pivot dimension per radial tag (`C_R = 3K_Q + 1`) -/
  CR : ℝ
  /-- slope floor: `g ≥ g₀ ε^{κ_B m}` (`g₀ = 1 − η₀` for radial rows; ordinary slopes `> 1`) -/
  g0 : ℝ
  /-- the weighted dominance constant `η_J < 1` of (6.4) -/
  ηJ : ℝ
  /-- number of Hölder groups `G_H` -/
  GH : ℕ
  /-- envelope exponents -/
  ρ : ℝ
  κ : ℝ
  CE : ℝ
  κB : ℝ
  /-- threshold prefactor `e^{−Cn}` -/
  C : ℝ
  /-- hard threshold `τ₀` -/
  τ0 : ℝ

namespace Consts

variable (K : Consts)

/-- `s = 1/(2G_H)`. -/
def s : ℝ := 1 / (2 * K.GH)

/-- `η = s (1 − ρ − κC_E − κ_B C_Σ)` (CP2-P (6.8)). -/
def η : ℝ := K.s * (1 - K.ρ - K.κ * K.CE - K.κB * K.Csig)

/-- `K_J = 2/(1 − η_J)`. -/
def KJ : ℝ := 2 / (1 - K.ηJ)

/-- `K_m = max(1, C_R/g₀)`. -/
def Km : ℝ := max 1 (K.CR / K.g0)

/-- `E_* = C_κ log max(1,2ρ₀) + s(C + V log(1/τ₀) + V log K_m + C_Σ) + V log(2 + 6K_J)`. -/
def Estar (P : DisorderLaw) : ℝ :=
  K.Cκ * Real.log (max 1 (2 * (P.densityBound : ℝ))) +
    K.s * (K.C + K.V * (-Real.log K.τ0) + K.V * Real.log K.Km + K.Csig) +
    K.V * Real.log (2 + 6 * K.KJ)

/-- Sign conditions on the constants. -/
structure Legal : Prop where
  GH_pos : 0 < K.GH
  V_nonneg : 0 ≤ K.V
  Cκ_nonneg : 0 ≤ K.Cκ
  κB_nonneg : 0 ≤ K.κB
  g0_pos : 0 < K.g0
  ηJ_lt : K.ηJ < 1
  τ0_pos : 0 < K.τ0
  τ0_le : K.τ0 ≤ 1

end Consts

/-- **An abstract Type II class** (CP2-P §6.1): a finite set of disorder coordinates, the domain,
the kept rows, the integer `q_c`, the Hölder groups and pivot blocks, slopes and radial tags. -/
structure CertClass where
  coords : Finset (ℤ × Fin 3)
  /-- the local unit/hard domain `D_c` with the angular tests at the pivot cores -/
  dom : Set (coords → ℝ)
  rows : ℕ
  /-- the kept rows `F_h` (with inverse-copy multiplicity) -/
  row : Fin rows → (coords → ℝ) → ℝ
  /-- the exponent of `τ₀^{−q_c}` -/
  q : ℕ
  groups : ℕ
  group : Fin rows → Fin groups
  /-- in group `j`, the pivot block (a set of coordinates) of each of its rows -/
  pivot : Fin groups → coords → Option (Fin rows)
  slope : Fin rows → ℝ
  /-- radial tag `m_h` (`0` for an ordinary field pivot) -/
  tag : Fin rows → ℕ

namespace CertClass

variable (c : CertClass)

/-- Size of the pivot block of row `i`. -/
def dim (i : Fin c.rows) : ℕ := SMTypeII.dim c.group c.pivot i

/-- The envelope `Z_c = ε^{−(ρ+κC_E)n} τ₀^{−q_c} ∏ max(1, |F_h|^{−1})` (CP2-P §6.5). -/
def Z (K : Consts) (ε : ℝ) (n : ℕ) (x : c.coords → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ε ^ (-(K.ρ + K.κ * K.CE) * n) * K.τ0 ^ (-(c.q : ℝ))) *
    ∏ i, max 1 (ENNReal.ofReal |c.row i x|)⁻¹

/-- The threshold `e^{−Cn} ε^{−n}`. -/
def threshold (K : Consts) (ε : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-K.C * n) * ε ^ (-(n : ℝ)))

/-- The class event `{D_c, Z_c > e^{−Cn} ε^{−n}}` as a set of disorders. -/
def event (K : Consts) (ε : ℝ) (n : ℕ) : Set Disorder :=
  {ω | sample c.coords ω ∈ c.dom ∧ threshold K ε n < c.Z K ε n (sample c.coords ω)}

/-- **The Y checks of CP2-P §6.1 consumed by the analysis**, at grade `n` and parameter `ε`. -/
structure Cert (K : Consts) (ε : ℝ) (n : ℕ) : Prop where
  /-- `D_c` and the rows are Borel (CP2-P §6.6: CP regularity) -/
  meas_dom : MeasurableSet c.dom
  meas_row : ∀ i, Measurable (c.row i)
  /-- at most `Vn` kept rows -/
  rows_le : (c.rows : ℝ) ≤ K.V * n
  /-- `0 ≤ q_c ≤ Vn` -/
  q_le : (c.q : ℝ) ≤ K.V * n
  /-- at least one and at most `G_H` groups -/
  groups_pos : 0 < c.groups
  groups_le : c.groups ≤ K.GH
  /-- the local input has at most `C_κ n` coordinates (`|Q| ≤ C_seed n`) -/
  coords_le : (c.coords.card : ℝ) ≤ K.Cκ * n
  /-- every row has a nonempty pivot block in its group -/
  pivot_ne : ∀ i, ∃ k, c.pivot (c.group i) k = some i
  /-- radial tag budget -/
  tags_le : ((∑ i, c.tag i : ℕ) : ℝ) ≤ K.Csig * n
  /-- pivot dimension: `1` for an ordinary pivot, `≤ C_R m` for a radial pivot of tag `m` -/
  dim_le : ∀ i, (c.dim i : ℝ) ≤ K.CR * max 1 (c.tag i : ℝ)
  /-- slope floor: `g₀` (ordinary), `(1 − η₀) ε^{κ_B m}` (radial) -/
  slope_ge : ∀ i, K.g0 * ε ^ (K.κB * c.tag i) ≤ c.slope i
  /-- weighted row dominance within each group (CP2-P (6.1), via §6.3), increment form -/
  dominance : ∃ (w : Fin c.rows → ℝ) (α : Fin c.rows → Fin c.rows → ℝ),
    (∀ i, 0 < w i) ∧ (∀ v k, 0 ≤ α v k) ∧
    (∀ v, ∑ k ∈ (univ.filter (c.group · = c.group v)).erase v, α v k * w k ≤
      K.ηJ * (c.slope v * w v)) ∧
    ∀ j, SMRows.RowsExpandOn (c.pivot j) (univ.filter (c.group · = j)) c.dom
      (fun x i => c.row i x) c.slope α

end CertClass

/-! ## Elementary arithmetic -/

theorem s_pos (K : Consts) (hK : K.Legal) : 0 < K.s :=
  div_pos one_pos (mul_pos two_pos (Nat.cast_pos.2 hK.GH_pos))

/-- `G s ≤ 1/2` for `G ≤ G_H`. -/
theorem groups_mul_s_le (K : Consts) (hK : K.Legal) {G : ℕ} (hG : G ≤ K.GH) :
    (G : ℝ) * K.s ≤ 1 / 2 := by
  have h0 : (0 : ℝ) < K.GH := Nat.cast_pos.2 hK.GH_pos
  have h1 : (G : ℝ) ≤ K.GH := Nat.cast_le.2 hG
  unfold Consts.s
  rw [mul_one_div, div_le_iff₀ (mul_pos two_pos h0)]
  linarith only [h1]

theorem KJ_nonneg (K : Consts) (hK : K.Legal) : 0 ≤ K.KJ :=
  div_nonneg zero_le_two (sub_nonneg.2 hK.ηJ_lt.le)

/-- The dyadic constant of `DressedWindowMoment.cost` at a moment exponent `σ ≤ 1/2`. -/
theorem one_add_cost_le {k σ : ℝ} (hk : 0 ≤ k) (hσ : σ ≤ 1 / 2) :
    1 + cost (ENNReal.ofReal k) σ ≤ ENNReal.ofReal (2 + 6 * k) := by
  have h2 : (2 : ℝ) ^ σ ≤ 3 / 2 := by
    have a : (2 : ℝ) ^ σ ≤ 2 ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hσ
    have b : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
      norm_num
    exact a.trans b
  have hf : factor σ ≤ ENNReal.ofReal (3 / 2) := ENNReal.ofReal_le_ofReal h2
  have hsub : ENNReal.ofReal (1 / 4) ≤ 1 - factor σ * ENNReal.ofReal (1 / 2) := by
    have e : ENNReal.ofReal (1 / 4) = 1 - ENNReal.ofReal (3 / 2) * ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    rw [e]
    exact tsub_le_tsub_left (mul_le_mul_left hf _) _
  have hinv : (1 - factor σ * ENNReal.ofReal (1 / 2))⁻¹ ≤ ENNReal.ofReal 4 := by
    have e : ENNReal.ofReal 4 = (ENNReal.ofReal (1 / 4))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [e]
    exact ENNReal.inv_le_inv.2 hsub
  have hk32 : 0 ≤ k * (3 / 2) := mul_nonneg hk (by norm_num)
  have hk6 : 0 ≤ k * (3 / 2) * 4 := mul_nonneg hk32 (by norm_num)
  have e : ENNReal.ofReal (2 + 6 * k) =
      1 + (1 + ENNReal.ofReal k * ENNReal.ofReal (3 / 2) * ENNReal.ofReal 4) := by
    rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul hk32, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one hk6,
      ← ENNReal.ofReal_add zero_le_one (add_nonneg zero_le_one hk6)]
    congr 1
    ring
  rw [e, cost]
  gcongr

/-- The per-row Hölder factor. -/
theorem holder_factor_le (K : Consts) (hK : K.Legal) {G : ℕ} (hG0 : 0 < G) (hG : G ≤ K.GH)
    (r : ℕ) :
    ((1 + cost (ENNReal.ofReal (2 / (1 - K.ηJ))) (G * K.s)) ^ ((G : ℝ)⁻¹)) ^ r ≤
      ENNReal.ofReal (Real.exp (r * Real.log (2 + 6 * K.KJ))) := by
  have hk := KJ_nonneg K hK
  have hb : (1 : ℝ) ≤ 2 + 6 * K.KJ := by linarith only [hk]
  have hb0 : (0 : ℝ) ≤ 2 + 6 * K.KJ := zero_le_one.trans hb
  have hc := one_add_cost_le hk (groups_mul_s_le K hK hG)
  have hG' : (0 : ℝ) < G := Nat.cast_pos.2 hG0
  have step : (1 + cost (ENNReal.ofReal (2 / (1 - K.ηJ))) (G * K.s)) ^ ((G : ℝ)⁻¹) ≤
      ENNReal.ofReal (2 + 6 * K.KJ) := by
    refine (ENNReal.rpow_le_rpow hc (inv_nonneg.2 hG'.le)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hb0 (inv_nonneg.2 hG'.le)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le hb
      (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hG0)))
  refine (pow_le_pow_left₀ zero_le step r).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow hb0, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hb)]

/-- The density prefactor. -/
theorem density_le (P : DisorderLaw) (k : ℕ) :
    (2 * (P.densityBound : ℝ≥0∞)) ^ k ≤
      ENNReal.ofReal (Real.exp (k * Real.log (max 1 (2 * (P.densityBound : ℝ))))) := by
  have hpos : (0 : ℝ) < max 1 (2 * (P.densityBound : ℝ)) :=
    zero_lt_one.trans_le (le_max_left _ _)
  have e : (2 * (P.densityBound : ℝ≥0∞)) = ENNReal.ofReal (2 * (P.densityBound : ℝ)) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
  rw [e, Real.exp_nat_mul, Real.exp_log hpos, ENNReal.ofReal_pow hpos.le]
  exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (le_max_right _ _)) k

theorem Km_pos (K : Consts) : 0 < K.Km := lt_of_lt_of_le one_pos (le_max_left _ _)

theorem log_Km_nonneg (K : Consts) : 0 ≤ Real.log K.Km := Real.log_nonneg (le_max_left _ _)

/-- **One pivot row** (CP2-P (6.7): `max(1,c_i) ≤ K_m m_i ε^{−κ_B m_i}`, `log m ≤ m`):
`max(1, d/g) ≤ exp(log K_m + m + κ_B m log(1/ε))`. -/
theorem pivot_factor_le (K : Consts) (hK : K.Legal) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {d g : ℝ} {m : ℕ} (hd0 : 0 ≤ d) (hd : d ≤ K.CR * max 1 (m : ℝ))
    (hg : K.g0 * ε ^ (K.κB * m) ≤ g) :
    max 1 (ENNReal.ofReal (d / g)) ≤
      ENNReal.ofReal (Real.exp (Real.log K.Km + m + -Real.log ε * (K.κB * m))) := by
  have L0 : 0 ≤ -Real.log ε := neg_nonneg.2 (Real.log_nonpos hε0.le hε1)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hκ : 0 ≤ K.κB * m := mul_nonneg hK.κB_nonneg hm
  have he : ε ^ (K.κB * m) = Real.exp (-(-Real.log ε * (K.κB * m))) := by
    rw [Real.rpow_def_of_pos hε0, neg_mul_eq_neg_mul, neg_neg]
  have epos : 0 < ε ^ (K.κB * m) := Real.rpow_pos_of_pos hε0 _
  have g0e : 0 < K.g0 * ε ^ (K.κB * m) := mul_pos hK.g0_pos epos
  have one : 1 ≤ Real.exp (Real.log K.Km + m + -Real.log ε * (K.κB * m)) :=
    Real.one_le_exp (add_nonneg (add_nonneg (log_Km_nonneg K) hm) (mul_nonneg L0 hκ))
  refine max_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal one)
    (ENNReal.ofReal_le_ofReal ?_)
  have hmax : max 1 (m : ℝ) ≤ Real.exp m :=
    max_le (Real.one_le_exp hm) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp m))
  have hCR : 0 ≤ K.CR * max 1 (m : ℝ) := hd0.trans hd
  have hCR' : 0 ≤ K.CR :=
    nonneg_of_mul_nonneg_left hCR (lt_of_lt_of_le one_pos (le_max_left _ _))
  calc d / g ≤ (K.CR * max 1 (m : ℝ)) / (K.g0 * ε ^ (K.κB * m)) :=
        div_le_div₀ hCR hd g0e hg
    _ = (K.CR / K.g0) * max 1 (m : ℝ) * (ε ^ (K.κB * m))⁻¹ := by
        rw [div_mul_eq_div_div, mul_div_right_comm, div_eq_mul_inv]
    _ ≤ K.Km * Real.exp m * Real.exp (-Real.log ε * (K.κB * m)) := by
        rw [he, Real.exp_neg, inv_inv]
        have h1 : K.CR / K.g0 ≤ K.Km := le_max_right _ _
        have h2 : 0 ≤ K.CR / K.g0 := div_nonneg hCR' hK.g0_pos.le
        have h3 : 0 ≤ K.Km := (Km_pos K).le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h1 hmax (le_trans zero_le_one (le_max_left _ _)) h3)
          (Real.exp_pos _).le
    _ = Real.exp (Real.log K.Km + m + -Real.log ε * (K.κB * m)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (Km_pos K)]

/-! ## The price -/

namespace CertClass

variable (c : CertClass)

theorem slope_pos (K : Consts) (hK : K.Legal) {ε : ℝ} (hε0 : 0 < ε) {n : ℕ}
    (hc : c.Cert K ε n) (i : Fin c.rows) : 0 < c.slope i :=
  (mul_pos hK.g0_pos (Real.rpow_pos_of_pos hε0 _)).trans_le (hc.slope_ge i)

theorem measurable_Z (K : Consts) (ε : ℝ) (n : ℕ) (hm : ∀ i, Measurable (c.row i)) :
    Measurable (c.Z K ε n) := by
  refine measurable_const.mul (Finset.measurable_prod _ fun i _ => ?_)
  exact measurable_const.max (ENNReal.measurable_ofReal.comp (hm i).abs).inv

/-- **The price before the arithmetic** (CP2-P (6.5)–(6.6) and Markov): `SMTypeII.price` with
the moment exponent `s = 1/(2G_H)` on the coordinates of the class. -/
theorem law_event_le_raw (P : DisorderLaw) (K : Consts) (hK : K.Legal) {ε : ℝ} (hε0 : 0 < ε)
    (n : ℕ) (hc : c.Cert K ε n) :
    law P (c.event K ε n) ≤
      (2 * (P.densityBound : ℝ≥0∞)) ^ c.coords.card *
        ((ENNReal.ofReal (ε ^ (-(K.ρ + K.κ * K.CE) * n) * K.τ0 ^ (-(c.q : ℝ))) *
            (∏ i, max 1 (ENNReal.ofReal ((c.dim i : ℝ) / c.slope i))) / threshold K ε n) ^ K.s *
          ((1 + cost (ENNReal.ofReal (2 / (1 - K.ηJ))) (c.groups * K.s)) ^
            ((c.groups : ℝ)⁻¹)) ^ c.rows) := by
  obtain ⟨w, α, hw, hα, dom, rows⟩ := hc.dominance
  have hT : threshold K ε n ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hε0 _))).ne'
  have hT' : threshold K ε n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcard : Fintype.card (Fin c.groups) = c.groups := Fintype.card_fin _
  have hp : (Fintype.card (Fin c.groups) : ℝ) * K.s < 1 := by
    rw [hcard]
    exact (groups_mul_s_le K hK hc.groups_le).trans_lt (by norm_num)
  have env : ∀ x ∈ c.dom, (∀ i, c.row i x ≠ 0) →
      c.Z K ε n x ≤ ENNReal.ofReal (ε ^ (-(K.ρ + K.κ * K.CE) * n) * K.τ0 ^ (-(c.q : ℝ))) *
        ∏ i, max 1 (ENNReal.ofReal (|c.row i x|⁻¹)) := by
    intro x _ hx
    refine le_of_eq ?_
    simp only [Z]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_inv_of_pos (abs_pos.mpr (hx i))]
  have key := SMTypeII.price P (fun k : c.coords => k.1) c.group
    (by rw [hcard]; exact hc.groups_pos) c.pivot hc.pivot_ne c.dom hc.meas_dom
    (fun x i => c.row i x) (fun i => hc.meas_row i) c.slope w α (slope_pos c K hK hε0 hc) hw
    hK.ηJ_lt hα dom rows (s_pos K hK) hp (c.Z K ε n) _ (threshold K ε n) hT hT' env
  rw [hcard, Fintype.card_fin, Fintype.card_coe] at key
  have mset : MeasurableSet (c.dom ∩ {x | threshold K ε n < c.Z K ε n x}) :=
    hc.meas_dom.inter (measurableSet_lt measurable_const (c.measurable_Z K ε n hc.meas_row))
  have pres := law_sample P c.coords
  calc law P (c.event K ε n)
      = law P (sample c.coords ⁻¹' (c.dom ∩ {x | threshold K ε n < c.Z K ε n x})) := rfl
    _ = Measure.pi (fun k : c.coords => P.marginal k.1)
          (c.dom ∩ {x | threshold K ε n < c.Z K ε n x}) :=
        pres.measure_preimage mset.nullMeasurableSet
    _ ≤ _ := key

/-- **The per-class Type II price** (CP2-P (6.8)):
`law P {D_c, Z_c > e^{−Cn} ε^{−n}} ≤ e^{E_* n} ε^{η n}`, `η = (1 − ρ − κC_E − κ_B C_Σ)/(2G_H)`. -/
theorem law_event_le (P : DisorderLaw) (K : Consts) (hK : K.Legal) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) (c : CertClass) (hc : c.Cert K ε n) :
    law P (c.event K ε n) ≤ ENNReal.ofReal (Real.exp (K.Estar P * n) * ε ^ (K.η * n)) := by
  refine (c.law_event_le_raw P K hK hε0 n hc).trans ?_
  -- notation
  set L : ℝ := -Real.log ε with hL
  set lτ : ℝ := -Real.log K.τ0 with hlτ
  set lK : ℝ := Real.log K.Km with hlK
  set lρ : ℝ := Real.log (max 1 (2 * (P.densityBound : ℝ))) with hlρ
  set lc : ℝ := Real.log (2 + 6 * K.KJ) with hlc
  set M : ℝ := ((∑ i, c.tag i : ℕ) : ℝ) with hM
  have L0 : 0 ≤ L := neg_nonneg.2 (Real.log_nonpos hε0.le hε1)
  have lτ0 : 0 ≤ lτ := neg_nonneg.2 (Real.log_nonpos hK.τ0_pos.le hK.τ0_le)
  have lK0 : 0 ≤ lK := log_Km_nonneg K
  have lρ0 : 0 ≤ lρ := Real.log_nonneg (le_max_left _ _)
  have lc0 : 0 ≤ lc := Real.log_nonneg (by have := KJ_nonneg K hK; linarith only [this])
  have hs := s_pos K hK
  -- the three factors
  have f1 := density_le P c.coords.card
  have f3 := holder_factor_le K hK hc.groups_pos hc.groups_le c.rows
  have hA : ε ^ (-(K.ρ + K.κ * K.CE) * n) * K.τ0 ^ (-(c.q : ℝ)) =
      Real.exp (L * (K.ρ + K.κ * K.CE) * n + lτ * c.q) := by
    rw [Real.rpow_def_of_pos hε0, Real.rpow_def_of_pos hK.τ0_pos, ← Real.exp_add]
    congr 1
    rw [hL, hlτ]
    ring
  have hTe : Real.exp (-K.C * n) * ε ^ (-(n : ℝ)) = Real.exp (-K.C * n + L * n) := by
    rw [Real.rpow_def_of_pos hε0, ← Real.exp_add]
    congr 1
    rw [hL]
    ring
  have hPi : ∏ i, max 1 (ENNReal.ofReal ((c.dim i : ℝ) / c.slope i)) ≤
      ENNReal.ofReal (Real.exp (c.rows * lK + M + L * K.κB * M)) := by
    have each (i : Fin c.rows) := pivot_factor_le K hK hε0 hε1 (Nat.cast_nonneg (c.dim i))
      (hc.dim_le i) (hc.slope_ge i)
    refine (Finset.prod_le_prod fun i _ => each i).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
    congr 2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hM, Nat.cast_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  set X : ℝ := L * (K.ρ + K.κ * K.CE) * n + lτ * c.q + (c.rows * lK + M + L * K.κB * M) -
    (-K.C * n + L * n) with hX
  have f2 : (ENNReal.ofReal (ε ^ (-(K.ρ + K.κ * K.CE) * n) * K.τ0 ^ (-(c.q : ℝ))) *
        (∏ i, max 1 (ENNReal.ofReal ((c.dim i : ℝ) / c.slope i))) / threshold K ε n) ^ K.s ≤
      ENNReal.ofReal (Real.exp (X * K.s)) := by
    rw [threshold, hA, hTe]
    calc _ ≤ (ENNReal.ofReal (Real.exp (L * (K.ρ + K.κ * K.CE) * n + lτ * c.q)) *
            ENNReal.ofReal (Real.exp (c.rows * lK + M + L * K.κB * M)) /
            ENNReal.ofReal (Real.exp (-K.C * n + L * n))) ^ K.s :=
          ENNReal.rpow_le_rpow
            (ENNReal.div_le_div_right (mul_le_mul' le_rfl hPi) _) hs.le
      _ = ENNReal.ofReal (Real.exp (X * K.s)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
            ENNReal.ofReal_rpow_of_nonneg
              (div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
              hs.le,
            ← Real.exp_add, ← Real.exp_sub, ← Real.exp_mul]
  have hprod : ENNReal.ofReal (Real.exp (c.coords.card * lρ)) *
        (ENNReal.ofReal (Real.exp (X * K.s)) * ENNReal.ofReal (Real.exp (c.rows * lc))) =
      ENNReal.ofReal (Real.exp (c.coords.card * lρ + X * K.s + c.rows * lc)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add, add_assoc]
  have htarget : Real.exp (K.Estar P * n) * ε ^ (K.η * n) =
      Real.exp (K.Estar P * n - L * (K.η * n)) := by
    rw [Real.rpow_def_of_pos hε0, ← Real.exp_add]
    congr 1
    rw [hL]
    ring
  calc _ ≤ ENNReal.ofReal (Real.exp (c.coords.card * lρ)) *
        (ENNReal.ofReal (Real.exp (X * K.s)) * ENNReal.ofReal (Real.exp (c.rows * lc))) :=
        mul_le_mul' f1 (mul_le_mul' f2 f3)
    _ = _ := hprod
    _ ≤ _ := by
      rw [htarget]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      -- the exponent: `card · lρ + s X + rows · lc ≤ E_* n − L η n`
      have e1 : (c.coords.card : ℝ) * lρ ≤ K.Cκ * n * lρ :=
        mul_le_mul_of_nonneg_right hc.coords_le lρ0
      have e2 : (c.rows : ℝ) * lc ≤ K.V * n * lc := mul_le_mul_of_nonneg_right hc.rows_le lc0
      have e3 : lτ * c.q ≤ lτ * (K.V * n) := mul_le_mul_of_nonneg_left hc.q_le lτ0
      have e4 : (c.rows : ℝ) * lK ≤ K.V * n * lK := mul_le_mul_of_nonneg_right hc.rows_le lK0
      have e5 : M ≤ K.Csig * n := hc.tags_le
      have e6 : L * K.κB * M ≤ L * K.κB * (K.Csig * n) :=
        mul_le_mul_of_nonneg_left e5 (mul_nonneg L0 hK.κB_nonneg)
      have hX_rhs : (K.C + K.V * lτ + K.V * lK + K.Csig) * n -
          L * (1 - K.ρ - K.κ * K.CE - K.κB * K.Csig) * n =
          L * (K.ρ + K.κ * K.CE) * n + lτ * (K.V * n) +
            (K.V * n * lK + K.Csig * n + L * K.κB * (K.Csig * n)) - (-K.C * n + L * n) := by
        ring
      have eX : X ≤ (K.C + K.V * lτ + K.V * lK + K.Csig) * n -
          L * (1 - K.ρ - K.κ * K.CE - K.κB * K.Csig) * n := by
        rw [hX, hX_rhs]
        linarith only [e3, e4, e5, e6]
      have eXs := mul_le_mul_of_nonneg_right eX hs.le
      have hE : K.Estar P * n - L * (K.η * n) = K.Cκ * n * lρ +
          ((K.C + K.V * lτ + K.V * lK + K.Csig) * n -
            L * (1 - K.ρ - K.κ * K.CE - K.κB * K.Csig) * n) * K.s + K.V * n * lc := by
        simp only [Consts.Estar, Consts.η, hlρ, hlτ, hlK, hlc]
        ring
      rw [hE]
      linarith only [e1, e2, eXs]

/-- **Locality**: the class event depends only on the blocks of the sites of its coordinates. -/
theorem event_depOn (K : Consts) (ε : ℝ) (n : ℕ) (T : Finset ℤ)
    (hT : ∀ p ∈ c.coords, p.1 ∈ T) : QPCyl.DepOn (c.event K ε n) T := by
  have h : ∀ ω ω' : Disorder, QPCyl.BlockEq T ω ω' → sample c.coords ω = sample c.coords ω' := by
    intro ω ω' hb
    funext k
    obtain ⟨hf, ht, hbd⟩ := hb k.1.1 (hT k.1 k.2)
    dsimp only [sample, rd]
    split_ifs <;> assumption
  exact QPCyl.DepOn.of_fun (sample c.coords)
    (c.dom ∩ {x | threshold K ε n < c.Z K ε n x}) h

end CertClass

/-! ## Witness: the hypotheses are satisfiable

One field coordinate, one ordinary row `F(x) = x`, one group whose pivot block is that
coordinate. Then the class event is `{|field 0| < ε}` (at `n = 1`, `C = ρ = κ = κ_B = 0`), and
`law_event_le` gives `law P {|field 0| < ε} ≤ e^{E_*} ε^{1/2}`. -/

namespace Witness

/-- The coordinate `(0, field)`. -/
def p0 : ℤ × Fin 3 := (0, 0)

def k0 : ({p0} : Finset (ℤ × Fin 3)) := ⟨p0, Finset.mem_singleton_self _⟩

theorem eq_k0 (k : ({p0} : Finset (ℤ × Fin 3))) : k = k0 :=
  Subtype.ext (Finset.mem_singleton.1 k.2)

/-- The one-row class. -/
abbrev cls : CertClass where
  coords := {p0}
  dom := Set.univ
  rows := 1
  row := fun _ x => x k0
  q := 0
  groups := 1
  group := fun _ => 0
  pivot := fun _ _ => some 0
  slope := fun _ => 1
  tag := fun _ => 0

/-- Its constants. -/
abbrev K : Consts where
  V := 1
  Cκ := 1
  Csig := 0
  CR := 1
  g0 := 1
  ηJ := 0
  GH := 1
  ρ := 0
  κ := 0
  CE := 0
  κB := 0
  C := 0
  τ0 := 1

theorem legal : K.Legal where
  GH_pos := Nat.one_pos
  V_nonneg := zero_le_one
  Cκ_nonneg := zero_le_one
  κB_nonneg := le_rfl
  g0_pos := one_pos
  ηJ_lt := zero_lt_one
  τ0_pos := one_pos
  τ0_le := le_rfl

theorem cert (ε : ℝ) : cls.Cert K ε 1 where
  meas_dom := MeasurableSet.univ
  meas_row := fun _ => measurable_pi_apply k0
  rows_le := by simp only [Nat.cast_one, mul_one, le_refl]
  q_le := by simp only [Nat.cast_zero, Nat.cast_one, mul_one, zero_le_one]
  groups_pos := Nat.one_pos
  groups_le := le_rfl
  coords_le := by simp only [Finset.card_singleton, Nat.cast_one, mul_one, le_refl]
  pivot_ne := fun i => ⟨k0, by rw [Fin.fin_one_eq_zero i]⟩
  tags_le := by simp only [Finset.sum_const_zero, Nat.cast_zero, zero_mul, le_refl]
  dim_le := fun i => by
    have : cls.dim i = 1 := by
      simp only [CertClass.dim, SMTypeII.dim, Fin.fin_one_eq_zero i, Finset.filter_true,
        Finset.card_univ, Fintype.card_coe, Finset.card_singleton]
    rw [this]
    simp only [Nat.cast_one, Nat.cast_zero, max_eq_left zero_le_one, mul_one, le_refl]
  slope_ge := fun _ => by simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, le_refl]
  dominance := by
    refine ⟨fun _ => 1, fun _ _ => 0, fun _ => one_pos, fun _ _ => le_rfl, fun v => ?_, ?_⟩
    · simp only [zero_mul, Finset.sum_const_zero, le_refl]
    · intro j x _ u _ _ N hN v hv
      obtain ⟨-, k, -, hk⟩ := hN v hv
      have hk' : k = k0 := eq_k0 k
      subst hk'
      have hv0 : v = 0 := Fin.fin_one_eq_zero v
      subst hv0
      have herase : (univ.filter fun i : Fin 1 => (0 : Fin 1) = j).erase 0 = ∅ := by
        ext i
        simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
        intro hne
        exact (hne (Fin.fin_one_eq_zero i)).elim
      simp only [cls, herase, Finset.sum_empty, sub_zero, one_mul]
      rw [← hk]
      have : SLRows.dilB (fun _ => some (0 : Fin 1)) u x k0 = u 0 * x k0 := rfl
      rw [this, ← abs_mul, ← sub_one_mul]

/-- The headline at the witness. -/
theorem price (P : DisorderLaw) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    law P (cls.event K ε 1) ≤ ENNReal.ofReal (Real.exp (K.Estar P) * ε ^ K.η) := by
  simpa only [Nat.cast_one, mul_one] using CertClass.law_event_le P K legal hε0 hε1 1 cls (cert ε)

/-- The witness event contains every disorder with `field 0 = 0` (the envelope is `∞`). -/
theorem mem_event {ε : ℝ} (ω : Disorder) (h : field ω 0 = 0) : ω ∈ cls.event K ε 1 := by
  refine ⟨Set.mem_univ _, ?_⟩
  have h0 : sample cls.coords ω k0 = 0 := by
    simp only [sample, rd, k0, p0, ↓reduceIte, h]
  simp only [CertClass.Z, CertClass.threshold, h0, abs_zero, ENNReal.ofReal_zero, ENNReal.inv_zero,
    Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, max_eq_right le_top,
    Nat.cast_one, mul_one, zero_mul, add_zero, neg_zero, Real.rpow_zero, Nat.cast_zero,
    one_mul, ENNReal.ofReal_one, Real.exp_zero, ENNReal.ofReal_lt_top]

end Witness

end ImbrieModel.QPT2Moment
