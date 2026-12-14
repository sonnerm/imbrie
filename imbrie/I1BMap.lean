import imbrie.I1BRun
import imbrie.I1BBase

/-!
# I1BMap: W6 (map) and W6ρ′ on a run, and the bound `Θ^{loc}_k ≤ Θ_k`

Round of 2026-12-07, worker B1. For a run `R`:

* `T_contr`, `T_lip`, `T_defect`, `defect_smallLE`: one gated map `T_B(x)` (FR 5.2), its defect
  between `x` and `x₀` and the slope of that defect: `2|∂χ_B| + c_ψ(‖∂K_B‖/g_B + |∂g_B|‖K_B‖/g_B²)`.
* `map_slope` — **W6 (map)**, IB 5.2 l.122–127 in the form W6′ (with the scale term): for every `V`
  and `η > 0`, near `x₀`, `‖𝒯_k(x)V − 𝒯_k(x₀)V‖ ≤ (Θ^{loc}_k + η)|x − x₀|‖V‖`,
  `Θ^{loc}_k = Σ_{B ∈ curr k}[2|∂χ_B| + c_ψ(‖∂K_B‖/g_B + |∂g_B|‖K_B‖/g_B²)]`.
* `thetaLoc_le` — `Θ^{loc}_k ≤ Θ_k` given W5 for the births of `curr k` (IB 5.2 `Θ_k`: one birth per
  clock over the coordinate, W6 (gate), (RQ), (D-a), W3′).
* `cell_le`, `cell_le_run` — **W6ρ′** (IB l.128–138, `iso2.md` §5 (e)): `‖∂ϱ_c‖₁ ≤ Σ_u[2|∂χ_u| +
  2·1_{χ_u>0}‖∂K_u‖/g_u]` (`I1Lip.lemmaLip_e_ph`) and, on the run, `≤ Σ_{u core B}[2|∂χ_B| + 2‖∂K_B‖/g_B]`.
* `cells_le` — the reset state of a shell: `Σ_c ‖∂ϱ_c‖₁ ≤ Θ_k`.
-/

set_option autoImplicit false

noncomputable section

namespace I1BMap

open scoped Matrix.Norms.L2Operator
open Filter Topology I1BRun I1BBase

variable {n : Type} [Fintype n] [DecidableEq n] {C : Consts} {N Bi Cl : Type}
variable (R : Run n C N Bi Cl)

/-! ## 1. One gated map -/

theorem χ_range (B : Bi) (x : ℝ) : 0 ≤ R.χ B x ∧ R.χ B x ≤ 1 := by
  rw [R.χ_eq B x]
  exact C.hϑr _

theorem Kt_herm (B : Bi) (x : ℝ) : (R.Kt B x).IsHermitian :=
  isSelfAdjoint_sum _ fun β hβ => (R.items_herm B β hβ x).isSelfAdjoint

theorem T_lip (B : Bi) (x : ℝ) (V V' : Matrix n n ℂ) : ‖R.T B x V - R.T B x V'‖ ≤ ‖V - V'‖ :=
  I1BCalc.Tg_lip C.μ (Kt_herm R B x) (χ_range R B x) (R.τ_contr B) V V'

theorem T_contr (B : Bi) (x : ℝ) (V : Matrix n n ℂ) : ‖R.T B x V‖ ≤ ‖V‖ :=
  I1BCalc.Tg_contr C.μ (Kt_herm R B x) (χ_range R B x) (R.τ_contr B) V

/-- The defect of `T_B` between `x` and `x₀`. -/
def eB (B : Bi) (x : ℝ) : ℝ :=
  2 * |R.χ B x - R.χ B R.x₀| +
    2 * (∫ t, |t| ∂C.μ) * ‖((R.g B x)⁻¹ : ℝ) • R.Kt B x - ((R.g B R.x₀)⁻¹ : ℝ) • R.Kt B R.x₀‖

theorem eB_nonneg (B : Bi) (x : ℝ) : 0 ≤ eB R B x :=
  add_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
    (mul_nonneg (mul_nonneg zero_le_two (MeasureTheory.integral_nonneg fun t => abs_nonneg t))
      (norm_nonneg _))

theorem T_defect (B : Bi) (x : ℝ) (V : Matrix n n ℂ) :
    ‖R.T B x V - R.T B R.x₀ V‖ ≤ eB R B x * ‖V‖ :=
  I1BCalc.Tg_defect C.μ C.μ_int (Kt_herm R B x) (Kt_herm R B R.x₀) (χ_range R B R.x₀)
    (R.τ_contr B) V

/-- The slope of one map (IB 5.2, W6′): `2|∂χ_B| + c_ψ(‖∂K_B‖/g_B + |∂g_B|‖K_B‖/g_B²)`. -/
def cB (B : Bi) : ℝ :=
  2 * |R.χ' B| + C.cψ * (‖R.Kder B‖ / R.g B R.x₀ + |R.g' B| * ‖R.Kt B R.x₀‖ / R.g B R.x₀ ^ 2)

theorem cB_nonneg (B : Bi) : 0 ≤ cB R B :=
  add_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
    (mul_nonneg (cψ_nonneg C)
      (add_nonneg (div_nonneg (norm_nonneg _) (g_pos R B).le)
        (div_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (sq_nonneg _))))

theorem defect_smallLE (B : Bi) : I1BCalc.SmallLE (eB R B) R.x₀ (cB R B) := by
  have hg0 := g_pos R B
  -- the derivative of `x ↦ (g x)⁻¹ • K(x)`
  have hinv : HasDerivAt (fun x => (R.g B x)⁻¹) (-R.g' B / R.g B R.x₀ ^ 2) R.x₀ :=
    (R.hg B).inv hg0.ne'
  have hKg : HasDerivAt (fun x => ((R.g B x)⁻¹ : ℝ) • R.Kt B x)
      ((R.g B R.x₀)⁻¹ • R.Kder B + (-R.g' B / R.g B R.x₀ ^ 2) • R.Kt B R.x₀) R.x₀ :=
    hinv.smul (hasDerivAt_Kt R B)
  have hnorm : ‖(R.g B R.x₀)⁻¹ • R.Kder B + (-R.g' B / R.g B R.x₀ ^ 2) • R.Kt B R.x₀‖ ≤
      ‖R.Kder B‖ / R.g B R.x₀ + |R.g' B| * ‖R.Kt B R.x₀‖ / R.g B R.x₀ ^ 2 := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hg0,
      abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hg0)]
    ring
  have h1 : I1BCalc.SmallLE (fun x => |R.χ B x - R.χ B R.x₀|) R.x₀ |R.χ' B| := by
    have := (I1BCalc.slopeLE_of_hasDerivAt (R.hχ B)).smallLE
    simpa only [Real.norm_eq_abs] using this
  have h2 : I1BCalc.SmallLE (fun x => ‖((R.g B x)⁻¹ : ℝ) • R.Kt B x -
      ((R.g B R.x₀)⁻¹ : ℝ) • R.Kt B R.x₀‖) R.x₀
      (‖R.Kder B‖ / R.g B R.x₀ + |R.g' B| * ‖R.Kt B R.x₀‖ / R.g B R.x₀ ^ 2) :=
    ((I1BCalc.slopeLE_of_hasDerivAt hKg).smallLE).mono hnorm (Eventually.of_forall fun _ => le_rfl)
  have hm : 0 ≤ 2 * (∫ t, |t| ∂C.μ) := cψ_nonneg C
  have := (h1.const_mul zero_le_two).add (h2.const_mul hm)
  unfold eB cB
  unfold Consts.cψ
  exact this

/-! ## 2. The composite: W6 (map) -/

/-- `Θ^{loc}_k`. -/
def thetaLoc (k : ℕ) : ℝ := ((R.curr k).map (cB R)).sum

theorem thetaLoc_nonneg (k : ℕ) : 0 ≤ thetaLoc R k :=
  List.sum_nonneg fun x hx => by
    obtain ⟨B, -, rfl⟩ := List.mem_map.mp hx
    exact cB_nonneg R B

theorem Tm_lip₀ (k : ℕ) (V V' : Matrix n n ℂ) :
    ‖R.Tm k R.x₀ V - R.Tm k R.x₀ V'‖ ≤ ‖V - V'‖ := by
  unfold Data.Tm
  refine (I1BCalc.foldT_lip (fun B _ => T_lip R B R.x₀) _ _).trans ?_
  rw [← map_sub]
  exact R.Z_contr k _

theorem Tm_contr (k : ℕ) (x : ℝ) (V : Matrix n n ℂ) : ‖R.Tm k x V‖ ≤ ‖V‖ :=
  (I1BCalc.foldT_contr (fun B _ => T_contr R B x) _).trans (R.Z_contr k V)

/-- **W6 (map)**, slope form (IB 5.2 l.122–127; W6′ for the composite, no dimension, no growth):
`‖𝒯_k(x)V − 𝒯_k(x₀)V‖ ≤ (Θ^{loc}_k + η)|x − x₀|‖V‖` near `x₀`, uniformly in `V`. -/
theorem map_slope (k : ℕ) :
    ∀ η > 0, ∀ᶠ x in 𝓝 R.x₀, ∀ V, ‖R.Tm k x V - R.Tm k R.x₀ V‖ ≤
      (thetaLoc R k + η) * |x - R.x₀| * ‖V‖ := by
  intro η hη
  have hs := I1BCalc.SmallLE.list_sum (R.curr k) (fun B _ => defect_smallLE R B) η hη
  filter_upwards [hs] with x hx V
  unfold Data.Tm
  have h := I1BCalc.foldT_defect (T := fun B => R.T B x) (T₀ := fun B => R.T B R.x₀)
    (l := R.curr k) (e := fun B => eB R B x) (fun B _ => T_lip R B x)
    (fun B _ => T_contr R B R.x₀) (fun B _ => T_defect R B x) (fun B _ => eB_nonneg R B x)
    (R.Z k V)
  refine h.trans ?_
  have hZ := R.Z_contr k V
  have h0 : 0 ≤ ((R.curr k).map fun B => eB R B x).sum :=
    List.sum_nonneg fun y hy => by
      obtain ⟨B, -, rfl⟩ := List.mem_map.mp hy
      exact eB_nonneg R B x
  calc ((R.curr k).map fun B => eB R B x).sum * ‖R.Z k V‖
      ≤ ((R.curr k).map fun B => eB R B x).sum * ‖V‖ := mul_le_mul_of_nonneg_left hZ h0
    _ ≤ (thetaLoc R k + η) * |x - R.x₀| * ‖V‖ :=
        mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-! ## 3. `Θ^{loc}_k ≤ Θ_k` -/

/-- Per birth, with W5: `cB ≤ θm` (IB 5.2: W6 (gate), (RQ), (D-a), W3′). -/
theorem cB_le (B : Bi) (hK : ‖R.Kder B‖ ≤ 3 / 2) : cB R B ≤ C.θm (R.bclk B) := by
  refine le_trans ?_ (C.hθm (R.bclk B))
  have hgate := gate_le' R B hK
  have hglo := C.hglo (R.bclk B)
  have hlo := R.g_lo B
  have hsl := R.g_sl B
  have hKr := R.K_ref B
  have hgs0 := C.hgsl (R.bclk B)
  have hKr0 := C.hKref (R.bclk B)
  have hcψ := cψ_nonneg C
  have e1 : ‖R.Kder B‖ / R.g B R.x₀ ≤ 3 / 2 / C.glo (R.bclk B) :=
    div_le_div₀ (by norm_num) hK hglo hlo
  have e2 : |R.g' B| * ‖R.Kt B R.x₀‖ / R.g B R.x₀ ^ 2 ≤
      C.gsl (R.bclk B) * C.Kref (R.bclk B) / C.glo (R.bclk B) ^ 2 :=
    div_le_div₀ (mul_nonneg hgs0 hKr0) (mul_le_mul hsl hKr (norm_nonneg _) hgs0)
      (sq_pos_of_pos hglo) (pow_le_pow_left₀ hglo.le hlo 2)
  have e3 : C.cψ * (‖R.Kder B‖ / R.g B R.x₀ + |R.g' B| * ‖R.Kt B R.x₀‖ / R.g B R.x₀ ^ 2) ≤
      C.cψ * (3 / 2 / C.glo (R.bclk B) + C.gsl (R.bclk B) * C.Kref (R.bclk B) /
        C.glo (R.bclk B) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add e1 e2) hcψ
  have e4 : 2 * |R.χ' B| ≤ 2 * C.Cϑ * C.pmax (R.bclk B) * (3 + C.gsl (R.bclk B)) /
      C.glo (R.bclk B) :=
    (mul_le_mul_of_nonneg_left hgate zero_le_two).trans_eq (by ring)
  unfold cB
  unfold Consts.cψ at e3 ⊢
  exact add_le_add e4 e3

/-- Off its box a birth contributes nothing. -/
theorem cB_eq_zero (B : Bi) (hB : ¬ R.inBBox B) : cB R B = 0 := by
  obtain ⟨hg, hK⟩ := R.bbox_dep B hB
  unfold cB
  rw [χ'_eq_zero R B hB, hg, hK]
  simp only [abs_zero, mul_zero, norm_zero, zero_div, zero_mul, add_zero]

/-- A sum over the births of `curr k` of a function that vanishes off the box and is bounded by
`θ (clock)` on it is at most `Σ_{j<k} θ_j` (one birth per clock over the coordinate). -/
theorem sum_curr_le (k : ℕ) (f : Bi → ℝ) (θ : ℕ → ℝ) (hθ : ∀ j, 0 ≤ θ j)
    (hf0 : ∀ B ∈ R.curr k, ¬ R.inBBox B → f B = 0)
    (hf : ∀ B ∈ R.curr k, R.inBBox B → f B ≤ θ (R.bclk B)) :
    ((R.curr k).map f).sum ≤ ∑ j ∈ Finset.range k, θ j := by
  classical
  rw [← List.sum_toFinset f (R.curr_nodup k)]
  set F := (R.curr k).toFinset
  rw [← Finset.sum_filter_add_sum_filter_not F (fun B => R.inBBox B)]
  have h0 : ∑ B ∈ F.filter (fun B => ¬ R.inBBox B), f B = 0 :=
    Finset.sum_eq_zero fun B hB => by
      rw [Finset.mem_filter, List.mem_toFinset] at hB
      exact hf0 B hB.1 hB.2
  rw [h0, add_zero]
  set G := F.filter (fun B => R.inBBox B)
  have hinj : Set.InjOn R.bclk G := by
    intro B hB B' hB' h
    rw [Finset.mem_coe, Finset.mem_filter] at hB hB'
    exact R.one_per_clock B B' h hB.2 hB'.2
  calc ∑ B ∈ G, f B ≤ ∑ B ∈ G, θ (R.bclk B) := Finset.sum_le_sum fun B hB => by
        simp only [G, F, Finset.mem_filter, List.mem_toFinset] at hB
        exact hf B hB.1 hB.2
    _ = ∑ j ∈ G.image R.bclk, θ j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ Finset.range k, θ j := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => hθ j)
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hj
        simp only [G, F, Finset.mem_filter, List.mem_toFinset] at hB
        exact Finset.mem_range.mpr (R.curr_clk k B hB.1)

/-- **`Θ^{loc}_k ≤ Θ_k`** given W5 (`‖∂K_B‖ ≤ 3/2`) for the births current at clock `k`. -/
theorem thetaLoc_le (k : ℕ) (hK : ∀ B ∈ R.curr k, ‖R.Kder B‖ ≤ 3 / 2) :
    thetaLoc R k ≤ C.S.Θ k :=
  (sum_curr_le R k (cB R) C.θm (θm_nonneg C) (fun B _ hB => cB_eq_zero R B hB)
    (fun B hB _ => cB_le R B (hK B hB))).trans (C.hΘm k)

/-! ## 4. The cells: W6ρ′ -/

theorem chi_hasDerivAt (cl : Cl) (u : Fin (R.cells cl).m) :
    HasDerivAt (fun t => (R.cells cl).chi R.χ t u) ((R.cells cl).chi' R.χ' u) R.x₀ := by
  unfold CellD.chi CellD.chi'
  cases h : (R.cells cl).core u with
  | none => exact hasDerivAt_const _ _
  | some B => exact R.hχ B

/-- **W6ρ′, `I1Lip` form** (`iso2.md` §5 (e), `I1Lip.lemmaLip_e_ph`). -/
theorem cell_le (cl : Cl) :
    I1LipAux.trN (R.cells cl).ρ' ≤ ∑ u, (2 * |(R.cells cl).chi' R.χ' u| +
      if 0 < (R.cells cl).chi R.χ R.x₀ u then 2 * ‖(R.cells cl).KP' u‖ / (R.cells cl).gc u
      else 0) :=
  I1Lip.lemmaLip_e_ph (R.cell_lip cl) (chi_hasDerivAt R cl) (R.cell_KP' cl) (R.cell_comm cl)
    (R.cells cl).L (R.cell_move cl) (R.cell_ρ cl)

/-- The contribution of a unit: `0` for a free site, `2|∂χ_B| + 2‖∂K_B‖/g_B` for a core. -/
def sB (B : Bi) : ℝ := 2 * |R.χ' B| + 2 * ‖R.Kder B‖ / R.g B R.x₀

def uTerm (o : Option Bi) : ℝ := o.elim 0 (sB R)

theorem sB_nonneg (B : Bi) : 0 ≤ sB R B :=
  add_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
    (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (g_pos R B).le)

/-- **W6ρ′ on the run** (IB l.128–131, `iso2.md` §5 (e)):
`‖∂ϱ_c‖₁ ≤ Σ_{u core B}[2|∂χ_B| + 2‖∂K_B^{ph}‖/g_B]`. -/
theorem cell_le_run (cl : Cl) :
    I1LipAux.trN (R.cells cl).ρ' ≤ ∑ u, uTerm R ((R.cells cl).core u) := by
  refine (cell_le R cl).trans (Finset.sum_le_sum fun u _ => ?_)
  unfold uTerm CellD.chi' CellD.chi
  cases h : (R.cells cl).core u with
  | none =>
    simp only [Option.elim, abs_zero, mul_zero, zero_add]
    rw [R.cell_free cl u h, norm_zero, mul_zero, zero_div, ite_self]
  | some B =>
    simp only [Option.elim]
    obtain ⟨hK, hgc⟩ := R.cell_link cl u B h
    unfold sB
    have hg := g_pos R B
    split_ifs
    · rw [hgc]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK zero_le_two) hg.le)
    · exact add_le_add le_rfl (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) hg.le)

/-- Per birth, with W5: `sB ≤ θs` (W6 (gate), (RQ)). -/
theorem sB_le (B : Bi) (hK : ‖R.Kder B‖ ≤ 3 / 2) : sB R B ≤ C.θs (R.bclk B) := by
  refine le_trans ?_ (C.hθs (R.bclk B))
  have hgate := gate_le' R B hK
  have hglo := C.hglo (R.bclk B)
  have e1 : 2 * ‖R.Kder B‖ / R.g B R.x₀ ≤ 3 / C.glo (R.bclk B) :=
    div_le_div₀ (by norm_num) ((mul_le_mul_of_nonneg_left hK zero_le_two).trans_eq (by norm_num))
      hglo (R.g_lo B)
  have e4 : 2 * |R.χ' B| ≤ 2 * C.Cϑ * C.pmax (R.bclk B) * (3 + C.gsl (R.bclk B)) /
      C.glo (R.bclk B) :=
    (mul_le_mul_of_nonneg_left hgate zero_le_two).trans_eq (by ring)
  exact add_le_add e4 e1

theorem sB_eq_zero (B : Bi) (hB : ¬ R.inBBox B) : sB R B = 0 := by
  obtain ⟨-, hK⟩ := R.bbox_dep B hB
  unfold sB
  rw [χ'_eq_zero R B hB, hK]
  simp only [abs_zero, mul_zero, norm_zero, zero_div, add_zero]

/-- **The reset state of a shell** (IB 2.4 (S3) (d), 5.3 item 3: `‖∂ϱ̂‖₁ ≤ Θ_k`): the cells of the
window of a generator of clock `k`, their cores current at `k` and each in one cell, given W5 for
those cores. -/
theorem cells_le {m w : N} {c₁ c₂ : Option N} {k : ℕ} (hm : R.con m = .gen w c₁ c₂ k)
    (hK : ∀ B ∈ R.curr k, ‖R.Kder B‖ ≤ 3 / 2) :
    ∑ cl ∈ R.shCells m, I1LipAux.trN (R.cells cl).ρ' ≤ C.S.Θ k := by
  classical
  set S := (R.shCells m).sigma fun cl => (Finset.univ : Finset (Fin (R.cells cl).m))
  have h1 : ∑ cl ∈ R.shCells m, I1LipAux.trN (R.cells cl).ρ' ≤
      ∑ i ∈ S, uTerm R ((R.cells i.1).core i.2) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_le_sum fun cl _ => cell_le_run R cl
  set F := (R.curr k).toFinset
  -- each term is a sum over the births of `curr k`
  have h2 : ∀ i ∈ S, uTerm R ((R.cells i.1).core i.2) =
      ∑ B ∈ F, if (R.cells i.1).core i.2 = some B then sB R B else 0 := by
    intro i hi
    have hcl : i.1 ∈ R.shCells m := (Finset.mem_sigma.mp hi).1
    unfold uTerm
    cases h : (R.cells i.1).core i.2 with
    | none => simp only [Option.elim, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
    | some B =>
      have hB : B ∈ F := List.mem_toFinset.mpr (R.gen_cells m w c₁ c₂ k hm i.1 hcl i.2 B h)
      simp only [Option.elim, Option.some.injEq, Finset.sum_ite_eq, hB, ↓reduceIte]
  have h3 : ∑ i ∈ S, uTerm R ((R.cells i.1).core i.2) ≤ ∑ B ∈ F, sB R B := by
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_le_sum fun B _ => ?_
    -- at most one unit is the core `B`
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.filter fun i => (R.cells i.1).core i.2 = some B).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      rw [Finset.mem_filter] at hi hj
      exact R.gen_inj m w c₁ c₂ k hm i j B (Finset.mem_sigma.mp hi.1).1
        (Finset.mem_sigma.mp hj.1).1 hi.2 hj.2
    exact mul_le_of_le_one_left (sB_nonneg R B) (by exact_mod_cast hcard)
  have h4 : ∑ B ∈ F, sB R B ≤ C.S.Θ k := by
    rw [List.sum_toFinset _ (R.curr_nodup k)]
    exact (sum_curr_le R k (sB R) C.θs (θs_nonneg C) (fun B _ hB => sB_eq_zero R B hB)
      (fun B hB _ => sB_le R B (hK B hB))).trans (C.hΘs k)
  exact h1.trans (h3.trans h4)

end I1BMap
