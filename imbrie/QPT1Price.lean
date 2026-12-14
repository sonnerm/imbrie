import imbrie.QPT1Def
import imbrie.QPPrice
import imbrie.QPT1PriceCount
import imbrie.QPT1PriceRow
import imbrie.QPCyl
import imbrie.QPRun

/-! # QPT1Price · the Type I price (package T1B)

Round QA, wave 2, package T1B of `QP_workorder.md`; log `QP_T1B_log.md`. Paper source:
`CP2_Event_Prices.md` (CP2-P) §§2–5.

**Headline** `typeI_price`: for the frozen event `QPT1Def.typeI F par' γ` of T1A,

  `law P (typeI F par' γ L e n) ≤ ofReal (r_I^n)`,  `r_I = e^{E_I} ε^{η_I}`,  `η_I = κ − κ_B/q_-`,

with `E_I = EI P F K` explicit in the family's fixed constants, `ρ_0 = P.densityBound` and
`K = (C_seed, η_0)`; plus `rI_nonneg`, and `rI_band` (`r_I ≤ e^{−λ}/12` under the explicit cut
`ε ≤ exp(−(E_I + λ + log 12)/η_I)`).

Route (CP2-P):
* **(a) rows** (2.3): `typeI ⊆ ⋃_{r ∈ keys e} rowEv r` (`typeI_subset_rows`, proved). A row key
  `r = (h, μ_Q, u_Q, v_Q)` records the SET of births of the witnessing history whose guards meet
  `Q` before the principal's clock (`QPT1PriceCount.locKey`), the hard mask on `Q`, and the two
  labels on `Q`; `rowEv r` is the hull of the witnesses with key `r`.
* **(b) count** (3.3)–(3.4): `card_keys_le`, `|keys e| ≤ e^{E_K n}`, proved from (A1)–(A5) of the
  witness's `AdmC` (`QPT1PriceCount`).
* **(c) transversality** (4.1)–(4.7): per row, a certificate `QPT1PriceRow.RowCert` (the field
  `T1Hyp.row`: Lemma RL's values + DR) and its price `QPT1PriceRow.law_le_of_cert` (proved).
* **(d)** `QPPrice.law_finUnion_le`, and the arithmetic `count · row price ≤ r_I^n`.

Hypotheses: the structure `T1Hyp` below, field by field in the log.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MeasureTheory MBL ImbrieModel PX PX.RP QPCyl QPRun QPT1Def

namespace QPT1Price
open QPT1PriceCount QPT1PriceRow

/-! ## Row keys and rows -/

/-- The residual box `Q = [lo e + 1, hi e]` as a register interval (clipped to be an interval when
`hi e < lo e + 1`, in which case the event is empty: `QPT1Def.lo_lt_hi_of_mem_baseI`). -/
def Qiv (e : CD.Key) : PP.Iv := ⟨min (CD.lo e + 1) (CD.hi e), CD.hi e, min_le_right _ _⟩

/-- The sites of `Q` where a label is `1`. -/
def labSet {L : ℕ} (e : CD.Key) (u : Config L) : Finset ℤ :=
  (resBox e).filter fun x => ∃ i : Fin L, (i : ℤ) = x ∧ u i = 1

/-- The hard sites of the mask on `Q`. -/
def maskQ (e : CD.Key) (μ : ℤ → Bool) : Finset ℤ := (resBox e).filter fun x => μ x = true

/-- A row key `(h, μ_Q, u_Q, v_Q)` (CP2-P §2.1; the principal itself is not recorded). -/
abbrev RowKey := Finset Code × Finset ℤ × Finset ℤ × Finset ℤ

/-- `PrincipalAt` with the labels' restrictions to `Q` prescribed. -/
def PrincipalK (F : RuleFam) (γ : ℝ) (ω : Disorder) (e : CD.Key) (n : ℕ) {L : ℕ}
    (X : PX.State L) (Fr : PP.Reg) (uQ vQ : Finset ℤ) : Prop :=
  ∃ i ∈ Weak.sel (F.Pr γ ω) X, (X.ord.entry i).grade = n ∧
    (boxG F.bp (F.Pr γ ω) 0 Fr X i).lo = CD.lo e + 1 ∧
    (boxG F.bp (F.Pr γ ω) 0 Fr X i).hi = CD.hi e ∧
    ∃ u v : Config L, u ≠ v ∧ (∀ c ∉ (X.ord.entry i).book, ∀ x ∈ X.part.cell c, u x = v x) ∧
      |PN.enear X i u - PN.enear X i v| < tI F γ n ∧ labSet e u = uQ ∧ labSet e v = vQ

/-- **The witnesses of a row**: the base of the Type I event with the row key `r` prescribed. -/
def rowBase (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey) : Set Disorder :=
  {ω | AJGood.UnitBox ω ∧ ∃ (H : I1Hist.Hist) (μ : ℤ → Bool),
    GF.AdmC par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H ∧
    ω ∈ maskDom (F.n γ) μ ∧
    BirthTestsIn F par' γ L ω μ H e ∧
    ∃ j, (F.P γ).a (j + 1) = CD.scale e ∧ locKey (Qiv e) (j + 1) H = r.1 ∧ maskQ e μ = r.2.1 ∧
      PrincipalK F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F
        r.2.2.1 r.2.2.2}

/-- **The row event** `π_Q^{−1}(…)` of CP2-P (2.3), as the hull of its witnesses. -/
def rowEv (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey) : Set Disorder :=
  cylHull (CD.box e) (rowBase F par' γ L e n r)

/-- The clock `j` with `a_{j+1} = scale e` (the least one; unique for a strictly increasing
schedule), `0` if there is none. -/
def jOf (par : PP.RegParams) (e : CD.Key) : ℕ :=
  if h : ∃ j, par.a (j + 1) = CD.scale e then Nat.find h else 0

theorem jOf_eq {par : PP.RegParams} {e : CD.Key} {j : ℕ} (hj : par.a (j + 1) = CD.scale e) :
    jOf par e = j := by
  have h : ∃ j, par.a (j + 1) = CD.scale e := ⟨j, hj⟩
  unfold jOf
  simp only [h, ↓reduceDIte]
  have h1 := Nat.find_spec h
  have := (strictMono_a par).injective (h1.trans hj.symm)
  omega

/-- **The finite catalogue of row keys** of the key `e`. -/
def keys (F : RuleFam) (e : CD.Key) : Finset RowKey :=
  histKeys F.par (Qiv e) (jOf F.par e + 1) ×ˢ
    ((resBox e).powerset ×ˢ ((resBox e).powerset ×ˢ (resBox e).powerset))

/-- The coordinates of the collared box `box e`. -/
def coords (e : CD.Key) : Finset (ℤ × Fin 3) := CD.box e ×ˢ Finset.univ

/-! ## (a) the hull is covered by the rows -/

/-- **(a)** (CP2-P (2.3), the inclusion used for the price): every witness of the Type I base is a
witness of one row of the catalogue, so the event lies in the union of the row events. Uses the
schedule identification `(F.P γ).a = F.par.a` (CONST's `sched_P`). -/
theorem baseI_subset_rows {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (hs : ∀ m, (F.P γ).a m = F.par.a m) (L : ℕ) (e : CD.Key) (n : ℕ) :
    baseI F par' γ L e n ⊆ ⋃ r ∈ keys F e, rowBase F par' γ L e n r := by
  rintro ω ⟨hu, H, μ, hA, hμ, hB, j, hj, i, hi, hg, hlo, hhi, u, v, huv, hoff, hlt⟩
  have hj' : F.par.a (j + 1) = CD.scale e := (hs _).symm.trans hj
  have hJ := jOf_eq hj'
  refine Set.mem_iUnion₂.mpr ⟨(locKey (Qiv e) (j + 1) H, maskQ e μ, labSet e u, labSet e v),
    ?_, ⟨hu, H, μ, hA, hμ, hB, j, hj, rfl, rfl, i, hi, hg, hlo, hhi, u, v, huv, hoff, hlt, rfl, rfl⟩⟩
  simp only [keys, Finset.mem_product, Finset.mem_powerset]
  refine ⟨?_, Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _⟩
  rw [hJ]
  exact locKey_mem hA

theorem typeI_subset_rows {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (hs : ∀ m, (F.P γ).a m = F.par.a m) (L : ℕ) (e : CD.Key) (n : ℕ) :
    typeI F par' γ L e n ⊆ ⋃ r ∈ keys F e, rowEv F par' γ L e n r := by
  apply cylHull_subset
  · exact DepOn.iUnion fun r => DepOn.iUnion fun _ => cylHull_depOn _ _
  · refine (baseI_subset_rows hs L e n).trans ?_
    exact Set.biUnion_mono subset_rfl fun r _ => subset_cylHull _ _

/-! ## Constants -/

/-- The two constants of the Type I price not read off the family: `C_seed` of (C-box) and the
slope defect `η_0` of CP2-P (1.2), (4.5). -/
structure T1Consts where
  Cseed : ℝ
  η0 : ℝ

/-- `η_I = κ − κ_B/q_-` (CP2-P (0.1)). -/
def etaI (F : RuleFam) (γ : ℝ) : ℝ := (F.P γ).κ - F.bp.κB / F.par.qm

/-- The row slope `(1 − η_0) ε^{κ_B n/q_-}` (CP2-P (4.5) with `m ≤ n/q_-`; a free label has slope
`1`, which is larger). -/
def slopeI (F : RuleFam) (K : T1Consts) (γ : ℝ) (n : ℕ) : ℝ :=
  (1 - K.η0) * (F.P γ).ε ^ (F.bp.κB * n / F.par.qm)

/-- The count exponent `E_K` (CP2-P (3.3)–(3.4), from `QPT1PriceCount`). -/
def EK (F : RuleFam) (K : T1Consts) : ℝ :=
  Real.log 4 * (K.Cseed / (F.par.A * (1 - F.par.qm ^ (1 - F.par.p))) +
      (2 * F.par.G / F.par.A + 1) * (F.par.qm / (F.par.qm - 1)))
    + (K.Cseed + 1) * (F.par.G + 1) ^ 6 * C6 + 3 * Real.log 2 * K.Cseed

/-- The row exponent `E_q` (CP2-P (4.6)–(4.7), prefactors). -/
def Eq (P : DisorderLaw) (F : RuleFam) (K : T1Consts) : ℝ :=
  3 * (K.Cseed + 1) * (1 + Real.log (max 1 (2 * (P.densityBound : ℝ)))) +
    4 * (F.Cdim + 1) / (1 - K.η0)

/-- `E_I = E_K + E_q` (CP2-P (5.1)). -/
def EI (P : DisorderLaw) (F : RuleFam) (K : T1Consts) : ℝ := EK F K + Eq P F K

/-- **`r_I = e^{E_I} ε^{η_I}`** (CP2-P (5.2)). -/
def rI (P : DisorderLaw) (F : RuleFam) (K : T1Consts) (γ : ℝ) : ℝ :=
  Real.exp (EI P F K) * (F.P γ).ε ^ etaI F γ

/-! ## The hypothesis structure -/

/-- **The inputs of the Type I price that are not proved here.** -/
structure T1Hyp (P : DisorderLaw) (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (K : T1Consts) :
    Prop where
  /-- the schedule of the rule at `γ` is the register schedule (CONST's `Consts.sched_P`) -/
  sched : ∀ m, (F.P γ).a m = F.par.a m
  /-- constants: `ε > 0` (`Consts.eps_pos`), `C_dim ≥ 0`, `η_0 < 1` (KC (1.2)) -/
  eps_pos : 0 < (F.P γ).ε
  Cdim_nonneg : 0 ≤ F.Cdim
  η0_lt : K.η0 < 1
  /-- **W1 for formal records**: a selected principal at the step of scale `a_{j+1} = scale e` has
  grade `≥ scale e` (CP2-P §1: `n ∈ [a_k, a_{k+1})`; on the rule's run `QPT1Cover.grade_ge`). -/
  grade_ge : ∀ L e n, (baseI F par' γ L e n).Nonempty → CD.scale e ≤ n
  /-- **(C-box) for formal records**: `|Q| ≤ C_seed n` (CP2-P §3 "`|Q| ≤ C_seed a`, by LC"; on the
  rule's run this is `QPT1Cover.BoxBound.len_le`, also open). -/
  box_le : ∀ L e n, (baseI F par' γ L e n).Nonempty →
    ((CD.hi e - CD.lo e : ℤ) : ℝ) ≤ K.Cseed * n
  /-- **Transversality of each row** (CP2-P (2.2)–(2.3) with Lemma RL's values (iv): the row is a
  `box e`-cylinder over a local window `|F_r| ≤ t_n` on a local domain; and CP's derivative
  package DR (8.3)/(4.4) with (4.1)/(4.5) in the radial form `SLRadial.Expands` at the slope
  `(1 − η_0) ε^{κ_B n/q_-}`), for every row of the catalogue that has a witness. -/
  row : ∀ L e n (r : RowKey), (rowBase F par' γ L e n r).Nonempty →
    Nonempty (RowCert (coords e) (rowEv F par' γ L e n r) (tI F γ n) (slopeI F K γ n))

/-! ## Arithmetic -/

theorem le_exp_self' (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

/-- **(b), the count of the row catalogue**: `|keys e| ≤ e^{E_K n}`. -/
theorem card_keys_le (F : RuleFam) (K : T1Consts) (e : CD.Key) {n : ℕ} (hn : 1 ≤ n)
    (hlo : CD.lo e + 1 ≤ CD.hi e)
    (hbox : ((CD.hi e - CD.lo e : ℤ) : ℝ) ≤ K.Cseed * n)
    (hsc : (F.par.a (jOf F.par e + 1) : ℝ) ≤ n) :
    ((keys F e).card : ℝ) ≤ Real.exp (EK F K * n) := by
  set par := F.par
  set t := jOf F.par e + 1
  have hA := A_pos par
  have hG := G_pos par
  have hq := par.qm_gt
  have hq1 : 0 < par.qm - 1 := sub_pos.mpr hq
  set ql : ℝ := (((Qiv e).hi - (Qiv e).lo : ℤ) : ℝ) with hqldef
  have hql : ql = ((CD.hi e - CD.lo e : ℤ) : ℝ) - 1 := by
    simp only [ql, Qiv, min_eq_left hlo, Int.cast_sub, Int.cast_add, Int.cast_one]
    ring
  have hr1 : par.qm ^ (1 - par.p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq (sub_neg.mpr par.p_gt)
  have hAr : 0 < par.A * (1 - par.qm ^ (1 - par.p)) := mul_pos hA (sub_pos.mpr hr1)
  -- the budget
  have hb : budget par (Qiv e) t ≤ (K.Cseed / (par.A * (1 - par.qm ^ (1 - par.p))) +
      (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1))) * n := by
    refine (budget_le par (Qiv e) t).trans ?_
    rw [← hqldef, hql]
    have b1 : (((CD.hi e - CD.lo e : ℤ) : ℝ) - 1) / (par.A * (1 - par.qm ^ (1 - par.p))) ≤
        K.Cseed * n / (par.A * (1 - par.qm ^ (1 - par.p))) :=
      div_le_div_of_nonneg_right (sub_le_self _ zero_le_one |>.trans hbox) hAr.le
    have b2 : (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1) * (par.a t : ℝ)) ≤
        (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1)) * n := by
      rw [← mul_assoc]
      have hfac : 0 ≤ (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1)) :=
        mul_nonneg (add_nonneg (div_nonneg (mul_nonneg zero_le_two hG.le) hA.le) zero_le_one)
          (div_nonneg (zero_lt_one.trans hq).le hq1.le)
      exact mul_le_mul_of_nonneg_left hsc hfac
    have e3 : (K.Cseed / (par.A * (1 - par.qm ^ (1 - par.p))) +
        (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1))) * n =
        K.Cseed * n / (par.A * (1 - par.qm ^ (1 - par.p))) +
        (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1)) * n := by ring
    rw [e3]
    exact add_le_add b1 b2
  have hh := card_histKeys_le par (Qiv e) t
  have h4 : (4 : ℝ) ^ budget par (Qiv e) t ≤ Real.exp (Real.log 4 *
      ((K.Cseed / (par.A * (1 - par.qm ^ (1 - par.p))) +
        (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1))) * n)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb (Real.log_nonneg (by norm_num)))
  have h5 : Real.exp ((ql + 1) * (par.G + 1) ^ 6 * C6) ≤
      Real.exp ((K.Cseed + 1) * (par.G + 1) ^ 6 * C6 * n) := by
    rw [hql, sub_add_cancel]
    apply Real.exp_le_exp.mpr
    have h1 : ((CD.hi e - CD.lo e : ℤ) : ℝ) ≤ (K.Cseed + 1) * n := by
      have hnr : (0 : ℝ) ≤ n := zero_le_one.trans (by exact_mod_cast hn)
      calc ((CD.hi e - CD.lo e : ℤ) : ℝ) ≤ K.Cseed * n := hbox
        _ ≤ K.Cseed * n + n := le_add_of_nonneg_right hnr
        _ = (K.Cseed + 1) * n := by ring
    have h2 : (0 : ℝ) ≤ (par.G + 1) ^ 6 * C6 :=
      mul_nonneg (pow_nonneg (add_nonneg hG.le zero_le_one) 6) C6_pos.le
    calc ((CD.hi e - CD.lo e : ℤ) : ℝ) * (par.G + 1) ^ 6 * C6
        = ((CD.hi e - CD.lo e : ℤ) : ℝ) * ((par.G + 1) ^ 6 * C6) := by ring
      _ ≤ ((K.Cseed + 1) * n) * ((par.G + 1) ^ 6 * C6) := mul_le_mul_of_nonneg_right h1 h2
      _ = (K.Cseed + 1) * (par.G + 1) ^ 6 * C6 * n := by ring
  -- the masks and labels
  set m := (resBox e).card
  have hm : (m : ℝ) ≤ K.Cseed * n := by
    have : (m : ℤ) = CD.hi e - CD.lo e := by
      simp only [m, resBox, Int.card_Icc]; omega
    have hmr : (m : ℝ) = ((CD.hi e - CD.lo e : ℤ) : ℝ) := by exact_mod_cast this
    rw [hmr]; exact hbox
  have h6 : ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (2 : ℝ) ^ m)) ≤ Real.exp (3 * Real.log 2 * K.Cseed * n) := by
    have e1 : ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (2 : ℝ) ^ m)) = Real.exp (3 * Real.log 2 * m) := by
      have e0 : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [e0, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e1]
    apply Real.exp_le_exp.mpr
    have hl : 0 ≤ 3 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    rw [mul_assoc (3 * Real.log 2)]
    exact mul_le_mul_of_nonneg_left hm hl
  have hcard : ((keys F e).card : ℝ) =
      ((histKeys par (Qiv e) t).card : ℝ) * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (2 : ℝ) ^ m)) := by
    simp only [keys, Finset.card_product, Finset.card_powerset]
    push_cast; rfl
  rw [hcard]
  have hpow2 : (0 : ℝ) ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) :=
    mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg zero_le_two _))
  have hhist_le : ((histKeys par (Qiv e) t).card : ℝ) ≤
      Real.exp (Real.log 4 * ((K.Cseed / (par.A * (1 - par.qm ^ (1 - par.p))) +
        (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1))) * n)) *
      Real.exp ((K.Cseed + 1) * (par.G + 1) ^ 6 * C6 * n) :=
    hh.trans (mul_le_mul h4 h5 (Real.exp_pos _).le (Real.exp_pos _).le)
  calc ((histKeys par (Qiv e) t).card : ℝ) * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (2 : ℝ) ^ m))
      ≤ (Real.exp (Real.log 4 * ((K.Cseed / (par.A * (1 - par.qm ^ (1 - par.p))) +
          (2 * par.G / par.A + 1) * (par.qm / (par.qm - 1))) * n)) *
          Real.exp ((K.Cseed + 1) * (par.G + 1) ^ 6 * C6 * n)) *
          Real.exp (3 * Real.log 2 * K.Cseed * n) :=
        mul_le_mul hhist_le h6 hpow2 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    _ = Real.exp (EK F K * n) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold EK; ring

/-- **(c)+(DR), the row price in closed form**:
`|T| (2ρ_0)^{|T|} · 2t_n/s ≤ e^{E_q n} ε^{η_I n}`. -/
theorem rowPrice_le (P : DisorderLaw) (F : RuleFam) (K : T1Consts) (γ : ℝ) (e : CD.Key) {n : ℕ}
    (hn : 1 ≤ n) (hCd : 0 ≤ F.Cdim) (hη : K.η0 < 1) (hε : 0 < (F.P γ).ε)
    (hbox : ((CD.hi e - CD.lo e : ℤ) : ℝ) ≤ K.Cseed * n) (hlo : CD.lo e ≤ CD.hi e) :
    (coords e).card * (2 * (P.densityBound : ℝ)) ^ (coords e).card *
        (2 * tI F γ n / slopeI F K γ n) ≤
      Real.exp (Eq P F K * n) * (F.P γ).ε ^ (etaI F γ * n) := by
  set c := (coords e).card
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcr : (c : ℝ) ≤ 3 * (K.Cseed + 1) * n := by
    have hcZ : (c : ℤ) = 3 * (CD.hi e - CD.lo e + 1) := by
      simp only [c, coords, Finset.card_product, Finset.card_univ, Fintype.card_fin, CD.box,
        Int.card_Icc]
      push_cast; omega
    have hcR : (c : ℝ) = 3 * (((CD.hi e - CD.lo e : ℤ) : ℝ) + 1) := by exact_mod_cast hcZ
    have he : 3 * (K.Cseed * n + n) = 3 * (K.Cseed + 1) * n := by ring
    linarith only [hcR, hbox, hnr, he]
  set ρm := max 1 (2 * (P.densityBound : ℝ))
  have hρm : 1 ≤ ρm := le_max_left _ _
  have hlρ : 0 ≤ Real.log ρm := Real.log_nonneg hρm
  have h2ρ : 0 ≤ 2 * (P.densityBound : ℝ) := mul_nonneg zero_le_two P.densityBound.coe_nonneg
  have h1 : (c : ℝ) * (2 * (P.densityBound : ℝ)) ^ c ≤
      Real.exp (3 * (K.Cseed + 1) * (1 + Real.log ρm) * n) := by
    have ha : (2 * (P.densityBound : ℝ)) ^ c ≤ ρm ^ c :=
      pow_le_pow_left₀ h2ρ (le_max_right _ _) c
    have hb : ρm ^ c = Real.exp (c * Real.log ρm) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans_le hρm), mul_comm]
    have hc0 : (c : ℝ) ≤ Real.exp c := le_exp_self' _
    calc (c : ℝ) * (2 * (P.densityBound : ℝ)) ^ c ≤ Real.exp c * Real.exp (c * Real.log ρm) :=
          mul_le_mul hc0 (ha.trans hb.le) (pow_nonneg h2ρ c) (Real.exp_pos _).le
      _ = Real.exp (c * (1 + Real.log ρm)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (3 * (K.Cseed + 1) * (1 + Real.log ρm) * n) := by
          apply Real.exp_le_exp.mpr
          rw [mul_right_comm (3 * (K.Cseed + 1))]
          exact mul_le_mul_of_nonneg_right hcr (add_nonneg zero_le_one hlρ)
  have hs : 0 < 1 - K.η0 := sub_pos.mpr hη
  have h2 : 2 * tI F γ n / slopeI F K γ n =
      4 * Real.sqrt (F.Cdim * n) / (1 - K.η0) * (F.P γ).ε ^ (etaI F γ * n) := by
    unfold tI slopeI etaI
    simp only [PX.Params.δ]
    rw [← mul_assoc, ← mul_assoc, mul_div_mul_comm, ← Real.rpow_sub hε,
      show (2 : ℝ) * 2 = 4 by norm_num,
      show (F.P γ).κ * n - F.bp.κB * n / F.par.qm = ((F.P γ).κ - F.bp.κB / F.par.qm) * n by ring]
  have h3 : 4 * Real.sqrt (F.Cdim * n) / (1 - K.η0) ≤ Real.exp (4 * (F.Cdim + 1) / (1 - K.η0) * n) := by
    have h1n : (1 : ℝ) ≤ (F.Cdim + 1) * n :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hCd) hnr
    have hsq : Real.sqrt (F.Cdim * n) ≤ (F.Cdim + 1) * n := by
      rw [Real.sqrt_le_left (zero_le_one.trans h1n)]
      calc F.Cdim * n ≤ (F.Cdim + 1) * n :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
        _ ≤ ((F.Cdim + 1) * n) ^ 2 := le_self_pow₀ h1n two_ne_zero
    calc 4 * Real.sqrt (F.Cdim * n) / (1 - K.η0) ≤ 4 * ((F.Cdim + 1) * n) / (1 - K.η0) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hs.le
      _ = 4 * (F.Cdim + 1) / (1 - K.η0) * n := by ring
      _ ≤ _ := le_exp_self' _
  rw [h2]
  have hεp : 0 ≤ (F.P γ).ε ^ (etaI F γ * n) := (Real.rpow_pos_of_pos hε _).le
  have h3nn : 0 ≤ 4 * Real.sqrt (F.Cdim * n) / (1 - K.η0) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hs.le
  calc (c : ℝ) * (2 * (P.densityBound : ℝ)) ^ c *
        (4 * Real.sqrt (F.Cdim * n) / (1 - K.η0) * (F.P γ).ε ^ (etaI F γ * n))
      = ((c : ℝ) * (2 * (P.densityBound : ℝ)) ^ c) *
        (4 * Real.sqrt (F.Cdim * n) / (1 - K.η0)) * (F.P γ).ε ^ (etaI F γ * n) := by ring
    _ ≤ Real.exp (3 * (K.Cseed + 1) * (1 + Real.log ρm) * n) *
        Real.exp (4 * (F.Cdim + 1) / (1 - K.η0) * n) * (F.P γ).ε ^ (etaI F γ * n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h3 h3nn (Real.exp_pos _).le) hεp
    _ = Real.exp (Eq P F K * n) * (F.P γ).ε ^ (etaI F γ * n) := by
        rw [← Real.exp_add]; congr 2; unfold Eq; ring

/-! ## The headline -/

theorem rI_nonneg (P : DisorderLaw) (F : RuleFam) (K : T1Consts) (γ : ℝ) (hε : 0 < (F.P γ).ε) :
    0 ≤ rI P F K γ :=
  mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hε _).le

/-- `r_I ≤ e^{−λ}/12` under the explicit cut on `ε` (CP2-P (5.3)). -/
theorem rI_band (P : DisorderLaw) (F : RuleFam) (K : T1Consts) (γ lam : ℝ) (hη : 0 < etaI F γ)
    (hε : 0 < (F.P γ).ε)
    (h : (F.P γ).ε ≤ Real.exp (-(EI P F K + lam + Real.log 12) / etaI F γ)) :
    rI P F K γ ≤ Real.exp (-lam) / 12 := by
  have h1 : (F.P γ).ε ^ etaI F γ ≤
      Real.exp (-(EI P F K + lam + Real.log 12) / etaI F γ) ^ etaI F γ :=
    Real.rpow_le_rpow hε.le h hη.le
  rw [← Real.exp_mul, div_mul_cancel₀ _ hη.ne'] at h1
  calc rI P F K γ ≤ Real.exp (EI P F K) * Real.exp (-(EI P F K + lam + Real.log 12)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (-lam) / 12 := by
        rw [← Real.exp_add,
          show EI P F K + -(EI P F K + lam + Real.log 12) = -lam - Real.log 12 by ring,
          Real.exp_sub, Real.exp_log (by norm_num)]

/-- **The Type I price** (CP2-P (5.2)): `law P (typeI L e n) ≤ r_I^n`, in the form of the field
`QPLadder.SeedPrices.typeI_price` with `typeI := QPT1Def.typeI F par' γ`, `rI := rI P F K γ`. -/
theorem typeI_price {P : DisorderLaw} {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {K : T1Consts}
    (hT : T1Hyp P F par' γ K) :
    ∀ L e n, law P (typeI F par' γ L e n) ≤ ENNReal.ofReal (rI P F K γ ^ n) := by
  intro L e n
  by_cases hne : (baseI F par' γ L e n).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp only [typeI, hne, QPPrice.cylHull_empty, measure_empty, zero_le]
  obtain ⟨ω0, hω0⟩ := hne
  have hsc := hT.grade_ge L e n ⟨ω0, hω0⟩
  have hbox := hT.box_le L e n ⟨ω0, hω0⟩
  have hlo := lo_lt_hi_of_mem_baseI hω0
  obtain ⟨-, H, μ, -, -, -, j, hj, -⟩ := hω0
  have hj' : F.par.a (j + 1) = CD.scale e := (hT.sched _).symm.trans hj
  have hJ := jOf_eq hj'
  have hn : 1 ≤ n := le_trans (F.par.a_pos _) (hj' ▸ hsc)
  have hsc' : (F.par.a (jOf F.par e + 1) : ℝ) ≤ n := by rw [hJ, hj']; exact_mod_cast hsc
  have hslope : 0 < slopeI F K γ n :=
    mul_pos (sub_pos.mpr hT.η0_lt) (Real.rpow_pos_of_pos hT.eps_pos _)
  set q := ((coords e).card * (2 * (P.densityBound : ℝ)) ^ (coords e).card *
    (2 * tI F γ n / slopeI F K γ n))
  have hrow : ∀ r ∈ keys F e, law P (rowEv F par' γ L e n r) ≤ ENNReal.ofReal q := by
    intro r _
    by_cases hb : (rowBase F par' γ L e n r).Nonempty
    · obtain ⟨c⟩ := hT.row L e n r hb
      exact law_le_of_cert P hslope c
    · rw [Set.not_nonempty_iff_eq_empty] at hb
      simp only [rowEv, hb, QPPrice.cylHull_empty, measure_empty, zero_le]
  have hcount := card_keys_le F K e hn hlo hbox hsc'
  have hq := rowPrice_le P F K γ e hn hT.Cdim_nonneg hT.η0_lt hT.eps_pos hbox
    (Int.le_of_lt (Int.lt_of_add_one_le hlo))
  calc law P (typeI F par' γ L e n) ≤ law P (⋃ r ∈ keys F e, rowEv F par' γ L e n r) :=
        measure_mono (typeI_subset_rows hT.sched L e n)
    _ ≤ ENNReal.ofReal ((keys F e).card * q) := QPPrice.law_finUnion_le _ _ hrow
    _ ≤ ENNReal.ofReal (rI P F K γ ^ n) := by
        apply ENNReal.ofReal_le_ofReal
        have hq0 : 0 ≤ q := by
          have ht : 0 ≤ tI F γ n := by
            unfold tI PX.Params.δ
            exact mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
              (Real.rpow_pos_of_pos hT.eps_pos _).le
          exact mul_nonneg
            (mul_nonneg (Nat.cast_nonneg _)
              (pow_nonneg (mul_nonneg zero_le_two P.densityBound.coe_nonneg) _))
            (div_nonneg (mul_nonneg zero_le_two ht) hslope.le)
        calc ((keys F e).card : ℝ) * q
            ≤ Real.exp (EK F K * n) * (Real.exp (Eq P F K * n) * (F.P γ).ε ^ (etaI F γ * n)) :=
              mul_le_mul hcount hq hq0 (Real.exp_pos _).le
          _ = rI P F K γ ^ n := by
              unfold rI EI
              rw [mul_pow, ← Real.rpow_mul_natCast hT.eps_pos.le, ← Real.exp_nat_mul,
                ← mul_assoc, ← Real.exp_add]
              congr 2; ring

end QPT1Price
