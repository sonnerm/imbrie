import imbrie.QPDRAeFin
import imbrie.QPDRA2Ext
import imbrie.QPDRAe
import imbrie.QPT1Price
import imbrie.QPDRSplit
import imbrie.QPDRARow
import imbrie.QPDRAFin

/-! # QPDRA2 · `DRT1HypAe` without the extension syntax: the pairwise form (package DRA2)

Log: `QP_DRA2_log.md`. Inputs: DRAE (`QPDRAe`, `QPDRAeFin`), the McShane step `QPDRA2Ext`.

**M2 and M3 are removed.** The fields `Ft`, `ext` (M3), `lip` (M2) and `der` of `FreeRowAe` /
`CoreRowAe` are together equivalent to one bound on the row domain `D` itself:

  `|R(y) − R(x)| ≤ Σ_{c∈S} β_c |y_c − x_c|` for `x, y ∈ D` equal off `S` with each segment
  `[x_c, y_c] ⊆ Ar c`, where `R = Fx − a x_{k₀}` (free, `S = {k₀}`, `β = 2/5`) or `R = Fx − Λ` (core).

* `FreeRowPair.toAe`, `CoreRowPair.toAe` (sufficiency): McShane extension (`QPDRA2.ext`) along the
  line-connected points of `D`; `Ft := ext + a x_{k₀}` resp. `ext + Λ`. No Weyl inequality is needed
  (the remainder is Lipschitz by construction, `Λ` never has to be).
* `FreeRowAe.toPair`, `CoreRowAe.toPair` (necessity): FTC along the coordinate path.
* `DRT1HypPair`, `Remaining3Pair`, `qaStatement_of_remaining3Pair`.
* Core budget at F3: `drConsts_F3` (DR's constants from the run constants, the cut being in `εX3`),
  `budget_of_rate`, `CoreRowPair.ofRate` (the `β`/`budget` fields from per-coordinate rate
  `3 b̃^{τ m}`, `|S| ≤ C_Q m`, `m ≥ 1`).

Gauge: the new clause reads `Fx` and `eigΛ` (sorted eigenvalues) only; no eigenvector.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal Topology
open MeasureTheory Set
open ImbrieModel

namespace QPDRA2
open QPT1Price QPDR QPDRA ImbrieModel.SLPolar QPDRAe

/-! ## 1. The pairwise row data -/

section Rows
variable (F : QPRun.RuleFam) (γ : ℝ) (e : CD.Key) (n : ℕ) (r : RowKey) (D : Set (coords e → ℝ))
  (Fx : (coords e → ℝ) → ℝ)

/-- **A free-label row, pairwise form**: the slope of `Fx − a x_{k₀}` between two points of `D` on
one `k₀`-line whose segment lies in the section is at most `2/5`. -/
structure FreeRowPair where
  k₀ : coords e
  a : ℝ
  a_abs : |a| = 2
  pair : PairLip (Ar (F.n γ).τ0 e r) {k₀} (fun _ => 2 / 5) D (fun x => Fx x - a * x k₀)

/-- **A pure-core row, pairwise form**: `CoreRowAe` with `Ft`, `ext`, `lip`, `der` replaced by the
pairwise bound of `Fx − Λ` on `D` (M4 fields and budget verbatim). -/
structure CoreRowPair where
  S : Finset (coords e)
  S_ne : S.Nonempty
  m : ℕ
  m_le : F.bp.κB * m ≤ F.bp.κB * n / F.par.qm
  d : ℕ
  K : (coords e → ℝ) → Matrix (Fin d) (Fin d) ℂ
  K_herm : ∀ x, (K x).IsHermitian
  K_hom : ∀ x, ∀ u : ℝ, 0 < u → K (dil S u x) = (u : ℂ) • K x
  ia : Fin d
  ib : Fin d
  N : (coords e → ℝ) → ℝ
  N_nonneg : ∀ x ∈ D, 0 ≤ N x
  norm : ∀ x ∈ D, ∀ k ∈ S, |x k| ≤ N x
  test : ∀ x ∈ D, 0 < N x → (F.P γ).ε ^ (F.bp.κB * m) ≤ |eigΛ K ia ib (dil S (N x)⁻¹ x)|
  β : coords e → ℝ
  β_nonneg : ∀ c ∈ S, 0 ≤ β c
  budget : ∑ c ∈ S, β c ≤ 1 / 5 * (F.P γ).ε ^ (F.bp.κB * m)
  /-- **the pairwise remainder bound** (replaces M2, M3 and DR (10.1) a.e.) -/
  pair : PairLip (Ar (F.n γ).τ0 e r) S β D (fun x => Fx x - eigΛ K ia ib x)

end Rows

/-! ## 2. Sufficiency: McShane -/

section Suff
variable {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {n : ℕ} {r : RowKey} {D : Set (coords e → ℝ)}
  {Fx : (coords e → ℝ) → ℝ}

/-- a.e. point of a section has the section as a neighbourhood (`Ar_open`). -/
theorem ae_nhds_Ar (τ : ℝ) (e : CD.Key) (r : RowKey) (k : coords e) :
    ∀ᵐ s, s ∈ Ar τ e r k → Ar τ e r k ∈ 𝓝 s := by
  obtain ⟨U, hU, hUA, hae⟩ := Ar_open τ e r k
  filter_upwards [hae] with s hs hmem
  exact Filter.mem_of_superset (hU.mem_nhds (hs hmem)) hUA

/-- **The free pairwise form gives the a.e. form.** -/
def FreeRowPair.toAe (R : FreeRowPair F γ e r D Fx) (hD : D ⊆ Prod (Ar (F.n γ).τ0 e r)) :
    FreeRowAe F γ e r D Fx where
  k₀ := R.k₀
  a := R.a
  Ft := fun x => ext (Ar (F.n γ).τ0 e r) {R.k₀} (fun _ => 2 / 5) D
    (fun x => Fx x - R.a * x R.k₀) x + R.a * x R.k₀
  a_abs := R.a_abs
  ext := fun x hx => by
    rw [ext_eq (fun _ _ => by norm_num) R.pair hx (hD hx)]; ring
  lip := fun z hz s t hst => by
    refine ⟨Real.toNNReal (2 / 5), ?_⟩
    have h := ext_lip (fun _ _ => by norm_num) R.pair hz (Finset.mem_singleton_self R.k₀) hst
    convert h using 2 with u
    simp
  der := fun z hz => by
    filter_upwards [ae_nhds_Ar (F.n γ).τ0 e r R.k₀] with s hs hmem
    have h := ext_deriv (fun _ _ => by norm_num) R.pair hz (Finset.mem_singleton_self R.k₀)
      (hs hmem)
    convert h using 4 with u
    simp

/-- **The core pairwise form gives the a.e. form.** -/
def CoreRowPair.toAe (R : CoreRowPair F γ e n r D Fx) (hD : D ⊆ Prod (Ar (F.n γ).τ0 e r)) :
    CoreRowAe F γ e n r D Fx where
  S := R.S
  S_ne := R.S_ne
  m := R.m
  m_le := R.m_le
  Ft := fun x => ext (Ar (F.n γ).τ0 e r) R.S R.β D (fun x => Fx x - eigΛ R.K R.ia R.ib x) x +
    eigΛ R.K R.ia R.ib x
  ext := fun x hx => by
    rw [ext_eq R.β_nonneg R.pair hx (hD hx)]; ring
  d := R.d
  K := R.K
  K_herm := R.K_herm
  K_hom := R.K_hom
  ia := R.ia
  ib := R.ib
  N := R.N
  N_nonneg := R.N_nonneg
  norm := R.norm
  test := R.test
  β := R.β
  β_nonneg := R.β_nonneg
  budget := R.budget
  lip := fun z hz c hc s t hst => by
    refine ⟨Real.toNNReal (R.β c), ?_⟩
    have h := ext_lip R.β_nonneg R.pair hz hc hst
    convert h using 2 with u
    simp
  der := fun z hz c hc => by
    filter_upwards [ae_nhds_Ar (F.n γ).τ0 e r c] with s hs hmem
    have h := ext_deriv R.β_nonneg R.pair hz hc (hs hmem)
    convert h using 4 with u
    simp

end Suff

/-! ## 3. Necessity: FTC along the coordinate path -/

section Nec
variable {κ : Type*} [DecidableEq κ]

/-- **Line regularity on the product domain gives the pairwise bound** (one coordinate at a time). -/
theorem pair_of_line {A : κ → Set ℝ} {S : Finset κ} {β : κ → ℝ} {G : (κ → ℝ) → ℝ}
    (lip : ∀ z ∈ Prod A, ∀ c ∈ S, ∀ s t : ℝ, uIcc s t ⊆ A c →
      ∃ K : ℝ≥0, LipschitzOnWith K (fun u => G (Function.update z c u)) (uIcc s t))
    (der : ∀ z ∈ Prod A, ∀ c ∈ S, ∀ᵐ s, s ∈ A c → |deriv (fun u => G (Function.update z c u)) s| ≤ β c)
    {x y : κ → ℝ} (hx : x ∈ Prod A) (hxy : Rel A S x y) :
    |G y - G x| ≤ rho S β x y := by
  -- the path vertex: `y` on `T`, `x` elsewhere
  let v : Finset κ → κ → ℝ := fun T k => if k ∈ T then y k else x k
  have hvA : ∀ T ⊆ S, v T ∈ Prod A := by
    intro T hT k
    by_cases hk : k ∈ T
    · have := hxy.2 k (hT hk)
      simp only [v, hk, ↓reduceIte]
      exact this right_mem_uIcc
    · simp only [v, hk, ↓reduceIte]; exact hx k
  have key : ∀ T ⊆ S, |G (v T) - G x| ≤ ∑ c ∈ T, β c * |x c - y c| := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have : v ∅ = x := by funext k; simp [v]
      simp [this]
    | insert a T ha ih =>
      intro hT
      have hTS : T ⊆ S := (Finset.subset_insert a T).trans hT
      have haS : a ∈ S := hT (Finset.mem_insert_self a T)
      have hv : v (insert a T) = Function.update (v T) a (y a) := by
        funext k
        by_cases hk : k = a
        · subst hk; simp [v]
        · simp [v, hk]
      have hva : v T a = x a := by simp [v, ha]
      have hseg : uIcc (x a) (y a) ⊆ A a := hxy.2 a haS
      obtain ⟨K, hK⟩ := lip (v T) (hvA T hTS) a haS (x a) (y a) hseg
      have hd : ∀ᵐ t, t ∈ uIcc (x a) (y a) →
          |deriv (fun u => G (Function.update (v T) a u)) t| ≤ β a := by
        filter_upwards [der (v T) (hvA T hTS) a haS] with t ht hmem
        exact ht (hseg hmem)
      have step := abs_sub_le_of_lip _ hK hd
      have hxa : Function.update (v T) a (x a) = v T := by
        rw [← hva]; exact Function.update_eq_self a (v T)
      rw [hxa, ← hv] at step
      rw [Finset.sum_insert ha]
      calc |G (v (insert a T)) - G x|
          ≤ |G (v (insert a T)) - G (v T)| + |G (v T) - G x| := abs_sub_le _ _ _
        _ ≤ β a * |y a - x a| + ∑ c ∈ T, β c * |x c - y c| := add_le_add step (ih hTS)
        _ = β a * |x a - y a| + ∑ c ∈ T, β c * |x c - y c| := by rw [abs_sub_comm (y a)]
  have hvS : v S = y := by
    funext k
    by_cases hk : k ∈ S
    · simp [v, hk]
    · simp [v, hk, hxy.1 k hk]
  have := key S le_rfl
  rw [hvS] at this
  exact this

end Nec

section NecRows
variable {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {n : ℕ} {r : RowKey} {D : Set (coords e → ℝ)}
  {Fx : (coords e → ℝ) → ℝ}

/-- **The a.e. free row gives the pairwise form** (so `FreeRowPair` is not stronger). -/
def FreeRowAe.toPair (R : FreeRowAe F γ e r D Fx) (hD : D ⊆ Prod (Ar (F.n γ).τ0 e r)) :
    FreeRowPair F γ e r D Fx where
  k₀ := R.k₀
  a := R.a
  a_abs := R.a_abs
  pair := by
    intro x hx y hy hxy
    have lip : ∀ z ∈ Prod (Ar (F.n γ).τ0 e r), ∀ c ∈ ({R.k₀} : Finset (coords e)), ∀ s t : ℝ,
        uIcc s t ⊆ Ar (F.n γ).τ0 e r c → ∃ K : ℝ≥0, LipschitzOnWith K
          (fun u => R.Ft (Function.update z c u) - R.a * Function.update z c u R.k₀)
          (uIcc s t) := by
      intro z hz c hc s t hst
      rw [Finset.mem_singleton.mp hc] at hst ⊢
      obtain ⟨K, hK⟩ := R.lip z hz s t hst
      exact ⟨K, by convert hK using 2 with u; simp⟩
    have der : ∀ z ∈ Prod (Ar (F.n γ).τ0 e r), ∀ c ∈ ({R.k₀} : Finset (coords e)), ∀ᵐ s,
        s ∈ Ar (F.n γ).τ0 e r c →
          |deriv (fun u => R.Ft (Function.update z c u) - R.a * Function.update z c u R.k₀) s|
            ≤ 2 / 5 := by
      intro z hz c hc
      rw [Finset.mem_singleton.mp hc]
      filter_upwards [R.der z hz] with s hs hmem
      convert hs hmem using 4 with u
      simp
    have h := pair_of_line (β := fun _ => 2 / 5) (G := fun x => R.Ft x - R.a * x R.k₀) lip der
      (hD hx) hxy
    simp only [R.ext x hx, R.ext y hy]
    exact h

/-- **The a.e. core row gives the pairwise form** (so `CoreRowPair` is not stronger). -/
def CoreRowAe.toPair (R : CoreRowAe F γ e n r D Fx) (hD : D ⊆ Prod (Ar (F.n γ).τ0 e r)) :
    CoreRowPair F γ e n r D Fx where
  S := R.S
  S_ne := R.S_ne
  m := R.m
  m_le := R.m_le
  d := R.d
  K := R.K
  K_herm := R.K_herm
  K_hom := R.K_hom
  ia := R.ia
  ib := R.ib
  N := R.N
  N_nonneg := R.N_nonneg
  norm := R.norm
  test := R.test
  β := R.β
  β_nonneg := R.β_nonneg
  budget := R.budget
  pair := by
    intro x hx y hy hxy
    have h := pair_of_line (G := fun x => R.Ft x - eigΛ R.K R.ia R.ib x) R.lip R.der (hD hx) hxy
    simp only [R.ext x hx, R.ext y hy]
    exact h

end NecRows

/-! ## 4. The hypothesis and the swap -/

/-- **`DRT1HypAe` in pairwise form**: at every witnessed new row, free-label or pure-core pairwise
data on `Dr''` for `Fr''`. -/
structure DRT1HypPair (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  rows : ∀ L e n (r : QPRLK.RowKey''), (QPRLK.rowBase'' F par' γ L e n r).Nonempty →
    Nonempty (FreeRowPair F γ e r.1 (QPRLK.Dr'' F par' γ L e n r) (QPRLK.Fr'' F par' γ L e n r)) ∨
      Nonempty (CoreRowPair F γ e n r.1 (QPRLK.Dr'' F par' γ L e n r) (QPRLK.Fr'' F par' γ L e n r))

theorem DRT1HypPair.toAe {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (h : DRT1HypPair F par' γ) : DRT1HypAe F par' γ :=
  ⟨fun L e n r hr => (h.rows L e n r hr).imp
    (fun ⟨R⟩ => ⟨R.toAe (QPRLK.Dr''_sub F par' γ L e n r)⟩)
    (fun ⟨R⟩ => ⟨R.toAe (QPRLK.Dr''_sub F par' γ L e n r)⟩)⟩

theorem DRT1HypAe.toPair {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (h : DRT1HypAe F par' γ) : DRT1HypPair F par' γ :=
  ⟨fun L e n r hr => (h.rows L e n r hr).imp
    (fun ⟨R⟩ => ⟨QPDRA2.FreeRowAe.toPair R (QPRLK.Dr''_sub F par' γ L e n r)⟩)
    (fun ⟨R⟩ => ⟨QPDRA2.CoreRowAe.toPair R (QPRLK.Dr''_sub F par' γ L e n r)⟩)⟩

/-- **`Remaining3Ae` with `dra` in pairwise form** (`drp`); every other field verbatim. -/
structure Remaining3Pair (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (QXFinal3.F3 P q).InRange γ →
    QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q)
  t2_rl : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLT2.RLT2Hyp (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ
  iso : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPCI.Reg.IsoHyp (QXFinal3.F3 P q) γ
  prin : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLK.PrinLocT1'' (QXFinal3.F3 P q) q.par1 γ
  gate : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLVGate.GateLocT1 (QXFinal3.F3 P q) q.par1 γ
  meas : ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ
  /-- **DRA2**: pairwise free-label or pure-core row data on `Dr''` for `Fr''` -/
  drp : ∀ γ, (QXFinal3.F3 P q).InRange γ → DRT1HypPair (QXFinal3.F3 P q) q.par1 γ

theorem Remaining3Pair.toAe {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3Pair P q) :
    Remaining3Ae P q :=
  ⟨h.S_pos, h.bx, h.t2_rl, h.iso, h.prin, h.gate, h.meas, fun γ hγ => (h.drp γ hγ).toAe⟩

/-- **`QAStatement P` from `Remaining3Pair P q`.** -/
theorem qaStatement_of_remaining3Pair (P : DisorderLaw) {q : QXFinal3.Par}
    (h : Remaining3Pair P q) : ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3Ae P h.toAe

/-! ## 5. Core budget at F3 -/

/-- **DR's constants at FIN3's family** from the run constants: the cut `ε ≤ eDR δ C_Q` is in
`εX3`, once `δ = β_B τ/2 − κ_B` is the parameter `q.δ` and `C_Q = q.CQ`. -/
theorem drConsts_F3 {P : DisorderLaw} {q : QXFinal3.Par} (hS : 0 < q.S) {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) (C : I1BRun.Consts) {βB dstar : ℝ} (hbt0 : 0 < C.bt)
    (hbt6 : C.bt ≤ 1 / 6) (hbtε : C.bt ≤ ((QXFinal3.F3 P q).P γ).ε ^ (βB / 2)) (hd : 0 ≤ dstar)
    (hδ : βB * min 1 (dstar / C.Cbox) / 2 - (QXFinal3.F3 P q).bp.κB = q.δ) (hδ0 : 0 < q.δ) :
    DRConsts C ((QXFinal3.F3 P q).P γ).ε βB dstar q.CQ (QXFinal3.F3 P q).bp.κB := by
  have hε := QXFinal.eps_X hγ
  have hcut : ((QXFinal3.F3 P q).P γ).ε ≤ QPDRA.eDR q.δ q.CQ := by
    have h1 : QPConstEx.epsOf γ < min (QPConstEx.e26 P.densityBound) (QXFinal3.εX3 P q) :=
      QPConstEx.eps_lt_x (QXFinal.FX_pos (QXFinal3.εX3_pos P q hS)) hγ
    exact (h1.le.trans ((min_le_right _ _).trans (QXFinal3.εX3_le_DR P q)) : QPConstEx.epsOf γ ≤ _)
  exact QPDRA.drConsts_of_cut hbt0 hbt6 hbtε hε.1 hd q.CQ.2 (hδ ▸ hδ0) (hδ ▸ hcut)

/-- **The core budget from the per-coordinate rate** `3 b̃^{τ m}` (DR (10.2)–(10.3)): `|S| ≤ C_Q m`,
`m ≥ 1` and `DRConsts`. (The computation of `QPDRAe.CoreRowOn.toAe`.) -/
theorem budget_of_rate {κ : Type*} {C : I1BRun.Consts} {ε βB dstar CQ κB : ℝ}
    (hC : DRConsts C ε βB dstar CQ κB) (S : Finset κ) (m : ℕ) (m_pos : 1 ≤ m)
    (card : (S.card : ℝ) ≤ CQ * m) :
    ∑ _c ∈ S, 3 * C.bt ^ (min 1 (dstar / C.Cbox) * m) ≤ 1 / 5 * ε ^ (κB * m) := by
  set τ := min 1 (dstar / C.Cbox)
  have hτ : 0 ≤ τ := le_min zero_le_one (div_nonneg hC.dstar_nonneg C.hCbox.le)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast m_pos
  have ht := tail_le (ε := ε) (b := C.bt) (τ := τ) (βB := βB) (κB := κB)
    (δ := βB * τ / 2 - κB) (C := 3 * CQ) (η₀ := 1 / 5) (a₀ := 1) (m := (m : ℝ))
    hC.eps_pos hC.bt_pos.le hC.bt_eps hτ rfl one_pos hm1 hC.hlog
    (mul_nonneg (by norm_num) hC.CQ_nonneg) hC.hsmall
  have hb : 0 ≤ C.bt ^ (τ * m) := Real.rpow_nonneg hC.bt_pos.le _
  calc (S.card : ℝ) * (3 * C.bt ^ (τ * m)) ≤ (CQ * m) * (3 * C.bt ^ (τ * m)) :=
        mul_le_mul_of_nonneg_right card (by positivity)
    _ = 3 * CQ * m * C.bt ^ (τ * m) := by ring
    _ ≤ 1 / 5 * ε ^ (κB * m) := ht

section OfRate
variable {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {n : ℕ} {r : RowKey} {D : Set (coords e → ℝ)}
  {Fx : (coords e → ℝ) → ℝ}

/-- **A pairwise core row from the per-coordinate rate** `3 b̃^{τ m}` and DR's constants: the fields
`β`, `β_nonneg`, `budget` are discharged; `|S| ≤ C_Q m`, `m ≥ 1` remain as inputs. -/
def CoreRowPair.ofRate (C : I1BRun.Consts) {βB dstar CQ : ℝ}
    (hC : DRConsts C (F.P γ).ε βB dstar CQ F.bp.κB) (S : Finset (coords e)) (S_ne : S.Nonempty)
    (m : ℕ) (m_pos : 1 ≤ m) (m_le : F.bp.κB * m ≤ F.bp.κB * n / F.par.qm) (d : ℕ)
    (K : (coords e → ℝ) → Matrix (Fin d) (Fin d) ℂ) (K_herm : ∀ x, (K x).IsHermitian)
    (K_hom : ∀ x, ∀ u : ℝ, 0 < u → K (dil S u x) = (u : ℂ) • K x) (ia ib : Fin d)
    (N : (coords e → ℝ) → ℝ) (N_nonneg : ∀ x ∈ D, 0 ≤ N x) (norm : ∀ x ∈ D, ∀ k ∈ S, |x k| ≤ N x)
    (test : ∀ x ∈ D, 0 < N x → (F.P γ).ε ^ (F.bp.κB * m) ≤ |eigΛ K ia ib (dil S (N x)⁻¹ x)|)
    (card : (S.card : ℝ) ≤ CQ * m)
    (pair : PairLip (Ar (F.n γ).τ0 e r) S (fun _ => 3 * C.bt ^ (min 1 (dstar / C.Cbox) * m)) D
      (fun x => Fx x - eigΛ K ia ib x)) :
    CoreRowPair F γ e n r D Fx :=
  ⟨S, S_ne, m, m_le, d, K, K_herm, K_hom, ia, ib, N, N_nonneg, norm, test,
    fun _ => 3 * C.bt ^ (min 1 (dstar / C.Cbox) * m),
    fun _ _ => mul_nonneg (by norm_num) (Real.rpow_nonneg hC.bt_pos.le _),
    budget_of_rate hC S m m_pos card, pair⟩

end OfRate

/-! ## 6. Non-vacuity -/

/-- `FreeRowPair` for the bare row function `2 x_{k₀}` on any domain (remainder `0`). -/
def freeRowPair_witness (F : QPRun.RuleFam) (γ : ℝ) (e : CD.Key) (r : RowKey)
    (D : Set (coords e → ℝ)) (k₀ : coords e) : FreeRowPair F γ e r D (fun x => 2 * x k₀) :=
  ⟨k₀, 2, by norm_num, fun x _ y _ _ => by
    simp only [sub_self, abs_zero]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (abs_nonneg _)⟩

/-- **Not trivial**: `3 x_{k₀}` has no free pairwise data on a domain containing two points of one
`k₀`-line with segment in the section (`|3 − a| ≥ 1 > 2/5` for `|a| = 2`). -/
theorem not_freeRowPair_three {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {D : Set (coords e → ℝ)} (k₀ : coords e) (x : coords e → ℝ) (hx : x ∈ D) (t : ℝ)
    (hy : Function.update x k₀ t ∈ D) (ht : t ≠ x k₀)
    (hseg : uIcc (x k₀) t ⊆ Ar (F.n γ).τ0 e r k₀)
    (R : FreeRowPair F γ e r D (fun x => 3 * x k₀)) (hk : R.k₀ = k₀) : False := by
  obtain ⟨k, a, ha, hp⟩ := R
  simp only at hk
  subst hk
  have hrel : Rel (Ar (F.n γ).τ0 e r) {k} x (Function.update x k t) := by
    refine ⟨fun j hj => ?_, fun c hc => ?_⟩
    · have : j ≠ k := by rintro rfl; exact hj (Finset.mem_singleton_self _)
      rw [Function.update_of_ne this]
    · rw [Finset.mem_singleton.mp hc]; simpa using hseg
  have h := hp x hx _ hy hrel
  simp only [rho, Finset.sum_singleton, Function.update_self] at h
  have ha2 : a ≤ 2 := (le_abs_self a).trans ha.le
  have hpos : 0 < |x k - t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ht))
  have heq : 3 * t - a * t - (3 * x k - a * x k) = (3 - a) * (t - x k) := by ring
  rw [heq, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 3 - a), abs_sub_comm t] at h
  have hle : 3 - a ≤ 2 / 5 := le_of_mul_le_mul_right h hpos
  linarith

end QPDRA2

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPDRA2
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem drConsts_F3g {P : DisorderLaw} {q : QXFinal3.Par} (hS : 0 < q.S) {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) (C : I1BRun.Consts) {βB dstar : ℝ} (hbt0 : 0 < C.bt)
    (hbt6 : C.bt ≤ 1 / 6) (hbtε : C.bt ≤ ((QXFinal3.F3g Crec P q).P γ).ε ^ (βB / 2))
    (hd : 0 ≤ dstar)
    (hδ : βB * min 1 (dstar / C.Cbox) / 2 - (QXFinal3.F3g Crec P q).bp.κB = q.δ) (hδ0 : 0 < q.δ) :
    QPDRA.DRConsts C ((QXFinal3.F3g Crec P q).P γ).ε βB dstar q.CQ
      (QXFinal3.F3g Crec P q).bp.κB := by
  have hε := QXFinal.eps_X hγ
  have hcut : ((QXFinal3.F3g Crec P q).P γ).ε ≤ QPDRA.eDR q.δ q.CQ := by
    have h1 : QPConstEx.epsOf γ < min (QPConstEx.e26 P.densityBound) (QXFinal3.εX3g Crec P q) :=
      QPConstEx.eps_lt_x (QXFinal.FX_pos (QXFinal3.εX3g_pos (C := Crec) P q hS)) hγ
    exact (h1.le.trans ((min_le_right _ _).trans (QXFinal3.εX3g_le_DR (C := Crec) P q)) :
      QPConstEx.epsOf γ ≤ _)
  exact QPDRA.drConsts_of_cut hbt0 hbt6 hbtε hε.1 hd q.CQ.2 (hδ ▸ hδ0) (hδ ▸ hcut)

end QPDRA2
