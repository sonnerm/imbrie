import imbrie.I1BCalc
import imbrie.I1P3
import imbrie.I1Ser
import imbrie.I1Gate
import imbrie.I1Lip

/-!
# I1BRun: the interface of a differentiable run (the bounds half of (I1), `i1_bounds.md` §5)

Round of 2026-12-07, worker B1. Field by field sources: `imbrie/I1B_log.md` §1.

**Setting.** One sample of `𝔇_μ ∩ Unit_Λ̂` and one coordinate `x` (a field `h_i`, a bond `J_i` or `Γ_i`);
the other coordinates are fixed, so every object of the run is a function of one real variable `x`
(IB 5.0). `x₀` is the point at which every statement is made; the statements are the paper's
"almost everywhere" statements: they hold at every point where the run's objects are differentiable
(`hder`, `hχ`, `hlam`, `gen_hA`, `cell_ρ` are these regularity hypotheses; the paper gets them almost
everywhere from local Lipschitz continuity, which is **not** proved here). Operators are `n × n`
complex matrices with the operator norm (`n` the configurations), physical values (FR 3.1).

**Names** (`N`, finite): every record, generator, positive atom, pending record and bare atom created
along the run, each with a constructor `con` (IB 5.1, 5.3 items 1–5), a creation clock `clk`
(`0` = the prefix, `k + 1` = clock `k`), a weight `α`, a grade `p`, an anchor, a box `[lo, hi]` of
blocks, a value `val : ℝ → Mat` and its derivative `der` at `x₀`. `pt` marks the names of the pointed
sums `Π_x(p)` (positive atoms and pending names, IB 5.4 (a), (b)). `ord` is the order of creation
(every input of a constructor is older).
**Births** (`Bi`, finite): clock, raw items `ℛ(B)` (the table `K_B^{ph}` is their sum, IB 6.2),
threshold `g_B`, gate `χ_B = ϑ(𝖲_B)` with the eigenvalues of the conditional blocks, `τ_B`, box `Q_B`.
**The composite** `𝒯_k = T_{B_r} ∘ ⋯ ∘ T_{B_1} ∘ 𝒵_k` over the cores current at clock `k`
(`curr k`, all born at clocks `< k`: `iso2.md` 3.2), `T_B = χ_BΨ_B + (1 − χ_B)τ_B`,
`Ψ_B = ∫μ_0(t)e^{itK_B/g_B}·e^{−itK_B/g_B}dt` (`TC.Psi`).
**Cells** (`Cl`, finite): the cell states `ϱ_c^+` entering the shells, in the form of `I1Lip`.

No field is a conclusion of W1–W8: each is the definition of an object (a constructor clause), a
structural input proved elsewhere (W10, W2′, W3′, the floor, one birth per clock, the count of
S 6.41), or the definition of a constant (RS 1.1); the log names each.
-/

set_option autoImplicit false

noncomputable section

namespace I1BRun

open scoped Matrix.Norms.L2Operator
open MeasureTheory

/-! ## The constructors -/

/-- The constructor of a name (IB 5.1, 5.3). -/
inductive Con (N : Type) where
  /-- a prefix record that is not an inverse (letters, words, carried records, (π1)–(π3)) -/
  | pre
  /-- a bare atom `h_iZ_i`, `J_iZ_iZ_{i+1}` (IB (D-b)) -/
  | bare
  /-- `g^d = 𝒯_k(Φ_g)` of a record `g` selected at clock `k` -/
  | split (g : N) (k : ℕ)
  /-- `g^{off} = Φ_g − 𝒯_k(Φ_g)` -/
  | off (g : N) (k : ℕ)
  /-- a stored generator `Â_t = c_t A_t` of the shell `t` of the principal with off-part `w`, with
  at most two connectors -/
  | gen (w : N) (c₁ c₂ : Option N) (k : ℕ)
  /-- a residual `R_g = g^{off} + Σ_t [Â_t, D_t^{rel}]` -/
  | resid (w : N) (ts : Finset N) (k : ℕ)
  /-- a word `[Â, V]` -/
  | word (a v : N) (k : ℕ)
  /-- the positive atom of a `g^d` (same operator, promoted) -/
  | promote (a : N)

/-! ## The constants -/

/-- The constants of RS 1.1 that the bounds read, with the conditions the proofs use. -/
structure Consts where
  /-- the serial recurrence: `K_pre`, `C_ser`, `τ_0`, `ε`, `κ`, the numbers `Θ_k`, the schedule `a_k` -/
  S : I1Ser.SerPar
  /-- the prefix parameters (`χ`, `γ`, `ε`, `κ_pre`, `τ_0`) of (P3-der′) -/
  P : I1P3Aux.Par
  /-- `Γ = γ/ε` -/
  Γ : ℝ
  Ksh : ℝ
  Cχ : ℝ
  cR : ℝ
  Cres : ℝ
  /-- W3′ for `D_t^{rel}`: `‖D_t^{rel}‖ ≤ C_d p_t` -/
  Cd : ℝ
  /-- the counts of S 6.41 (Proposition R (R-a), (R-b) of `i1z_shells_nr.md`) -/
  Ra : ℝ
  Rb : ℝ
  /-- the gate function `ϑ` and `C_ϑ ≥ ‖ϑ′‖_∞` -/
  ϑ : ℝ → ℝ
  Cϑ : ℝ
  /-- the measure `μ_0` of `Ψ_B` -/
  μ : Measure ℝ
  μ_prob : IsProbabilityMeasure μ
  μ_int : Integrable (fun t => |t|) μ
  /-- the second-order constant of the table lemma -/
  cq : ℝ
  /-- per clock `j` of a birth: lower bound of `g_B` ((RQ)), bound of `|∂g_B|` ((D-a)), bound of
  `‖K_B^{ph}‖` (W3′), bound of `p_B` -/
  glo : ℕ → ℝ
  gsl : ℕ → ℝ
  Kref : ℕ → ℝ
  pmax : ℕ → ℕ
  /-- the contribution of a birth of clock `j` to `Θ_k` (map, state) -/
  θm : ℕ → ℝ
  θs : ℕ → ℝ
  /-- `C_♯ = max(C_par, C_Q, C_pd)` -/
  Cbox : ℝ
  /-- the weight inventory per anchor and grade (W2′, cumulative corollary) -/
  inv : ℕ → ℝ
  /-- `b̃` (W7, consumer form) -/
  bt : ℝ
  /-- `β′` of the floor `p ≥ β′a_j` -/
  β' : ℝ
  -- the conditions
  hPε : P.ε = S.ε
  hPτ : P.τ0 = S.τ0
  hΓ : Γ = P.γ / P.ε
  hKpre : P.Kpre ≤ S.Kpre
  hKpre1 : 1 ≤ S.Kpre
  hKsh : 0 < Ksh
  hCχ : 0 ≤ Cχ
  hcR : 1 ≤ cR
  /-- the repaired `C_ser := c_R·max(1, 22C_χ/K_sh)` (`i1z_shells_nr.md` Proposition dR) -/
  hCser : S.Cser = cR * max 1 (22 * Cχ / Ksh)
  hCd : 0 ≤ Cd
  hRa : 0 ≤ Ra
  hRb : 0 ≤ Rb
  /-- the definition of `c_R` (IB 5.3 item 4, normalised to `M_{g^{off}}`) -/
  hcRdef : 1 + 2 * Cd * Rb + 4 * Ra ≤ cR * Cres
  /-- (res) of S 6.45 -/
  hres : 1 + 2 * Cd * Ra ≤ Cres
  hϑd : Differentiable ℝ ϑ
  hϑb : ∀ s, |deriv ϑ s| ≤ Cϑ
  hϑz : ∀ s, 1 / 2 < s → deriv ϑ s = 0
  hϑr : ∀ s, 0 ≤ ϑ s ∧ ϑ s ≤ 1
  hcq : 0 ≤ cq
  hglo : ∀ j, 0 < glo j
  hgsl : ∀ j, 0 ≤ gsl j
  hKref : ∀ j, 0 ≤ Kref j
  /-- the per-birth contributions (IB 5.2 `Θ_k`, with W5 `‖∂K_B‖ ≤ 3/2` and W6 (gate)) -/
  hθm : ∀ j, 2 * Cϑ * pmax j * (3 + gsl j) / glo j +
    2 * (∫ t, |t| ∂μ) * (3 / 2 / glo j + gsl j * Kref j / glo j ^ 2) ≤ θm j
  hθs : ∀ j, 2 * Cϑ * pmax j * (3 + gsl j) / glo j + 3 / glo j ≤ θs j
  /-- `Θ_k` dominates the births of the clocks `< k` (`iso2.md` 3.2) -/
  hΘm : ∀ k, ∑ j ∈ Finset.range k, θm j ≤ S.Θ k
  hΘs : ∀ k, ∑ j ∈ Finset.range k, θs j ≤ S.Θ k
  hCbox : 0 < Cbox
  hinv : ∀ q, 0 ≤ inv q
  hbt : 0 ≤ bt ∧ bt ≤ 1 / 3
  /-- the budget (IB 5.4, `I1Ser.budget` with the definition of `C_b(τ_0)`, consumer form): for a name
  of grade `q` created at clock `k − 1` (floor `β′a_{k−1} ≤ q`) -/
  hbud : ∀ (k q : ℕ), 1 ≤ q → (k = 0 ∨ β' * S.a (k - 1) ≤ q) →
    (2 * Cbox * q + 1) * inv q * (q * Γ ^ q * S.K k) ≤ bt ^ q

attribute [instance] Consts.μ_prob

/-- `c_ψ = 2∫|t|μ_0(t)dt`. -/
def Consts.cψ (C : Consts) : ℝ := 2 * ∫ t, |t| ∂C.μ

/-- `K^{gen}_k = (22C_χ/K_sh) τ_0^{−4} ε^{−4κ a_{k+1}} K′_k`, `K′_k = (1 + Θ_k) K_{k−1}`. -/
def Consts.Kgen (C : Consts) (k : ℕ) : ℝ :=
  22 * C.Cχ / C.Ksh * C.S.τ0⁻¹ ^ 4 * C.S.ε ^ (-(4 * C.S.κ * C.S.a (k + 1))) *
    ((1 + C.S.Θ k) * C.S.K k)

/-! ## Cells (the cell states of IB Lemma JR (iii), in the form of `I1Lip`) -/

/-- A cell: units `Fin m` in the order of birth, each a free site (`core u = none`) or a current core;
plus labels, conditional bases, the tables of the units on the cell space, the eigenvalues of the
conditional blocks, the gaps `g_u`, a Lipschitz constant of the bases, and the derivative of the
state at `x₀`. -/
structure CellD (Bi : Type) where
  m : ℕ
  d : Fin m → ℕ
  pl : ∀ u, Fin (d u)
  core : Fin m → Option Bi
  B : ℝ → I1Lip.Bases d
  KP : ℝ → Fin m → (I1LipAux.Cell d →L[ℂ] I1LipAux.Cell d)
  KP' : Fin m → (I1LipAux.Cell d →L[ℂ] I1LipAux.Cell d)
  l : ℝ → Fin m → I1LipAux.Lab d → ℝ
  gc : Fin m → ℝ
  L : ℝ
  ρ' : I1LipAux.Cell d →L[ℂ] I1LipAux.Cell d

/-- The gate of a unit: `1` on a free site, `χ_B` on a core. -/
def CellD.chi {Bi : Type} (c : CellD Bi) (χ : Bi → ℝ → ℝ) (t : ℝ) (u : Fin c.m) : ℝ :=
  match c.core u with
  | none => 1
  | some B => χ B t

/-- The derivative of the gate of a unit. -/
def CellD.chi' {Bi : Type} (c : CellD Bi) (χ' : Bi → ℝ) (u : Fin c.m) : ℝ :=
  match c.core u with
  | none => 0
  | some B => χ' B

/-! ## The data of a run -/

variable (n : Type) [Fintype n] [DecidableEq n]

/-- The data of a run along one coordinate line (no propositions). -/
structure Data (C : Consts) (N Bi Cl : Type) where
  x₀ : ℝ
  /-- the block of the coordinate `x` -/
  xb : ℤ
  con : N → Con N
  ord : N → ℕ
  clk : N → ℕ
  α : N → ℝ
  p : N → ℕ
  pt : N → Bool
  anc : N → ℤ
  lo : N → ℤ
  hi : N → ℤ
  val : N → ℝ → Matrix n n ℂ
  der : N → Matrix n n ℂ
  /-- shells: the uncapped shell `A_t`, its derivative, `r_t`, the threshold `δ` and its derivative at
  `x₀`, the raw items of the lifted references, `‖∂E_*‖`, `‖∂ϱ̂‖₁`, the cells of the window -/
  shA : N → ℝ → Matrix n n ℂ
  shA' : N → Matrix n n ℂ
  shr : N → ℕ
  shδ : N → ℝ
  shδ' : N → ℝ
  shE : N → Finset N
  shdE : N → ℝ
  shdρ : N → ℝ
  shCells : N → Finset Cl
  /-- residuals: the raw items of `D_t^{rel}` of the residual `m` and the shell `t` -/
  resD : N → N → Finset N
  /-- births -/
  bclk : Bi → ℕ
  items : Bi → Finset N
  g : Bi → ℝ → ℝ
  g' : Bi → ℝ
  χ : Bi → ℝ → ℝ
  χ' : Bi → ℝ
  τ : Bi → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
  blo : Bi → ℤ
  bhi : Bi → ℤ
  pB : Bi → ℕ
  nM : Bi → ℕ
  nd : Bi → ℕ
  lam : (B : Bi) → Fin (nM B) → Fin (nd B) → ℝ → ℝ
  lam' : (B : Bi) → Fin (nM B) → Fin (nd B) → ℝ
  /-- the cores current at clock `k`, in the order of birth, and the pinching `𝒵_k` -/
  curr : ℕ → List Bi
  Z : ℕ → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
  /-- the cells -/
  cells : Cl → CellD Bi

variable {n}

namespace Data

variable {C : Consts} {N Bi Cl : Type} (D : Data n C N Bi Cl)

/-- `M_g = α_g Γ^{p_g}`. -/
def M (m : N) : ℝ := D.α m * C.Γ ^ D.p m

/-- `K_B^{ph}(x) = Σ_{β ∈ ℛ(B)} Φ_β(x)`. -/
def Kt (B : Bi) (x : ℝ) : Matrix n n ℂ := ∑ β ∈ D.items B, D.val β x

/-- `∂_xK_B^{ph}`. -/
def Kder (B : Bi) : Matrix n n ℂ := ∑ β ∈ D.items B, D.der β

/-- `T_B(x)`. -/
def T (B : Bi) (x : ℝ) (V : Matrix n n ℂ) : Matrix n n ℂ :=
  I1BCalc.Tg C.μ (D.χ B x) (D.g B x) (D.Kt B x) (D.τ B) V

/-- `𝒯_k(x) = T_{B_r}(x) ∘ ⋯ ∘ T_{B_1}(x) ∘ 𝒵_k`. -/
def Tm (k : ℕ) (x : ℝ) (V : Matrix n n ℂ) : Matrix n n ℂ :=
  I1BCalc.foldT (fun B => D.T B x) (D.curr k) (D.Z k V)

/-- `D_t^{rel}(x)` of the residual `m` at its shell `t`. -/
def Dt (m t : N) (x : ℝ) : Matrix n n ℂ := ∑ β ∈ D.resD m t, D.val β x

/-- Norm, derivative norm, weight and grade of an optional connector (absent: `1`, `0`, `1`, `0`). -/
def cn (c : Option N) : ℝ := c.elim 1 fun c => ‖D.val c D.x₀‖
def cd (c : Option N) : ℝ := c.elim 0 fun c => ‖D.der c‖
def cα (c : Option N) : ℝ := c.elim 1 D.α
def cp (c : Option N) : ℕ := c.elim 0 D.p

/-- The coordinate lies in the box of `m`. -/
def inBox (m : N) : Prop := D.lo m ≤ D.xb ∧ D.xb ≤ D.hi m

/-- The coordinate lies in the box `Q_B` of the birth `B`. -/
def inBBox (B : Bi) : Prop := D.blo B ≤ D.xb ∧ D.xb ≤ D.bhi B

/-- The level of a name: the constant its derivative bound is proved with (IB 5.3: `K_{−1}`,
`K′_k`, `K^{gen}_k`, `K_k`). -/
def Klev (m : N) : ℝ :=
  match D.con m with
  | .pre => C.S.K 0
  | .bare => 0
  | .split _ k => (1 + C.S.Θ k) * C.S.K k
  | .off _ k => (1 + C.S.Θ k) * C.S.K k
  | .gen _ _ _ k => C.Kgen k
  | .resid _ _ k => C.S.K (k + 1)
  | .word _ _ k => C.S.K (k + 1)
  | .promote _ => C.S.K (D.clk m)

/-- The pointed sum `Π_x(q)` over the pointed names in `s`. -/
def Pi (s : Finset N) (q : ℕ) : ℝ :=
  ∑ β ∈ s.filter (fun β => D.pt β = true ∧ D.p β = q), ‖D.der β‖

end Data

/-- The complex diagonal (the sector calculus of the prefix, fact (s) of IB 5.1). -/
def diagC : (n → ℝ) →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Matrix.diagonal fun i => (v i : ℂ)
      map_add' := fun v w => by
        ext i j
        by_cases h : i = j <;> simp [h]
      map_smul' := fun r v => by
        ext i j
        by_cases h : i = j <;> simp [h, Complex.real_smul] }

theorem diagC_apply (v : n → ℝ) : diagC v = Matrix.diagonal fun i => (v i : ℂ) := rfl

theorem norm_diagC_le (v : n → ℝ) : ‖(diagC v : Matrix n n ℂ)‖ ≤ ‖v‖ := by
  rw [diagC_apply, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  rw [Complex.norm_real]
  exact norm_le_pi_norm v i

/-! ## The run: the data and the constructor clauses -/

section

private theorem normed_continuousSMul (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousSMul ℝ E := inferInstance

private local instance (priority := high) instCSMulCLM {m : ℕ} {d : Fin m → ℕ} :
    ContinuousSMul ℝ (I1LipAux.Cell d →L[ℂ] I1LipAux.Cell d) :=
  normed_continuousSMul (I1LipAux.Cell d →L[ℂ] I1LipAux.Cell d)

private local instance (priority := high) instCSMulMat {n : Type} [Fintype n] [DecidableEq n] :
    ContinuousSMul ℝ (Matrix n n ℂ) :=
  normed_continuousSMul (Matrix n n ℂ)

set_option genSizeOf false in
set_option genSizeOfSpec false in
set_option genInjectivity false in
variable (n) in
/-- **A differentiable run.** -/
structure Run (C : Consts) (N Bi Cl : Type) extends Data n C N Bi Cl where
  -- regularity at `x₀` (almost everywhere in the paper)
  hder : ∀ m, HasDerivAt (val m) (der m) x₀
  -- names: weights, grades, locality, inventory
  α_nonneg : ∀ m, 0 ≤ α m
  p_pos : ∀ m, con m ≠ .bare → 1 ≤ p m
  pt_nb : ∀ m, pt m = true → con m ≠ .bare
  box_dep : ∀ m, der m ≠ 0 → toData.inBox m
  anc_box : ∀ m, pt m = true → lo m ≤ anc m ∧ anc m ≤ hi m
  box_len : ∀ m, pt m = true → ((hi m - lo m + 1 : ℤ) : ℝ) ≤ C.Cbox * p m
  floor : ∀ m, pt m = true → 1 ≤ clk m → C.β' * C.S.a (clk m - 1) ≤ p m
  inv : ∀ (y : ℤ) (q : ℕ) (s : Finset N), (∀ β ∈ s, pt β = true ∧ anc β = y ∧ p β = q) →
    ∑ β ∈ s, α β ≤ C.inv q
  -- bare atoms
  bare_der : ∀ m, con m = .bare → ‖der m‖ ≤ 1
  bare_one : ∀ m m', con m = .bare → con m' = .bare → der m ≠ 0 → der m' ≠ 0 → m = m'
  -- prefix records
  pre_rec : ∀ m, con m = .pre → clk m = 0 ∧ ∃ (kd : I1P3.Kind) (d : ℕ) (gg : ℝ), kd ≠ .gen ∧
    I1P3.Rec C.P (diagC (n := n)) x₀ kd (val m) (α m) (p m) d gg
  -- the split
  split_val : ∀ m a k, con m = .split a k → ∀ x, val m x = toData.Tm k x (val a x)
  split_meta : ∀ m a k, con m = .split a k → α m = α a ∧ p m = p a ∧ clk m = k + 1 ∧
    clk a ≤ k ∧ ord a < ord m ∧ con a ≠ .bare
  off_val : ∀ m a k, con m = .off a k → ∀ x, val m x = val a x - toData.Tm k x (val a x)
  off_meta : ∀ m a k, con m = .off a k → α m = 2 * α a ∧ p m = p a ∧ clk m = k + 1 ∧
    clk a ≤ k ∧ ord a < ord m ∧ con a ≠ .bare
  split_curr : ∀ m a k, (con m = .split a k ∨ con m = .off a k) →
    ∀ B ∈ curr k, ∀ β ∈ items B, ord β < ord m
  -- the composite
  curr_clk : ∀ k, ∀ B ∈ curr k, bclk B < k
  curr_nodup : ∀ k, (curr k).Nodup
  Z_contr : ∀ k V, ‖Z k V‖ ≤ ‖V‖
  -- births
  items_kind : ∀ B, ∀ β ∈ items B, con β = .bare ∨ pt β = true
  items_herm : ∀ B, ∀ β ∈ items B, ∀ x, (val β x).IsHermitian
  hg : ∀ B, HasDerivAt (g B) (g' B) x₀
  g_lo : ∀ B, C.glo (bclk B) ≤ g B x₀
  g_sl : ∀ B, |g' B| ≤ C.gsl (bclk B)
  K_ref : ∀ B, ‖toData.Kt B x₀‖ ≤ C.Kref (bclk B)
  pB_le : ∀ B, 1 ≤ pB B ∧ pB B ≤ C.pmax (bclk B)
  hχ : ∀ B, HasDerivAt (χ B) (χ' B) x₀
  χ_eq : ∀ B x, χ B x = C.ϑ (I1Gate.gateSum (pB B) (g B x) (fun y a => lam B y a x))
  hlam : ∀ B y a, HasDerivAt (lam B y a) (lam' B y a) x₀
  lam_table : ∀ B y a, ∀ᶠ x in nhds x₀,
    |lam B y a x - lam B y a x₀| ≤ ‖toData.Kt B x - toData.Kt B x₀‖ + C.cq * |x - x₀| ^ 2
  τ_contr : ∀ B, TC.Contraction (τ B)
  bbox_dep : ∀ B, ¬ toData.inBBox B → g' B = 0 ∧ toData.Kder B = 0
  one_per_clock : ∀ B B', bclk B = bclk B' → toData.inBBox B → toData.inBBox B' → B = B'
  -- generators: the shell and the cap
  gen_val : ∀ m w c₁ c₂ k, con m = .gen w c₁ c₂ k →
    ∀ x, val m x = I1Retract.retr (toData.M m) (shA m x)
  gen_hA : ∀ m w c₁ c₂ k, con m = .gen w c₁ c₂ k → HasDerivAt (shA m) (shA' m) x₀
  gen_S3 : ∀ m w c₁ c₂ k, con m = .gen w c₁ c₂ k →
    ‖shA' m‖ ≤ C.Cχ * (shδ m)⁻¹ ^ shr m *
      (‖der w‖ * (toData.cn c₁ * toData.cn c₂) +
        ‖val w x₀‖ * (toData.cd c₁ * toData.cn c₂ + toData.cn c₁ * toData.cd c₂) +
        ‖val w x₀‖ * (toData.cn c₁ * toData.cn c₂) *
          ((shδ m)⁻¹ * shdE m + (shδ m)⁻¹ * |shδ' m| + shdρ m))
  gen_meta : ∀ m w c₁ c₂ k, con m = .gen w c₁ c₂ k →
    α m = C.Ksh * (α w / 2 * toData.cα c₁ * toData.cα c₂) ∧
    p m = p w + toData.cp c₁ + toData.cp c₂ ∧ clk m = k + 1 ∧
    (∃ a, con w = .off a k) ∧ ord w < ord m ∧ shr m ≤ 3 ∧
    C.S.τ0 * C.S.ε ^ (C.S.κ * (p w : ℝ)) ≤ shδ m ∧ |shδ' m| ≤ 1 ∧ (p w : ℝ) ≤ C.S.a (k + 1) ∧
    0 ≤ shdE m ∧ 0 ≤ shdρ m
  gen_conn : ∀ m w c₁ c₂ k, con m = .gen w c₁ c₂ k → ∀ c, (c₁ = some c ∨ c₂ = some c) →
    pt c = true ∧ clk c ≤ k ∧ ord c < ord m
  gen_dE : ∀ m w c₁ c₂ k, con m = .gen w c₁ c₂ k →
    shdE m ≤ ∑ β ∈ shE m, ‖der β‖ ∧ ∀ β ∈ shE m, (con β = .bare ∨ pt β = true) ∧ ord β < ord m
  gen_dρ : ∀ m w c₁ c₂ k, con m = .gen w c₁ c₂ k →
    shdρ m ≤ ∑ cl ∈ shCells m, I1LipAux.trN (cells cl).ρ'
  gen_cells : ∀ m w c₁ c₂ k, con m = .gen w c₁ c₂ k →
    ∀ cl ∈ shCells m, ∀ u B, (cells cl).core u = some B → B ∈ curr k
  gen_curr : ∀ m w c₁ c₂ k, con m = .gen w c₁ c₂ k → ∀ B ∈ curr k, ∀ β ∈ items B, ord β < ord m
  gen_inj : ∀ m w c₁ c₂ k, con m = .gen w c₁ c₂ k →
    ∀ (i j : Σ cl : Cl, Fin (cells cl).m) (B : Bi), i.1 ∈ shCells m → j.1 ∈ shCells m →
      (cells i.1).core i.2 = some B → (cells j.1).core j.2 = some B → i = j
  -- residuals
  resid_val : ∀ m w ts k, con m = .resid w ts k → ∀ x,
    val m x = val w x + ∑ t ∈ ts, (val t x * toData.Dt m t x - toData.Dt m t x * val t x)
  resid_meta : ∀ m w ts k, con m = .resid w ts k →
    α m = C.Cres * (1 + p w) ^ 5 * α w ∧ p m = p w ∧ clk m = k + 1 ∧
    (∃ a, con w = .off a k) ∧ ord w < ord m ∧
    (∀ t ∈ ts, (∃ c₁ c₂, con t = .gen w c₁ c₂ k) ∧ ord t < ord m) ∧
    (∀ t ∈ ts, ∀ β ∈ resD m t, (con β = .bare ∨ pt β = true) ∧ ord β < ord m)
  resid_Ra : ∀ m w ts k, con m = .resid w ts k →
    ∑ t ∈ ts, toData.M t * p t ≤ C.Ra * (1 + p w) ^ 5 * toData.M w
  resid_Rb : ∀ m w ts k, con m = .resid w ts k →
    ∑ t ∈ ts, toData.M t * (p t : ℝ) ^ 2 ≤ C.Rb * p w * (1 + p w) ^ 5 * toData.M w
  resid_W3 : ∀ m w ts k, con m = .resid w ts k → ∀ t ∈ ts, ‖toData.Dt m t x₀‖ ≤ C.Cd * p t
  -- words
  word_val : ∀ m a v k, con m = .word a v k → ∀ x, val m x = val a x * val v x - val v x * val a x
  word_meta : ∀ m a v k, con m = .word a v k → α m = 2 * α a * α v ∧ p m = p a + p v ∧
    clk m = k + 1 ∧ clk a ≤ k + 1 ∧ clk v ≤ k + 1 ∧ ord a < ord m ∧ ord v < ord m ∧
    con a ≠ .bare ∧ con v ≠ .bare
  -- promotion
  promote_val : ∀ m a, con m = .promote a → val m = val a
  promote_meta : ∀ m a, con m = .promote a → α m = α a ∧ p m = p a ∧ clk m = clk a ∧
    ord a < ord m ∧ con a ≠ .bare
  -- cells (Lemma Lip, in the form of `I1Lip.lemmaLip_e_ph`)
  cell_lip : ∀ cl, I1Lip.LipHyp (cells cl).pl ((cells cl).chi χ) (cells cl).B
    (fun t u y => I1Lip.cblock (I1Lip.vec ((cells cl).B t) y) u ((cells cl).KP t u))
    (cells cl).l (cells cl).gc x₀
  cell_KP' : ∀ cl u, 0 < (cells cl).chi χ x₀ u →
    HasDerivAt (fun t => (cells cl).KP t u) ((cells cl).KP' u) x₀
  cell_comm : ∀ cl u, 0 < (cells cl).chi χ x₀ u → ∀ᶠ t in nhds x₀, ∀ y,
    (cells cl).KP t u ∘L I1Lip.slotProj (I1Lip.vec ((cells cl).B t) y) u =
      I1Lip.slotProj (I1Lip.vec ((cells cl).B t) y) u ∘L (cells cl).KP t u
  cell_move : ∀ cl, ∀ᶠ t in nhds x₀, ∀ y v,
    I1LipAux.sinD (I1Lip.vec ((cells cl).B t) y v) (I1Lip.vec ((cells cl).B x₀) y v) ≤
      (cells cl).L * |t - x₀|
  cell_ρ : ∀ cl, HasDerivAt (fun t => I1Lip.cellState (cells cl).pl ((cells cl).chi χ t)
    ((cells cl).B t)) (cells cl).ρ' x₀
  cell_free : ∀ cl u, (cells cl).core u = none → (cells cl).KP' u = 0
  cell_link : ∀ cl u B, (cells cl).core u = some B →
    ‖(cells cl).KP' u‖ ≤ ‖toData.Kder B‖ ∧ (cells cl).gc u = g B x₀

end

end I1BRun
