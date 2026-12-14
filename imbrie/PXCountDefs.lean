import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # PXCount · definitions: the skeleton of one clock's pass, weights only

Module `PXCount` of `PX_spec.md` table 8.2: T3(a),(b) as pure combinatorics. No operator
appears. This file freezes the data and the definitions; the theorems are in
`PXCountShell` (6.14), `PXCountWord` (6.20–6.26), `PXCountRun` (6.27, 6.28, the induction over
clocks), `PXCountNum` (the real inequalities of 6.23–6.26) and `PXCountConst` (6.41–6.45).

Weights live in `ℝ≥0∞`, so that per-anchor sums over the (infinite, graded-finite) ledger are
`tsum`s that always exist; finite families (positive atoms, accepted shells) carry a `Fintype`.

* `Consts` : `s, C_ph, K_e, K_sh, C_res` (spec §9).
* `Pass` : one clock's weak pass seen through weights: ledger records, positive atoms, accepted
  shells, cells, and the hypotheses 6.11, 6.12, 6.21 (in its two parts), 6.22, J3, T2(c) as
  fields. Each field says which spec line it is and what proves it in the run.
* derived: shell grade/anchor/weight (W5), seeds (6.25), words (W10), the inventories
  `recInv, posInv, shellInv, oldInv, wordInv, outInv`, the registers `promoted, resNew` (2.1.7).
* `Run` : a sequence of passes linked by the strong steps (6.28: no weight is created).
* constants `Psh, P0, Kp, Kcnt, Cinvt, Dnext, Dpre, Lam` and the recursion `comp`.

Crowding amendment (`PX_spec_crowding.md` 3.3, 4.3): a pass carries the paid grade `rpaid` of
each record (`rpaid = rgrade` unless crowded), the shell floor `ashell = a′_k` and the reserve
`δ` (`δ_aux`); a shell has grade `rpaid g + p_{C_1} + p_{C_2}` and weight
`K_sh δ^{rgrade g - rpaid g} α_g α_{C_1} α_{C_2}`. The crowded shell inventory costs the factor
`c2 θ = Σ_r (r+1)^2 θ^r` (`D δ ≤ θ`), carried by `Consts.crowd`. With `rpaid = rgrade`,
`ashell = a`, `δ = 0` a pass is the spec's (`θ = 0`, `c2 0 = 1`, `K.crowd 1 = K`).
-/

open scoped ENNReal
open Finset Real

noncomputable section
namespace PX.Count

/-! ### Constants -/

/-- The constants of the count (spec §9): width `s`, length `C_ph`, shell multiplicity `K_e`,
shell weight factor `K_sh`, residual factor `C_res`. -/
structure Consts where
  s : ℕ
  Cph : ℕ
  Ke : ℕ
  Ksh : ℝ
  Cres : ℝ

/-- Standing lower bounds on the constants (spec 1.2: `C_ph ≥ 3`, `K_sh, K_e ≥ 1`, `C_res ≥ 2`,
`s = 3`; only these weaker bounds are used). -/
structure Consts.Ok (K : Consts) : Prop where
  s_pos : 1 ≤ K.s
  Cph_pos : 1 ≤ K.Cph
  Ke_pos : 1 ≤ K.Ke
  Ksh_ge : 1 ≤ K.Ksh
  Cres_ge : 1 ≤ K.Cres

/-- The constants with the shell weight constant multiplied by `c` (amendment 3.3:
`P_shᶜ = c P_sh`, and `K′`, `K_cnt`, `C_invt` computed with it). -/
def Consts.crowd (K : Consts) (c : ℝ) : Consts := { K with Ksh := c * K.Ksh }

theorem Consts.crowd_one (K : Consts) : K.crowd 1 = K := by
  cases K; simp [Consts.crowd]

theorem Consts.crowd_ok {K : Consts} (hK : K.Ok) {c : ℝ} (hc : 1 ≤ c) : (K.crowd c).Ok :=
  ⟨hK.s_pos, hK.Cph_pos, hK.Ke_pos, one_le_mul_of_one_le_of_one_le hc hK.Ksh_ge, hK.Cres_ge⟩

/-- `c_2(θ) = Σ_{r ≥ 0} (r+1)^2 θ^r` (amendment 3.3). A `tsum`: meaningful for `0 ≤ θ < 1`
only (it is `0` where the series diverges); every theorem using it assumes `θ < 1`. -/
def c2 (θ : ℝ) : ℝ := ∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * θ ^ r

/-- Grade of an optional connector (`0` if absent). -/
def oGrade {P : Type} (g : P → ℕ) : Option P → ℕ
  | none => 0
  | some d => g d

/-- Weight of an optional connector (`1` if absent). -/
def oWeight {P : Type} (w : P → ℝ≥0∞) : Option P → ℝ≥0∞
  | none => 1
  | some d => w d

/-! ### The skeleton of one pass -/

open Classical in
/-- **One clock's weak pass, through weights only** (spec §3 W1–W11 and §6).

Types: `Rec` the ordinary ledger `𝒢` of the state at clock `k` *before* the pass (2.1.5; it
may be infinite); `Pos` the positive atoms of the frozen reference `𝒜` (2.1.4; finite); `Sh` the
**accepted** shells `Acc` of this pass (W5, W6; finite); `Cell` the cells of the partition `𝒫`
(1.4), a booking being a `Finset Cell`. "Two bookings share a cell" is `∃ c ∈ B₁, c ∈ B₂`.

Data: `a = a_k`, `b = b_k` (1.2); for records grade `p_g`, anchor `x_g`, weight `α_g`, booking
`Σ_g`, base `B_g` (W8; meaningful for selected records) and the length test `long` (W2); for
positive atoms grade, anchor, weight; for a shell `t = (A_t; g; C_1, C_2; index)` its principal
`g`, its connectors `C_1, C_2` (absent = `none`), its booking `Σ_t`. The shell's grade, anchor,
weight are *defined* from these (W5): `p_t = p_g + p_{C_1} + p_{C_2}`, `x_t = x_g`,
`α_t = K_sh α_g α_{C_1} α_{C_2}`. The index of a shell is the element of `Sh` itself.

Two witness functions carry the geometry of the length screen: `connSites y q` (6.11, the sites
within `C_ph q - 1` of `y`) and `near c q` (6.22, the sites within `C_ph q - 1` of the cell `c`).

No field is a conclusion of 6.14 or 6.26: the weight bounds (J10) are hypotheses of the
theorems, not fields. -/
structure Pass (Site : Type) (K : Consts) where
  Cell : Type
  Rec : Type
  Pos : Type
  Sh : Type
  [finPos : Fintype Pos]
  [finSh : Fintype Sh]
  /-- the floor `a_k` (1.2, J4). -/
  a : ℕ
  /-- the next floor `b_k = a_{k+1}` (1.2, W1). -/
  b : ℕ
  rgrade : Rec → ℕ
  ranchor : Rec → Site
  rweight : Rec → ℝ≥0∞
  rbook : Rec → Finset Cell
  rbase : Rec → Finset Cell
  /-- amendment 2.2: the paid grade `P_g` (`= rgrade` unless `g` is crowded). -/
  rpaid : Rec → ℕ
  /-- amendment 2.1: the shell floor `a′_k`. -/
  ashell : ℕ
  /-- amendment 2.3: the reserve `δ_aux` of a crowded shell's weight. -/
  δ : ℝ≥0∞
  /-- W2: `g` is long iff `|I(Σ_g)| > C_ph p_g`. -/
  long : Rec → Bool
  pgrade : Pos → ℕ
  panchor : Pos → Site
  pweight : Pos → ℝ≥0∞
  prin : Sh → Rec
  conn1 : Sh → Option Pos
  conn2 : Sh → Option Pos
  sbook : Sh → Finset Cell
  connSites : Site → ℕ → Finset Site
  near : Cell → ℕ → Finset Site
  /-- **(J3) for the ledger**, `|Σ_g| ≤ s p_g` (spec 2.2). In the run: T1 (J3), i.e. T2(c) for
  shells, `[CP 10]` for words, (S6) and `[PN 1.38]` for the rebooking. -/
  rbook_card : ∀ g, (rbook g).card ≤ K.s * rgrade g
  /-- **2.2.1** `P_g ≤ n` for the principals of shells (selected records). -/
  rpaid_le : ∀ t, rpaid (prin t) ≤ rgrade (prin t)
  /-- **2.2.1** and (Sch): every shell's principal has paid grade at least `a′_k`. -/
  ashell_le : ∀ t, ashell ≤ rpaid (prin t)
  /-- `a′_k ≤ a_k` (`β < 1`). -/
  ashell_le_a : ashell ≤ a
  /-- **6.21, the base**: for a selected `g` (`a ≤ p_g < b`), `|B_g| ≤ 10 s p_g`. In the run:
  W8 (two layers of positive atoms of `𝒜`, consecutive bookings) with (J2), (J3) for `g` and for
  the positive atoms (grades `< a`, (J4)) and `b ≤ 2a`: `|B_g| ≤ |Σ_g| + 4(s b - 1) ≤ 5 s b`. -/
  rbase_card : ∀ g, a ≤ rgrade g → rgrade g < b → (rbase g).card ≤ 10 * K.s * rgrade g
  /-- Positive atoms have grade `≥ 1` (2.1.5: every grade is `≥ 1`; promotion keeps it, W11). -/
  pgrade_pos : ∀ d, 1 ≤ pgrade d
  /-- Shells are built only on short selected principals (W1, W2, W4′, W5). By construction. -/
  prin_sel : ∀ t, a ≤ rgrade (prin t) ∧ rgrade (prin t) < b ∧ long (prin t) = false
  /-- **6.11 (count)**: the candidate sites for a connector of an accepted shell of anchor `y`
  and grade `q` are at most `2 C_ph q + 1`. In the run: `connSites y q` = sites within
  `C_ph q - 1` of `y`; a count. -/
  connSites_card : ∀ y q, (connSites y q).card ≤ 2 * K.Cph * q + 1
  /-- **6.11 (location)**: every connector of an accepted shell has its anchor in
  `connSites x_t p_t`. In the run: `I(Σ_{C_i}) ⊂ I(Σ_t)` and `x_{C_i} ∈ I(Σ_{C_i})` (J2 for the
  atom, `Σ_t ⊇ Σ_{C_i}` by W5), `x_t ∈ I(Σ_t)` (J2), `|I(Σ_t)| ≤ C_ph p_t` (LS, W6). -/
  conn_mem : ∀ t d, (conn1 t = some d ∨ conn2 t = some d) →
    panchor d ∈ connSites (ranchor (prin t))
      (rpaid (prin t) + oGrade pgrade (conn1 t) + oGrade pgrade (conn2 t))
  /-- **6.12**: for fixed `(g, C_1, C_2)` at most `K_e (p_t + 1)^2` accepted shells. In the run:
  T2(e) (the index `(kind, l, r)` with `l, r ≤ s p_C`, at most four kinds; spec 11.2). -/
  mult : ∀ g c1 c2,
    (univ.filter fun t => prin t = g ∧ conn1 t = c1 ∧ conn2 t = c2).card ≤
      K.Ke * (rgrade g + oGrade pgrade c1 + oGrade pgrade c2 + 1) ^ 2
  /-- **6.21, the shells**: `|Σ_t| ≤ s p_t`. In the run: T2(c). -/
  sbook_card : ∀ t, (sbook t).card ≤
    K.s * (rpaid (prin t) + oGrade pgrade (conn1 t) + oGrade pgrade (conn2 t))
  /-- **6.22 (count)**: given a cell `c` and a grade `q`, at most `2 C_ph q` candidate anchors.
  In the run: `near c q` = sites within `C_ph q - |c|` of `c`, at most `2 C_ph q - |c|`. -/
  near_card : ∀ c q, (near c q).card ≤ 2 * K.Cph * q
  /-- **6.22 (location)**: an accepted shell whose booking contains the cell `c` has its anchor
  in `near c p_t`. In the run: `c ⊂ I(Σ_t)`, `x_t ∈ I(Σ_t)` (J2), `|I(Σ_t)| ≤ C_ph p_t` (LS). -/
  near_mem : ∀ t c, c ∈ sbook t →
    ranchor (prin t) ∈ near c (rpaid (prin t) + oGrade pgrade (conn1 t) + oGrade pgrade (conn2 t))

attribute [instance] Pass.finPos Pass.finSh

namespace Pass

open Classical

variable {Site : Type} {K : Consts} (X : Pass Site K)

/-! ### Derived data of shells (W5) -/

/-- `p_t = P_g + p_{C_1} + p_{C_2}` (amendment W5ᶜ; `P_g = p_g` unless crowded). -/
def sgrade (t : X.Sh) : ℕ :=
  X.rpaid (X.prin t) + oGrade X.pgrade (X.conn1 t) + oGrade X.pgrade (X.conn2 t)

/-- `x_t = x_g`. -/
def sanchor (t : X.Sh) : Site := X.ranchor (X.prin t)

/-- `α_t = K_sh δ^{p_g - P_g} α_g α_{C_1} α_{C_2}` (amendment W5ᶜ). -/
def sweight (t : X.Sh) : ℝ≥0∞ :=
  ENNReal.ofReal K.Ksh * X.δ ^ (X.rgrade (X.prin t) - X.rpaid (X.prin t)) * X.rweight (X.prin t) *
    oWeight X.pweight (X.conn1 t) * oWeight X.pweight (X.conn2 t)

/-! ### Per-anchor inventories -/

/-- `Σ_{g ∈ 𝒢, x_g = y, p_g = n} α_g` (the left side of (J10)). -/
def recInv (y : Site) (n : ℕ) : ℝ≥0∞ :=
  ∑' g, if X.ranchor g = y ∧ X.rgrade g = n then X.rweight g else 0

/-- `Σ_{d ∈ 𝒜 positive, x_d = z, p_d = j} α_d`. -/
def posInv (z : Site) (j : ℕ) : ℝ≥0∞ :=
  ∑ d, if X.panchor d = z ∧ X.pgrade d = j then X.pweight d else 0

/-- `Σ_{t ∈ Acc, x_t = y, p_t = q} α_t` (T3(b)). -/
def shellInv (y : Site) (q : ℕ) : ℝ≥0∞ :=
  ∑ t, if X.sanchor t = y ∧ X.sgrade t = q then X.sweight t else 0

/-! ### Seeds (6.25) and words (W10) -/

/-- The kinds of seeds of W10: an unselected record (`old`, in `W`), and for a selected `g`:
`g^d`, `g^off`, `R_g` (short `g`), or the long `g` itself (W4′). -/
inductive Kind
  | old | diag | off | res | long
  deriving DecidableEq

instance : Fintype Kind :=
  ⟨{.old, .diag, .off, .res, .long}, by intro x; cases x <;> simp⟩

/-- `g` is selected (W1): `a ≤ p_g < b`. -/
def sel (g : X.Rec) : Prop := X.a ≤ X.rgrade g ∧ X.rgrade g < X.b

/-- Weight of a seed (W3, W8, W4′; 6.25): `α_g`, `α_g`, `2 α_g`, `C_res (1+p_g)^5 α_g`, `α_g`,
and `0` for a kind that does not apply to `g`. (W9's deletion of zero residuals is not modelled:
counting them too only enlarges the inventory being bounded.) -/
def seedWeight : X.Rec × Kind → ℝ≥0∞
  | (g, .old) => if X.b ≤ X.rgrade g then X.rweight g else 0
  | (g, .diag) => if X.sel g ∧ X.long g = false then X.rweight g else 0
  | (g, .off) => if X.sel g ∧ X.long g = false then 2 * X.rweight g else 0
  | (g, .res) => if X.sel g ∧ X.long g = false then
      ENNReal.ofReal (K.Cres * (1 + (X.rgrade g : ℝ)) ^ 5) * X.rweight g else 0
  | (g, .long) => if X.sel g ∧ X.long g = true then X.rweight g else 0

/-- Booking of a seed: `Σ_g` for `old`, `g^d`, `g^off`; the base `B_g` for `R_g` and a long `g`
(W8, W4′, W10). -/
def seedBook : X.Rec × Kind → Finset X.Cell
  | (g, .res) => X.rbase g
  | (g, .long) => X.rbase g
  | (g, _) => X.rbook g

/-- Admissibility of an ordered tuple of shells against an initial set of cells `X₀`: the
`i`-th shell shares a cell with `X₀` or with an earlier shell (W10: "a bracket whose two
bookings share no cell is omitted"; the `i`-th bracket is taken against the partial word
`X₀ ∪ ⋃_{j<i} Σ_{t_j}`). -/
def AdmFrom (X₀ : Finset X.Cell) {m : ℕ} (f : Fin m → X.Sh) : Prop :=
  ∀ i, ∃ c ∈ X.sbook (f i), c ∈ X₀ ∨ ∃ j, j < i ∧ c ∈ X.sbook (f j)

/-- `c_m = 2^m / m!`. -/
def cm (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2 ^ m / (m.factorial : ℝ))

/-- The words of grade `p` at anchor `y` created by the pass (W10): a seed `sd`, `m ≥ 1`
accepted shells `f 0, …, f (m-1)`, admissible against the seed's booking; grade
`p_0 + Σ p_{t_i}`, anchor of the seed, weight `c_m α_{sd} ∏ α_{t_i}`. -/
def wordInv (y : Site) (p : ℕ) : ℝ≥0∞ :=
  ∑' sd : X.Rec × Kind, ∑' m : ℕ, ∑ f : Fin m → X.Sh,
    if 1 ≤ m ∧ X.AdmFrom (X.seedBook sd) f ∧ X.ranchor sd.1 = y ∧
        X.rgrade sd.1 + ∑ i, X.sgrade (f i) = p
      then cm m * X.seedWeight sd * ∏ i, X.sweight (f i) else 0

/-- The unselected records `W` (grade `≥ b`), carried by the pass. -/
def oldInv (y : Site) (p : ℕ) : ℝ≥0∞ :=
  ∑' g, if X.b ≤ X.rgrade g ∧ X.ranchor g = y ∧ X.rgrade g = p then X.rweight g else 0

/-- `N_k(y,p)`: the ordinary ledger `𝒢^w = W ∪ {words}` after the pass (3.1). -/
def outInv (y : Site) (p : ℕ) : ℝ≥0∞ := X.oldInv y p + X.wordInv y p

/-! ### Registers (2.1.7) -/

/-- Weight promoted to positive atoms in this pass at `(y, p)` (W11: `α_{g^d} = α_g`, short
selected `g`). -/
def promoted (y : Site) (p : ℕ) : ℝ≥0∞ :=
  ∑' g, if X.sel g ∧ X.long g = false ∧ X.ranchor g = y ∧ X.rgrade g = p then X.rweight g else 0

/-- Weight of the residuals created in this pass at `(y, p)` (W8: `C_res (1+p)^5 α_g`; W4′:
`α_g` for a long `g`). -/
def resNew (y : Site) (p : ℕ) : ℝ≥0∞ :=
  ∑' g, if X.sel g ∧ X.ranchor g = y ∧ X.rgrade g = p then
      (if X.long g then X.rweight g
        else ENNReal.ofReal (K.Cres * (1 + (X.rgrade g : ℝ)) ^ 5) * X.rweight g)
    else 0

end Pass

/-! ### Constants of 6.14, 6.23–6.26 -/

/-- `P_sh(q) = K_sh K_e (q+1)^4 (2 C_ph q + 1)^2` (6.14). -/
def Psh (K : Consts) (q : ℕ) : ℝ :=
  K.Ksh * K.Ke * ((q : ℝ) + 1) ^ 4 * (2 * K.Cph * q + 1) ^ 2

/-- `P_0(q) = (3 + C_res)(1+q)^5` (6.25). -/
def P0 (K : Consts) (q : ℕ) : ℝ := (3 + K.Cres) * (1 + (q : ℝ)) ^ 5

/-- `K′ = 144 K_sh K_e C_ph^2` (6.23). -/
def Kp (K : Consts) : ℝ := 144 * K.Ksh * K.Ke * (K.Cph : ℝ) ^ 2

/-- `K_cnt = 40 e^2 s C_ph K′ = 5760 e^2 s K_sh K_e C_ph^3` (6.23). -/
def Kcnt (K : Consts) : ℝ := 5760 * exp 1 ^ 2 * K.s * K.Ksh * K.Ke * (K.Cph : ℝ) ^ 3

/-- `C_invt = max(15, 11 + log(33 (3 + C_res) K_cnt))` (6.26). -/
def Cinvt (K : Consts) : ℝ := max 15 (11 + log (33 * (3 + K.Cres) * Kcnt K))

/-- `E = K_cnt e^{9/e} a^9` (6.24). -/
def Ebase (K : Consts) (a : ℕ) : ℝ := Kcnt K * exp (9 / exp 1) * (a : ℝ) ^ 9

/-- `D_k = D_{k-1} exp(C_invt log(e a_k) / a_k)` (6.26, 9.1). -/
def Dnext (K : Consts) (D : ℝ) (a : ℕ) : ℝ := D * exp (Cinvt K * log (exp 1 * a) / a)

/-- `Dpre K a k = D_{k-1} = exp(C_invt Σ_{j<k} log(e a_j)/a_j)`, so `Dpre 0 = D_{-1} = 1`. -/
def Dpre (K : Consts) (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  exp (Cinvt K * ∑ j ∈ range k, log (exp 1 * a j) / a j)

/-- `Λ = Σ_k log(e a_k)/a_k` (1.2). -/
def Lam (a : ℕ → ℕ) : ℝ := ∑' k, log (exp 1 * a k) / a k

/-! ### Compositions -/

/-- `comp h m P = Σ_{q_1 + … + q_m = P} ∏ h(q_i)` (ordered, `q_i ∈ ℕ`), by recursion on `m`. -/
def comp {R : Type} [CommSemiring R] (h : ℕ → R) : ℕ → ℕ → R
  | 0, P => if P = 0 then 1 else 0
  | m + 1, P => ∑ q ∈ range (P + 1), h q * comp h m (P - q)

/-- The real shell factor of 6.22–6.23 for a word of final grade `≤ p`:
`h_p(q) = [a ≤ q] · 10 s p · 2 C_ph q · P_sh(q)` (cells of the partial word × anchors given a
shared cell × shell inventory without its `D^q`). -/
def hword (K : Consts) (a p : ℕ) (q : ℕ) : ℝ :=
  if a ≤ q then (10 * K.s * p : ℝ) * (2 * K.Cph * q) * Psh K q else 0

/-! ### Runs (6.28 and the induction over clocks) -/

/-- **A run seen through weights**: a schedule `a`, one pass per clock, and the links made by
the strong steps. The hypotheses on the schedule are taken by the theorems. -/
structure Run (Site : Type) (K : Consts) where
  a : ℕ → ℕ
  /-- the shell floors `a′_k` (amendment 2.1). -/
  ash : ℕ → ℕ
  X : ℕ → Pass Site K
  floor_a : ∀ k, (X k).a = a k
  floor_b : ∀ k, (X k).b = a (k + 1)
  floor_sh : ∀ k, (X k).ashell = ash k
  /-- Def. 2.4: the initial ledger `{γ x_i X_i}` has one record of weight `1` and grade `1`
  per anchor, so `recInv ≤ 1 = D_{-1}^p`. -/
  init : ∀ y p, (X 0).recInv y p ≤ 1
  /-- **6.28**: the strong step creates no weight. (S5) carries every unassigned record of `𝒢^w`
  with the same `p, x, α`; assigned records leave the ledger; `𝒬′ = ∅`. -/
  carry : ∀ k y p, (X (k + 1)).recInv y p ≤ (X k).outInv y p
  /-- The positive atoms of `𝒜` at clock `k` were promoted at earlier clocks, each once, with
  the weight of their source (W11, (S5)); so their per-anchor weight is at most the register
  `N⁺ = Σ_{i<k} promoted_i` (2.1.7). -/
  posReg : ∀ k z j, (X k).posInv z j ≤ ∑ i ∈ range k, (X i).promoted z j

/-- A schedule as in (Sch) (amendment 2.1): `a_0 = 1`, `a_k < a_{k+1} ≤ a_k + a′_k`,
`a′_k ≤ a_k`. (`Λᶜ < ∞` is a hypothesis of `Run.T3`. `a′_k ≥ 1` follows: `Schedule.one_le_ash`.)
With `a′ = a` this is the spec's schedule `a_k < a_{k+1} ≤ 2 a_k`. -/
structure Schedule (a ash : ℕ → ℕ) : Prop where
  zero : a 0 = 1
  lt : ∀ k, a k < a (k + 1)
  step : ∀ k, a (k + 1) ≤ a k + ash k
  ash_le : ∀ k, ash k ≤ a k

lemma Schedule.one_le {a ash : ℕ → ℕ} (h : Schedule a ash) (k : ℕ) : 1 ≤ a k := by
  induction k with
  | zero => rw [h.zero]
  | succ k ih => exact ih.trans (h.lt k).le

lemma Schedule.one_le_ash {a ash : ℕ → ℕ} (h : Schedule a ash) (k : ℕ) : 1 ≤ ash k := by
  have := h.lt k; have := h.step k; omega

namespace Run

variable {Site : Type} {K : Consts} (R : Run Site K)

/-- The register `N⁺(y,p)` at clock `k` (2.1.7). -/
def Nplus (k : ℕ) (y : Site) (p : ℕ) : ℝ≥0∞ := ∑ i ∈ range k, (R.X i).promoted y p

/-- The register `N^R(y,p)` at clock `k` (2.1.7). -/
def NR (k : ℕ) (y : Site) (p : ℕ) : ℝ≥0∞ := ∑ i ∈ range k, (R.X i).resNew y p

end Run

end PX.Count
