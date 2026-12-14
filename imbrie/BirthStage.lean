import imbrie.BirthRecords
import imbrie.SmoothGate
import imbrie.NormCap

/-!
# The recursion with births: state, exactness and the phases of a stage

Definitions only; see `birth_recursion_design.md` (S1–S7 refer to that note). This file
transcribes Definitions `fixspec:state`, `fixspec:phases`, `fixspec:birth` and
`fixspec:origin-transfer` (lines 989–1268) and the stage identities of lines 3021–3120 of
`imbrie-log-moment/pointwise_exponential_lioms.tex`.

* `Constants`, `Numerics`, `Kit`: constants fixed before the rate, numbers fixed after, and
  the fixed cutoff with the thresholds of the original-gap events.
* `Block`, `Reference`, `State`, `State.Exact`.
* `Cutoff`, `IsInverse`, `Resolution`, `ShellData`: the analytic inputs, introduced with
  their defining properties and not constructed.
* `StageData` and its derived objects: selection, crowdedness, split, triads, caps and
  resets, generator, aggregate residual origins, the BCH words, promotion (`WeakStep`).
* `seedIntervals`, `gapAnchors`, `Commit`, `PrefixStep`, `PrefixSeed`, `RegularStage`,
  `Run`, `IsRun`.

**The reference is closed.** A `Reference` is made of reference records only, and every
denominator, cutoff, gate and completed table defined here is a function of a `Reference`
(`Reference.IsDenominator`, `Mode.invRef`, `Resolution.Compatible`, `Block.gate`). No
definition takes a pending record as an input to any of them. A pending record enters a
reference only inside the assigned family of a block, at the commitment of the birth whose
retiring waiting base contains its origin's immutable base (`Commit`).
-/

noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator ComplexOrder

namespace ImbrieModel.Birth.Stage

open ImbrieModel.Birth.Geometry ImbrieModel.Birth.Records

variable {L : ℕ}

/-! ## Constants -/

/-- The deterministic constants fixed before the event rate: schedule, geometry, compact
bounds `q_* = qLo`, `q^* = qHi`, `β_* = βLo`, and the support, parameter, activation, event
and comparison constants (items 1–5 of the order of choices, lines 7093–7180). -/
structure Constants where
  sched : Schedule
  geo : Geo
  qLo : ℝ
  qHi : ℝ
  βLo : ℝ
  Cphys : ℝ
  Hpar : ℝ
  Cact : ℝ
  Cdep : ℝ
  Csp : ℝ
  Kcmp : ℝ
  Ccmp : ℝ

/-- The inequalities among these constants that involve only named quantities. -/
structure Constants.Admissible (c : Constants) : Prop where
  sched : c.sched.Admissible c.qLo c.qHi c.βLo
  geo : c.geo.Admissible c.qLo c.qHi c.sched.a0
  /-- the final separation enlargement of Lemma `fixgeom:isolation` (line 1516) -/
  isolation : c.Ccmp + 2 * c.Cphys * c.qHi + c.geo.G + 10 < c.geo.A / c.qHi ^ c.geo.pgeo
  /-- `C_act ≥ max {1, 1/β_*}` (line 1612) -/
  act : 1 ≤ c.Cact ∧ 1 / c.βLo ≤ c.Cact
  /-- `C_sp ≥ 3 q^*`, `C_dep ≥ max {C_sp, 7 q^*}` (lines 6972–6974) -/
  events : 3 * c.qHi ≤ c.Csp ∧ c.Csp ≤ c.Cdep ∧ 7 * c.qHi ≤ c.Cdep
  phys : 4 ≤ c.Cphys ∧ c.geo.G ≤ c.Cphys

def Constants.witness : Constants where
  sched := Schedule.witness
  geo := Geo.witness
  qLo := 7 / 5
  qHi := 8 / 5
  βLo := 7 / 10
  Cphys := 285
  Hpar := 1
  Cact := 2
  Cdep := 12
  Csp := 5
  Kcmp := 1
  Ccmp := 1

theorem Constants.witness_admissible : Constants.witness.Admissible where
  sched := Schedule.witness_admissible
  geo := Geo.witness_admissible
  isolation := by
    have hCp := Geo.witness_Cp
    have hpow : (8 / 5 : ℝ) ^ (5 / 4 : ℝ) ≤ (8 / 5 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hsq : (8 / 5 : ℝ) ^ (2 : ℝ) = 64 / 25 := by
      rw [Real.rpow_two]
      norm_num
    have hpos : (0 : ℝ) < (8 / 5 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    show (1 : ℝ) + 2 * 285 * (8 / 5) + 285 + 10 < Geo.witness.A / (8 / 5 : ℝ) ^ (5 / 4 : ℝ)
    rw [lt_div_iff₀ hpos, Geo.witness_A]
    rw [hsq] at hpow
    nlinarith
  act := by simp only [Constants.witness]; norm_num
  events := by simp only [Constants.witness]; norm_num
  phys := by
    refine ⟨by simp only [Constants.witness]; norm_num, ?_⟩
    show (285 : ℝ) ≤ 285
    norm_num

/-- The numbers chosen after the rate (items 7–10, lines 7200–7256): `ε`, the cutoff
exponents `κ, κ_B, κ_pre`, the reserve `δ_aux`, the hard threshold `τ₀`, the power `B`
with `γ = ε^B`, and the constructor constants `K_sh`, `C_res`. -/
structure Numerics where
  ε : ℝ
  κ : ℝ
  κB : ℝ
  κpre : ℝ
  δaux : ℝ
  τ0 : ℝ
  B : ℝ
  Ksh : ℝ
  Cres : ℝ

/-- `Γ = γ / ε` (line 4427). -/
def Numerics.Γ (n : Numerics) (γ : ℝ) : ℝ := |γ| / n.ε

/-- The elementary conditions on the numbers and the relation `|γ| = ε^B`. -/
structure Numerics.Admissible (n : Numerics) (γ : ℝ) : Prop where
  ε : 0 < n.ε ∧ n.ε ≤ n.δaux ∧ n.ε ≤ n.τ0
  τ0 : n.τ0 ≤ 1
  κ : 0 < n.κ ∧ 0 < n.κB ∧ 0 < n.κpre ∧ n.κpre ≤ n.κ ∧ n.κpre ≤ 1 / 4
  B : 1 < n.B
  coupling : |γ| = n.ε ^ n.B
  consts : 1 ≤ n.Ksh ∧ 1 ≤ n.Cres

def Numerics.witness : Numerics := ⟨1 / 2, 1 / 4, 1 / 4, 1 / 4, 1 / 2, 1 / 2, 2, 1, 1⟩

theorem Numerics.witness_admissible : Numerics.witness.Admissible (1 / 4) where
  ε := by simp only [Numerics.witness]; norm_num
  τ0 := by simp only [Numerics.witness]; norm_num
  κ := by simp only [Numerics.witness]; norm_num
  B := by simp only [Numerics.witness]; norm_num
  coupling := by
    show |(1 / 4 : ℝ)| = (1 / 2 : ℝ) ^ (2 : ℝ)
    rw [Real.rpow_two]
    norm_num
  consts := by simp only [Numerics.witness]; norm_num

/-! ## The fixed cutoff and the inverse -/

/-- The fixed smooth even cutoff `χ`, zero on `[-1, 1]` and one outside `(-2, 2)` (lines
4459–4460). -/
structure Cutoff where
  χ : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  even : ∀ t, χ (-t) = χ t
  zero : ∀ t, |t| ≤ 1 → χ t = 0
  one : ∀ t, 2 ≤ |t| → χ t = 1

/-- `f_δ(x) = χ(x/δ)/x` (line 3433); zero at `x = 0`. -/
def Cutoff.fδ (χ : Cutoff) (δ x : ℝ) : ℝ := χ.χ (x / δ) / x

def Cutoff.witness : Cutoff where
  χ := fun t => Real.smoothTransition (t ^ 2 - 1)
  smooth := Real.smoothTransition.contDiff.comp (by fun_prop)
  even := fun t => by simp
  zero := fun t ht => by
    apply Real.smoothTransition.zero_of_nonpos
    have := abs_le.mp ht
    nlinarith
  one := fun t ht => by
    apply Real.smoothTransition.one_of_one_le
    have h1 := sq_abs t
    have h2 := abs_nonneg t
    nlinarith

/-- The cutoff together with the thresholds of the predeclared original-gap events
(`gapθ a J ω` for stage scale `a` and comparison interval `J`; reading S5). -/
structure Kit where
  χ : Cutoff
  gapθ : ℕ → Ival → Disorder → ℝ

def Kit.witness : Kit := ⟨Cutoff.witness, fun _ _ _ => 0⟩

/-- `F` is the regularized inverse `f_δ(ad E)`: on an eigen-operator of `ad E` with
eigenvalue `lam` it multiplies by `f_δ(lam)`. Then `[F X, E] = -χ(lam/δ) X`. For Hermitian
`E` this determines `F`. Not constructed. -/
def IsInverse (χ : Cutoff) (E : Op L) (δ : ℝ) (F : Op L →ₗ[ℂ] Op L) : Prop :=
  ∀ (X : Op L) (lam : ℝ), E * X - X * E = (lam : ℂ) • X → F X = ((χ.fδ δ lam : ℝ) : ℂ) • X

theorem isInverse_zero (χ : Cutoff) (δ : ℝ) : IsInverse χ (0 : Op L) δ 0 := by
  intro X lam h
  have h' : (lam : ℂ) • X = 0 := by
    rw [← h]
    simp
  rcases smul_eq_zero.mp h' with h0 | h0
  · have hl : lam = 0 := by exact_mod_cast h0
    subst hl
    simp [Cutoff.fδ]
  · subst h0
    simp

/-! ## Blocks, reference, state -/

/-- A committed birth: the core (quantum interval, full guard, tag), the retiring waiting
base `C`, the comparison interval `J_B`, the box `Q_B`, the hard anchor, the clock, and the
whole assigned records. `cond` are the conditional matrices `K_B^η` on `ctx` older contexts,
in dimension `d`; `p` is the exponent of the gate. -/
structure Block (L : ℕ) where
  core : Core
  base : Ival
  cmp : Ival
  box : Ival
  anchor : ℤ
  clock : Clock
  assigned : Family L
  d : ℕ
  ctx : ℕ
  p : ℕ
  cond : Disorder → Fin ctx → Matrix (Fin d) (Fin d) ℂ

namespace Block

/-- The birth matrix `K_B`: the whole assigned sum, zero and ghost records included. -/
def K (b : Block L) (ω : Disorder) : Op L := b.assigned.total ω

/-- The recorded success threshold `s_B = r_{Q_B} ε^(κ_B m_B)` (line 3670). -/
def threshold (n : Numerics) (b : Block L) (ω : Disorder) : ℝ :=
  radius b.box ω * n.ε ^ (n.κB * b.core.tag)

/-- The one all-context gate `χ_B`, with `g_B = s_B / 2` (Lemma `fixref:gate`), by the
function of `SmoothGate.lean`. -/
def gate (n : Numerics) (b : Block L) (ω : Disorder) : ℝ :=
  SmoothGate.chi b.p (b.cond ω) (b.threshold n ω / 2)

/-- The block has a quantum port or a control port in `B` (reading S7). -/
def Touches (b : Block L) (B : Ival) : Prop :=
  b.core.quantum.Meets B ∨ ∃ i, (b.assigned.get i).Touches B

end Block

/-- The Hermitian commuting reference `E` (lines 992–997): the surviving bare atoms, the
positive diagonal accumulator, and the live blocks in the order of their births. Pending
circuits, including diagonal ones, are not part of it. -/
structure Reference (L : ℕ) where
  bare : Family L
  diag : Family L
  blocks : List (Block L)

namespace Reference

def blockValue (E : Reference L) (ω : Disorder) : Op L := (E.blocks.map fun b => b.K ω).sum

def value (E : Reference L) (ω : Disorder) : Op L :=
  E.bare.total ω + E.diag.total ω + E.blockValue ω

def Summable (E : Reference L) (ω : Disorder) : Prop :=
  E.bare.Summable ω ∧ E.diag.Summable ω ∧ ∀ b ∈ E.blocks, b.assigned.Summable ω

/-- The bare and weak atoms. -/
def atoms (E : Reference L) : Family L := E.bare.append E.diag

/-- `lam` is the scalar denominator of the row operator `X` in the reference `E`: the
difference of reference energies across `X`. It is a function of the reference alone; the
state's pending and regular families cannot enter it. A row created at clock `t` uses the
reference of the state at clock `t`. -/
def IsDenominator (E : Reference L) (ω : Disorder) (X : Op L) (lam : ℝ) : Prop :=
  E.value ω * X - X * E.value ω = (lam : ℂ) • X

/-- Every atom of the reference has status `atom`, and every record with pending status
inside a block was transferred at a retirement: its origin's base lies in the block's
quantum interval. -/
def Closed (E : Reference L) : Prop :=
  (∀ i, (E.atoms.get i).status = .atom) ∧
    ∀ b ∈ E.blocks, ∀ i, (b.assigned.get i).status ≠ .regular ∧
      ∀ t I, (b.assigned.get i).origin = some (t, I) → I ≤ b.core.quantum

end Reference

/-- The record of a successful birth `(a, C, B, R)` (lines 1012–1014, 3134). -/
structure BirthRecord where
  stage : ℕ
  base : Ival
  quantum : Ival
  guard : Ival
  box : Ival

/-- The state at a clock value (Definition `fixspec:state`). `mask` and `births` are the
formal history; every operator-valued object is a function of the disorder for that
history. -/
structure State (L : ℕ) where
  clock : Clock
  /-- the frozen hard/soft mask: `true` is hard -/
  mask : ℤ → Bool
  /-- the accumulated weak unitary -/
  U : Disorder → unitaryGroup (Config L) ℂ
  ref : Reference L
  regular : Family L
  pending : Pending L
  geo : GeoState
  births : List BirthRecord

/-- Exactness: the weakly conjugated Hamiltonian is the reference plus the regular family
plus the pending family, at every parameter point (display 11, line 3024). -/
def State.Exact (γ : ℝ) (o : ℤ) (s : State L) : Prop :=
  ∀ ω, s.ref.Summable ω ∧ s.regular.Summable ω ∧ s.pending.family.Summable ω ∧
    Imbrie.inEigenbasis (s.U ω) (boxHam γ ω o L) =
      s.ref.value ω + s.regular.total ω + s.pending.total ω

/-! ## The bare reference and the initial state -/

/-- The on-site atom `h_j Z_j`, assigned by its genuine support `{j}` (line 3108). -/
def fieldAtom (o : ℤ) (i : Fin L) : Record L where
  expr := fun ω => diagonal fun s => ((field ω (o + (i.val : ℤ)) * spinSign (s i) : ℝ) : ℂ)
  status := .atom
  paid := 0
  bare := 0
  weight := 1
  supp := ⟨Ival.point (o + i.val), ∅, {o + (i.val : ℤ)}, ∅⟩
  box := Ival.point (o + i.val)
  clock := ⟨⊥, .freeze, 0⟩
  anchor := o + i.val
  origin := none
  owner := none
  crowded := false

/-- The bond atom indexed by `k`, between the sites `o + k - 1` and `o + k`, with the frozen
exterior spins of `Model.lean`; its support is its genuine sites inside the box. -/
def bondAtom (o : ℤ) (k : Fin (L + 1)) : Record L where
  expr := fun ω => diagonal fun s =>
    ((bond ω (o + (k.val : ℤ) - 1) * leftSpin s k * rightSpin s k : ℝ) : ℂ)
  status := .atom
  paid := 0
  bare := 0
  weight := 1
  supp := ⟨Ival.clip o L ⟨o + k.val - 1, 1⟩, ∅,
    ({o + (k.val : ℤ) - 1, o + (k.val : ℤ)} : Finset ℤ).filter fun x => o ≤ x ∧ x < o + L, ∅⟩
  box := Ival.clip o L ⟨o + k.val - 1, 1⟩
  clock := ⟨⊥, .freeze, 0⟩
  anchor := o + k.val
  origin := none
  owner := none
  crowded := false

/-- The bare reference `E₀ = Σ h Z + Σ J Z Z`, one atom per term. -/
def bareFamily (o : ℤ) (L : ℕ) : Family L :=
  (Family.ofFn (fieldAtom o)).append (Family.ofFn (bondAtom o))

theorem bare_summable (o : ℤ) (ω : Disorder) : (bareFamily o L).Summable ω := by
  show _root_.Summable fun x : Fin L ⊕ Fin (L + 1) =>
    ((Sum.elim (fieldAtom o) (bondAtom o) x).expr ω : Op L)
  exact Summable.of_finite

theorem bare_total (o : ℤ) (ω : Disorder) : (bareFamily o L).total ω = bareDiagonal ω o L := by
  show (∑' x : Fin L ⊕ Fin (L + 1), ((Sum.elim (fieldAtom o) (bondAtom o) x).expr ω : Op L)) = _
  rw [tsum_fintype, Fintype.sum_sum_type]
  ext s t
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.sum_apply, fieldAtom,
    bondAtom, bareDiagonal, bareEnergy, Matrix.diagonal_apply]
  by_cases h : s = t
  · subst h
    simp
  · simp [h]

/-- The mask of a sample: a site is hard when `|Γ_x| ≥ τ₀`. It is computed once, for the
initial state, and frozen. -/
def hardMask (τ0 : ℝ) (ω₀ : Disorder) : ℤ → Bool := fun x => decide (τ0 ≤ |transverse ω₀ x|)

/-- The three-site buffered footprint of the transverse term at site `i`, clipped to the
box. -/
def footprint (o : ℤ) (L : ℕ) (i : Fin L) : Ival :=
  Ival.clip o L ((Ival.point (o + i.val)).pad 1)

/-- The prefix leaf `γ Γ_i X_i`: `p = w = 1`, three-site buffered footprint, original
coordinate box, ordinary flip at the transverse site (lines 1044–1046). -/
def leaf (γ : ℝ) (o : ℤ) (i : Fin L) (st : Status) (origin : Option (Clock × Ival))
    (owner : Option Ival) : Record L where
  expr := fun ω => flipTerm γ ω o i
  status := st
  paid := 1
  bare := 1
  weight := 1
  supp := ⟨footprint o L i, {o + (i.val : ℤ)},
    ({o + (i.val : ℤ) - 1, o + (i.val : ℤ) + 1} : Finset ℤ).filter fun x => o ≤ x ∧ x < o + L,
    {o + (i.val : ℤ)}⟩
  box := Ival.point (o + i.val)
  clock := ⟨⊥, .freeze, 0⟩
  anchor := o + i.val
  origin := origin
  owner := owner
  crowded := false

/-- A soft transverse term as a pending origin with base its footprint; it has a waiting
owner when it is nonzero at the realized sample `ω₀` (reading S4). -/
def softLeaf (γ : ℝ) (o : ℤ) (ω₀ : Disorder) (i : Fin L) : Record L :=
  leaf γ o i .origin (some (⟨⊥, .freeze, 0⟩, footprint o L i))
    (if flipTerm γ ω₀ o i = 0 then none else some (footprint o L i))

/-- The state before the prefix: bare reference, identity unitary, hard transverse terms
regular and soft ones pending (line 2907), no waiting object and no core. -/
def initial (γ : ℝ) (o : ℤ) (L : ℕ) (mask : ℤ → Bool) (ω₀ : Disorder) : State L where
  clock := ⟨⊥, .freeze, 0⟩
  mask := mask
  U := fun _ => 1
  ref := ⟨bareFamily o L, Family.empty L, []⟩
  regular := ⟨{i : Fin L // mask (o + (i.val : ℤ)) = true}, fun i => leaf γ o i.1 .regular none none⟩
  pending := ⟨{i : Fin L // ¬ mask (o + (i.val : ℤ)) = true}, fun i =>
    ⟨softLeaf γ o ω₀ i.1, false, ⟨Unit, fun _ => softLeaf γ o ω₀ i.1⟩⟩⟩
  geo := GeoState.empty
  births := []

theorem initial_exact (γ : ℝ) (o : ℤ) (mask : ℤ → Bool) (ω₀ : Disorder) :
    (initial γ o L mask ω₀).Exact γ o := by
  intro ω
  have hreg : (initial γ o L mask ω₀).regular.total ω =
      ∑ i : {i : Fin L // mask (o + (i.val : ℤ)) = true}, flipTerm γ ω o i.1 := by
    show (∑' i : {i : Fin L // mask (o + (i.val : ℤ)) = true}, flipTerm γ ω o i.1) = _
    exact tsum_fintype _
  have hpen : (initial γ o L mask ω₀).pending.total ω =
      ∑ i : {i : Fin L // ¬ mask (o + (i.val : ℤ)) = true}, flipTerm γ ω o i.1 := by
    show (∑' x : (Σ _ : {i : Fin L // ¬ mask (o + (i.val : ℤ)) = true}, Unit),
      flipTerm γ ω o x.1.1) = _
    rw [tsum_fintype, Fintype.sum_sigma]
    simp
  refine ⟨⟨bare_summable o ω, Family.summable_empty ω, by simp [initial]⟩, ?_, ?_, ?_⟩
  · show _root_.Summable fun i : {i : Fin L // mask (o + (i.val : ℤ)) = true} =>
      flipTerm γ ω o i.1
    exact Summable.of_finite
  · show _root_.Summable fun x : (Σ _ : {i : Fin L // ¬ mask (o + (i.val : ℤ)) = true}, Unit) =>
      flipTerm γ ω o x.1.1
    exact Summable.of_finite
  · rw [hreg, hpen]
    show Imbrie.inEigenbasis 1 (boxHam γ ω o L) =
      (bareFamily o L).total ω + (Family.empty L).total ω + 0 + _ + _
    rw [bare_total, Family.total_empty, add_zero, add_zero, add_assoc,
      Fintype.sum_subtype_add_sum_subtype (fun i : Fin L => mask (o + (i.val : ℤ)) = true)
        (fun i => flipTerm γ ω o i)]
    simp [Imbrie.inEigenbasis, boxHam]

/-- The trivial state: the diagonal Hamiltonian `boxHam 0 ω o L`, with the bare reference,
no record, no core and the identity unitary. -/
def State.trivial (o : ℤ) (L : ℕ) : State L where
  clock := ⟨⊥, .freeze, 0⟩
  mask := fun _ => true
  U := fun _ => 1
  ref := ⟨bareFamily o L, Family.empty L, []⟩
  regular := Family.empty L
  pending := Pending.empty L
  geo := GeoState.empty
  births := []

theorem trivial_exact (o : ℤ) : (State.trivial o L).Exact 0 o := by
  intro ω
  refine ⟨⟨bare_summable o ω, Family.summable_empty ω, by simp [State.trivial]⟩,
    Family.summable_empty ω, Pending.summable_empty ω, ?_⟩
  show Imbrie.inEigenbasis 1 (boxHam 0 ω o L) =
    (bareFamily o L).total ω + (Family.empty L).total ω + 0 + (Family.empty L).total ω +
      (Pending.empty L).total ω
  rw [bare_total, Family.total_empty, Pending.total_empty, boxHam_zero]
  simp [Imbrie.inEigenbasis]

/-! ## Completed pinching -/

/-- A joint spectral resolution with completed states (Lemma `fixref:resolution`): rank-one
orthogonal projections `P z` summing to one, and states `ρ z ≥ 0` of trace one summing to
one. The product formula of `ρ z` in terms of the gates is not rendered. -/
structure Resolution (L : ℕ) where
  Z : Type
  [fintype : Fintype Z]
  P : Z → Op L
  ρ : Z → Op L
  P_herm : ∀ z, (P z).IsHermitian
  P_idem : ∀ z, P z * P z = P z
  P_orth : ∀ z z', z ≠ z' → P z * P z' = 0
  P_trace : ∀ z, (P z).trace = 1
  P_sum : ∑ z, P z = 1
  ρ_psd : ∀ z, (ρ z).PosSemidef
  ρ_trace : ∀ z, (ρ z).trace = 1
  ρ_sum : ∑ z, ρ z = 1

attribute [instance] Resolution.fintype

namespace Resolution

/-- The completed map `𝒯(W) = Σ_z Tr(ρ_z W) P_z` (display `fixref:completed-map`). -/
def T (R : Resolution L) (W : Op L) : Op L := ∑ z, (R.ρ z * W).trace • R.P z

/-- The resolution belongs to the reference `E` at `ω`: its projections commute with every
atom and every birth matrix, and when every gate is one the completed states are the
projections, so that `T` is exact joint pinching. Only the reference is read. -/
def Compatible (R : Resolution L) (n : Numerics) (E : Reference L) (ω : Disorder) : Prop :=
  (∀ z i, Commute (R.P z) ((E.atoms.get i).expr ω)) ∧
    (∀ z, ∀ b ∈ E.blocks, Commute (R.P z) (b.K ω)) ∧
    ((∀ b ∈ E.blocks, b.gate n ω = 1) → R.ρ = R.P)

/-- The computational basis: `P z = ρ z = |z⟩⟨z|`. -/
def standard (L : ℕ) : Resolution L where
  Z := Config L
  P := fun z => diagonal (Pi.single z 1)
  ρ := fun z => diagonal (Pi.single z 1)
  P_herm := fun z => by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext s
    by_cases h : s = z <;> simp [h]
  P_idem := fun z => by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    by_cases h : s = z <;> simp [h]
  P_orth := fun z z' hne => by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1
    funext s
    by_cases h : s = z
    · subst h
      simp [hne]
    · simp [h]
  P_trace := fun z => by
    rw [Matrix.trace_diagonal]
    simp [Pi.single_apply]
  P_sum := by
    ext s t
    rw [Matrix.sum_apply]
    by_cases h : s = t
    · subst h
      simp [Pi.single_apply]
    · simp [h]
  ρ_psd := fun z => by
    apply Matrix.PosSemidef.diagonal
    intro s
    by_cases h : s = z <;> simp [h]
  ρ_trace := fun z => by
    rw [Matrix.trace_diagonal]
    simp [Pi.single_apply]
  ρ_sum := by
    ext s t
    rw [Matrix.sum_apply]
    by_cases h : s = t
    · subst h
      simp [Pi.single_apply]
    · simp [h]

theorem standard_P (z : Config L) : (standard L).P z = diagonal (Pi.single z (1 : ℂ)) := rfl

theorem standard_commute_fieldAtom (z : Config L) (o : ℤ) (i : Fin L) (ω : Disorder) :
    Commute ((standard L).P z) ((fieldAtom o i).expr ω) := by
  rw [standard_P]
  exact Matrix.commute_diagonal _ _

theorem standard_commute_bondAtom (z : Config L) (o : ℤ) (k : Fin (L + 1)) (ω : Disorder) :
    Commute ((standard L).P z) ((bondAtom o k).expr ω) := by
  rw [standard_P]
  exact Matrix.commute_diagonal _ _

/-- For the standard resolution the completed map is the diagonal part. -/
theorem standard_T (W : Op L) : (standard L).T W = diagonal fun s => W s s := by
  ext s t
  simp only [T, standard, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul]
  by_cases h : s = t
  · subst h
    simp [Pi.single_apply]
    exact fun h => absurd (Finset.mem_univ s) h
  · simp [h]

/-- The standard resolution is compatible with the trivial state's reference. -/
theorem standard_compatible (n : Numerics) (o : ℤ) (ω : Disorder) :
    (standard L).Compatible n (State.trivial o L).ref ω := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · rintro z ((i | k) | e)
    · exact standard_commute_fieldAtom z o i ω
    · exact standard_commute_bondAtom z o k ω
    · exact e.elim
  · intro z b hb
    simp [State.trivial] at hb

end Resolution

/-! ## One weak step: phases 2 to 6 -/

/-- A prefix elimination step `j` (window `[j, j+1)`, bare inverse reference, no cap, no
crowding) or a regular stage `k` (window `[L_k, L_{k+1})`). -/
inductive Mode
  | pre (j : ℕ)
  | reg (k : ℕ)

namespace Mode

def lo (S : Schedule) : Mode → ℕ
  | pre j => j
  | reg k => S.L k

def hi (S : Schedule) : Mode → ℕ
  | pre j => j + 1
  | reg k => S.L (k + 1)

def stage : Mode → Stage
  | pre _ => ⊥
  | reg k => (k : ℕ)

def sub : Mode → ℕ
  | pre j => j
  | reg _ => 0

def clock (m : Mode) (ph : Phase) : Clock := ⟨m.stage, ph, m.sub⟩

def isRegular : Mode → Bool
  | pre _ => false
  | reg _ => true

/-- The part of the reference read by the weak inverse: the bare `E₀` in the prefix (line
2907), the whole frozen reference at a regular stage. A function of the reference only. -/
def invRef (m : Mode) (E : Reference L) (ω : Disorder) : Op L :=
  match m with
  | pre _ => E.bare.total ω
  | reg _ => E.value ω

/-- The cutoff `δ`: `r ε^(κ_pre)` in the prefix (line 2909), `r ε^(κ n)` with the original
principal grade `n` at a regular stage. -/
def cutoff (m : Mode) (n : Numerics) (grade : ℕ) (r : ℝ) : ℝ :=
  match m with
  | pre _ => r * n.ε ^ n.κpre
  | reg _ => r * n.ε ^ (n.κ * grade)

end Mode

/-- The record's paid grade lies in the selected window. -/
def InWindow (S : Schedule) (m : Mode) (r : Record L) : Prop := m.lo S ≤ r.paid ∧ r.paid < m.hi S

/-- The selected regular principals: precisely those with paid grade in the window.
Waiting intervals do not suppress selection (lines 1126–1129). -/
abbrev Sel (S : Schedule) (m : Mode) (s : State L) : Type :=
  {i : s.regular.ι // InWindow S m (s.regular.get i)}

/-- The shells of one principal: a finite index type, at most two connectors per shell
among the positive diagonal atoms of the frozen reference, and the raw operator `B_t`. The
definition of `B_t` by endpoint differences of the reset maps is not rendered. -/
structure ShellData (E : Reference L) where
  ι : Type
  [fintype : Fintype ι]
  left : ι → Option E.diag.ι
  right : ι → Option E.diag.ι
  raw : ι → Disorder → Op L

attribute [instance] ShellData.fintype

/-- The analytic and syntactic choices of one weak step on the state `s`: the spectral
resolution of the frozen reference, the regularized inverse and the shells of each selected
principal, the base of its aggregate origin (S1) and its complete creation box (S2). -/
structure StageData (S : Schedule) (m : Mode) (s : State L) where
  res : Disorder → Resolution L
  inv : Sel S m s → Disorder → (Op L →ₗ[ℂ] Op L)
  shells : Sel S m s → ShellData s.ref
  base : Sel S m s → Ival
  ibox : Sel S m s → Ival

/-- The scalar cap `𝒞_M(A) = c(‖A‖/M) A` of Lemma `fixder:cap`, with the profile `c` of
`NormCap.lean`. -/
def capOp (M : ℝ) (A : Op L) : Op L := ((NormCap.c (‖A‖ / M) : ℝ) : ℂ) • A

namespace StageData

variable {S : Schedule} {m : Mode} {s : State L} (d : StageData S m s) (n : Numerics) (γ : ℝ)

/-- The selected principal `W_g`. -/
def W (_d : StageData S m s) (i : Sel S m s) : Record L := s.regular.get i.1

/-- Number of current cells of the principal's full footprint. Only processed guards
enter; waiting geometry does not (line 3154). -/
def cells (_d : StageData S m s) (i : Sel S m s) : ℕ :=
  cellCount s.geo.guards (s.regular.get i.1).supp.ival

/-- Crowdedness (line 2893): the normalized full footprint `R = cells / 3` is at most
`⌊β n⌋`. Never in the prefix. -/
def crowded (i : Sel S m s) : Bool :=
  m.isRegular && decide (d.cells i ≤ 3 * ⌊S.β * ((d.W i).paid : ℝ)⌋₊)

/-- The reset principal grade `P = max {⌈R⌉, ⌊β a⌋}` (lines 1052–1055). -/
def resetGrade (i : Sel S m s) : ℕ :=
  max ⌈(d.cells i : ℝ) / 3⌉₊ ⌊S.β * ((m.lo S : ℕ) : ℝ)⌋₊

/-- The paid grade of the principal inside its shells: `n`, or `P` when crowded. -/
def principalPaid (i : Sel S m s) : ℕ := if d.crowded i then d.resetGrade i else (d.W i).paid

/-- `D_g = 𝒯(W_g)`. -/
def D (i : Sel S m s) : Record L :=
  (d.W i).diagPart (fun ω => (d.res ω).T) (d.ibox i) (m.clock .select)

/-- `O_g = (1 - 𝒯) W_g`. -/
def O (i : Sel S m s) : Record L :=
  (d.W i).offPart (fun ω => (d.res ω).T) (d.ibox i) (m.clock .select)

/-- The common cutoff of the principal: the radius of its complete box times the power of
`ε` at its original grade, the same in every shell and reset context (line 3036). -/
def δ (i : Sel S m s) (ω : Disorder) : ℝ := m.cutoff n (d.W i).paid (radius (d.ibox i) ω)

/-- The whole inverse `f_δ(ad E) O_g`. -/
def rawInv (i : Sel S m s) (ω : Disorder) : Op L := d.inv i ω ((d.O i).expr ω)

/-- A connector as a record of the frozen reference. -/
def connector (_d : StageData S m s) (x : Option s.ref.diag.ι) : Option (Record L) :=
  x.map s.ref.diag.get

/-- The actual triad `A_t = (B_t - B_t^*)/2` (line 3034). -/
def triad (i : Sel S m s) (t : (d.shells i).ι) (ω : Disorder) : Op L :=
  (1 / 2 : ℂ) • ((d.shells i).raw t ω - ((d.shells i).raw t ω)ᴴ)

/-- The shell record with a given expression: principal `O_g`, its connectors, paid grade
`n + d_L + d_R` or `P + d_L + d_R`, additive bare weights, weight `K_sh α_O α_L α_R`. -/
def shellMeta (i : Sel S m s) (t : (d.shells i).ι) (f : Disorder → Op L) : Record L :=
  Record.shell (d.O i) (d.connector ((d.shells i).left t)) (d.connector ((d.shells i).right t))
    (d.principalPaid i) (d.crowded i) n.Ksh (d.ibox i) (m.clock .shells) f

/-- The individual cap threshold `M_t` of a shell. -/
def capLevel (i : Sel S m s) (t : (d.shells i).ι) : ℝ :=
  (d.shellMeta n i t fun _ => 0).M n.δaux (n.Γ γ)

/-- A triad is capped at a regular stage when its principal is not crowded. -/
def capped (i : Sel S m s) : Bool := m.isRegular && !d.crowded i

/-- The shell of the generator: the individually capped triad for a noncrowded principal;
the uncapped triad, with reset paid grade, for a crowded one (lines 3032–3036). -/
def shellRec (i : Sel S m s) (t : (d.shells i).ι) : Record L :=
  d.shellMeta n i t fun ω =>
    if d.capped i then capOp (d.capLevel n γ i t) (d.triad i t ω) else d.triad i t ω

/-- The generator `A_g` of one principal. -/
def gen (i : Sel S m s) (ω : Disorder) : Op L := ∑ t, (d.shellRec n γ i t).expr ω

/-- The weak generator `A` of the step. -/
def A (ω : Disorder) : Op L := ∑' i, d.gen n γ i ω

/-- `R_g = O_g + [A_g, E]`, with the actual (capped) generator and the inverse reference. -/
def residExpr (i : Sel S m s) (ω : Disorder) : Op L :=
  (d.O i).expr ω + (d.gen n γ i ω * m.invRef s.ref ω - m.invRef s.ref ω * d.gen n γ i ω)

/-- The low-frequency residual `(1 - χ(ad E/δ)) O_g = O_g + [f_δ(ad E) O_g, E]`. -/
def lowFreq (i : Sel S m s) (ω : Disorder) : Op L :=
  (d.O i).expr ω + (d.rawInv i ω * m.invRef s.ref ω - m.invRef s.ref ω * d.rawInv i ω)

/-- An individual cap failed at the sample. -/
def CapFailed (i : Sel S m s) (ω : Disorder) : Prop :=
  d.capped i = true ∧ ∃ t, d.capLevel n γ i t < ‖d.triad i t ω‖

/-- The seed test of phase 7 for a principal, an actual matrix test at the realized sample
(lines 1140–1143): its origin is nonzero, or an individual cap failed, or its low-frequency
residual is nonzero. -/
def SeedTest (ω₀ : Disorder) (i : Sel S m s) : Prop :=
  d.residExpr n γ i ω₀ ≠ 0 ∨ d.CapFailed n γ i ω₀ ∨ d.lowFreq i ω₀ ≠ 0

/-- All raw ports of the shells of a principal. -/
def shellPorts (i : Sel S m s) : Support where
  ival := d.base i
  spins := (d.O i).supp.spins ∪ Finset.univ.biUnion fun t => (d.shellRec n γ i t).supp.spins
  controls := (d.O i).supp.controls ∪
    Finset.univ.biUnion fun t => (d.shellRec n γ i t).supp.controls
  flips := (d.O i).supp.flips ∪ Finset.univ.biUnion fun t => (d.shellRec n γ i t).supp.flips

/-- The aggregate pending origin of a selected principal, created for every principal, a
zero one included (phase 4). It has a waiting owner exactly when the seed test holds. -/
def resid (ω₀ : Disorder) (i : Sel S m s) : Record L :=
  Record.residual (d.O i) n.Cres (d.base i) (d.shellPorts n γ i) (d.ibox i) (m.clock .origins)
    (if d.SeedTest n γ ω₀ i then some (d.base i) else none) (d.residExpr n γ i)

/-! ### The exact BCH identity (phase 5) -/

/-- A shell of some selected principal: one colleague of the BCH expansion. -/
abbrev ShellIx (d : StageData S m s) : Type := Σ i : Sel S m s, (d.shells i).ι

/-- The three coefficient families of display 13 (line 3066). -/
inductive SeedKind
  /-- old high regular, promoted diagonal and old pending seeds: `1/m!` -/
  | old
  /-- the selected off-diagonal principals: `m/(m+1)!` -/
  | principal
  /-- the new origins: `1/(m+1)!` -/
  | fresh

/-- The scalar and the weight factor of the `j`-th bracket (table item 6). -/
def stepCoef : SeedKind → ℕ → ℝ × ℝ
  | .fresh, j => (1 / ((j : ℝ) + 1), 2 / ((j : ℝ) + 1))
  | _, j => (1 / (j : ℝ), 2 / (j : ℝ))

/-- The nested commutator of the seed `X` with the shells `ts`, the head being applied
last, with the product of the bracket scalars. -/
def wordAux (kind : SeedKind) (X : Record L) : List d.ShellIx → Record L
  | [] => X
  | t :: ts =>
    Record.comm (d.shellRec n γ t.1 t.2) (wordAux kind X ts)
      (stepCoef kind (ts.length + 1)).1 (stepCoef kind (ts.length + 1)).2 (m.clock .bch)

/-- A word is retained when every attached shell's declared interval meets the declared
interval of the word so far; otherwise the commutator is omitted as identically zero. A
retained word is kept even when its value is zero (lines 1067–1073). -/
def Retained (kind : SeedKind) (X : Record L) : List d.ShellIx → Prop
  | [] => True
  | t :: ts => Retained kind X ts ∧ Contact (d.shellRec n γ t.1 t.2) (d.wordAux n γ kind X ts)

/-- The word with its final factor: `m/(m+1)` for a principal word, one otherwise. -/
def word (kind : SeedKind) (X : Record L) (ts : List d.ShellIx) : Record L :=
  match kind with
  | .principal =>
    { d.wordAux n γ kind X ts with
      expr := fun ω =>
        (((ts.length : ℝ) / ((ts.length : ℝ) + 1) : ℝ) : ℂ) • (d.wordAux n γ kind X ts).expr ω
      weight := (ts.length : ℝ) / ((ts.length : ℝ) + 1) * (d.wordAux n γ kind X ts).weight }
  | _ => d.wordAux n γ kind X ts

/-- All retained words of positive length over a family of seeds. -/
def wordFamily (kind : SeedKind) (seeds : Family L) (post : Record L → Record L) : Family L :=
  ⟨Σ x : seeds.ι, {ts : List d.ShellIx // ts ≠ [] ∧ d.Retained n γ kind (seeds.get x) ts},
    fun y => post (d.word n γ kind (seeds.get y.1) y.2.1)⟩

/-- The unselected regular records `V_high`, carried unchanged. -/
def high (_d : StageData S m s) : Family L :=
  s.regular.filter fun i => ¬ InWindow S m (s.regular.get i)

def Dfam : Family L := ⟨Sel S m s, d.D⟩

def Ofam : Family L := ⟨Sel S m s, d.O⟩

/-- The new regular family (display 14, line 3083): `V_high`, the words on `V_high` and on
the selected diagonal pieces, and the principal words. Every nonlinear output is untyped. -/
def newRegular : Family L :=
  let regular := ((d.high.append (d.wordFamily n γ .old d.high id)).append
    (d.wordFamily n γ .old d.Dfam id)).append (d.wordFamily n γ .principal d.Ofam id)
  match m with
  | .reg _ => regular
  | .pre _ => regular.append (d.wordFamily n γ .old s.ref.diag Record.release)

/-- The new pending roster (display 15, line 3091): each old origin keeps its descendants,
the unchanged carry exactly once, and gains their words by the full exponential; each
selected principal contributes a new origin, transported by the integral exponential. -/
def newPending (ω₀ : Disorder) : Pending L where
  ι := s.pending.ι ⊕ Sel S m s
  origin := fun x =>
    match x with
    | .inl j =>
      { s.pending.origin j with
        desc := (s.pending.origin j).desc.append
          (d.wordFamily n γ .old (s.pending.origin j).desc Record.asDescendant) }
    | .inr i =>
      ⟨d.resid n γ ω₀ i, false,
        (Family.ofFn fun _ : Fin 1 => d.resid n γ ω₀ i).append
          (d.wordFamily n γ .fresh (Family.ofFn fun _ : Fin 1 => d.resid n γ ω₀ i)
            Record.asDescendant)⟩

/-- The reference after promotion of the unchanged selected diagonal pieces (phase 6).
Nothing else is promoted, and no pending record is read. -/
def newRef : Reference L :=
  { s.ref with diag := s.ref.diag.append ⟨Sel S m s, fun i => (d.D i).promote⟩ }

/-- An interval of the first context of a principal: its own declared interval, or that of
a possible connector (a positive diagonal atom of grade below the window whose declared
interval meets the principal's). -/
def Ctx (i : Sel S m s) (I : Ival) : Prop :=
  I = (d.W i).supp.ival ∨
    ∃ x : s.ref.diag.ι, 1 ≤ (s.ref.diag.get x).paid ∧ (s.ref.diag.get x).paid < m.lo S ∧
      (s.ref.diag.get x).supp.ival.Meets (d.W i).supp.ival ∧ I = (s.ref.diag.get x).supp.ival

/-- The conditions on the data of a step. -/
structure Valid (χ : Cutoff) (d : StageData S m s) (n : Numerics) (γ : ℝ) : Prop where
  /-- the resolution is that of the frozen reference -/
  res : ∀ ω, (d.res ω).Compatible n s.ref ω
  /-- the inverse is `f_δ(ad E)` for the inverse reference and the principal's cutoff -/
  inv : ∀ i ω, IsInverse χ (m.invRef s.ref ω) (d.δ n i ω) (d.inv i ω)
  /-- the raw shells of a principal sum to its whole inverse -/
  shells_sum : ∀ i ω, ∑ t, (d.shells i).raw t ω = d.rawInv i ω
  /-- a connector is a positive weak atom of grade below the window meeting the principal -/
  connectors : ∀ i t x, ((d.shells i).left t = some x ∨ (d.shells i).right t = some x) →
    d.Ctx i (s.ref.diag.get x).supp.ival
  /-- the prefix inverse reads the bare reference: no connector -/
  prefix_bare : m.isRegular = false →
    ∀ i t, (d.shells i).left t = none ∧ (d.shells i).right t = none
  /-- the base contains the first context -/
  base_ctx : ∀ i I, d.Ctx i I → I ≤ d.base i
  /-- and every reference atom meeting the first context -/
  base_atoms : ∀ i I, d.Ctx i I → ∀ y, (s.ref.atoms.get y).supp.ival.Meets I →
    (s.ref.atoms.get y).supp.ival ≤ d.base i
  /-- and the guard of every block meeting it -/
  base_blocks : ∀ i I, d.Ctx i I → ∀ b ∈ s.ref.blocks, b.core.guard.Meets I →
    b.core.guard ≤ d.base i
  /-- the complete box contains the input box, the base, and the boxes of the reference
  atoms and blocks consulted there, before its radius is used -/
  ibox : ∀ i, (d.W i).box ≤ d.ibox i ∧ d.base i ≤ d.ibox i ∧
    (∀ y, (s.ref.atoms.get y).supp.ival.Meets (d.base i) → (s.ref.atoms.get y).box ≤ d.ibox i) ∧
    ∀ b ∈ s.ref.blocks, b.core.guard.Meets (d.base i) → b.box ≤ d.ibox i
  /-- the generator sum converges -/
  summable : ∀ ω, Summable fun i => d.gen n γ i ω

end StageData

/-- The weak step with given data: exact conjugation by `exp A`, the BCH regrouping, and
diagonal promotion. The geometry, the mask and the birth list are unchanged. -/
def WeakStepWith {S : Schedule} {m : Mode} {s : State L} (d : StageData S m s)
    (n : Numerics) (γ : ℝ) (ω₀ : Disorder) (s' : State L) : Prop :=
  (∀ ω, (s'.U ω : Op L) = NormedSpace.exp (d.A n γ ω) * (s.U ω : Op L)) ∧
    s'.ref = d.newRef ∧ s'.regular = d.newRegular n γ ∧ s'.pending = d.newPending n γ ω₀ ∧
    s'.geo = s.geo ∧ s'.mask = s.mask ∧ s'.births = s.births ∧ s'.clock = m.clock .promote

/-- One prefix elimination step at degree `j` (lines 2952–2957). -/
def PrefixStep (kit : Kit) (c : Constants) (n : Numerics) (γ : ℝ) (ω₀ : Disorder) (j : ℕ)
    (s s' : State L) : Prop :=
  ∃ d : StageData c.sched (.pre j) s, d.Valid kit.χ n γ ∧ WeakStepWith d n γ ω₀ s'

/-- After the prefix: batch its physical seeds with requirement `a0` and run stable
coalescence only. No weak map, no promotion, no birth (lines 1097–1104). The seeds are the
seed intervals of the origins that have a waiting owner. -/
def PrefixSeed (c : Constants) (s : State L) (seeds : Finset Ival) (s' : State L) : Prop :=
  (∀ I, I ∈ seeds ↔ ∃ j, (s.pending.origin j).orig.owner = some I) ∧
    Coalesces c.geo (insertSeeds s.geo seeds c.sched.a0) s'.geo ∧
    s' = { s with geo := s'.geo, clock := ⟨⊥, .seed, 0⟩ }

/-! ## Phase 7: seeds -/

/-- The seed intervals of the principals of a step at the realized sample. -/
def seedIntervals {S : Schedule} {m : Mode} {s : State L} (d : StageData S m s)
    (n : Numerics) (γ : ℝ) (ω₀ : Disorder) : Set Ival :=
  {I | ∃ i, d.SeedTest n γ ω₀ i ∧ I = d.base i}

/-- The anchors of the occurring predeclared original-gap events: for every interval `J`
of the box with `|J| ≤ C_cmp a`, the event that the original `H_J` has no gap `gapθ a J`,
with anchor the left end of `J` (Lemma `fixgeom:anchors`; reading S5). -/
def gapAnchors (kit : Kit) (c : Constants) (γ : ℝ) (o : ℤ) (L a : ℕ) (ω₀ : Disorder) :
    Set Ival :=
  {I | ∃ J : Ival, o ≤ J.lo ∧ J.hi < o + L ∧ (J.len : ℝ) ≤ c.Ccmp * a ∧
    ¬ HeavyTail.HasGap (boxHam γ ω₀ J.lo J.len) (kit.gapθ a J ω₀) ∧ I = Ival.point J.lo}

/-! ## Phase 8: commitment -/

/-- `J` is the least interval containing every interval satisfying `p`. -/
def IsHullOf (p : Ival → Prop) (J : Ival) : Prop :=
  (∀ I, p I → I ≤ J) ∧ ∀ J', (∀ I, p I → I ≤ J') → J ≤ J'

theorem isHullOf_unique {p : Ival → Prop} {J J' : Ival} (h : IsHullOf p J)
    (h' : IsHullOf p J') : J = J' :=
  Ival.le_antisymm' (h.2 J' h'.1) (h'.2 J h.1)

/-- The origin `j` is in the list `𝒪(C)`: unretired, with immutable base contained in the
retiring waiting base `C`. Its value and its having a waiting owner play no part. -/
def InList (s : State L) (C : Ival) (j : s.pending.ι) : Prop :=
  (s.pending.origin j).retired = false ∧ (s.pending.origin j).base ≤ C

/-- The old blocks assigned whole to a birth with quantum interval `B`. -/
abbrev TouchedBlocks (s : State L) (B : Ival) : Type :=
  {j : Fin s.ref.blocks.length // (s.ref.blocks.get j).Touches B}

/-- The low pending inputs of a birth: every descendant of degree below `b` of every origin
of `𝒪(C)`, zero ones included. -/
def lowPending (s : State L) (C : Ival) (b : ℕ) : Family L :=
  Family.sigma fun j : {j : s.pending.ι // InList s C j} =>
    (s.pending.origin j.1).desc.filter fun x => ((s.pending.origin j.1).desc.get x).paid < b

/-- The whole assigned family of a birth with waiting base `C` and quantum interval `B`
(lines 1203–1210, 1233–1246): every bare and weak atom with a raw quantum port or a raw
ordinary control in `B`; the assigned records of every old block touching `B`; the low
pending inputs. -/
def assignedFamily (s : State L) (C B : Ival) (b : ℕ) : Family L :=
  (((s.ref.bare.filter fun i => (s.ref.bare.get i).Touches B).append
      (s.ref.diag.filter fun i => (s.ref.diag.get i).Touches B)).append
    (Family.sigma fun j : TouchedBlocks s B => (s.ref.blocks.get j.1).assigned)).append
    (lowPending s C b)

/-- The conditions fixing a new block of stage `k` (scale `a`, next scale `b`) in the box
`[o, o + L - 1]`, from the state `s` before commitment and the settled geometry `g`. -/
structure BlockOK (c : Constants) (o : ℤ) (k a b : ℕ) (s : State L) (g : GeoState)
    (nb : Block L) : Prop where
  tag : nb.core.tag = a
  clock : nb.clock = ⟨(k : ℕ), .commit, 0⟩
  /-- whole assignment: the birth matrix is the sum of exactly these records -/
  assigned : nb.assigned = assignedFamily s nb.base nb.core.quantum b
  /-- the full guard: the full old-cell preimage of the quantum interval and of all assigned
  declared supports, united with the old guards it meets -/
  guard : ∃ H, IsHullOf (fun I => I = nb.core.quantum ∨ (∃ x, I = (nb.assigned.get x).supp.ival) ∨
      ∃ j : TouchedBlocks s nb.core.quantum, I = (s.ref.blocks.get j.1).core.guard) H ∧
    IsSaturation g.guards H nb.core.guard
  /-- the comparison interval (reading S6) -/
  cmp : nb.cmp = Ival.clip o L (nb.core.guard.pad ⌈c.Kcmp * a⌉₊)
  /-- the hard anchor, when the comparison interval has a hard site -/
  anchor : (∃ x, nb.cmp.Mem x ∧ s.mask x = true) → nb.cmp.Mem nb.anchor ∧ s.mask nb.anchor = true
  /-- the box: every assigned input box, zero inputs included, the comparison interval and
  the anchor, before any radius or threshold is evaluated -/
  box : IsHullOf (fun I => I = nb.cmp ∨ I = Ival.point nb.anchor ∨
    ∃ x, I = (nb.assigned.get x).box) nb.box

/-- The graph of the simultaneous transfer. Each newborn has a unique full waiting ID,
and the candidate projection of the graph is exactly the successful geometric scan. -/
def CandidateRoster (c : Constants) (o : ℤ) (L k : ℕ) (g : GeoState)
    (news : List (Block L)) (fs : Finset (Waiting × Ival × Ival)) : Prop :=
  (∀ C B, IsCandidate c.geo (c.sched.L k) o L g C B ↔ ∃ G, (C, B, G) ∈ fs) ∧
  (∀ x ∈ fs, ∀ y ∈ fs, x.1 = y.1 → x = y) ∧
  (∀ x ∈ fs, ∃ nb ∈ news, nb.base = x.1.ival ∧ nb.core.quantum = x.2.1 ∧
    nb.core.guard = x.2.2) ∧
  ∀ nb ∈ news, ∃! C : Waiting, (C, nb.core.quantum, nb.core.guard) ∈ fs ∧ C.ival = nb.base

/-- Simultaneous commitment of the surviving candidates of the settled geometry `g`
(phase 8; Definition `fixspec:origin-transfer`). The new blocks are in bijection with the
candidates and ordered by endpoints. Assigned atoms and blocks leave the reference whole.
Every origin of a list `𝒪(C)` is retired; its descendants of degree below `b` are inside
the new block, those of degree at least `b` are released to the regular family as the same
records. Nothing else changes; in particular the unitary does not. -/
def Commit (c : Constants) (o : ℤ) (k : ℕ) (s : State L) (g : GeoState) (s' : State L) : Prop :=
  ∃ news : List (Block L), ∃ fs : Finset (Waiting × Ival × Ival),
    CandidateRoster c o L k g news fs ∧
    news.Pairwise (fun x y => x.core.quantum.key < y.core.quantum.key) ∧
    (∀ nb ∈ news, BlockOK c o k (c.sched.L k) (c.sched.L (k + 1)) s g nb) ∧
    s'.ref =
      ⟨s.ref.bare.filter fun i => ∀ nb ∈ news, ¬ (s.ref.bare.get i).Touches nb.core.quantum,
        s.ref.diag.filter fun i => ∀ nb ∈ news, ¬ (s.ref.diag.get i).Touches nb.core.quantum,
        (s.ref.blocks.filter fun X => decide (∀ nb ∈ news, ¬ X.Touches nb.core.quantum)) ++
          news⟩ ∧
    s'.regular = s.regular.append
      (Family.sigma fun j : {j : s.pending.ι // ∃ nb ∈ news, InList s nb.base j} =>
        ((s.pending.origin j.1).desc.filter fun x =>
          c.sched.L (k + 1) ≤ ((s.pending.origin j.1).desc.get x).paid).map Record.release) ∧
    s'.pending = ⟨s.pending.ι, fun j =>
      if ∃ nb ∈ news, InList s nb.base j then
        ⟨(s.pending.origin j).orig, true, Family.empty L⟩
      else s.pending.origin j⟩ ∧
    s'.geo = commitGeo g (c.sched.L k) fs ∧
    s'.births = s.births ++
      news.map (fun nb => ⟨k, nb.base, nb.core.quantum, nb.core.guard, nb.box⟩) ∧
    s'.U = s.U ∧ s'.mask = s.mask ∧ s'.clock = ⟨(k : ℕ), .commit, 0⟩

/-! ## Stages and runs -/

/-- The regular stage `k` at the realized sample `ω₀`, in the fixed phase order: the weak
step (phases 1–6) to an intermediate state; the seed batch with requirement `b` and the
loop of phase 7 on the geometry; the commitment (phase 8). `seeds` is the batch inserted.
The anchors of the original-gap events are inserted in phase 7, before any birth. -/
def RegularStage (kit : Kit) (c : Constants) (n : Numerics) (γ : ℝ) (o : ℤ) (ω₀ : Disorder)
    (k : ℕ) (s : State L) (seeds : Finset Ival) (s' : State L) : Prop :=
  ∃ (d : StageData c.sched (.reg k) s) (s₁ : State L) (g : GeoState),
    d.Valid kit.χ n γ ∧ WeakStepWith d n γ ω₀ s₁ ∧
    (∀ I, I ∈ seeds ↔
      I ∈ seedIntervals d n γ ω₀ ∪ gapAnchors kit c γ o L (c.sched.L k) ω₀) ∧
    BirthLoop c.geo (c.sched.L k) o L (insertSeeds s₁.geo seeds (c.sched.L (k + 1))) g ∧
    Commit c o k s₁ g s'

/-- A run: the states after each step, and the seed batch inserted in forming each state.
Index `0` is the initial state; `1, …, a0 - 1` follow the prefix elimination steps; `a0`
follows the prefix coalescence; `a0 + k + 1` follows the regular stage `k`. -/
structure Run (L : ℕ) where
  state : ℕ → State L
  seeds : ℕ → Finset Ival

def Run.trivial (o : ℤ) (L : ℕ) : Run L := ⟨fun _ => State.trivial o L, fun _ => ∅⟩

/-- The run is the recursion at the realized sample `ω₀` in the box `[o, o + L - 1]`. -/
def IsRun (kit : Kit) (c : Constants) (n : Numerics) (γ : ℝ) (o : ℤ) (ω₀ : Disorder)
    (r : Run L) : Prop :=
  r.state 0 = initial γ o L (hardMask n.τ0 ω₀) ω₀ ∧
    (∀ j, j + 1 < c.sched.a0 →
      PrefixStep kit c n γ ω₀ (j + 1) (r.state j) (r.state (j + 1)) ∧ r.seeds j = ∅) ∧
    PrefixSeed c (r.state (c.sched.a0 - 1)) (r.seeds (c.sched.a0 - 1)) (r.state c.sched.a0) ∧
    ∀ k, RegularStage kit c n γ o ω₀ k (r.state (c.sched.a0 + k)) (r.seeds (c.sched.a0 + k))
      (r.state (c.sched.a0 + k + 1))

/-! ## Witnesses for the stage structures -/

/-- A block with no assigned record. -/
def Block.trivial (L : ℕ) : Block L where
  core := ⟨Ival.point 0, Ival.point 0, 0⟩
  base := Ival.point 0
  cmp := Ival.point 0
  box := Ival.point 0
  anchor := 0
  clock := ⟨⊥, .commit, 0⟩
  assigned := Family.empty L
  d := 1
  ctx := 1
  p := 1
  cond := fun _ _ => 0

theorem Block.trivial_K (ω : Disorder) : (Block.trivial L).K ω = 0 := Family.total_empty ω

def ShellData.trivial (E : Reference L) : ShellData E where
  ι := Empty
  left := fun e => e.elim
  right := fun e => e.elim
  raw := fun e => e.elim

/-- The data of a step on the trivial state: no principal is selected. -/
def StageData.trivial (S : Schedule) (m : Mode) (o : ℤ) (L : ℕ) :
    StageData S m (State.trivial o L) where
  res := fun _ => Resolution.standard L
  inv := fun _ _ => 0
  shells := fun _ => ShellData.trivial _
  base := fun _ => Ival.point 0
  ibox := fun _ => Ival.point 0

theorem sel_trivial_isEmpty (S : Schedule) (m : Mode) (o : ℤ) :
    IsEmpty (Sel S m (State.trivial o L)) :=
  ⟨fun i => Empty.elim i.1⟩

theorem StageData.trivial_valid (χ : Cutoff) (S : Schedule) (m : Mode) (o : ℤ) (n : Numerics)
    (γ : ℝ) : (StageData.trivial S m o L).Valid χ n γ where
  res := fun ω => Resolution.standard_compatible n o ω
  inv := fun i => Empty.elim i.1
  shells_sum := fun i => Empty.elim i.1
  connectors := fun i => Empty.elim i.1
  prefix_bare := fun _ i => Empty.elim i.1
  base_ctx := fun i => Empty.elim i.1
  base_atoms := fun i => Empty.elim i.1
  base_blocks := fun i => Empty.elim i.1
  ibox := fun i => Empty.elim i.1
  summable := fun ω => by
    have := sel_trivial_isEmpty (L := L) S m o
    exact summable_empty

/-- The weak step relation is satisfiable on the trivial state. -/
theorem weakStep_trivial (S : Schedule) (m : Mode) (o : ℤ) (n : Numerics) (γ : ℝ)
    (ω₀ : Disorder) : ∃ s' : State L, WeakStepWith (StageData.trivial S m o L) n γ ω₀ s' := by
  refine ⟨{ clock := m.clock .promote
            mask := fun _ => true
            U := fun _ => 1
            ref := (StageData.trivial S m o L).newRef
            regular := (StageData.trivial S m o L).newRegular n γ
            pending := (StageData.trivial S m o L).newPending n γ ω₀
            geo := GeoState.empty
            births := [] }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro ω
  have := sel_trivial_isEmpty (L := L) S m o
  have hA : (StageData.trivial S m o L).A n γ ω = 0 := tsum_empty
  rw [hA]
  simp [State.trivial]

/-- The commitment relation is satisfiable on the trivial state: no candidate, no birth. -/
theorem commit_trivial (c : Constants) (o : ℤ) (k : ℕ) :
    ∃ s' : State L, Commit c o k (State.trivial o L) GeoState.empty s' := by
  refine ⟨{ State.trivial o L with
            ref := _
            regular := _
            pending := _
            geo := commitGeo GeoState.empty (c.sched.L k) ∅
            clock := ⟨(k : ℕ), .commit, 0⟩ }, [], ∅, ?_, List.Pairwise.nil, by simp,
    rfl, rfl, rfl, rfl, by simp [State.trivial], rfl, rfl, rfl⟩
  simp [CandidateRoster, IsCandidate, GeoState.empty]

end ImbrieModel.Birth.Stage
