import imbrie.BirthStage
import imbrie.MasterFrameAt
import imbrie.CertificateProbability

/-!
# The recursion with births: invariants, the seed law and the goal

Statements only; see `birth_recursion_design.md` (I1, I2 refer to that note). Each
invariant is a `Prop`-valued definition on a state; none is proved for a run. They are the
assertions of Lemmas `fixgeom:support`, `fixgeom:separation`, `fixgeom:isolation`,
`fixgeom:activation`, `fixgeom:parameters` and `fixinv:norm` of
`imbrie-log-moment/pointwise_exponential_lioms.tex`.

`SeedLaw` is the one-step probability hypothesis of the processing theorem (lines
3242–3257), with the block events of `CertificateProbability.lean`. `RecursionGoal` is the
proposition that runs with the invariants and the seed law give `MasterFrameAt₀`. It is a
definition, not a theorem, and it may be false as stated.

No invariant asserts anything about an unowned record that vanishes at the realized
sample: its declared ports may lie inside a foreign guard. No invariant lets a pending
record into the reference (`RefClosed`).
-/

noncomputable section
open MBL Matrix MeasureTheory
open scoped Classical Matrix.Norms.L2Operator ENNReal

namespace ImbrieModel.Birth.Invariants

open ImbrieModel.Birth.Geometry ImbrieModel.Birth.Records ImbrieModel.Birth.Stage

variable {L : ℕ}

/-! ## Support and geometry -/

/-- Span bounded by paid grade (Lemma `fixgeom:support`, display 19): the full footprint of
every regular circuit, and of every positive diagonal atom, has at most `3 p_g` current
cells. Aggregate pending origins are the stated exception and are not constrained. -/
def SpanBound (s : State L) : Prop :=
  (∀ i, cellCount s.geo.guards (s.regular.get i).supp.ival ≤ 3 * (s.regular.get i).paid) ∧
    ∀ i, 1 ≤ (s.ref.diag.get i).paid →
      cellCount s.geo.guards (s.ref.diag.get i).supp.ival ≤ 3 * (s.ref.diag.get i).paid

/-- Guard size: every guard has length at most `G` times its tag. -/
def GuardBound (c : Constants) (s : State L) : Prop := s.geo.GuardBound c.geo

/-- Pairwise disjoint guards, disjoint cores, and minimum-tag separation of the cores. -/
def GuardsDisjoint (c : Constants) (s : State L) : Prop :=
  s.geo.GuardsDisjoint ∧ s.geo.CoresDisjoint ∧ s.geo.CoresSeparated c.geo

/-- The state is at the end of a stage: after the prefix coalescence or after a
commitment. -/
def StageComplete (s : State L) : Prop := s.clock.phase = .seed ∨ s.clock.phase = .commit

/-- Waiting floor: at the end of the stage of scale `a`, every waiting mass exceeds `a`, and
every birth tag is at most `a`. -/
def WaitingFloor (c : Constants) (s : State L) : Prop :=
  StageComplete s →
    s.geo.WaitingFloor (c.sched.scale s.clock.stage) ∧ s.geo.TagBound (c.sched.scale s.clock.stage)

/-- The structural conditions of the geometric state. -/
def GeoWellFormed (s : State L) : Prop :=
  s.geo.WellFormed ∧ (StageComplete s → s.geo.OperationalDisjoint ∧ s.geo.ContainsCores)

/-! ## Ownership -/

/-- Own-collar absorption (Lemma `fixgeom:isolation`, first part; checklist item 2): every
pending record assigned to a live block has its whole declared support — interval, spins,
controls — inside the block's quantum interval. Zero records are not exempt. -/
def OwnCollar (s : State L) : Prop :=
  ∀ b ∈ s.ref.blocks, ∀ i,
    ((b.assigned.get i).status = .origin ∨ (b.assigned.get i).status = .descendant) →
      (b.assigned.get i).supp.Within b.core.quantum

/-- Foreign isolation (Lemma `fixgeom:isolation`, last part; checklist item 8): a
descendant, of degree below the next scale, of an unretired origin does not meet the
comparison interval (hence the full guard) of a block born at the current stage, provided
the origin has a waiting owner or the descendant is nonzero at the realized sample. Nothing
is asserted for an unowned record that vanishes at `ω₀`. -/
def ForeignIsolation (c : Constants) (ω₀ : Disorder) (s : State L) : Prop :=
  ∀ b ∈ s.ref.blocks, b.clock.stage = s.clock.stage → ∀ j, (s.pending.origin j).retired = false →
    ∀ x, ((s.pending.origin j).desc.get x).paid < c.sched.next s.clock.stage →
      ((s.pending.origin j).orig.owner.isSome ∨ ((s.pending.origin j).desc.get x).expr ω₀ ≠ 0) →
        ¬ ((s.pending.origin j).desc.get x).supp.ival.Meets b.cmp

/-- The reference is closed (checklist item 9): its atoms are atoms, and a record of pending
status occurs in it only inside a block whose quantum interval contains its origin's base.
Together with the types of `Reference.IsDenominator`, `Mode.invRef` and
`Resolution.Compatible`, this is the statement that no pending record enters a denominator,
a gap function or a completed table before its retirement. -/
def RefClosed (s : State L) : Prop := s.ref.Closed

/-! ## Activation -/

/-- `Z` at the absolute site `x` of the box `[o, o + L - 1]`; zero outside. -/
def siteZ (o : ℤ) (x : ℤ) : Op L :=
  if h : o ≤ x ∧ x < o + L then siteOp ⟨(x - o).toNat, by omega⟩ (pauli 2) else 0

/-- The site lies in no unretired quantum core. -/
def Ordinary (s : State L) (x : ℤ) : Prop := ∀ P ∈ s.geo.cores, ¬ P.quantum.Mem x

/-- The operator changes the joint label of the cell (reading I1): it fails to commute with
the birth matrix of a block whose guard lies in the cell, or with `Z` at an ordinary site
of the cell. -/
def ChangesCell (o : ℤ) (s : State L) (ω : Disorder) (X : Op L) (cell : Ival) : Prop :=
  (∃ b ∈ s.ref.blocks, b.core.guard ≤ cell ∧ ¬ Commute X (b.K ω)) ∨
    ∃ x, cell.Mem x ∧ Ordinary s x ∧ ¬ Commute X (siteZ o x)

/-- Activation floor (Lemma `fixgeom:activation`, propagated form, line 1608): if `M_P` is
the latest birth tag of a full current cell, every regular or pending record that is
nonzero at the realized sample and changes that cell has paid mass `m` with
`M_P ≤ C_act m`. On the actual history only. -/
def ActivationFloor (c : Constants) (o : ℤ) (ω₀ : Disorder) (s : State L) : Prop :=
  ∀ g ∈ s.geo.guards, ∀ P ∈ s.geo.cores, P.guard ≤ g →
    (∀ P' ∈ s.geo.cores, P'.guard ≤ g → P'.tag ≤ P.tag) →
    ∀ r, (s.regular.Mem r ∨ s.pending.family.Mem r) → r.expr ω₀ ≠ 0 →
      ChangesCell o s ω₀ (r.expr ω₀) g → (P.tag : ℝ) ≤ c.Cact * r.paid

/-! ## Parameters and norms -/

/-- The scale of a creation clock: `a0` for the prefix, `L_k` for stage `k`. -/
def creationScale (c : Constants) (t : Clock) : ℕ := Option.elim t.stage c.sched.a0 c.sched.L

/-- A positive circuit of the state: regular, pending, or a diagonal atom. -/
def Positive (s : State L) (r : Record L) : Prop :=
  s.regular.Mem r ∨ s.pending.family.Mem r ∨ s.ref.diag.Mem r

/-- Linear parameter reach (Lemma `fixgeom:parameters`): the box of a circuit created at
scale `L_k` extends at most `H_par L_k` beyond its frozen physical interval on either side,
and a birth box has length at most `(G + 2 H_par + 6) a_B`. -/
def ParameterReach (c : Constants) (s : State L) : Prop :=
  (∀ r, Positive s r →
    ((r.supp.ival.lo - r.box.lo : ℤ) : ℝ) ≤ c.Hpar * creationScale c r.clock ∧
      ((r.box.hi - r.supp.ival.hi : ℤ) : ℝ) ≤ c.Hpar * creationScale c r.clock) ∧
    ∀ b ∈ s.ref.blocks, (b.box.len : ℝ) ≤ (c.geo.G + 2 * c.Hpar + 6) * b.core.tag

/-- Every expression reads only the coordinates of its box. -/
def BoxLocality (s : State L) : Prop := ∀ r, Positive s r → r.DependsOnBox

/-- The domain of the formal bounds for a frozen mask (reading I2): coordinates bounded by
one, and `|Γ_x| ≥ τ₀` at the hard sites. -/
def HardDomain (mask : ℤ → Bool) (τ0 : ℝ) : Set Disorder :=
  {ω | (∀ x, |field ω x| ≤ 1 ∧ |transverse ω x| ≤ 1 ∧ |bond ω x| ≤ 1) ∧
    ∀ x, mask x = true → τ0 ≤ |transverse ω x|}

/-- The two-grade majorant of a record: the strong `S_g` for a crowded shell, the weak
`M_g` otherwise. -/
def majorant (n : Numerics) (γ : ℝ) (r : Record L) : ℝ :=
  if r.crowded then r.S n.δaux |γ| else r.M n.δaux (n.Γ γ)

/-- Norm inventory (Lemma `fixinv:norm`): `‖F_g‖ ≤ M_g` for every positive circuit, on the
hard domain. -/
def NormInventory (n : Numerics) (γ : ℝ) (s : State L) : Prop :=
  ∀ ω ∈ HardDomain s.mask n.τ0, ∀ r, Positive s r → ‖r.expr ω‖ ≤ majorant n γ r

/-- The generator part of the norm inventory, for the shells of a step: `‖A_t‖ ≤ M_t` for
a capped triad, `‖A_t‖ ≤ S_t` for the shells of a crowded principal. -/
def GeneratorBound {S : Schedule} {m : Mode} {s : State L} (d : StageData S m s)
    (n : Numerics) (γ : ℝ) : Prop :=
  ∀ ω ∈ HardDomain s.mask n.τ0, ∀ i t,
    ‖(d.shellRec n γ i t).expr ω‖ ≤ majorant n γ (d.shellRec n γ i t)

/-- The named invariants of a state at the realized sample `ω₀`. -/
structure AllInvariants (c : Constants) (n : Numerics) (γ : ℝ) (o : ℤ) (ω₀ : Disorder)
    (s : State L) : Prop where
  span : SpanBound s
  guardBound : GuardBound c s
  guardsDisjoint : GuardsDisjoint c s
  waitingFloor : WaitingFloor c s
  geo : GeoWellFormed s
  ownCollar : OwnCollar s
  foreign : ForeignIsolation c ω₀ s
  refClosed : RefClosed s
  activation : ActivationFloor c o ω₀ s
  reach : ParameterReach c s
  locality : BoxLocality s
  norm : NormInventory n γ s

/-! ## The seed law and the goal -/

/-- The stage of the seed batch at index `idx` of a run. -/
def stageOfIndex (a0 idx : ℕ) : Stage := if idx < a0 then ⊥ else ((idx - a0 : ℕ) : Stage)

/-- The one-step law hypothesis (lines 3242–3257): there are measurable block events
`B t left span`, tests of the three channels on `[left, left + span]`, fixed before the
sample, of probability at most `exp(-lam a)` whenever the block has at most `C_dep a`
coordinates blocks (`a` the scale of the stage `t`), such that every seed interval inserted
at stage `t` in the run of any sample `ω` has its coordinate blocks inside such a block
whose event contains `ω`. -/
def SeedLaw (P : DisorderLaw) (c : Constants) (lam : ℝ) (run : Disorder → Run L) : Prop :=
  ∃ B : Stage → (left : ℤ) → (span : ℕ) → Set (CertificateProbability.Block span),
    (∀ t left span, MeasurableSet (B t left span)) ∧
    (∀ (t : Stage) (left : ℤ) (span : ℕ), (span : ℝ) + 1 ≤ c.Cdep * c.sched.scale t →
      law P (CertificateProbability.block left span ⁻¹' B t left span) ≤
        ENNReal.ofReal (Real.exp (-lam * c.sched.scale t))) ∧
    ∀ ω idx, ∀ I ∈ (run ω).seeds idx, ∃ (left : ℤ) (span : ℕ),
      (span : ℝ) + 1 ≤ c.Cdep * c.sched.scale (stageOfIndex c.sched.a0 idx) ∧
      left ≤ blockLo I ∧ I.hi ≤ left + span ∧
      ω ∈ CertificateProbability.block left span ⁻¹' B (stageOfIndex c.sched.a0 idx) left span

/-- The hypothesis of the goal: for every `ν > 0` and `C ≥ 1` there are admissible
constants such that for every rate `lam > 0` there is `γ₀ > 0` such that, for every coupling
`0 < |γ| < γ₀` satisfying `LLA`, there are a kit and numbers with `|γ| = ε^B` and, for every
length `L`, runs at origin `0` for all samples which are the recursion, are exact, satisfy
every invariant at every index, and satisfy the seed law with rate `lam`. The constants are
chosen before the rate and the rate before the coupling. -/
def RunHypothesis (P : DisorderLaw) : Prop :=
  ∀ ν C : ℝ, 0 < ν → 1 ≤ C → ∃ c : Constants, c.Admissible ∧
    ∀ lam : ℝ, 0 < lam → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < |γ| → |γ| < γ₀ → LLA P γ ν C →
        ∃ (kit : Kit) (n : Numerics), n.Admissible γ ∧
          ∀ L : ℕ, ∃ run : Disorder → Run L,
            (∀ ω, IsRun kit c n γ 0 ω (run ω)) ∧
            (∀ ω idx, ((run ω).state idx).Exact γ 0 ∧
              AllInvariants c n γ 0 ω ((run ω).state idx)) ∧
            SeedLaw P c lam run

/-- The goal of the recursion, as a proposition: the run hypothesis implies the master
frame at origin zero. Not proved, and not known to be true in this form. -/
def RecursionGoal (P : DisorderLaw) : Prop := RunHypothesis P → Master.MasterFrameAt₀ P

/-! ## The trivial state satisfies every invariant -/

theorem trivial_refClosed (o : ℤ) : RefClosed (State.trivial o L) := by
  refine ⟨?_, ?_⟩
  · rintro ((i | k) | e)
    · rfl
    · rfl
    · exact e.elim
  · intro b hb
    simp [State.trivial] at hb

theorem not_positive_trivial (o : ℤ) (r : Record L) : ¬ Positive (State.trivial o L) r := by
  rintro (⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩)
  · exact Empty.elim i
  · exact (Pending.isEmpty_empty (L := L)).false i
  · exact Empty.elim i

theorem trivial_invariants (c : Constants) (n : Numerics) (γ : ℝ) (o : ℤ) (ω₀ : Disorder) :
    AllInvariants c n γ o ω₀ (State.trivial o L) where
  span := ⟨fun i => Empty.elim i, fun i => Empty.elim i⟩
  guardBound := (empty_invariants c.geo 0).2.2.2.2.2.2.1
  guardsDisjoint := ⟨(empty_invariants c.geo 0).2.2.2.2.2.1, (empty_invariants c.geo 0).2.2.2.1,
    (empty_invariants c.geo 0).2.2.2.2.1⟩
  waitingFloor := fun _ =>
    ⟨(empty_invariants c.geo _).2.2.2.2.2.2.2.1, (empty_invariants c.geo _).2.2.2.2.2.2.2.2⟩
  geo := ⟨(empty_invariants c.geo 0).1,
    fun _ => ⟨(empty_invariants c.geo 0).2.1, (empty_invariants c.geo 0).2.2.1⟩⟩
  ownCollar := fun b hb => by simp [State.trivial] at hb
  foreign := fun b hb => by simp [State.trivial] at hb
  refClosed := trivial_refClosed o
  activation := fun g hg => by simp [State.trivial, GeoState.empty] at hg
  reach := ⟨fun r hr => (not_positive_trivial o r hr).elim,
    fun b hb => by simp [State.trivial] at hb⟩
  locality := fun r hr => (not_positive_trivial o r hr).elim
  norm := fun _ _ r hr => (not_positive_trivial o r hr).elim

/-- The trivial run has no seed, so the seed law holds for it with empty events. -/
theorem seedLaw_trivial (P : DisorderLaw) (c : Constants) (lam : ℝ) (o : ℤ) :
    SeedLaw P c lam fun _ => Run.trivial o L := by
  refine ⟨fun _ _ _ => ∅, fun _ _ _ => MeasurableSet.empty, ?_, ?_⟩
  · intro t left span _
    simp
  · intro ω idx I hI
    simp [Run.trivial] at hI

/-! ## The invariants are not vacuous -/

/-- Without guards the quotient span of an interval is its number of sites. -/
theorem cellCount_empty (I : Ival) : cellCount ∅ I = I.len := by
  have h : (Finset.Icc I.lo I.hi).filter (Unguarded ∅) = Finset.Icc I.lo I.hi :=
    Finset.filter_true_of_mem fun x _ => by simp [Unguarded]
  have h0 : ∀ (p : Ival → Prop) [DecidablePred p], ((∅ : Finset Ival).filter p).card = 0 :=
    fun p _ => by
      rw [Finset.card_eq_zero]
      exact Finset.subset_empty.mp (Finset.filter_subset _ _)
  unfold cellCount cellCountIcc
  rw [h, h0]
  simp only [Ival.hi, Ival.len, Int.card_Icc]
  omega

/-- The span bound holds on the initial state: each leaf has grade one and a footprint of
at most three sites. -/
theorem initial_spanBound (γ : ℝ) (o : ℤ) (mask : ℤ → Bool) (ω₀ : Disorder) :
    SpanBound (initial γ o L mask ω₀) := by
  refine ⟨?_, fun i => Empty.elim i⟩
  rintro ⟨i, hi⟩
  have hL := i.isLt
  show cellCount ∅ (footprint o L i) ≤ 3 * 1
  rw [cellCount_empty]
  simp only [Ival.len, footprint, Ival.clip, Ival.ofEnds, Ival.pad, Ival.point, Ival.hi]
  omega

/-- The span bound can fail: a regular record of grade one on four unguarded sites. -/
theorem spanBound_fails :
    ¬ SpanBound ({ State.trivial 0 4 with
      regular := Family.ofFn fun _ : Fin 1 =>
        { Record.zero 4 with supp := Support.bare ⟨0, 3⟩ } } : State 4) := by
  intro h
  have h0 := h.1 (0 : Fin 1)
  have h1 : cellCount (∅ : Finset Ival) ⟨0, 3⟩ ≤ 3 * 1 := h0
  have h2 : cellCount (∅ : Finset Ival) ⟨0, 3⟩ = 4 := cellCount_empty _
  omega

end ImbrieModel.Birth.Invariants
