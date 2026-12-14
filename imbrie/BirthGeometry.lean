import Mathlib

/-!
# The recursion with births: geometry

Definitions only. This file transcribes the geometric part of the construction of
`imbrie-log-moment/pointwise_exponential_lioms.tex` (Definitions `fixspec:state`,
`fixspec:phases`, `fixspec:birth`, lines 947–1218, and the processing algorithm, lines
3279–3315). Nothing of the manuscript is proved. The design, the ambiguities of the text and
the readings chosen are in `birth_recursion_design.md` (G1–G8 refer to that note).

* `Schedule`: the scales `L k = ⌈a0 q^k⌉`, the prefix witness scale `aPre`.
* `Geo`: the geometric constants `A, p_geo, K₀, D₀, G`.
* `Ival`: nonempty integer intervals `[lo, lo + span]` in absolute coordinates.
* `Waiting`, `Core`, `Obj`, `GeoState`: operational objects and the geometric state.
* `cellCount`, `qdist`, `IsCollar`, `IsSaturation`: guard cells, the quotient collar and
  the full old-cell preimage.
* `MergeEligible`, `IsChosenPair`, `mergeObjs`, `CoalStep`, `Stable`, `Coalesces`: stable
  coalescence with the fewest-intervening-objects rule and the endpoint tie-break.
* `AttemptFrom`, `Attempt`, `LoopStep`, `Settled`, `BirthLoop`, `commitGeo`: provisional
  attempts, the restart loop and the simultaneous commitment.

Every choice in a scan is "least for an explicit linear key". Uniqueness of the result is
specified, not proved; only `chosen_key_unique` is proved.
-/

noncomputable section
open scoped Classical

namespace ImbrieModel.Birth.Geometry

/-! ## Scales -/

/-- A stage label: `⊥` is the prefix packet `L_{-1} = a_pre`, `(k : ℕ)` the regular stage `L_k`. -/
abbrev Stage := WithBot ℕ

/-- Initial scale `a0`, ratio `q`, crowding constant `β` (lines 976–977, 2893). -/
structure Schedule where
  a0 : ℕ
  q : ℝ
  β : ℝ

namespace Schedule

variable (S : Schedule)

/-- `L_k = ⌈a0 q^k⌉`. -/
def L (k : ℕ) : ℕ := ⌈(S.a0 : ℝ) * S.q ^ k⌉₊

/-- The prefix witness scale `a_pre = ⌈a0 / q⌉` (line 1085). -/
def aPre : ℕ := ⌈(S.a0 : ℝ) / S.q⌉₊

def qMinus : ℝ := S.q - 2 / S.a0
def qPlus : ℝ := S.q + 2 / S.a0
def betaPrime : ℝ := S.β - 1 / S.a0

/-- The scale `a` of a stage. -/
def scale (t : Stage) : ℕ := Option.elim t S.aPre S.L

/-- The next scale `b`. For the prefix packet it is `a0`. -/
def next (t : Stage) : ℕ := Option.elim t S.a0 (fun k => S.L (k + 1))

/-- The inequalities on the schedule from items 1 and 5 of the order of choices (lines
7094–7167), for compact bounds `qLo < q < qHi < 1 + βLo` (the manuscript's `q_*, q^*, β_*`).
The nonlinear floor is a hypothesis, as in the text. -/
structure Admissible (qLo qHi βLo : ℝ) : Prop where
  a0_pos : 1 ≤ S.a0
  compact : 1 < qLo ∧ qLo < S.q ∧ S.q < qHi ∧ qHi < 1 + βLo ∧ 1 + βLo < 2
  beta : βLo ≤ S.betaPrime ∧ S.β < 1
  rounded : qLo ≤ S.qMinus ∧ S.qPlus ≤ qHi
  window : S.qPlus < 1 + S.betaPrime
  prefix_scale : S.q * qLo / (S.q - qLo) < S.a0
  floor : ∀ k, S.L (k + 1) ≤ S.L k + ⌊S.β * S.L k⌋₊

/-- `a0 = 100`, `q = 3/2`, `β = 9/10`. -/
def witness : Schedule := ⟨100, 3 / 2, 9 / 10⟩

theorem witness_L_zero : witness.L 0 = 100 := by
  simp [L, witness]

theorem witness_admissible : witness.Admissible (7 / 5) (8 / 5) (7 / 10) where
  a0_pos := by simp [witness]
  compact := by simp only [witness]; norm_num
  beta := by simp only [betaPrime, witness]; norm_num
  rounded := by simp only [qMinus, qPlus, witness]; norm_num
  window := by simp only [qPlus, betaPrime, witness]; norm_num
  prefix_scale := by simp only [witness]; norm_num
  floor := by
    intro k
    show ⌈((100 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ (k + 1)⌉₊ ≤
      ⌈((100 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ k⌉₊ +
        ⌊(9 / 10 : ℝ) * (⌈((100 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ k⌉₊ : ℝ)⌋₊
    set x : ℝ := ((100 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ k with hx
    have hx1 : (100 : ℝ) ≤ x := by
      have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [hx]
      push_cast
      nlinarith
    have hnx : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hfl : (9 / 10 : ℝ) * (⌈x⌉₊ : ℝ) - 1 < (⌊(9 / 10 : ℝ) * (⌈x⌉₊ : ℝ)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hstep : ((100 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ (k + 1) = 3 / 2 * x := by
      rw [hx, pow_succ]
      ring
    rw [Nat.ceil_le, hstep]
    push_cast
    nlinarith

end Schedule

/-! ## Geometric constants -/

/-- `A`, `p_geo`, `K₀`, `D₀`, `G` of Lemma `fixgeom:separation` (lines 1415–1432). -/
structure Geo where
  A : ℝ
  pgeo : ℝ
  K0 : ℝ
  D0 : ℝ
  G : ℝ

namespace Geo

/-- `C_p = 4 + 2 / (1 - 2^(1 - p_geo))` (line 1374). -/
def Cp (c : Geo) : ℝ := 4 + 2 / (1 - (2 : ℝ) ^ (1 - c.pgeo))

/-- `C₀ = D₀ + 6 q^* + 6` (line 1421). -/
def C0 (c : Geo) (qHi : ℝ) : ℝ := c.D0 + 6 * qHi + 6

/-- The choices of Lemma `fixgeom:separation` (lines 1417–1428). The further enlargements
of `A` (isolation, anchors, history) involve constants defined with the state and are in
`BirthStage.lean`. -/
structure Admissible (c : Geo) (qLo qHi : ℝ) (a0 : ℕ) : Prop where
  pgeo : 1 < c.pgeo ∧ c.pgeo < Real.sqrt 2
  A_pos : 0 < c.A
  K0 : 3 * qHi + 2 ≤ c.K0
  D0 : 1 + 2 * c.K0 + 2 * (qHi + 3) < c.D0
  G : 2 * c.C0 qHi / (1 - qLo⁻¹) ≤ c.G
  packing : c.G * c.Cp / c.A ≤ (1 - qLo⁻¹) / 4
  first : 2 * c.G + 2 < c.A * (a0 : ℝ) ^ (c.pgeo - 1)

def witness : Geo where
  A := 3990 * (4 + 2 / (1 - (2 : ℝ) ^ (1 - (5 / 4 : ℝ))))
  pgeo := 5 / 4
  K0 := 7
  D0 := 25
  G := 285

theorem witness_Cp : 4 ≤ witness.Cp := by
  show (4 : ℝ) ≤ 4 + 2 / (1 - (2 : ℝ) ^ (1 - (5 / 4 : ℝ)))
  have h : (2 : ℝ) ^ (1 - (5 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h2 : 0 ≤ 2 / (1 - (2 : ℝ) ^ (1 - (5 / 4 : ℝ))) := div_nonneg (by norm_num) (by linarith)
  linarith

theorem witness_A : witness.A = 3990 * witness.Cp := rfl

theorem witness_admissible : witness.Admissible (7 / 5) (8 / 5) 100 where
  pgeo := by
    refine ⟨by simp only [witness]; norm_num, ?_⟩
    show (5 / 4 : ℝ) < Real.sqrt 2
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  A_pos := by
    rw [witness_A]
    have := witness_Cp
    positivity
  K0 := by simp only [witness]; norm_num
  D0 := by simp only [witness]; norm_num
  G := by simp only [C0, witness]; norm_num
  packing := by
    have h := witness_Cp
    have hpos : 0 < 3990 * witness.Cp := by positivity
    rw [witness_A, div_le_iff₀ hpos]
    show 285 * witness.Cp ≤ (1 - (7 / 5 : ℝ)⁻¹) / 4 * (3990 * witness.Cp)
    nlinarith
  first := by
    have h := witness_Cp
    have h1 : (1 : ℝ) ≤ ((100 : ℕ) : ℝ) ^ (witness.pgeo - 1) := by
      apply Real.one_le_rpow
      · norm_num
      · show (0 : ℝ) ≤ 5 / 4 - 1
        norm_num
    rw [witness_A]
    show 2 * (285 : ℝ) + 2 < 3990 * witness.Cp * ((100 : ℕ) : ℝ) ^ (witness.pgeo - 1)
    nlinarith

end Geo

/-! ## Intervals -/

/-- The nonempty integer interval `[lo, lo + span]`, in absolute coordinates. The same
shape as the block intervals of `CertificateProbability.block`. -/
structure Ival where
  lo : ℤ
  span : ℕ
  deriving DecidableEq

namespace Ival

def hi (I : Ival) : ℤ := I.lo + I.span

/-- Number of sites. -/
def len (I : Ival) : ℕ := I.span + 1

def Mem (I : Ival) (x : ℤ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

def sites (I : Ival) : Finset ℤ := Finset.Icc I.lo I.hi

/-- The one-site interval. -/
def point (x : ℤ) : Ival := ⟨x, 0⟩

/-- `[a, b]`; equal to `[a, a]` when `b < a`. -/
def ofEnds (a b : ℤ) : Ival := ⟨a, (b - a).toNat⟩

/-- Containment. -/
protected def le (I J : Ival) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

instance : LE Ival := ⟨Ival.le⟩

theorem le_def {I J : Ival} : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Iff.rfl

/-- The two intervals share a site. -/
def Meets (I J : Ival) : Prop := I.lo ≤ J.hi ∧ J.lo ≤ I.hi

/-- Number of sites strictly between two disjoint intervals (lines 981–984); zero when
they meet (reading G1). -/
def gap (I J : Ival) : ℕ :=
  if I.hi < J.lo then (J.lo - I.hi - 1).toNat
  else if J.hi < I.lo then (I.lo - J.hi - 1).toNat else 0

/-- The unpadded hull. -/
def hull (I J : Ival) : Ival := ofEnds (min I.lo J.lo) (max I.hi J.hi)

/-- Endpoint order: left endpoint, then right endpoint. -/
def key (I : Ival) : ℤ ×ₗ ℤ := toLex (I.lo, I.hi)

/-- Enlarge by `r` sites on each side. -/
def pad (I : Ival) (r : ℕ) : Ival := ⟨I.lo - r, I.span + 2 * r⟩

/-- Intersection with the box `[o, o + L - 1]`, when they meet. -/
def clip (o : ℤ) (L : ℕ) (I : Ival) : Ival := ofEnds (max I.lo o) (min I.hi (o + L - 1))

/-- The sites of the box `[o, o + L - 1]` in `I`, as indices of the chain. -/
def chainSites (o : ℤ) (L : ℕ) (I : Ival) : Finset (Fin L) :=
  Finset.univ.filter fun i => I.Mem (o + (i.val : ℤ))

theorem le_rfl' (I : Ival) : I ≤ I := ⟨le_refl _, le_refl _⟩

theorem le_trans' {I J K : Ival} (h : I ≤ J) (h' : J ≤ K) : I ≤ K :=
  ⟨le_trans h'.1 h.1, le_trans h.2 h'.2⟩

theorem le_antisymm' {I J : Ival} (h : I ≤ J) (h' : J ≤ I) : I = J := by
  rw [le_def] at h h'
  rcases I with ⟨a, m⟩
  rcases J with ⟨b, n⟩
  simp only [hi] at h h'
  have ha : a = b := by omega
  have hm : m = n := by omega
  subst ha hm
  rfl

theorem meets_self (I : Ival) : I.Meets I := by
  unfold Meets hi
  omega

theorem gap_self (I : Ival) : I.gap I = 0 := by
  unfold gap hi
  have h : ¬ (I.lo + (I.span : ℤ) < I.lo) := by omega
  simp [h]

theorem left_le_hull (I J : Ival) : I ≤ I.hull J := by
  rw [le_def]
  unfold hull ofEnds hi
  simp only
  omega

theorem right_le_hull (I J : Ival) : J ≤ I.hull J := by
  rw [le_def]
  unfold hull ofEnds hi
  simp only
  omega

end Ival

/-! ## Operational objects -/

/-- A waiting object: physical interval `C_U` and stored activation requirement `ν_U`
(lines 1002–1004, 3281). -/
structure Waiting where
  ival : Ival
  req : ℕ
  deriving DecidableEq

/-- `m_U = max {|C_U|, ν_U}`, never rounded and never stored. -/
def Waiting.mass (w : Waiting) : ℕ := max w.ival.len w.req

/-- A processed core: quantum interval `P`, full spin guard, frozen birth tag `r_P`. -/
structure Core where
  quantum : Ival
  guard : Ival
  tag : ℕ
  deriving DecidableEq

/-- `max {|P|, r_P}` (line 1005). -/
def Core.certMass (P : Core) : ℕ := max P.quantum.len P.tag

inductive Obj
  | wait (w : Waiting)
  | core (c : Core)
  deriving DecidableEq

namespace Obj

/-- The operational interval: the waiting interval, or the quantum interval of a core. -/
def ival : Obj → Ival
  | wait w => w.ival
  | core c => c.quantum

/-- The tag of the separation rule: `t_U = m_U`, `t_P = r_P` (lines 1165–1166). -/
def tag : Obj → ℕ
  | wait w => w.mass
  | core c => c.tag

/-- What a merger inherits as a requirement: a stored requirement or a birth tag. -/
def inherit : Obj → ℕ
  | wait w => w.req
  | core c => c.tag

def IsWaiting : Obj → Prop
  | wait _ => True
  | core _ => False

end Obj

/-- The geometric state. `cores` are the unretired cores, including those inside a waiting
interval; `guards` are the current guard components (reading G2: intervals). -/
structure GeoState where
  waiting : Finset Waiting
  cores : Finset Core
  guards : Finset Ival

namespace GeoState

def empty : GeoState := ⟨∅, ∅, ∅⟩

/-- Cores not contained in a waiting interval. -/
def exposed (s : GeoState) : Finset Core :=
  s.cores.filter fun P => ∀ w ∈ s.waiting, ¬ P.quantum ≤ w.ival

/-- The operational objects: waiting objects and exposed cores. -/
def objs (s : GeoState) : Finset Obj := s.waiting.image Obj.wait ∪ s.exposed.image Obj.core

end GeoState

/-! ## Cells, quotient span, collar, saturation -/

/-- The site lies in no guard: it is a one-site cell. -/
def Unguarded (guards : Finset Ival) (x : ℤ) : Prop := ∀ g ∈ guards, ¬ g.Mem x

/-- Number of current cells meeting `[x, y]`, not counting the guards satisfying `excl`. -/
def cellCountIcc (guards : Finset Ival) (x y : ℤ) (excl : Ival → Prop) : ℕ :=
  ((Finset.Icc x y).filter (Unguarded guards)).card +
    (guards.filter fun g => (g.lo ≤ y ∧ x ≤ g.hi) ∧ ¬ excl g).card

/-- Quotient span: the number of current cells meeting `I`, a whole guard counting as one
(lines 984–986). The normalized length of the text is this number divided by three. -/
def cellCount (guards : Finset Ival) (I : Ival) : ℕ :=
  cellCountIcc guards I.lo I.hi fun _ => False

/-- Quotient distance from the site `z` to the cells of `C`: the number of cells meeting the
stretch from `z` to `C` which do not meet `C`. -/
def qdist (guards : Finset Ival) (C : Ival) (z : ℤ) : ℕ :=
  if z < C.lo then cellCountIcc guards z (C.lo - 1) fun g => g.Meets C
  else if C.hi < z then cellCountIcc guards (C.hi + 1) z fun g => g.Meets C
  else 0

/-- `z` lies in the full physical preimage of the quotient collar of radius `r` of `C`,
inside the box `[o, o + L - 1]`. -/
def InCollar (guards : Finset Ival) (o : ℤ) (L : ℕ) (C : Ival) (r : ℕ) (z : ℤ) : Prop :=
  o ≤ z ∧ z < o + L ∧ qdist guards C z ≤ r

/-- `J` is the full physical preimage of the single quotient collar `(π_k C)^(r)` (lines
1191–1193). Specification; that the collar is an interval is not proved. -/
def IsCollar (guards : Finset Ival) (o : ℤ) (L : ℕ) (C : Ival) (r : ℕ) (J : Ival) : Prop :=
  ∀ z, J.Mem z ↔ InCollar guards o L C r z

/-- `J` contains `I` and every guard it meets. -/
def Saturated (guards : Finset Ival) (I J : Ival) : Prop :=
  I ≤ J ∧ ∀ g ∈ guards, g.Meets J → g ≤ J

/-- `J` is the full old-cell preimage of `I`, united with the old guards it meets (lines
1213–1216): the least interval containing `I` and every guard it meets. -/
def IsSaturation (guards : Finset Ival) (I J : Ival) : Prop :=
  Saturated guards I J ∧ ∀ J', Saturated guards I J' → J ≤ J'

theorem isSaturation_unique {guards : Finset Ival} {I J J' : Ival}
    (h : IsSaturation guards I J) (h' : IsSaturation guards I J') : J = J' :=
  Ival.le_antisymm' (h.2 J' h'.1) (h'.2 J h.1)

theorem isSaturation_empty (I : Ival) : IsSaturation ∅ I I :=
  ⟨⟨I.le_rfl', by simp⟩, fun _ h => h.1⟩

/-! ## Stable coalescence -/

/-- The separation test `gap ≤ A t^{p_geo}`. -/
def Near (c : Geo) (I J : Ival) (t : ℕ) : Prop := (I.gap J : ℝ) ≤ c.A * (t : ℝ) ^ c.pgeo

/-- A pair to which the stable merger applies (lines 1166–1168, 3296): two operational
objects, the first earlier in endpoint order, at least one waiting, and
`gap ≤ A min(t_C, t_D)^{p_geo}`. Two processed cores are never merged by this rule. -/
def MergeEligible (c : Geo) (s : GeoState) (C D : Obj) : Prop :=
  C ∈ s.objs ∧ D ∈ s.objs ∧ C.ival.key < D.ival.key ∧ (C.IsWaiting ∨ D.IsWaiting) ∧
    Near c C.ival D.ival (min C.tag D.tag)

/-- The intervening objects: the other operational objects inside the hull of the pair. -/
def between (s : GeoState) (C D : Obj) : Finset Obj :=
  s.objs.filter fun X => X ≠ C ∧ X ≠ D ∧ X.ival ≤ C.ival.hull D.ival

abbrev PairKey := ℕ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ

/-- The four endpoints of a pair, in the lexicographic order. -/
def endKey (I J : Ival) : ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ :=
  toLex (I.lo, toLex (I.hi, toLex (J.lo, J.hi)))

/-- Fewest intervening objects first, then the ordered tuple of the four endpoints (lines
1169–1170; reading G3). -/
def pairKey (s : GeoState) (C D : Obj) : PairKey :=
  toLex ((between s C D).card, endKey C.ival D.ival)

/-- The pair selected by the scan. -/
def IsChosenPair (c : Geo) (s : GeoState) (C D : Obj) : Prop :=
  MergeEligible c s C D ∧ ∀ C' D', MergeEligible c s C' D' → pairKey s C D ≤ pairKey s C' D'

theorem chosen_key_unique {c : Geo} {s : GeoState} {C D C' D' : Obj}
    (h : IsChosenPair c s C D) (h' : IsChosenPair c s C' D') :
    pairKey s C D = pairKey s C' D' :=
  le_antisymm (h.2 _ _ h'.1) (h'.2 _ _ h.1)

/-- The merger of `C` and `D`: one waiting object on the unpadded hull, replacing every
waiting object inside the hull. Its requirement is the maximum of the inherited
requirements and birth tags of the pair and of the operational objects inside the hull
(lines 1171–1172, 3288–3290; reading G4). Cores are not removed. -/
def mergeObjs (s : GeoState) (C D : Obj) : GeoState :=
  { s with
    waiting := insert
      ⟨C.ival.hull D.ival,
        max (max C.inherit D.inherit)
          ((s.objs.filter fun X => X.ival ≤ C.ival.hull D.ival).sup Obj.inherit)⟩
      (s.waiting.filter fun w => ¬ w.ival ≤ C.ival.hull D.ival) }

/-- One step of stable coalescence. -/
def CoalStep (c : Geo) (s s' : GeoState) : Prop :=
  ∃ C D, IsChosenPair c s C D ∧ s' = mergeObjs s C D

/-- No stable merger applies. -/
def Stable (c : Geo) (s : GeoState) : Prop := ∀ C D, ¬ MergeEligible c s C D

/-- `s'` is the result of stable coalescence from `s`. -/
def Coalesces (c : Geo) (s s' : GeoState) : Prop :=
  Relation.ReflTransGen (CoalStep c) s s' ∧ Stable c s'

/-- Insert a batch of seed intervals with requirement `ν`. A seed on an existing waiting
interval is identified with it; the requirement is the maximum (lines 1145–1146). -/
def insertSeeds (s : GeoState) (seeds : Finset Ival) (ν : ℕ) : GeoState :=
  { s with
    waiting := (s.waiting.filter fun w => w.ival ∉ seeds) ∪
      seeds.image fun I => ⟨I, max ν ((s.waiting.filter fun w => w.ival = I).sup Waiting.req)⟩ }

/-! ## Provisional attempts -/

/-- Eligibility at stage `a`: `m_C ≤ a` (line 1190). -/
def Eligible (a : ℕ) (C : Waiting) : Prop := C.mass ≤ a

inductive Outcome
  | success (B : Ival)
  | fail (X : Obj)

/-- `x` satisfies `p` and is least for `key` among those that do. -/
def First {α : Type} (key : α → ℤ ×ₗ ℤ) (p : α → Prop) (x : α) : Prop :=
  p x ∧ ∀ y, p y → key x ≤ key y

/-- Another waiting interval meets the provisional interval `Q`. -/
def Encounter (s : GeoState) (C : Waiting) (Q : Ival) (W : Waiting) : Prop :=
  W ∈ s.waiting ∧ W ≠ C ∧ W.ival.Meets Q

/-- The quotient span of `Q` exceeds `D₀ a`. -/
def CutOff (c : Geo) (a : ℕ) (s : GeoState) (Q : Ival) : Prop :=
  c.D0 * a < cellCount s.guards Q

/-- Prospective new-tag conflict: another waiting interval within `A a^{p_geo}` of `Q`. -/
def Conflict (c : Geo) (a : ℕ) (s : GeoState) (C : Waiting) (Q : Ival) (W : Waiting) : Prop :=
  W ∈ s.waiting ∧ W ≠ C ∧ Near c Q W.ival a

/-- An unretired core not inside `Q`, at distance at most `A r_P^{p_geo}` (lines
1193–1195; reading G7). This includes reverse-control closure. -/
def Absorbable (c : Geo) (s : GeoState) (Q : Ival) (P : Core) : Prop :=
  P ∈ s.cores ∧ ¬ P.quantum ≤ Q ∧ Near c Q P.quantum P.tag

/-- The provisional attempt of the waiting object `C` from the provisional quantum interval
`Q`, with the last absorbed core. At each interval the three stopping tests are made in
their listed order (reading G5); then the earliest absorbable core in endpoint order is
absorbed by an unpadded hull and the scan restarts (lines 1174–1201). A cutoff failure
names the last absorbed core (reading G6); before any absorption it has no outcome. -/
inductive AttemptFrom (c : Geo) (a : ℕ) (s : GeoState) (C : Waiting) :
    Ival → Option Core → Outcome → Prop
  | encounter {Q : Ival} {last : Option Core} {W : Waiting} :
      First (fun W => W.ival.key) (Encounter s C Q) W →
      AttemptFrom c a s C Q last (.fail (.wait W))
  | cutoff {Q : Ival} {P : Core} :
      (∀ W, ¬ Encounter s C Q W) → CutOff c a s Q →
      AttemptFrom c a s C Q (some P) (.fail (.core P))
  | conflict {Q : Ival} {last : Option Core} {W : Waiting} :
      (∀ W, ¬ Encounter s C Q W) → ¬ CutOff c a s Q →
      First (fun W => W.ival.key) (Conflict c a s C Q) W →
      AttemptFrom c a s C Q last (.fail (.wait W))
  | absorb {Q : Ival} {last : Option Core} {P : Core} {out : Outcome} :
      (∀ W, ¬ Encounter s C Q W) → ¬ CutOff c a s Q → (∀ W, ¬ Conflict c a s C Q W) →
      First (fun P => P.quantum.key) (Absorbable c s Q) P →
      AttemptFrom c a s C (Q.hull P.quantum) (some P) out →
      AttemptFrom c a s C Q last out
  | done {Q : Ival} {last : Option Core} :
      (∀ W, ¬ Encounter s C Q W) → ¬ CutOff c a s Q → (∀ W, ¬ Conflict c a s C Q W) →
      (∀ P, ¬ Absorbable c s Q P) →
      AttemptFrom c a s C Q last (.success Q)

/-- The attempt of `C` at stage `a` in the box `[o, o + L - 1]`, started from the full
preimage of the single collar of radius `⌈K₀ a⌉`. No collar is attached after an
absorption. -/
def Attempt (c : Geo) (a : ℕ) (o : ℤ) (L : ℕ) (s : GeoState) (C : Waiting)
    (out : Outcome) : Prop :=
  ∃ Q, IsCollar s.guards o L C.ival ⌈c.K0 * a⌉₊ Q ∧ AttemptFrom c a s C Q none out

/-- `C` is eligible and its attempt succeeds with quantum interval `B`. -/
def IsCandidate (c : Geo) (a : ℕ) (o : ℤ) (L : ℕ) (s : GeoState) (C : Waiting)
    (B : Ival) : Prop :=
  C ∈ s.waiting ∧ Eligible a C ∧ Attempt c a o L s C (.success B)

/-- Every eligible waiting object has a successful attempt. -/
def AllSucceed (c : Geo) (a : ℕ) (o : ℤ) (L : ℕ) (s : GeoState) : Prop :=
  ∀ C ∈ s.waiting, Eligible a C → ∃ B, Attempt c a o L s C (.success B)

/-- Two candidates whose provisional quantum intervals are within `A a^{p_geo}` (reading
G8). -/
def PairConflict (c : Geo) (a : ℕ) (o : ℤ) (L : ℕ) (s : GeoState) (C C' : Waiting) : Prop :=
  ∃ B B', IsCandidate c a o L s C B ∧ IsCandidate c a o L s C' B' ∧
    C.ival.key < C'.ival.key ∧ Near c B B' a

/-- One step of the loop of phase 7 (lines 1185–1188, 3307–3313): a stable merger; or, in a
stable state, the merger of the first failing eligible candidate with its witness; or, when
every attempt succeeds, the merger of the first conflicting pair of candidates. After each
step all provisional candidates are discarded: the next step is taken from the new state. -/
inductive LoopStep (c : Geo) (a : ℕ) (o : ℤ) (L : ℕ) : GeoState → GeoState → Prop
  | coal {s s' : GeoState} : CoalStep c s s' → LoopStep c a o L s s'
  | failed {s : GeoState} {C : Waiting} {X : Obj} :
      Stable c s → C ∈ s.waiting → Eligible a C → Attempt c a o L s C (.fail X) →
      (∀ C' ∈ s.waiting, Eligible a C' → C'.ival.key < C.ival.key →
        ∃ B, Attempt c a o L s C' (.success B)) →
      LoopStep c a o L s (mergeObjs s (.wait C) X)
  | pair {s : GeoState} {C C' : Waiting} :
      Stable c s → AllSucceed c a o L s → PairConflict c a o L s C C' →
      (∀ D D', PairConflict c a o L s D D' → endKey C.ival C'.ival ≤ endKey D.ival D'.ival) →
      LoopStep c a o L s (mergeObjs s (.wait C) (.wait C'))

/-- Every same-stage conflict has been resolved. -/
def Settled (c : Geo) (a : ℕ) (o : ℤ) (L : ℕ) (s : GeoState) : Prop :=
  Stable c s ∧ AllSucceed c a o L s ∧ ∀ C C', ¬ PairConflict c a o L s C C'

/-- `s'` is the settled state reached from `s` by the loop. Its candidates
(`IsCandidate c a o L s'`) are the births committed simultaneously. -/
def BirthLoop (c : Geo) (a : ℕ) (o : ℤ) (L : ℕ) (s s' : GeoState) : Prop :=
  Relation.ReflTransGen (LoopStep c a o L) s s' ∧ Settled c a o L s'

/-- Simultaneous commitment of the births `(C, B, guard)` with tag `a`: the waiting objects
retire, the old cores inside a new quantum interval retire, and a new guard replaces the
old guards it contains. -/
def commitGeo (s : GeoState) (a : ℕ) (new : Finset (Waiting × Ival × Ival)) : GeoState where
  waiting := s.waiting.filter fun w => ∀ n ∈ new, n.1 ≠ w
  cores := (s.cores.filter fun P => ∀ n ∈ new, ¬ P.quantum ≤ n.2.1) ∪
    new.image fun n => ⟨n.2.1, n.2.2, a⟩
  guards := (s.guards.filter fun g => ∀ n ∈ new, ¬ g ≤ n.2.2) ∪ new.image fun n => n.2.2

/-! ## Geometric invariants -/

namespace GeoState

/-- Waiting intervals are distinct objects, a core's quantum interval lies in its guard,
and every core's guard lies in a current guard component. -/
def WellFormed (s : GeoState) : Prop :=
  (∀ w ∈ s.waiting, ∀ w' ∈ s.waiting, w.ival = w'.ival → w = w') ∧
    (∀ P ∈ s.cores, P.quantum ≤ P.guard) ∧ ∀ P ∈ s.cores, ∃ g ∈ s.guards, P.guard ≤ g

/-- Operational intervals are disjoint (line 1002). -/
def OperationalDisjoint (s : GeoState) : Prop :=
  ∀ X ∈ s.objs, ∀ Y ∈ s.objs, X ≠ Y → ¬ X.ival.Meets Y.ival

/-- A waiting interval contains each old quantum core which it meets (lines 1005–1006). -/
def ContainsCores (s : GeoState) : Prop :=
  ∀ w ∈ s.waiting, ∀ P ∈ s.cores, P.quantum.Meets w.ival → P.quantum ≤ w.ival

/-- Quantum cores are pairwise disjoint. -/
def CoresDisjoint (s : GeoState) : Prop :=
  ∀ P ∈ s.cores, ∀ P' ∈ s.cores, P ≠ P' →
    P.quantum.hi < P'.quantum.lo ∨ P'.quantum.hi < P.quantum.lo

/-- Minimum-tag separation, in the form of the hypothesis `hgap` of
`MinTagPacking.sum_tags_le` (lines 1366–1367, 1433–1434). -/
def CoresSeparated (c : Geo) (s : GeoState) : Prop :=
  ∀ P ∈ s.cores, ∀ P' ∈ s.cores, P ≠ P' → P.quantum.hi < P'.quantum.lo →
    c.A * ((min P.tag P'.tag : ℕ) : ℝ) ^ c.pgeo <
      ((P'.quantum.lo - P.quantum.hi - 1 : ℤ) : ℝ)

/-- Current guard components are pairwise disjoint. -/
def GuardsDisjoint (s : GeoState) : Prop :=
  ∀ g ∈ s.guards, ∀ g' ∈ s.guards, g ≠ g' → ¬ g.Meets g'

/-- Every guard has length at most `G` times its birth tag (lines 1434–1436). -/
def GuardBound (c : Geo) (s : GeoState) : Prop :=
  ∀ P ∈ s.cores, (P.guard.len : ℝ) ≤ c.G * P.tag

/-- After stage `a` every waiting mass exceeds `a` (lines 1437–1438). -/
def WaitingFloor (a : ℕ) (s : GeoState) : Prop := ∀ w ∈ s.waiting, a < w.mass

/-- Birth tags are at most `a`. -/
def TagBound (a : ℕ) (s : GeoState) : Prop := ∀ P ∈ s.cores, P.tag ≤ a

end GeoState

/-! ## Witnesses -/

theorem objs_empty : GeoState.empty.objs = ∅ := by
  simp [GeoState.objs, GeoState.exposed, GeoState.empty]

theorem stable_empty (c : Geo) : Stable c GeoState.empty := by
  intro C D h
  have := h.1
  rw [objs_empty] at this
  simp at this

theorem settled_empty (c : Geo) (a : ℕ) (o : ℤ) (L : ℕ) : Settled c a o L GeoState.empty := by
  refine ⟨stable_empty c, ?_, ?_⟩
  · intro C hC
    simp [GeoState.empty] at hC
  · rintro C C' ⟨B, B', h, -⟩
    have := h.1
    simp [GeoState.empty] at this

theorem birthLoop_empty (c : Geo) (a : ℕ) (o : ℤ) (L : ℕ) :
    BirthLoop c a o L GeoState.empty GeoState.empty :=
  ⟨Relation.ReflTransGen.refl, settled_empty c a o L⟩

theorem coalesces_empty (c : Geo) : Coalesces c GeoState.empty GeoState.empty :=
  ⟨Relation.ReflTransGen.refl, stable_empty c⟩

theorem empty_invariants (c : Geo) (a : ℕ) :
    GeoState.empty.WellFormed ∧ GeoState.empty.OperationalDisjoint ∧
      GeoState.empty.ContainsCores ∧ GeoState.empty.CoresDisjoint ∧
      GeoState.empty.CoresSeparated c ∧ GeoState.empty.GuardsDisjoint ∧
      GeoState.empty.GuardBound c ∧ GeoState.empty.WaitingFloor a ∧
      GeoState.empty.TagBound a := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [GeoState.empty, GeoState.OperationalDisjoint, GeoState.ContainsCores,
      GeoState.CoresDisjoint, GeoState.CoresSeparated, GeoState.GuardsDisjoint,
      GeoState.GuardBound, GeoState.WaitingFloor, GeoState.TagBound, GeoState.objs,
      GeoState.exposed]

/-- A state with one waiting object and no core. -/
def single (w : Waiting) : GeoState := ⟨{w}, ∅, ∅⟩

theorem objs_single (w : Waiting) : (single w).objs = {Obj.wait w} := by
  simp [GeoState.objs, GeoState.exposed, single]

/-- One object alone is stable: a merger needs two objects with different endpoint keys. -/
theorem stable_single (c : Geo) (w : Waiting) : Stable c (single w) := by
  rintro C D ⟨hC, hD, hlt, -⟩
  rw [objs_single, Finset.mem_singleton] at hC hD
  subst hC hD
  exact lt_irrefl _ hlt

/-- The waiting floor is not vacuous: a one-site waiting object of requirement `5` passes the
floor `4` and fails the floor `5`. -/
theorem waitingFloor_single :
    (single ⟨Ival.point 0, 5⟩).WaitingFloor 4 ∧ ¬ (single ⟨Ival.point 0, 5⟩).WaitingFloor 5 := by
  simp [GeoState.WaitingFloor, single, Waiting.mass, Ival.len, Ival.point]

/-- Two adjacent one-site waiting objects are merge-eligible for `A = 1`: their gap is zero. -/
theorem mergeEligible_adjacent :
    MergeEligible ⟨1, 1, 0, 0, 0⟩ ⟨{⟨Ival.point 0, 1⟩, ⟨Ival.point 1, 1⟩}, ∅, ∅⟩
      (.wait ⟨Ival.point 0, 1⟩) (.wait ⟨Ival.point 1, 1⟩) := by
  refine ⟨by simp [GeoState.objs], by simp [GeoState.objs], ?_, Or.inl trivial, ?_⟩
  · show toLex ((0 : ℤ), (0 : ℤ) + ((0 : ℕ) : ℤ)) < toLex ((1 : ℤ), (1 : ℤ) + ((0 : ℕ) : ℤ))
    rw [Prod.Lex.toLex_lt_toLex]
    left
    norm_num
  · simp [Near, Ival.gap, Ival.hi, Ival.point, Obj.ival, Obj.tag, Waiting.mass, Ival.len]

end ImbrieModel.Birth.Geometry
