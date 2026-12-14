import imbrie.ConnectorGradedLabel

/-! # The connector-graded run: definitions and exactness

This is the first stage of the regrading proposed in `fables_opinion.md`
§87.2 and §88.4: the interval-graded run (`IntervalGradedRun.lean`), in which
a new key pays a *hole charge* for the sites between its constituents, is
replaced by a run in which the colleagues of the BCH expansion are the
**connector shells** of `ConnectorGradedLabel.lean`, each carrying the
degrees of its connectors, and no hole is ever charged.

**Labels.** A family (`CFamily`) is a `Family` with a declared interval
`[left i, right i]` for every label and, in addition, the *atoms*: the
diagonal labels installed at earlier rotations, each with its degree and
interval. The connectors of a rotation are `Option atom`, where `none` is the
bare energy (degree zero).

* Bare flip at site `i`: degree one, interval `[i-1, i+1]` clipped to the
  box (the manuscript's three-site buffered footprint, line 960).
* Shell `⟨i, σ⟩` of an accepted principal `i` (`shells`): flip of `i`,
  grade `deg i + connector degrees` (`ShellIdx.conDeg`), interval the
  window of `σ` (`ShellIdx.window`).
* New key of rotation `k+1` (seed of the family, multiset of shells):
  degree = seed degree + sum of the shell grades (this is `layer`, unchanged),
  interval = smallest interval containing the seed interval and the shell
  windows (`keyLeft`, `keyRight`). **No hole charge.**
* Carried labels keep everything; installed labels become atoms.

**Rows and divisors.** The state (`CState`) keeps the bare energy and the
rows of the atoms separately; the energy is their sum (`CState.energy`). A
principal's divisor is the gap of that energy, and each shell's row is
`shell` of `ConnectorGradedLabel.lean` evaluated on the state
(`shellRows`).

**Tests** (`CPass`, parameters `ε κ α : ℝ`, real exponents through `rpow`).
For every accepted principal `i` and row `t` with nonzero numerator:
(floor) `ε^(κ·deg i) ≤ |divisor in window [l, r]|` for **every** context
window `[l, r] ⊇ [left i, right i]`; (amplitude) every shell `σ` of `i`
satisfies `|shell row| ≤ ε^(α·grade σ)`. The floor is tested at the reset
rows because those are the divisors the shells divide by. No inequality
between `κ`, `α` is assumed here: exactness holds for every `κ`, `α` and
every `ε > 0`; the budget `1 − ρ − κ C_E − κ_B C_R > 0` of the manuscript
is a hypothesis of the (future) probability bounds, not of the run.

**Exactness** (`cexact_run`): on `cpassing`, the snapshot equals the box
Hamiltonian conjugated by the exponentials of the *physical generators*
`∑ b/gap` (`crotatedBox`). The point is `shells_total`: the shells of a
principal add up exactly to its generator (`shell_identity`), so the BCH
series with the shells as colleagues is the same operator series as with
the generators. Nothing about locality is used.

**Generic parts reused.** `Family`, `layer`, `layerRows`, `layer_total`,
`layer_lower`, `generators`, `accepted`, `installed`, `install`,
`install_split`, `split_total`, `part`, `weighted`, `Tail`, `genRows`,
`physical`, `gap`, `bareFamily`, `initial_value`, `graph_bch_hasSum`, `cut`.
Restated because they are private or hard-wire `generators F hi` as the
colleague family: `outgoing` (→ `outgoingWith`), `outgoingRows`,
`outgoing_total`, `weighted_total`, `cancellation_nonzero`,
`correction_series_nonzero`, `advance`, `advance_exact_nonzero`.
-/

noncomputable section
open MBL Matrix NormedSpace Finset BoundedMBL.Interaction
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.GraphRotation.ConnectorGraded
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-! ## Families -/

def emptyFamily (L : ℕ) : Family L where
  Label := Empty
  finite := inferInstance
  degree := Empty.elim
  flip := Empty.elim

/-- A family with declared intervals and the installed atoms of earlier
rotations. Label types and intervals do not depend on the disorder. -/
structure CFamily (L : ℕ) extends Family L where
  left : Label → ℕ
  right : Label → ℕ
  atoms : Family L
  atomLeft : atoms.Label → ℕ
  atomRight : atoms.Label → ℕ

/-- Connectors: the bare energy (`none`) or one atom. -/
abbrev Con (F : CFamily L) := Option F.atoms.Label

def conDeg (F : CFamily L) : Con F → ℕ
  | none => 0
  | some Y => F.atoms.degree Y

abbrev Principal (F : CFamily L) (hi : ℕ) := (generators F.toFamily hi).Label

/-- The shells of all accepted principals: the colleagues of the next BCH
expansion. -/
def shells (F : CFamily L) (hi : ℕ) : Family L where
  Label := (i : Principal F hi) × ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val)
  finite := inferInstance
  degree p := F.degree p.1.val + p.2.conDeg (conDeg F)
  flip p := F.flip p.1.val

def shellLeft (F : CFamily L) (hi : ℕ) (p : (shells F hi).Label) : ℕ :=
  (p.2.window (F.left p.1.val) (F.right p.1.val)).1

def shellRight (F : CFamily L) (hi : ℕ) (p : (shells F hi).Label) : ℕ :=
  (p.2.window (F.left p.1.val) (F.right p.1.val)).2

/-- `outgoing` with an arbitrary colleague family `G`. -/
def outgoingWith (F G : Family L) (hi N : ℕ) : Family L where
  Label := (F.select (fun i => hi ≤ F.degree i)).Label ⊕
    ((j : Fin N) × (layer G F (j.val+1)).Label)
  finite := inferInstance
  degree
    | .inl i => F.degree i.val
    | .inr ⟨j,c⟩ => (layer G F (j.val+1)).degree c
  flip
    | .inl i => F.flip i.val
    | .inr ⟨j,c⟩ => (layer G F (j.val+1)).flip c

/-- Left end of the smallest interval containing the seed interval and all
child windows. -/
def keyLeft (F : CFamily L) (G : Family L) (gl : G.Label → ℕ) (p : ℕ)
    (c : (layer G F.toFamily p).Label) : ℕ :=
  (insert (F.left c.val.1) (c.val.2.toFinset.image gl)).min' (insert_nonempty _ _)

def keyRight (F : CFamily L) (G : Family L) (gr : G.Label → ℕ) (p : ℕ)
    (c : (layer G F.toFamily p).Label) : ℕ :=
  (insert (F.right c.val.1) (c.val.2.toFinset.image gr)).max' (insert_nonempty _ _)

/-- The atoms after one installation: the old atoms and the installed labels. -/
def atomsNext (F : CFamily L) (hi : ℕ) : Family L where
  Label := F.atoms.Label ⊕ (F.select (installed F.toFamily hi)).Label
  finite := inferInstance
  degree
    | .inl Y => F.atoms.degree Y
    | .inr i => F.degree i.val
  flip
    | .inl Y => F.atoms.flip Y
    | .inr i => F.flip i.val

def cnext (F : CFamily L) (hi N : ℕ) : CFamily L where
  toFamily := outgoingWith F.toFamily (shells F hi) hi N
  left
    | .inl i => F.left i.val
    | .inr ⟨j,c⟩ => keyLeft F (shells F hi) (shellLeft F hi) (j.val+1) c
  right
    | .inl i => F.right i.val
    | .inr ⟨j,c⟩ => keyRight F (shells F hi) (shellRight F hi) (j.val+1) c
  atoms := atomsNext F hi
  atomLeft
    | .inl Y => F.atomLeft Y
    | .inr i => F.left i.val
  atomRight
    | .inl Y => F.atomRight Y
    | .inr i => F.right i.val

/-- Bare flips with their three-site buffered footprints, no atoms. -/
def cinitialFamily (L : ℕ) : CFamily L where
  toFamily := bareFamily L
  left i := i.val - 1
  right i := min (i.val + 1) (L - 1)
  atoms := emptyFamily L
  atomLeft := Empty.elim
  atomRight := Empty.elim

def cfamily (L N : ℕ) : ℕ → CFamily L
  | 0 => cinitialFamily L
  | k+1 => cnext (cfamily L N k) (cut (k+1)) N

theorem outgoingWith_lower (F G : Family L) (lo hi N : ℕ) (h : Lower F lo)
    (hG : ∀ g, lo ≤ G.degree g) (room : hi ≤ 2*lo) : Lower (outgoingWith F G hi N) hi := by
  rintro (i | ⟨j,c⟩)
  · exact i.property
  · exact room.trans ((Nat.mul_le_mul_right lo (by omega : 2 ≤ j.val+1+1)).trans
      (layer_lower G F hG h _ c))

theorem shells_lower (F : CFamily L) (lo hi : ℕ) (h : Lower F.toFamily lo)
    (p : (shells F hi).Label) : lo ≤ (shells F hi).degree p :=
  (h p.1.val).trans (Nat.le_add_right _ _)

theorem clower (L N k : ℕ) : Lower (cfamily L N k).toFamily (cut k) := by
  induction k with
  | zero => exact fun _ => first_cuts.1.le
  | succ k ih =>
    exact outgoingWith_lower _ _ _ _ N ih (shells_lower _ _ _ ih) (cut_double k)

/-! ## States, rows and tests -/

/-- The energy is kept as the bare energy plus the rows of the atoms. -/
structure CState (F : CFamily L) (N : ℕ) where
  bare : Config L → ℝ
  atomRows : Rows F.atoms
  rows : Rows F.toFamily
  tail : Tail L N

variable {F : CFamily L}

def CState.con (X : CState F N) : Con F → Config L → ℝ
  | none => X.bare
  | some Y => X.atomRows Y

def CState.energy (X : CState F N) : Config L → ℝ := energyOf X.con

def CState.value (X : CState F N) : Op L :=
  diag X.energy + F.total X.rows + X.tail.value

/-- The row of each shell of each accepted principal. -/
def shellRows (F : CFamily L) (hi : ℕ) (X : CState F N) : Rows (shells F hi) :=
  fun p t => shell X.con (F.flip p.1.val) (X.rows p.1.val) (F.left p.1.val)
    (F.right p.1.val) t p.2

/-- Floor in every context window and amplitude test on every shell. -/
def CPass (ε κ α : ℝ) (F : CFamily L) (hi : ℕ) (X : CState F N) : Prop :=
  ∀ (i : Principal F hi) t, X.rows i.val t ≠ 0 →
    (∀ l r, l ≤ F.left i.val → F.right i.val ≤ r →
      ε ^ (κ * (F.degree i.val : ℝ)) ≤ |dw X.con (F.flip i.val) t l r|) ∧
    ∀ σ : ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val),
      |shellRows F hi X ⟨i,σ⟩ t| ≤ ε ^ (α * ((shells F hi).degree ⟨i,σ⟩ : ℝ))

def outgoingRowsWith (F G : Family L) (hi N : ℕ) (g : Rows G) (b : Rows F) :
    Rows (outgoingWith F G hi N)
  | .inl i => b i.val
  | .inr ⟨j,c⟩ => layerRows G F g (weighted F hi (j.val+1) b) (j.val+1) c

/-- One rotation: shells as colleagues, all arities above `N` in the tail. -/
def cadvance (F : CFamily L) (lo hi : ℕ) (pos : 1 ≤ lo) (h : Lower F.toFamily lo)
    (X : CState F N) : CState (cnext F hi N) N :=
  let G := shells F hi
  let g := shellRows F hi X
  { bare := X.bare
    atomRows := fun
      | .inl Y => X.atomRows Y
      | .inr i => X.rows i.val
    rows := outgoingRowsWith F.toFamily G hi N g X.rows
    tail := .add (.series (fun j => layer G F.toFamily (j+N+1))
        (fun j => layerRows G F.toFamily g (weighted F.toFamily hi (j+N+1) X.rows) (j+N+1)) (by
          intro j c
          have lb := layer_lower G F.toFamily (shells_lower F lo hi h) h (j+N+1) c
          have mon := Nat.mul_le_mul_left (j+N+1+1) pos
          rw [Nat.mul_one] at mon
          omega))
      (.transport G g (fun p => pos.trans (shells_lower F lo hi h p)) X.tail) }

/-- Conjugation by the exponential of the physical generators `∑ b/gap`. -/
def crotation (F : CFamily L) (hi : ℕ) (X : CState F N) (H : Op L) : Op L :=
  exp ((generators F.toFamily hi).total (genRows F.toFamily hi physical X.energy X.rows)) * H *
    exp (-(generators F.toFamily hi).total (genRows F.toFamily hi physical X.energy X.rows))

section Run
variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

def cinitial : CState (cinitialFamily L) N where
  bare := bareEnergy ω o
  atomRows := fun Y => Empty.elim Y
  rows i _ := γ * transverse ω (o+i.val)
  tail := .zero

def csnapshot : (k : ℕ) → CState (cfamily L N k) N
  | 0 => cinitial γ ω o L N
  | k+1 => cadvance (cfamily L N k) (cut k) (cut (k+1)) (cut_pos k) (clower L N k)
      (csnapshot k)

def cpassing (ε κ α : ℝ) : ℕ → Prop
  | 0 => True
  | k+1 => cpassing ε κ α k ∧
      CPass ε κ α (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k)

def crotatedBox : ℕ → Op L
  | 0 => boxHam γ ω o L
  | k+1 => crotation (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k) (crotatedBox k)

end Run

/-! ## Exactness -/

theorem op_sum {ι : Type} [Fintype ι] (a : Config L) (f : ι → Config L → ℝ) :
    op a (fun t => ∑ i, f i t) = ∑ i, op a (f i) := by
  ext s u
  simp only [op, Matrix.sum_apply]
  by_cases h : u = s + a
  · simp [h]
  · simp [h]

/-- On the pass event every divisor that a shell uses is nonzero. -/
theorem cpass_dw {ε κ α : ℝ} (he : 0 < ε) {hi : ℕ} {X : CState F N}
    (pass : CPass ε κ α F hi X) (i : Principal F hi) (t : Config L) (hn : X.rows i.val t ≠ 0)
    (l r : ℕ) (hl : l ≤ F.left i.val) (hr : F.right i.val ≤ r) :
    dw X.con (F.flip i.val) t l r ≠ 0 := by
  have floor := (pass i t hn).1 l r hl hr
  have pos : 0 < ε ^ (κ * (F.degree i.val : ℝ)) := Real.rpow_pos_of_pos he _
  exact abs_pos.mp (pos.trans_le floor)

theorem cpass_nz {ε κ α : ℝ} (he : 0 < ε) {hi : ℕ} {X : CState F N}
    (pass : CPass ε κ α F hi X) (i : Principal F hi) (t : Config L)
    (hn : X.rows i.val t ≠ 0) : gap X.energy (F.flip i.val) t ≠ 0 := by
  have := cpass_dw he pass i t hn 0 (F.right i.val + L) (Nat.zero_le _) (Nat.le_add_right _ _)
  rwa [dw, reset_all (by omega)] at this

/-- **The shells add up to the generators** on the pass event. -/
theorem shells_total {ε κ α : ℝ} (he : 0 < ε) {hi : ℕ} {X : CState F N}
    (pass : CPass ε κ α F hi X) :
    (shells F hi).total (shellRows F hi X) =
      (generators F.toFamily hi).total (genRows F.toFamily hi physical X.energy X.rows) := by
  unfold Family.total
  change (∑ p : (i : Principal F hi) × ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val),
    op (F.flip p.1.val) (shellRows F hi X p)) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  refine (op_sum (F.flip i.val) (fun σ t => shellRows F hi X ⟨i,σ⟩ t)).symm.trans ?_
  change _ = op (F.flip i.val) _
  congr 1
  funext t
  exact shell_identity X.con (F.flip i.val) (X.rows i.val) (F.left i.val) (F.right i.val) t
    (fun hn l r hl hr => cpass_dw he pass i t hn l r hl hr)

theorem cancellation_of_nz (F : Family L) (hi : ℕ) (E : Config L → ℝ) (b : Rows F)
    (nz : ∀ (i : (generators F hi).Label) s, b i.val s ≠ 0 → gap E (F.flip i.val) s ≠ 0) :
    ad ((generators F hi).total (genRows F hi physical E b)) (diag E) =
      -part F (accepted F hi) b := by
  rw [ad_apply]
  unfold part Family.total
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ext s t
  simp only [diag, Matrix.sub_apply, mul_diagonal, diagonal_mul, op, Matrix.neg_apply]
  change (if t = s+F.flip i.val then (genRows F hi physical E b i s : ℂ) else 0) * (E t : ℂ) -
    (E s : ℂ) * (if t = s+F.flip i.val then (genRows F hi physical E b i s : ℂ) else 0) =
    -(if t = s+F.flip i.val then (b i.val s : ℂ) else 0)
  by_cases h : t = s+F.flip i.val
  · subst t
    by_cases zero : b i.val s = 0
    · simp [genRows,physical,zero]
    have nonzero := nz i s zero
    simp only [genRows, physical, ↓reduceIte, Complex.ofReal_div]
    have ne : (E s : ℂ) - E (s+F.flip i.val) ≠ 0 := by exact_mod_cast nonzero
    simp only [gap, Complex.ofReal_sub]
    field_simp
    ring
  · simp [h]

theorem weighted_total' (F : Family L) (hi p : ℕ) (b : Rows F) :
    F.total (weighted F hi p b) =
      ((p : ℂ)/(p+1).factorial) • part F (accepted F hi) b +
      (p.factorial : ℂ)⁻¹ • part F (fun i => ¬accepted F hi i) b := by
  have total_select (pred : F.Label → Prop) :
      (F.select pred).total (restricted pred b) =
        ∑ i, if pred i then op (F.flip i) (b i) else 0 := by
    change (∑ i : {i // pred i}, op (F.flip i.val) (b i.val)) = _
    rw [← Finset.sum_filter, Finset.sum_subtype _ (by simp : ∀ i, i ∈ Finset.univ.filter pred ↔ pred i)]
  simp only [part, total_select]
  rw [Family.total, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ext s t
  by_cases take : accepted F hi i <;> by_cases hit : t = s+F.flip i <;>
    simp [weighted, weight, take, op, hit]

/-- The BCH series with any colleague family whose total is the generator. -/
theorem series_with {F : Family L} {hi : ℕ} {E : Config L → ℝ} {b : Rows F}
    (nz : ∀ (i : (generators F hi).Label) s, b i.val s ≠ 0 → gap E (F.flip i.val) s ≠ 0)
    (G : Family L) (g : Rows G)
    (hS : G.total g = (generators F hi).total (genRows F hi physical E b)) :
    HasSum (fun n => (layer G F (n+1)).total (layerRows G F g (weighted F hi (n+1) b) (n+1)))
      (exp (G.total g) * (diag E + F.total b) * exp (-G.total g) -
        (diag (install F hi E b) + part F (fun i => hi ≤ F.degree i) b)) := by
  rw [← install_split, split_total F hi b, ← add_assoc]
  have cancel : ad (G.total g) (diag E) = -part F (accepted F hi) b := by
    rw [hS]
    exact cancellation_of_nz F hi E b nz
  apply (Multiscale.graph_bch_hasSum _ _ _ _ cancel).congr_fun
  intro n
  rw [layer_total, weighted_total', map_add, map_smul, map_smul]

theorem outgoingWith_total (F G : Family L) (hi N : ℕ) (g : Rows G) (b : Rows F) :
    (outgoingWith F G hi N).total (outgoingRowsWith F G hi N g b) =
      part F (fun i => hi ≤ F.degree i) b +
      ∑ j ∈ Finset.range N, (layer G F (j+1)).total
        (layerRows G F g (weighted F hi (j+1) b) (j+1)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  let f (i : (F.select (fun i => hi ≤ F.degree i)).Label ⊕
      ((j : Fin N) × (layer G F (j.val+1)).Label)) :=
    op ((outgoingWith F G hi N).flip i) (outgoingRowsWith F G hi N g b i)
  exact (Fintype.sum_sum_type f).trans
    (congrArg (part F (fun i => hi ≤ F.degree i) b + ·)
      (Fintype.sum_sigma (fun i => f (.inr i))))

theorem cadvance_energy (F : CFamily L) (lo hi : ℕ) (pos : 1 ≤ lo) (h : Lower F.toFamily lo)
    (X : CState F N) :
    (cadvance F lo hi pos h X).energy = install F.toFamily hi X.energy X.rows := by
  funext s
  have sel : ∑ i : (F.select (installed F.toFamily hi)).Label, X.rows i.val s =
      ∑ i, if installed F.toFamily hi i then X.rows i s else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) (fun i => X.rows i s)).symm
  simp only [CState.energy, energyOf, install, Fintype.sum_option]
  rw [← sel, add_assoc]
  exact congrArg (X.bare s + ·) (Fintype.sum_sum_type
    (fun c : F.atoms.Label ⊕ (F.select (installed F.toFamily hi)).Label =>
      (cadvance F lo hi pos h X).con (some c) s))

/-- **One exact rotation.** -/
theorem cadvance_exact {ε κ α : ℝ} (he : 0 < ε) (F : CFamily L) (lo hi : ℕ)
    (pos : 1 ≤ lo) (h : Lower F.toFamily lo) (X : CState F N)
    (pass : CPass ε κ α F hi X) :
    (cadvance F lo hi pos h X).value = crotation F hi X X.value := by
  let G := shells F hi
  let g := shellRows F hi X
  let S := G.total g
  let a (j : ℕ) := (layer G F.toFamily (j+1)).total
    (layerRows G F.toFamily g (weighted F.toFamily hi (j+1) X.rows) (j+1))
  have hS : S = _ := shells_total he pass
  have series := series_with (cpass_nz he pass) G g hS
  have rest := ((hasSum_nat_add_iff' N).mpr series).tsum_eq
  have en := cadvance_energy F lo hi pos h X
  unfold crotation
  rw [← hS]
  change diag (cadvance F lo hi pos h X).energy +
      (outgoingWith F.toFamily G hi N).total (outgoingRowsWith F.toFamily G hi N g X.rows) +
      ((∑' j, a (j+N)) + exp S * X.tail.value * exp (-S)) =
    exp S * (diag X.energy + F.total X.rows + X.tail.value) * exp (-S)
  rw [en]
  conv_rhs => rw [mul_add, add_mul]
  rw [outgoingWith_total, rest]
  change _ + (_ + ∑ i ∈ Finset.range N, a i) +
    (_ - (_ + _) - (∑ i ∈ Finset.range N, a i) + _) = _
  abel

theorem cinitial_value (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ) :
    (cinitial γ ω o L N).value = boxHam γ ω o L := by
  rw [← initial_value γ ω o L N]
  have en : (cinitial γ ω o L N).energy = bareEnergy ω o := by
    funext s
    have : IsEmpty (cinitialFamily L).atoms.Label := inferInstanceAs (IsEmpty Empty)
    simp only [CState.energy, energyOf, Fintype.sum_option]
    rw [Fintype.sum_empty, add_zero]
    rfl
  unfold CState.value State.value
  rw [en]
  rfl

/-- **Exactness of the connector-graded run.** On its pass event the
snapshot is the box Hamiltonian conjugated by the physical generators of
every rotation so far. -/
theorem cexact_run (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ) {ε κ α : ℝ} (he : 0 < ε)
    (k : ℕ) (hp : cpassing γ ω o L N ε κ α k) :
    (csnapshot γ ω o L N k).value = crotatedBox γ ω o L N k := by
  induction k with
  | zero => exact cinitial_value γ ω o L N
  | succ k ih =>
    exact (cadvance_exact he _ _ _ (cut_pos k) (clower L N k) _ hp.2).trans
      (congrArg (crotation _ _ _) (ih hp.1))

end ImbrieModel.GraphRotation.ConnectorGraded
