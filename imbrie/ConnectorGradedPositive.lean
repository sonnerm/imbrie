import imbrie.ConnectorGradedReach
import imbrie.GraphPassingChart

/-! # Positive probability of the connector-graded pass event

The argument is the one of `IntervalGradedPositive.lean`.

* **Surrogate run** (`ssnap`). The shells of the connector-graded run divide
  by the window divisors `dw`. In the surrogate every inverse `x⁻¹` of a
  principal `i` is replaced by `floorInv (ε^(κ·deg i)) x`, which is smooth and
  equals `x⁻¹` once `ε^(κ·deg i) ≤ |x|` (`coefWith`). The surrogate rows,
  atom rows and bare energy are continuous in the disorder
  (`ssnap_continuous`), and on the pass event the surrogate snapshot *is* the
  physical one (`ssnap_agrees`): every shell coefficient only uses windows
  containing the principal interval, where `CPass` gives the floor.
* **Measurability** (`cpassing_measurable`): by induction, the event of rotation
  `k+1` is the event of rotation `k` intersected with `CPass` evaluated on the
  surrogate snapshot, which is measurable (division is measurable).
* **Neighbourhood** (`cpassing_neighborhood`). At a sample with zero
  transverse fields all rows and atom rows of the surrogate vanish and the
  energy is the bare energy. If every *short* principal (interval at most
  three sites per unit of degree; by `linear_reach` the others have rows
  identically zero, so their tests are vacuous) has bare gap strictly above
  its floor at *every* configuration, then the tests hold on a neighbourhood:
  the floors by continuity of the energy (finitely many configurations, so
  every reset window is covered), the amplitudes because the surrogate shell
  rows are continuous and vanish at the centre while the thresholds
  `ε^(α·grade)` are fixed positive numbers.
* **Positivity** (`uniformLaw_cpassing_pos`): bonds zero, transverse zero,
  longitudinal fields `q·2^((z-o) mod Q)` with `Q = 3·cut K`, `q = 2^(-Q)`.
  A short principal of rotation `k < K` has its mask inside an interval of
  fewer than `Q` sites, so `binary_gap` gives bare gaps `≥ q` at every
  configuration; with `κ > 0`, `ε < q^(1/κ)` gives `ε^(κ·deg) ≤ ε^κ < q`.

**Hypotheses.** `κ > 0` is needed (for `κ ≤ 0` the floor `ε^(κ·deg) ≥ 1`
would have to beat a gap of size at most `2·∑|h|`, which this argument does
not provide). `α` is arbitrary. The threshold `ε₀ = 2^(-3·cut K/κ)` depends
only on `K` and `κ`; it holds for all `γ, o, L, N`.

This is a non-nullness statement only: the neighbourhood depends on `L` and
`N`, and near the centre all rows are small, so the amplitude test is met with
room to spare. No lower bound on the probability uniform in the volume follows.

`uniformLaw_cpassing_live` adds that for `γ ≠ 0`, `L ≥ 1` the event "rotation
one passes *and* some generator row (a bare flip row `γ·J`) is nonzero" has
positive probability, so the tests are actually exercised on a non-null set.
Its centre has a small constant nonzero transverse field instead of zero
(`cpassing_neighborhood_of` is the general neighbourhood lemma: strict tests of
the surrogate at the centre). This is only rotation one; for `K ≥ 2` only the
zero-transverse version (`uniformLaw_cpassing_pos`) is proved.
-/

noncomputable section
open MBL Finset MeasureTheory Filter BoundedMBL.Interaction
open scoped ENNReal Topology
namespace ImbrieModel.GraphRotation.ConnectorGraded.Positive
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-! ## Shell coefficients with an arbitrary inverse -/

section Coef
variable {C : Type} [Fintype C]

/-- `coef` with every inverse divisor replaced by `inv`. -/
def coefWith (inv : ℝ → ℝ) (e : C → Config L → ℝ) (a : Config L) (l₀ r₀ : ℕ) {m n : ℕ}
    (t : Config L) : ShellIdx C m n → ℝ
  | .inl _ => inv (dw e a t l₀ r₀)
  | .inr (.inl (x, Y)) =>
      -lch e a t Y x.val r₀ * inv (dw e a t x.val r₀) * inv (dw e a t (x.val+1) r₀)
  | .inr (.inr (.inl (k, Y))) =>
      -rch e a t Y l₀ (r₀+k.val) * inv (dw e a t l₀ (r₀+k.val+1)) *
        inv (dw e a t l₀ (r₀+k.val))
  | .inr (.inr (.inr (.inl (x, k, Y)))) =>
      -(rch e a t Y x.val (r₀+k.val) - rch e a t Y (x.val+1) (r₀+k.val)) *
        inv (dw e a t x.val (r₀+k.val+1)) * inv (dw e a t x.val (r₀+k.val))
  | .inr (.inr (.inr (.inr (.inl (x, k, Y, Y'))))) =>
      lch e a t Y x.val (r₀+k.val+1) * rch e a t Y' (x.val+1) (r₀+k.val) *
        inv (dw e a t x.val (r₀+k.val+1)) * inv (dw e a t (x.val+1) (r₀+k.val+1)) *
          inv (dw e a t x.val (r₀+k.val))
  | .inr (.inr (.inr (.inr (.inr (x, k, Y, Y'))))) =>
      lch e a t Y x.val (r₀+k.val) * rch e a t Y' (x.val+1) (r₀+k.val) *
        inv (dw e a t (x.val+1) (r₀+k.val+1)) * inv (dw e a t x.val (r₀+k.val)) *
          inv (dw e a t (x.val+1) (r₀+k.val))

theorem coef_eq (e : C → Config L → ℝ) (a : Config L) (l₀ r₀ : ℕ) {m n : ℕ} (t : Config L)
    (σ : ShellIdx C m n) : coef e a l₀ r₀ t σ = coefWith Inv.inv e a l₀ r₀ t σ := by
  rcases σ with _ | ⟨x, Y⟩ | ⟨k, Y⟩ | ⟨x, k, Y⟩ | ⟨x, k, Y, Y'⟩ | ⟨x, k, Y, Y'⟩ <;>
    simp only [coef, coefWith, div_eq_mul_inv, mul_inv] <;> ring

/-- With the floor in every window containing `[l₀, r₀]`, the floored
inverse is the inverse in every shell coefficient. -/
theorem coefWith_floor (e : C → Config L → ℝ) (a : Config L) (l₀ r₀ : ℕ) {m n : ℕ}
    (hm : m ≤ l₀) {c : ℝ} (hc : 0 < c) (t : Config L)
    (floor : ∀ l r, l ≤ l₀ → r₀ ≤ r → c ≤ |dw e a t l r|) (σ : ShellIdx C m n) :
    coefWith (GraphFloorResponse.floorInv c) e a l₀ r₀ t σ = coefWith Inv.inv e a l₀ r₀ t σ := by
  have f : ∀ l r, l ≤ l₀ → r₀ ≤ r →
      GraphFloorResponse.floorInv c (dw e a t l r) = (dw e a t l r)⁻¹ :=
    fun l r hl hr => GraphFloorResponse.floorInv_eq hc (floor l r hl hr)
  rcases σ with _ | ⟨x, Y⟩ | ⟨k, Y⟩ | ⟨x, k, Y⟩ | ⟨x, k, Y, Y'⟩ | ⟨x, k, Y, Y'⟩ <;>
    simp only [coefWith] <;> (try have := x.isLt) <;> simp (disch := omega) only [f]

section Regularity
variable {Ω : Type*} (e : Ω → C → Config L → ℝ) (a : Config L) (l₀ r₀ : ℕ) {m n : ℕ}
  (t : Config L)

theorem coefWith_continuous [TopologicalSpace Ω] {inv : ℝ → ℝ} (hinv : Continuous inv)
    (he : ∀ c s, Continuous fun x => e x c s) (σ : ShellIdx C m n) :
    Continuous fun x => coefWith inv (e x) a l₀ r₀ t σ := by
  have hdc (c : C) (t' : Config L) (l r : ℕ) : Continuous fun x => dc (e x) a t' c l r :=
    (he c _).sub (he c _)
  have hdw (l r : ℕ) : Continuous fun x => dw (e x) a t l r :=
    (continuous_finsetSum _ fun c _ => he c _).sub (continuous_finsetSum _ fun c _ => he c _)
  have hI (l r : ℕ) : Continuous fun x => inv (dw (e x) a t l r) := hinv.comp (hdw l r)
  have hl (c : C) (l r : ℕ) : Continuous fun x => lch (e x) a t c l r :=
    (hdc c t l r).sub (hdc c t (l+1) r)
  have hr (c : C) (l r : ℕ) : Continuous fun x => rch (e x) a t c l r :=
    (hdc c t l (r+1)).sub (hdc c t l r)
  rcases σ with _ | ⟨x, Y⟩ | ⟨k, Y⟩ | ⟨x, k, Y⟩ | ⟨x, k, Y, Y'⟩ | ⟨x, k, Y, Y'⟩ <;>
    simp only [coefWith]
  · exact hI _ _
  · exact ((hl _ _ _).neg.mul (hI _ _)).mul (hI _ _)
  · exact ((hr _ _ _).neg.mul (hI _ _)).mul (hI _ _)
  · exact ((((hr _ _ _).sub (hr _ _ _)).neg).mul (hI _ _)).mul (hI _ _)
  · exact ((((hl _ _ _).mul (hr _ _ _)).mul (hI _ _)).mul (hI _ _)).mul (hI _ _)
  · exact ((((hl _ _ _).mul (hr _ _ _)).mul (hI _ _)).mul (hI _ _)).mul (hI _ _)

theorem coefWith_measurable [MeasurableSpace Ω] {inv : ℝ → ℝ} (hinv : Measurable inv)
    (he : ∀ c s, Measurable fun x => e x c s) (σ : ShellIdx C m n) :
    Measurable fun x => coefWith inv (e x) a l₀ r₀ t σ := by
  have hdc (c : C) (t' : Config L) (l r : ℕ) : Measurable fun x => dc (e x) a t' c l r :=
    (he c _).sub (he c _)
  have hdw (l r : ℕ) : Measurable fun x => dw (e x) a t l r :=
    (Finset.measurable_sum _ fun c _ => he c _).sub (Finset.measurable_sum _ fun c _ => he c _)
  have hI (l r : ℕ) : Measurable fun x => inv (dw (e x) a t l r) := hinv.comp (hdw l r)
  have hl (c : C) (l r : ℕ) : Measurable fun x => lch (e x) a t c l r :=
    (hdc c t l r).sub (hdc c t (l+1) r)
  have hr (c : C) (l r : ℕ) : Measurable fun x => rch (e x) a t c l r :=
    (hdc c t l (r+1)).sub (hdc c t l r)
  rcases σ with _ | ⟨x, Y⟩ | ⟨k, Y⟩ | ⟨x, k, Y⟩ | ⟨x, k, Y, Y'⟩ | ⟨x, k, Y, Y'⟩ <;>
    simp only [coefWith]
  · exact hI _ _
  · exact ((hl _ _ _).neg.mul (hI _ _)).mul (hI _ _)
  · exact ((hr _ _ _).neg.mul (hI _ _)).mul (hI _ _)
  · exact ((((hr _ _ _).sub (hr _ _ _)).neg).mul (hI _ _)).mul (hI _ _)
  · exact ((((hl _ _ _).mul (hr _ _ _)).mul (hI _ _)).mul (hI _ _)).mul (hI _ _)
  · exact ((((hl _ _ _).mul (hr _ _ _)).mul (hI _ _)).mul (hI _ _)).mul (hI _ _)

end Regularity
end Coef

/-! ## The surrogate run -/

/-- `cadvance` with an arbitrary colleague row family `g` for the shells. -/
def advanceWith (F : CFamily L) (lo hi : ℕ) (pos : 1 ≤ lo) (h : Lower F.toFamily lo)
    (X : CState F N) (g : Rows (shells F hi)) : CState (cnext F hi N) N :=
  let G := shells F hi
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

theorem cadvance_eq (F : CFamily L) (lo hi : ℕ) (pos : 1 ≤ lo) (h : Lower F.toFamily lo)
    (X : CState F N) : cadvance F lo hi pos h X = advanceWith F lo hi pos h X (shellRows F hi X) :=
  rfl

/-- Shell rows with the floored inverse `floorInv (ε^(κ·deg i))`. -/
def sshell (ε κ : ℝ) (F : CFamily L) (hi : ℕ) (X : CState F N) : Rows (shells F hi) :=
  fun p t => X.rows p.1.val t *
    coefWith (GraphFloorResponse.floorInv (ε ^ (κ * (F.degree p.1.val : ℝ))))
      X.con (F.flip p.1.val) (F.left p.1.val) (F.right p.1.val) t p.2

/-- The surrogate snapshot. -/
def ssnap (ε κ γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ) : (k : ℕ) → CState (cfamily L N k) N
  | 0 => cinitial γ ω o L N
  | k+1 => advanceWith (cfamily L N k) (cut k) (cut (k+1)) (cut_pos k) (clower L N k)
      (ssnap ε κ γ ω o L N k) (sshell ε κ (cfamily L N k) (cut (k+1)) (ssnap ε κ γ ω o L N k))

theorem sshell_eq {ε κ : ℝ} (he : 0 < ε) {F : CFamily L} {hi : ℕ} (X : CState F N)
    (p : (shells F hi).Label) (t : Config L)
    (floor : X.rows p.1.val t ≠ 0 → ∀ l r, l ≤ F.left p.1.val → F.right p.1.val ≤ r →
      ε ^ (κ * (F.degree p.1.val : ℝ)) ≤ |dw X.con (F.flip p.1.val) t l r|) :
    sshell ε κ F hi X p t = shellRows F hi X p t := by
  simp only [sshell, shellRows, shell]
  by_cases hn : X.rows p.1.val t = 0
  · simp only [hn, zero_mul]
  rw [coefWith_floor _ _ _ _ le_rfl (Real.rpow_pos_of_pos he _) t (floor hn), coef_eq]

theorem sshell_agrees {ε κ α : ℝ} (he : 0 < ε) {F : CFamily L} {hi : ℕ} {X : CState F N}
    (pass : CPass ε κ α F hi X) : sshell ε κ F hi X = shellRows F hi X := by
  funext p t
  exact sshell_eq he X p t fun hn => (pass p.1 t hn).1

/-- Surrogate and physical snapshots agree on the pass event. -/
theorem ssnap_agrees (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ) {ε κ α : ℝ} (he : 0 < ε)
    (k : ℕ) (pass : cpassing γ ω o L N ε κ α k) :
    ssnap ε κ γ ω o L N k = csnapshot γ ω o L N k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ssnap, csnapshot, ih pass.1, sshell_agrees he pass.2]
    rfl

theorem advanceWith_continuous {F : CFamily L} {lo hi : ℕ} {pos : 1 ≤ lo}
    {h : Lower F.toFamily lo} (X : Disorder → CState F N) (g : Disorder → Rows (shells F hi))
    (hc : ∀ c s, Continuous fun ω => (X ω).con c s)
    (hb : ∀ i s, Continuous fun ω => (X ω).rows i s)
    (hg : ∀ p s, Continuous fun ω => g ω p s) :
    (∀ c s, Continuous fun ω => (advanceWith F lo hi pos h (X ω) (g ω)).con c s) ∧
      ∀ i s, Continuous fun ω => (advanceWith F lo hi pos h (X ω) (g ω)).rows i s := by
  constructor
  · rintro (_ | (Y | i)) s
    · exact hc none s
    · exact hc (some Y) s
    · exact hb i.val s
  · rintro (i | ⟨j, c⟩) s
    · exact hb i.val s
    · change Continuous (fun ω => layerRows (shells F hi) F.toFamily (g ω)
        (fun i t => weight (accepted F.toFamily hi i) (j.val+1) * (X ω).rows i t) (j.val+1) c s)
      simp_rw [layerRows_eq_ordered]
      apply continuous_finsetSum _
      intro w _
      exact continuous_const.mul (row_continuous _ _ hg _ _ (hb c.val.1) _ s)

theorem ssnap_continuous (ε κ γ : ℝ) (o : ℤ) (L N k : ℕ) :
    (∀ c s, Continuous fun ω => (ssnap ε κ γ ω o L N k).con c s) ∧
      ∀ i s, Continuous fun ω => (ssnap ε κ γ ω o L N k).rows i s := by
  induction k with
  | zero =>
    constructor
    · rintro (_ | Y) s
      · change Continuous (fun ω => bareEnergy ω o s)
        unfold bareEnergy field bond
        fun_prop
      · exact Empty.elim Y
    · intro i _
      change Continuous (fun ω => γ * transverse ω (o+i.val))
      unfold transverse
      fun_prop
  | succ k ih =>
    exact advanceWith_continuous (fun ω => ssnap ε κ γ ω o L N k)
      (fun ω => sshell ε κ (cfamily L N k) (cut (k+1)) (ssnap ε κ γ ω o L N k)) ih.1 ih.2
      (fun p s => (ih.2 _ s).mul (coefWith_continuous _ _ _ _ _
        (GraphFloorResponse.floorInv_smooth _).continuous ih.1 _))

/-! ## Measurability -/

theorem cpass_measurable (ε κ α : ℝ) (F : CFamily L) (hi : ℕ) (X : Disorder → CState F N)
    (hc : ∀ c s, Measurable fun ω => (X ω).con c s)
    (hb : ∀ i s, Measurable fun ω => (X ω).rows i s) :
    MeasurableSet {ω | CPass ε κ α F hi (X ω)} := by
  have hdw (a t : Config L) (l r : ℕ) : Measurable fun ω => dw (X ω).con a t l r :=
    (Finset.measurable_sum _ fun c _ => hc c _).sub (Finset.measurable_sum _ fun c _ => hc c _)
  have hsh (p : (shells F hi).Label) (t : Config L) :
      Measurable fun ω => shellRows F hi (X ω) p t := by
    simp only [shellRows, shell, coef_eq]
    exact (hb _ _).mul (coefWith_measurable _ _ _ _ _ measurable_inv hc _)
  refine measurableSet_setOfPred.mpr ?_
  unfold CPass
  refine Measurable.forall fun i => Measurable.forall fun t => Measurable.imp ?_ (Measurable.and ?_ ?_)
  · exact measurableSet_setOfPred.mp ((hb i.val t) (measurableSet_singleton 0).compl)
  · refine Measurable.forall fun l => Measurable.forall fun r =>
      Measurable.imp measurable_const (Measurable.imp measurable_const ?_)
    exact measurableSet_setOfPred.mp (measurableSet_le measurable_const (hdw _ _ _ _).abs)
  · refine Measurable.forall fun σ => ?_
    exact measurableSet_setOfPred.mp (measurableSet_le (hsh _ t).abs measurable_const)

/-- **The pass event is measurable.** -/
theorem cpassing_measurable (γ ε κ α : ℝ) (he : 0 < ε) (o : ℤ) (L N K : ℕ) :
    MeasurableSet {ω | cpassing γ ω o L N ε κ α K} := by
  induction K with
  | zero => simp [cpassing]
  | succ k ih =>
    have eq : {ω | cpassing γ ω o L N ε κ α (k+1)} = {ω | cpassing γ ω o L N ε κ α k} ∩
        {ω | CPass ε κ α (cfamily L N k) (cut (k+1)) (ssnap ε κ γ ω o L N k)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, cpassing]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [ssnap_agrees γ ω o L N he k h1]; exact h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [← ssnap_agrees γ ω o L N he k h1]; exact h2⟩
    rw [eq]
    have cont := ssnap_continuous ε κ γ o L N k
    exact ih.inter (cpass_measurable ε κ α _ _ _ (fun c s => (cont.1 c s).measurable)
      (fun i s => (cont.2 i s).measurable))

/-! ## The neighbourhood of a zero-transverse sample -/

theorem advanceWith_zero (F : CFamily L) (lo hi : ℕ) (pos : 1 ≤ lo) (h : Lower F.toFamily lo)
    (X : CState F N) (g : Rows (shells F hi))
    (za : ∀ Y s, X.atomRows Y s = 0) (zr : ∀ i s, X.rows i s = 0) :
    (advanceWith F lo hi pos h X g).bare = X.bare ∧
      (∀ Y s, (advanceWith F lo hi pos h X g).atomRows Y s = 0) ∧
      ∀ i s, (advanceWith F lo hi pos h X g).rows i s = 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · rintro (Y | i) s
    · exact za Y s
    · exact zr i.val s
  · rintro (i | ⟨j, c⟩) s
    · exact zr i.val s
    · change layerRows (shells F hi) F.toFamily g
        (fun i t => weight (accepted F.toFamily hi i) (j.val+1) * X.rows i t) (j.val+1) c s = 0
      rw [layerRows_eq_ordered]
      apply sum_eq_zero
      intro w _
      have rz (a : Config L) (l : List (Config L × (Config L → ℝ))) (t : Config L) :
          GraphRecursion.row a (fun _ => 0) l t = 0 := by
        induction l generalizing t with
        | nil => rfl
        | cons i l ih => simp [GraphRecursion.row, ih]
      rw [show X.rows c.val.1 = fun _ => 0 from funext (zr c.val.1), rz, mul_zero]

theorem ssnap_center (ε κ γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)
    (zero : ∀ j, transverse ω j = 0) (k : ℕ) :
    (ssnap ε κ γ ω o L N k).bare = bareEnergy ω o ∧
      (∀ Y s, (ssnap ε κ γ ω o L N k).atomRows Y s = 0) ∧
      ∀ i s, (ssnap ε κ γ ω o L N k).rows i s = 0 := by
  induction k with
  | zero => exact ⟨rfl, fun Y => Empty.elim Y, fun i _ => mul_eq_zero_of_right _ (zero (o+i.val))⟩
  | succ k ih =>
    have a := advanceWith_zero _ _ _ (cut_pos k) (clower L N k) (ssnap ε κ γ ω o L N k)
      (sshell ε κ (cfamily L N k) (cut (k+1)) (ssnap ε κ γ ω o L N k)) ih.2.1 ih.2.2
    exact ⟨a.1.trans ih.1, a.2.1, a.2.2⟩

/-- A label is short if its interval has at most three sites per unit of
degree. By `linear_reach` the rows of the other labels vanish identically. -/
def Short (F : CFamily L) (i : F.Label) : Prop := F.right i + 1 ≤ F.left i + 3 * F.degree i

theorem energy_of_atoms_zero {F : CFamily L} (X : CState F N)
    (za : ∀ Y s, X.atomRows Y s = 0) : energyOf X.con = X.bare := by
  funext s
  simp only [energyOf, Fintype.sum_option]
  change X.bare s + ∑ Y, X.atomRows Y s = _
  simp [za]

/-- **Neighbourhood lemma.** If at a sample `ω` the surrogate snapshot of
every rotation `k < K` passes the tests of its short principals strictly
(floors at every configuration, amplitudes at every row), then the pass event
holds on a neighbourhood of `ω`. -/
theorem cpassing_neighborhood_of (γ : ℝ) {ε κ α : ℝ} (he : 0 < ε) (ω : Disorder) (o : ℤ)
    (L N K : ℕ)
    (strict : ∀ k < K, ∀ i : Principal (cfamily L N k) (cut (k+1)),
      Short (cfamily L N k) i.val →
        (∀ s, ε ^ (κ * ((cfamily L N k).degree i.val : ℝ)) <
          |gap (energyOf (ssnap ε κ γ ω o L N k).con) ((cfamily L N k).flip i.val) s|) ∧
        ∀ t σ, |sshell ε κ (cfamily L N k) (cut (k+1)) (ssnap ε κ γ ω o L N k) ⟨i, σ⟩ t| <
          ε ^ (α * ((shells (cfamily L N k) (cut (k+1))).degree ⟨i, σ⟩ : ℝ))) :
    ∀ᶠ x in 𝓝 ω, cpassing γ x o L N ε κ α K := by
  induction K with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ K ih =>
    let F := cfamily L N K
    let hi := cut (K+1)
    let X := fun x => ssnap ε κ γ x o L N K
    have prev := ih (fun k hk => strict k (by omega))
    have cont := ssnap_continuous ε κ γ o L N K
    have hE (s : Config L) : Continuous fun x => energyOf (X x).con s :=
      continuous_finsetSum _ fun c _ => cont.1 c s
    have each (i : Principal F hi) (t : Config L) : ∀ᶠ x in 𝓝 ω, Short F i.val →
        (∀ s, ε ^ (κ * (F.degree i.val : ℝ)) < |gap (energyOf (X x).con) (F.flip i.val) s|) ∧
        ∀ σ, |sshell ε κ F hi (X x) ⟨i, σ⟩ t| <
          ε ^ (α * ((shells F hi).degree ⟨i, σ⟩ : ℝ)) := by
      by_cases sh : Short F i.val
      · have fl (s : Config L) : ∀ᶠ x in 𝓝 ω,
            ε ^ (κ * (F.degree i.val : ℝ)) < |gap (energyOf (X x).con) (F.flip i.val) s| := by
          have g : Continuous fun x => |gap (energyOf (X x).con) (F.flip i.val) s| :=
            ((hE s).sub (hE _)).abs
          have c0 : ε ^ (κ * (F.degree i.val : ℝ)) <
              |gap (energyOf (X ω).con) (F.flip i.val) s| :=
            (strict K (by omega) i sh).1 s
          exact g.continuousAt.tendsto.eventually (eventually_gt_nhds c0)
        have am (σ : ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val)) : ∀ᶠ x in 𝓝 ω,
            |sshell ε κ F hi (X x) ⟨i, σ⟩ t| < ε ^ (α * ((shells F hi).degree ⟨i, σ⟩ : ℝ)) := by
          have g : Continuous fun x => |sshell ε κ F hi (X x) ⟨i, σ⟩ t| :=
            ((cont.2 _ t).mul (coefWith_continuous _ _ _ _ _
              (GraphFloorResponse.floorInv_smooth _).continuous cont.1 _)).abs
          have c0 : |sshell ε κ F hi (X ω) ⟨i, σ⟩ t| <
              ε ^ (α * ((shells F hi).degree ⟨i, σ⟩ : ℝ)) :=
            (strict K (by omega) i sh).2 t σ
          exact g.continuousAt.tendsto.eventually (eventually_lt_nhds c0)
        filter_upwards [eventually_all.mpr fl, eventually_all.mpr am] with x h1 h2
        exact fun _ => ⟨h1, h2⟩
      · exact Eventually.of_forall fun _ h => (sh h).elim
    filter_upwards [prev, eventually_all.mpr fun i => eventually_all.mpr (each i)] with x hp hx
    refine ⟨hp, ?_⟩
    have ag : X x = csnapshot γ x o L N K := ssnap_agrees γ x o L N he K hp
    have hG := good γ x o L N K
    rw [← ag] at hG ⊢
    intro i t hn
    obtain ⟨h1, h2⟩ := hx i t (hG.span i.val ⟨t, hn⟩)
    have floor : ∀ l r, l ≤ F.left i.val → F.right i.val ≤ r →
        ε ^ (κ * (F.degree i.val : ℝ)) ≤ |dw (X x).con (F.flip i.val) t l r| :=
      fun l r _ _ => (h1 (reset l r t)).le
    refine ⟨floor, fun σ => ?_⟩
    rw [← sshell_eq he (X x) ⟨i, σ⟩ t fun _ => floor]
    exact (h2 σ).le

/-- Strict bare floors of the short principals, at every configuration, at a
zero-transverse sample give the pass event on a neighbourhood of that sample.
The amplitudes are automatic: all surrogate rows vanish at such a sample. -/
theorem cpassing_neighborhood (γ : ℝ) {ε κ α : ℝ} (he : 0 < ε) (ω : Disorder) (o : ℤ)
    (L N K : ℕ) (zero : ∀ j, transverse ω j = 0)
    (floors : ∀ k < K, ∀ i : Principal (cfamily L N k) (cut (k+1)),
      Short (cfamily L N k) i.val → ∀ s,
        ε ^ (κ * ((cfamily L N k).degree i.val : ℝ)) <
          |gap (bareEnergy ω o) ((cfamily L N k).flip i.val) s|) :
    ∀ᶠ x in 𝓝 ω, cpassing γ x o L N ε κ α K := by
  apply cpassing_neighborhood_of γ he ω o L N K
  intro k hk i sh
  have center := ssnap_center ε κ γ ω o L N zero k
  constructor
  · intro s
    rw [energy_of_atoms_zero _ center.2.1, center.1]
    exact floors k hk i sh s
  · intro t σ
    simp only [sshell, center.2.2, zero_mul, abs_zero]
    exact Real.rpow_pos_of_pos he _

/-! ## Positive probability under the uniform law -/

/-- The centre samples: binary-spaced longitudinal fields `q·2^((z-o) mod Q)`,
transverse stream `T`, zero bonds. -/
def binSample (q : ℝ) (Q : ℕ) (o : ℤ) (T : Stream) : Disorder :=
  (fun z => q*((2:ℕ)^((z-o).toNat%Q) : ℕ), T, 0)

theorem binSample_inside {Q : ℕ} (Qpos : 0 < Q) (o : ℤ) (T : Stream) (j : ℤ) :
    (binSample (1/(2:ℝ)^Q) Q o T).1 j ∈ Set.Ioo (-1) 1 := by
  change _ < (1/(2:ℝ)^Q)*((2:ℕ)^((j-o).toNat%Q) : ℕ) ∧
    (1/(2:ℝ)^Q)*((2:ℕ)^((j-o).toNat%Q) : ℕ) < _
  push_cast
  constructor
  · have : 0 < (1/(2:ℝ)^Q) * (2:ℝ)^((j-o).toNat%Q) := by positivity
    linarith
  · rw [one_div, mul_comm, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (Nat.mod_lt _ Qpos)

/-- At a centre sample the bare gap of a short principal of a rotation
`k < K` is at least `q = 2^(-3·cut K)` at every configuration. -/
theorem short_gap {K k : ℕ} (hk : k < K) (o : ℤ) (L N : ℕ) (T : Stream)
    (i : Principal (cfamily L N k) (cut (k+1))) (sh : Short (cfamily L N k) i.val)
    (s : Config L) :
    1/(2:ℝ)^(3 * cut K) ≤
      |gap (bareEnergy (binSample (1/(2:ℝ)^(3 * cut K)) (3 * cut K) o T) o)
        ((cfamily L N k).flip i.val) s| := by
  let Q := 3 * cut K
  let q : ℝ := 1/(2:ℝ)^Q
  let F := cfamily L N k
  have qpos : 0 < q := by positivity
  let ω' : Disorder := (fun z => q*((2:ℕ)^(z.toNat%Q) : ℕ), 0, 0)
  have shift : bareEnergy (binSample q Q o T) o = bareEnergy (L := L) ω' 0 := by
    funext s
    simp [bareEnergy, field, bond, binSample, ω']
  have upper : F.degree i.val < cut K :=
    lt_of_lt_of_le i.property.1 (monotone_nat_of_le_succ cut_mono hk)
  have hG := good 0 (binSample q Q o T) o L N k
  change q ≤ |gap (bareEnergy (binSample q Q o T) o) (F.flip i.val) s|
  rw [shift]
  refine binary_gap Q q qpos ω' (fun j => by simp [ω', field]) (fun _ => rfl)
    (F.flip i.val) s i.property.2 ?_
  intro u hu v hv
  have mu : F.left i.val ≤ u.val ∧ u.val ≤ F.right i.val :=
    mem_seg.mp (hG.buffer i.val (sub_pad _ 1 hu))
  have mv : F.left i.val ≤ v.val ∧ v.val ≤ F.right i.val :=
    mem_seg.mp (hG.buffer i.val (sub_pad _ 1 hv))
  have : F.right i.val + 1 ≤ F.left i.val + 3 * F.degree i.val := sh
  omega

/-- Below `q^(1/κ)` every floor `ε^(κ·d)` with `d ≥ 1` is below `q`. -/
theorem floor_small {q κ ε : ℝ} (qpos : 0 < q) (qle : q ≤ 1) (hκ : 0 < κ) (he : 0 < ε)
    (small : ε < q ^ (1/κ)) {d : ℕ} (hd : 1 ≤ d) : ε ^ (κ * (d : ℝ)) < q := by
  have εle : ε ≤ 1 := small.le.trans (Real.rpow_le_one qpos.le qle (by positivity))
  have εκ : ε ^ κ < q := by
    have := Real.rpow_lt_rpow he.le small hκ
    rwa [← Real.rpow_mul qpos.le, one_div, inv_mul_cancel₀ hκ.ne', Real.rpow_one] at this
  have dpos : (1:ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_ge he εle (by nlinarith)) εκ

/-- **Positive probability of the connector-graded pass event.** For every
number of rotations `K`, every floor exponent `κ > 0` and every amplitude
exponent `α` there is one threshold `ε₀ = 2^(-3·cut K/κ)` (depending only on
`K` and `κ`) for all couplings, box origins, volumes and working orders. -/
theorem uniformLaw_cpassing_pos (K : ℕ) {κ : ℝ} (hκ : 0 < κ) (α : ℝ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (γ : ℝ) (o : ℤ) (L N : ℕ),
      0 < law uniformLaw {ω | cpassing γ ω o L N ε κ α K} := by
  let Q := 3 * cut K
  have Qpos : 0 < Q := by have := cut_pos K; omega
  let q : ℝ := 1/(2:ℝ)^Q
  have qpos : 0 < q := by positivity
  have qle : q ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  refine ⟨q ^ (1/κ), Real.rpow_pos_of_pos qpos _, ?_⟩
  intro ε he small γ o L N
  let ω := binSample q Q o 0
  apply neighborhood_pos ω (binSample_inside Qpos o 0)
    (fun _ => by change (0:ℝ) ∈ _; constructor <;> norm_num)
    (fun _ => by change (0:ℝ) ∈ _; constructor <;> norm_num)
  exact cpassing_neighborhood γ he ω o L N K (fun _ => rfl) fun k hk i sh s =>
    (floor_small qpos qle hκ he small ((cut_pos k).trans (clower L N k i.val))).trans_le
      (short_gap hk o L N 0 i sh s)

/-! ## Rows that are actually tested -/

theorem cut_one : cut 1 = 2 := first_cuts.2.1

/-- **Non-vacuity at rotation one.** For `γ ≠ 0` and `L ≥ 1` the event that
the first rotation passes *and* some generator row is nonzero (so that the
floor and amplitude tests are actually evaluated) has positive probability,
below a threshold depending only on `κ`. The centre is a sample with constant
nonzero transverse field `c`, chosen small depending on `ε, α, γ, L`. -/
theorem uniformLaw_cpassing_live {κ : ℝ} (hκ : 0 < κ) (α : ℝ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (γ : ℝ), γ ≠ 0 → ∀ (o : ℤ) (L N : ℕ), 0 < L →
      0 < law uniformLaw {ω | cpassing γ ω o L N ε κ α 1 ∧
        ∃ (i : Principal (cfamily L N 0) (cut 1)) (t : Config L),
          (csnapshot γ ω o L N 0).rows i.val t ≠ 0} := by
  let Q := 3 * cut 1
  have Qpos : 0 < Q := by have := cut_pos 1; omega
  let q : ℝ := 1/(2:ℝ)^Q
  have qpos : 0 < q := by positivity
  have qle : q ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  refine ⟨q ^ (1/κ), Real.rpow_pos_of_pos qpos _, ?_⟩
  intro ε he small γ hγ o L N hL
  let F := cfamily L N 0
  let hi := cut 1
  let ω₀ := binSample q Q o 0
  -- the shell coefficients at the centre do not depend on the transverse field
  let A : (shells F hi).Label → Config L → ℝ := fun p t =>
    coefWith (GraphFloorResponse.floorInv (ε ^ (κ * (F.degree p.1.val : ℝ))))
      (cinitial γ ω₀ o L N).con (F.flip p.1.val) (F.left p.1.val) (F.right p.1.val) t p.2
  let B : (shells F hi).Label → ℝ := fun p => ε ^ (α * ((shells F hi).degree p : ℝ))
  have ev : ∀ᶠ c in 𝓝 (0:ℝ), ∀ p t, |γ * c * A p t| < B p := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun t => ?_
    have g : Continuous fun c : ℝ => |γ * c * A p t| :=
      ((continuous_const.mul continuous_id).mul continuous_const).abs
    have c0 : |γ * 0 * A p t| < B p := by
      simp only [mul_zero, zero_mul, abs_zero]
      exact Real.rpow_pos_of_pos he _
    exact g.continuousAt.tendsto.eventually (eventually_lt_nhds c0)
  have ev2 : ∀ᶠ c in 𝓝[>] (0:ℝ), ((∀ p t, |γ * c * A p t| < B p) ∧ c ∈ Set.Ioo (-1) 1) ∧
      c ∈ Set.Ioi 0 :=
    ((ev.and (Ioo_mem_nhds (by norm_num) (by norm_num))).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨c, ⟨amp, hc1⟩, hc0⟩ := ev2.exists
  let ω := binSample q Q o fun _ => c
  have hcon : (cinitial γ ω o L N).con = (cinitial γ ω₀ o L N).con := rfl
  apply neighborhood_pos ω (binSample_inside Qpos o _) (fun _ => hc1)
    (fun _ => by change (0:ℝ) ∈ _; constructor <;> norm_num)
  have pass := cpassing_neighborhood_of γ (α := α) he ω o L N 1 (by
    intro k hk i sh
    obtain rfl : k = 0 := by omega
    constructor
    · intro s
      rw [energy_of_atoms_zero _ (fun Y => Empty.elim Y)]
      exact (floor_small qpos qle hκ he small ((cut_pos 0).trans (clower L N 0 i.val))).trans_le
        (short_gap (K := 1) (by omega) o L N _ i sh s)
    · intro t σ
      have := amp ⟨i, σ⟩ t
      change |γ * c * coefWith _ (cinitial γ ω o L N).con _ _ _ t σ| < _
      rw [hcon]
      exact this)
  let i0 : Principal F hi := ⟨⟨0, hL⟩, by
    refine ⟨?_, ?_⟩
    · change 1 < cut 1
      rw [cut_one]
      omega
    · intro h
      have := congrFun h ⟨0, hL⟩
      simp [F, cfamily, cinitialFamily, bareFamily] at this⟩
  have live : ∀ᶠ x in 𝓝 ω, transverse x (o + ((i0.val : Fin L).val : ℤ)) ≠ 0 := by
    have g : Continuous fun x : Disorder => transverse x (o + ((i0.val : Fin L).val : ℤ)) :=
      (continuous_apply _).comp (continuous_fst.comp continuous_snd)
    exact g.continuousAt.eventually_ne (show c ≠ 0 from hc0.ne')
  filter_upwards [pass, live] with x h1 h2
  exact ⟨h1, i0, 0, mul_ne_zero hγ h2⟩

end ImbrieModel.GraphRotation.ConnectorGraded.Positive
