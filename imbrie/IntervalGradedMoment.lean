import imbrie.IntervalGradedReach
import imbrie.GraphPhysicalMoment

/-! # Rectangle law and joint inverse-gap moment on the interval-graded pass event

The probabilistic half of E2 is stated here for an arbitrary stage-indexed
extended energy `En` that agrees with a physical energy on an event. The
inputs are measurability, smoothness along joint pivot fibers, agreement on
the event, and the column bound (V) of the tree-subtracted remainder,
packaged as `ColumnV`. The old run satisfies `ColumnV` by
`physical_jacobian_column` (`old_columnV`). For the interval-graded run this
file proves measurability, smoothness and agreement, and so reduces the
rectangle law and the joint moment on `IntervalGraded.passing` to `ColumnV`
for its extended energies.
-/

noncomputable section
open MBL Finset Matrix MeasureTheory BoundedMBL.Interaction BoundedMBL.DressedWindowMoment
open scoped ENNReal
namespace ImbrieModel.GraphRotation.IntervalGraded.Moment
open GraphPivotReservation GraphReadWindowColumn GraphTreeJacobian Multiscale Multiscale.JointWindow

variable {L n : ℕ}

section Generic

/-- Nonlinear part of the selected installed gap sums for any stage-indexed
energy, after the tree subtraction, on a joint pivot fiber. -/
def remainder (En : Disorder → ℕ → Config L → ℝ) (S : Finset ℤ) (ω : Disorder) (o : ℤ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (x : S → ℝ) : S → ℝ :=
  let Ω := replacePivots S ω x
  treeMatrix J *ᵥ fun u => stepGap (fun s => En Ω (stage u) s - bareEnergy Ω o s) sites rows (J u)

/-- Condition (V) for a stage-indexed extended energy: on every joint pivot fiber
of a seeded sample, every good pivot has tree-subtracted column sum at most `η`. -/
def ColumnV (En : Disorder → ℕ → Config L → ℝ) (γ ε : ℝ) (o : ℤ) (K : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (good : Finset ℤ) (η : ℝ) : Prop :=
  ∀ (S : Finset ℤ) (J : S → Finset (Fin n)) (stage : S → ℕ),
    (∀ u, stage u ≤ K) → (∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) →
    Function.Injective J → (∀ u v, J u ⊂ J v → stage u ≤ stage v) →
    ∀ ω : Disorder, (∀ i : Fin L, |γ * transverse ω (o+i.val)| ≤ ε^19) →
    ∀ (x : S → ℝ) (e : S), e.val ∈ good →
      ∑ w, |fderiv ℝ (remainder En S ω o sites rows J stage) x (Pi.single e 1) w| ≤ η

private theorem bare_stepGap (S : Finset ℤ) (ω : Disorder) (o : ℤ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (piv : S → Fin n)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (once : ∀ e : S, mult (fun j => o+(sites j).val) e.val = 1)
    (x : S → ℝ) (I : Finset (Fin n)) :
    stepGap (bareEnergy (replacePivots S ω x) o) sites rows I =
      stepGap (bareEnergy (replacePivots S ω 0) o) sites rows I +
      ∑ e : S, if piv e ∈ I then 2 * (-spinSign (rows (piv e) (sites (piv e)))) * x e else 0 := by
  classical
  let v := fun j => o+((sites j).val : ℤ)
  let a := fun e : S => 2 * (-spinSign (rows (piv e) (sites (piv e)))) * x e
  let B := fun (y : S → ℝ) (j : Fin n) => bareEnergy (replacePivots S ω y) o (flip (rows j) (sites j)) -
    bareEnergy (replacePivots S ω y) o (rows j)
  have unique (j : Fin n) (e : S) (h : v j = e.val) : piv e = j :=
    Finset.card_le_one.mp (once e).le _ (mem_filter.mpr ⟨mem_univ _,address e⟩)
      _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have delta (j : Fin n) : B x j - B 0 j = ∑ e : S, if piv e = j then a e else 0 := by
    have formula (y : S → ℝ) : B y j = -(2 * spinSign (rows j (sites j)) *
        (field (replacePivots S ω y) (v j) +
          bond ω (v j - 1) * leftSpin (rows j) (sites j).castSucc +
          bond ω (v j) * rightSpin (rows j) (sites j).succ)) := by
      exact (neg_sub _ _).symm.trans (congrArg Neg.neg
        (bareEnergy_flip_sub (replacePivots S ω y) o (rows j) (sites j)))
    rw [formula, formula]
    by_cases mem : v j ∈ S
    · let e : S := ⟨v j,mem⟩
      have eq := unique j e rfl
      rw [sum_eq_single e]
      · simp only [eq,↓reduceIte,field,replacePivots,Function.updateFinset,mem,↓reduceDIte,
          Pi.zero_apply,a]
        ring
      · intro b _ ne
        have diff : piv b ≠ j := fun h => ne (Subtype.ext ((address b).symm.trans (congrArg v h)))
        simp [diff]
      · simp
    · have absent (e : S) : piv e ≠ j := fun eq => mem ((congrArg v eq).symm.trans (address e) ▸ e.property)
      simp [absent,field,replacePivots,Function.updateFinset,mem]
  change (∑ j ∈ I, B x j) = (∑ j ∈ I, B 0 j) + ∑ e : S, if piv e ∈ I then a e else 0
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  simp_rw [delta]
  rw [sum_comm]
  simp

/-- After the tree subtraction the bare part of the selected gap sums is
diagonal and affine in the pivot fields, for any stage-indexed energy. -/
theorem transformed_gap (En : Disorder → ℕ → Config L → ℝ) (S : Finset ℤ) (ω : Disorder)
    (o : ℤ) (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (piv : S → Fin n)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) (inj : Function.Injective J)
    (owns : ∀ e, piv e ∈ J e) (priv : ∀ e w, J w ⊂ J e → piv e ∉ J w)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (once : ∀ e : S, mult (fun j => o+(sites j).val) e.val = 1) (x : S → ℝ) :
    let Ω := replacePivots S ω x
    let base := treeMatrix J *ᵥ fun u => stepGap (bareEnergy (replacePivots S ω 0) o) sites rows (J u)
    treeMatrix J *ᵥ (fun u => stepGap (En Ω (stage u)) sites rows (J u)) = fun e =>
      2 * (-spinSign (rows (piv e) (sites (piv e)))) * x e +
        (base e + remainder En S ω o sites rows J stage x e) := by
  intro Ω base
  let bare := bareEnergy Ω o (L := L)
  let val := fun e => 2 * (-spinSign (rows (piv e) (sites (piv e)))) * x e
  have split : (fun u => stepGap (En Ω (stage u)) sites rows (J u)) =
      (fun u => stepGap bare sites rows (J u)) +
        fun u => stepGap (fun s => En Ω (stage u) s - bare s) sites rows (J u) := by
    funext u
    simp only [Pi.add_apply,stepGap,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have leading : (fun u => stepGap bare sites rows (J u)) =
      (fun u => stepGap (bareEnergy (replacePivots S ω 0) o) sites rows (J u)) +
      fun u => ∑ e : S, if piv e ∈ J u then val e else 0 :=
    funext fun u => bare_stepGap S ω o sites rows piv address once x (J u)
  rw [split,leading,mulVec_add,mulVec_add]
  funext e
  simp only [Pi.add_apply,treeMatrix_bare_diagonal lam inj piv owns priv val]
  exact (add_assoc (base e) (val e) _).trans (add_left_comm _ _ _)

theorem remainder_smooth (En : Disorder → ℕ → Config L → ℝ)
    (smooth : ∀ (S : Finset ℤ) (ω : Disorder) k s,
      ContDiff ℝ 1 (fun x : S → ℝ => En (replacePivots S ω x) k s))
    (S : Finset ℤ) (ω : Disorder) (o : ℤ) (sites : Fin n → Fin L) (rows : Fin n → Config L)
    (J : S → Finset (Fin n)) (stage : S → ℕ) :
    ContDiff ℝ 1 (remainder En S ω o sites rows J stage) := by
  classical
  have bare (s : Config L) : ContDiff ℝ 1 (fun x : S → ℝ => bareEnergy (replacePivots S ω x) o s) := by
    change ContDiff ℝ 1 (fun x : S → ℝ =>
      (∑ i : Fin L, (replacePivots S ω x).1 (o+i.val) * spinSign (s i)) +
        ∑ j : Fin (L+1), bond ω (o+j.val-1) * leftSpin s j * rightSpin s j)
    refine (ContDiff.sum (fun i _ => ?_)).add contDiff_const
    apply ContDiff.mul _ contDiff_const
    by_cases h : o+(i.val:ℤ) ∈ S
    · simpa only [replacePivots,Function.updateFinset,h,↓reduceDIte] using
        (contDiff_apply ℝ (fun _ : S => ℝ) ⟨_,h⟩ (n := 1))
    · simp only [replacePivots,Function.updateFinset,h,↓reduceDIte]
      exact contDiff_const
  have sh (k : ℕ) (s : Config L) :=
    (smooth S ω k s).sub (bare s)
  apply contDiff_pi.mpr
  intro w
  apply ContDiff.sum
  intro u _
  exact contDiff_const.mul (ContDiff.sum (fun j _ => (sh (stage u) (flip (rows j) (sites j))).sub
    (sh (stage u) (rows j))))

/-- Rectangle law for the selected installed gap sums of any run with a
measurable smooth extension satisfying (V) and agreeing on the event. -/
theorem law_rectangle (P : DisorderLaw) (S : Finset ℤ) (En Eph : Disorder → ℕ → Config L → ℝ)
    (Ev : Set Disorder) (γ ε : ℝ) (o : ℤ) (K : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (piv : S → Fin n)
    (stages : ∀ u, stage u ≤ K)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) (inj : Function.Injective J)
    (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (owns : ∀ e, piv e ∈ J e) (priv : ∀ e w, J w ⊂ J e → piv e ∉ J w)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (good : Finset ℤ) (usable : ∀ e : S, e.val ∈ good)
    (once : ∀ e : S, e.val ∈ onceVisited (fun j => o+(sites j).val))
    (mE : ∀ k s, Measurable fun ω => En ω k s)
    (smooth : ∀ (S : Finset ℤ) (ω : Disorder) k s,
      ContDiff ℝ 1 (fun x : S → ℝ => En (replacePivots S ω x) k s))
    (agree : ∀ ω ∈ Ev, ∀ k ≤ K, Eph ω k = En ω k)
    {η : ℝ} (η0 : 0 ≤ η) (η2 : η < 2) (col : ColumnV En γ ε o K sites rows good η)
    (coupling : |γ| ≤ ε^19) (c rad : S → ℝ) (hr : ∀ u, 0 ≤ rad u) :
    law P {ω | ω ∈ Ev ∧ ∀ u, |stepGap (Eph ω (stage u)) sites rows (J u) - c u| ≤ rad u} ≤
      ∏ u : S, ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (rad u/(2-η))) := by
  classical
  let gaps := fun (ω : Disorder) (u : S) => stepGap (En (clipTransverse ω) (stage u)) sites rows (J u)
  let G : Set Disorder := {ω | ∀ u, |gaps ω u - c u| ≤ rad u}
  have mG : MeasurableSet G := by
    dsimp only [G]
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro u
    apply measurableSet_le _ measurable_const
    apply Measurable.abs
    apply Measurable.sub _ measurable_const
    apply Finset.measurable_fun_sum
    intro j _
    exact ((mE _ _).comp clipTransverse_measurable).sub ((mE _ _).comp clipTransverse_measurable)
  have incl : law P {ω | ω ∈ Ev ∧ ∀ u,
      |stepGap (Eph ω (stage u)) sites rows (J u) - c u| ≤ rad u} ≤ law P G := by
    apply measure_mono_ae
    filter_upwards [clipTransverse_ae P] with ω clip h
    intro u
    change |stepGap (En (clipTransverse ω) (stage u)) sites rows (J u) - c u| ≤ rad u
    rw [clip, ← agree ω h.1 _ (stages u)]
    exact h.2 u
  let base := fun ω => treeMatrix J *ᵥ fun u =>
    stepGap (bareEnergy (replacePivots S (clipTransverse ω) 0) o) sites rows (J u)
  let R := fun ω => remainder En S (clipTransverse ω) o sites rows J stage
  have seed (ω : Disorder) (i : Fin L) : |γ * transverse (clipTransverse ω) (o+i.val)| ≤ ε^19 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (clipTransverse_bound ..)).trans coupling
  apply incl.trans
  apply law_column_budget_rectangle P S G mG (fun _ => treeMatrix J)
    (fun ω x => gaps (replacePivots S ω x)) (fun ω x => base ω + R ω x)
    (fun ω x => fderiv ℝ (R ω) x) (fun _ e => -spinSign (rows (piv e) (sites (piv e))))
    c rad hr η0 η2
  · intro ω
    simp [treeMatrix_det_eq_one]
  · intro ω e
    by_cases h : rows (piv e) (sites (piv e)) = 0 <;> simp [spinSign,h]
  · intro ω x
    exact transformed_gap En S (clipTransverse ω) o sites rows J stage piv lam inj
      owns priv address (fun e => (mem_filter.mp (once e)).2) x
  · intro ω x
    exact (((remainder_smooth En smooth S (clipTransverse ω) o sites rows J stage).differentiable
      (by norm_num) x).hasFDerivAt).const_add (base ω)
  · intro ω x e
    exact col S J stage stages lam inj nested _ (seed ω) x e (usable e)
  · exact fun _ _ h => h

/-- Joint inverse-gap fractional moment for any run as in `law_rectangle`.
Every subfamily of the pivots inherits the rectangle bound at scale one. -/
theorem law_moment (P : DisorderLaw) (S : Finset ℤ) (En Eph : Disorder → ℕ → Config L → ℝ)
    (Ev : Set Disorder) (mEv : MeasurableSet Ev) (γ ε : ℝ) (o : ℤ) (K : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (piv : S → Fin n)
    (stages : ∀ u, stage u ≤ K)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) (inj : Function.Injective J)
    (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (owns : ∀ e, piv e ∈ J e) (priv : ∀ e w, J w ⊂ J e → piv e ∉ J w)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (good : Finset ℤ) (usable : ∀ e : S, e.val ∈ good)
    (once : ∀ e : S, e.val ∈ onceVisited (fun j => o+(sites j).val))
    (mE : ∀ k s, Measurable fun ω => En ω k s)
    (smooth : ∀ (S : Finset ℤ) (ω : Disorder) k s,
      ContDiff ℝ 1 (fun x : S → ℝ => En (replacePivots S ω x) k s))
    (agree : ∀ ω ∈ Ev, ∀ k ≤ K, Eph ω k = En ω k)
    {η : ℝ} (η0 : 0 ≤ η) (η2 : η < 2) (col : ColumnV En γ ε o K sites rows good η)
    (coupling : |γ| ≤ ε^19) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∫⁻ ω in Ev, ∏ u : S, ENNReal.ofReal
      ((|stepGap (Eph ω (stage u)) sites rows (J u)|⁻¹) ^ p) ∂law P) ≤
      (cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) p) ^ S.card := by
  classical
  let gaps := fun (u : S) (ω : Disorder) => stepGap (En ω (stage u)) sites rows (J u)
  have mg (u : S) : Measurable (gaps u) :=
    Finset.measurable_fun_sum _ fun j _ => (mE _ _).sub (mE _ _)
  have rect : RectangleBound (law P) gaps Ev 1
      ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) Finset.univ := by
    intro T _ rad
    by_cases neg : ∃ i ∈ T, rad i < 0
    · obtain ⟨i,hi,lt⟩ := neg
      have empty : Ev ∩ {ω | ∀ i ∈ T, |gaps i ω| ≤ rad i} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => absurd ((abs_nonneg _).trans (h.2 i hi)) (not_le.mpr lt)
      rw [empty, measure_empty]
      exact zero_le
    push Not at neg
    let S' : Finset ℤ := T.map (Function.Embedding.subtype _)
    have memS (e : S') : e.val ∈ S := by
      obtain ⟨x,_,hx⟩ := Finset.mem_map.mp e.property
      exact hx ▸ x.property
    let ι : S' → S := fun e => ⟨e.val, memS e⟩
    have ιmem (e : S') : ι e ∈ T := by
      obtain ⟨x,hx,hxe⟩ := Finset.mem_map.mp e.property
      have : x = ι e := Subtype.ext hxe
      exact this ▸ hx
    have ιinj : Function.Injective ι := fun a b h =>
      Subtype.ext (congrArg Subtype.val h :)
    have col' : ColumnV En γ ε o K sites rows good η := col
    have bound := law_rectangle P S' En Eph Ev γ ε o K sites rows (J ∘ ι) (stage ∘ ι) (piv ∘ ι)
      (fun u => stages _) (fun u w => lam _ _) (inj.comp ιinj) (fun u w => nested _ _)
      (fun e => owns _) (fun e w => priv _ _) (fun e => address _) good (fun e => usable (ι e))
      (fun e => once (ι e)) mE smooth agree η0 η2 col' coupling 0 (rad ∘ ι)
      (fun u => neg _ (ιmem u))
    refine le_trans (measure_mono ?_) (bound.trans_eq ?_)
    · rintro ω ⟨hF,hw⟩
      refine ⟨hF, fun u => ?_⟩
      simp only [Function.comp_apply, Pi.zero_apply, sub_zero]
      rw [agree ω hF _ (stages _)]
      exact hw _ (ιmem u)
    · rw [one_mul]
      refine Finset.prod_bij (fun u _ => ι u) (fun u _ => ιmem u)
        (fun a _ b _ h => ιinj h) ?_ ?_
      · intro b hb
        refine ⟨⟨b.val, Finset.mem_map.mpr ⟨b,hb,rfl⟩⟩, Finset.mem_univ _, rfl⟩
      · intro u _
        simp only [Function.comp_apply]
        rw [mul_assoc (2*(P.densityBound : ℝ≥0∞)), ← ENNReal.ofReal_mul
          (by have := sub_pos.mpr η2; positivity), one_div_mul_eq_div]
  have moment := law_tree_moment_of_hereditary_rectangles P gaps mg Finset.univ Ev η2 hp0 hp1 rect
  rw [Finset.card_univ, Fintype.card_coe] at moment
  refine le_trans (le_of_eq ?_) moment
  refine setLIntegral_congr_fun mEv fun ω hω => ?_
  exact Finset.prod_congr rfl fun u _ => by rw [agree ω hω _ (stages u)]

/-- The old run satisfies (V) with the constants of `physical_jacobian_column`. -/
theorem old_columnV (γ ε : ℝ) (o : ℤ) (N K : ℕ) (sites : Fin n → Fin L) (rows : Fin n → Config L)
    (he : 0 < ε) (small : ε ≤ 1) :
    let t := 22*countBase*ε^17
    let r := 1568*t
    let v := fun j => o+(sites j).val
    r < 1/100 →
    ColumnV (fun ω k => (GraphRotation.snapshot γ ω o L N (extended ε) k).energy) γ ε o K sites rows
      (onceVisited v \ overloadedWith v (kernel (cut K) (fun m => 24*m^5) t) (r/(1-r)) 32)
      (198*(r/(1-r))) := by
  intro t r v room S J stage stages lam inj nested ω seed x e good
  exact (physical_jacobian_column S γ ε ω o N K sites rows J stage stages lam inj nested
    he small seed x e room good).2.1

end Generic

section Run

variable (γ : ℝ) (o : ℤ)

theorem passing_before (ε : ℝ) (ω : Disorder) (L N : ℕ) {k K : ℕ} (le : k ≤ K) :
    passing γ ω o L N ε K → passing γ ω o L N ε k := by
  induction K with
  | zero => simp [Nat.eq_zero_of_le_zero le]
  | succ K ih =>
    rcases le.eq_or_lt with rfl|lt
    · exact id
    · exact fun h => ih (by omega) h.1

/-- Extended and physical interval-graded snapshots agree on the run's own
nonzero-row pass event. -/
theorem snapshot_agrees {ε : ℝ} (he : 0 < ε) (ω : Disorder) (L N k : ℕ)
    (pass : passing γ ω o L N ε k) :
    snapshot γ ω o L N (extended ε) k = snapshot γ ω o L N physical k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [snapshot]
    rw [ih pass.1]
    unfold advance
    rw [gen_agrees_nonzero he _ _ _ _ pass.2]

/-- Continuity in all three disorder streams of the extended energy and of
every row of the interval-graded run. -/
theorem snapshot_continuous (ε : ℝ) (L N k : ℕ) :
    let X := fun ω => snapshot γ ω o L N (extended ε) k
    (∀ s, Continuous (fun ω => (X ω).energy s)) ∧
      ∀ i s, Continuous (fun ω => (X ω).rows i s) := by
  classical
  induction k with
  | zero =>
    constructor
    · intro s
      change Continuous (fun ω => bareEnergy ω o s)
      unfold bareEnergy field bond
      fun_prop
    · intro i _
      change Continuous (fun ω => γ * transverse ω (o+i.val))
      unfold transverse
      fun_prop
  | succ k ih =>
    let F := (family L N k).toFamily
    let hi := cut (k+1)
    let X := fun ω => snapshot γ ω o L N (extended ε) k
    let g := fun ω => genRows F hi (extended ε) (X ω).energy (X ω).rows
    have hg (i : (generators F hi).Label) (s : Config L) : Continuous (fun ω => g ω i s) :=
      (GraphFloorResponse.cap_smooth _).continuous.comp ((ih.2 i.val s).mul
        ((GraphFloorResponse.floorInv_smooth _).continuous.comp
          ((ih.1 s).sub (ih.1 (s+F.flip i.val)))))
    constructor
    · intro s
      apply (ih.1 s).add
      apply continuous_finsetSum _
      intro i _
      change Continuous (fun ω => if installed F hi i then (X ω).rows i s else 0)
      split_ifs
      · exact ih.2 i s
      · exact continuous_const
    · rintro (i | ⟨j,c⟩) s
      · exact ih.2 i.val s
      · change Continuous (fun ω => layerRows (generators F hi) F (g ω)
          (fun i t => weight (accepted F hi i) (j.val+1) * (X ω).rows i t) (j.val+1) c s)
        simp_rw [layerRows_eq_ordered]
        apply continuous_finsetSum _
        intro w _
        exact continuous_const.mul (row_continuous _ _ hg _ _ (ih.2 c.val.1) _ s)

theorem snapshot_measurable (ε : ℝ) (L N k : ℕ) :
    let X := fun ω => snapshot γ ω o L N (extended ε) k
    (∀ s, Measurable (fun ω => (X ω).energy s)) ∧
      ∀ i s, Measurable (fun ω => (X ω).rows i s) := by
  obtain ⟨E,b⟩ := snapshot_continuous γ o ε L N k
  exact ⟨fun s => (E s).measurable,fun i s => (b i s).measurable⟩

/-- E2a, target 1: the interval-graded pass event is measurable. -/
theorem passing_measurable (ε : ℝ) (he : 0 < ε) (L N K : ℕ) :
    MeasurableSet {ω | passing γ ω o L N ε K} := by
  induction K with
  | zero => simp [passing]
  | succ k ih =>
    have eq : {ω | passing γ ω o L N ε (k+1)} = {ω | passing γ ω o L N ε k} ∩
        {ω | let X := snapshot γ ω o L N (extended ε) k
          PassNonzero ε (family L N k).toFamily (cut (k+1)) X.energy X.rows} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, passing]
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨h1, by rw [snapshot_agrees γ o he ω L N k h1]; exact h2⟩
      · rintro ⟨h1,h2⟩
        exact ⟨h1, by rw [← snapshot_agrees γ o he ω L N k h1]; exact h2⟩
    rw [eq]
    exact ih.inter (passNonzero_measurable ε _ _ _ _ (snapshot_measurable γ o ε L N k).1
      (snapshot_measurable γ o ε L N k).2)

section Smooth

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem row_contDiff {ι : Type*} (mask : ι → Config L)
    (g : ι → Config L → V → ℝ) (hg : ∀ i s, ContDiff ℝ 1 (g i s))
    (a : Config L) (B : Config L → V → ℝ) (hB : ∀ s, ContDiff ℝ 1 (B s))
    (l : List ι) (s : Config L) :
    ContDiff ℝ 1 (fun x => GraphRecursion.row a (fun t => B t x)
      (l.map fun i => (mask i, fun t => g i t x)) s) := by
  induction l generalizing s with
  | nil => exact hB s
  | cons i l ih =>
    simp only [List.map_cons, GraphRecursion.row, GraphRecursion.out, List.map_map,
      Function.comp_def]
    exact ((hg i s).mul (ih _)).sub ((ih s).mul (hg i _))

/-- Joint differentiability of the extended interval-graded run along any
smooth parametrization of the box's longitudinal fields. -/
theorem snapshot_contDiff (ε : ℝ) (ω : Disorder) (L N : ℕ) (fields : V → ℤ → ℝ)
    (smooth : ∀ i : Fin L, ContDiff ℝ 1 (fun x => fields x (o+i.val))) (k : ℕ) :
    let X := fun x => snapshot γ (fields x, ω.2) o L N (extended ε) k
    (∀ s, ContDiff ℝ 1 (fun x => (X x).energy s)) ∧
      ∀ i s, ContDiff ℝ 1 (fun x => (X x).rows i s) := by
  classical
  induction k with
  | zero =>
    constructor
    · intro s
      change ContDiff ℝ 1 (fun x => (∑ i : Fin L, fields x (o+i.val) * spinSign (s i)) +
        ∑ j : Fin (L+1), bond ω (o+j.val-1) * leftSpin s j * rightSpin s j)
      exact (ContDiff.sum (fun i _ => (smooth i).mul contDiff_const)).add contDiff_const
    · intro i _
      change ContDiff ℝ 1 (fun _ : V => γ * transverse ω (o+i.val))
      exact contDiff_const
  | succ k ih =>
    let F := (family L N k).toFamily
    let hi := cut (k+1)
    let X := fun x => snapshot γ (fields x, ω.2) o L N (extended ε) k
    let g := fun x => genRows F hi (extended ε) (X x).energy (X x).rows
    have hg (i : (generators F hi).Label) (s : Config L) :
        ContDiff ℝ 1 (fun x => g x i s) :=
      (GraphFloorResponse.cap_smooth _).comp ((ih.2 i.val s).mul
        ((GraphFloorResponse.floorInv_smooth _).comp ((ih.1 s).sub (ih.1 (s+F.flip i.val)))))
    constructor
    · intro s
      apply (ih.1 s).add
      apply ContDiff.sum
      intro i _
      change ContDiff ℝ 1 (fun x => if installed F hi i then (X x).rows i s else 0)
      by_cases h : installed F hi i
      · simpa only [h, ↓reduceIte] using ih.2 i s
      · simp only [h, ↓reduceIte]
        exact contDiff_const
    · rintro (i | ⟨j,c⟩) s
      · exact ih.2 i.val s
      · change ContDiff ℝ 1 (fun x => layerRows (generators F hi) F (g x)
          (fun i t => weight (accepted F hi i) (j.val+1) * (X x).rows i t) (j.val+1) c s)
        simp_rw [layerRows_eq_ordered]
        apply ContDiff.sum
        intro w _
        exact contDiff_const.mul (row_contDiff _ _ hg _ _ (ih.2 c.val.1) _ s)

end Smooth

/-- The extended interval-graded energies are smooth on every joint pivot fiber. -/
theorem fiber_smooth (ε : ℝ) (L N : ℕ) (S : Finset ℤ) (ω : Disorder) (k : ℕ) (s : Config L) :
    ContDiff ℝ 1 (fun x : S → ℝ => (snapshot γ (replacePivots S ω x) o L N (extended ε) k).energy s) := by
  classical
  have smooth (i : Fin L) : ContDiff ℝ 1 (fun x : S → ℝ => (replacePivots S ω x).1 (o+i.val)) := by
    by_cases h : o+(i.val:ℤ) ∈ S
    · simpa only [replacePivots,Function.updateFinset,h,↓reduceDIte] using
        (contDiff_apply ℝ (fun _ : S => ℝ) ⟨_,h⟩ (n := 1))
    · simp only [replacePivots,Function.updateFinset,h,↓reduceDIte]
      exact contDiff_const
  exact (snapshot_contDiff γ o ε ω L N (fun x => (replacePivots S ω x).1) smooth k).1 s

/-- E2a, target 3, rectangle half, on the interval-graded pass event. The only
input not proved here is the column bound (V), `col`, for the extended
interval-graded energies. -/
theorem law_gap_rectangle (P : DisorderLaw) (S : Finset ℤ) (ε : ℝ) (L N K : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (piv : S → Fin n)
    (stages : ∀ u, stage u ≤ K)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) (inj : Function.Injective J)
    (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (owns : ∀ e, piv e ∈ J e) (priv : ∀ e w, J w ⊂ J e → piv e ∉ J w)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (good : Finset ℤ) (usable : ∀ e : S, e.val ∈ good)
    (once : ∀ e : S, e.val ∈ onceVisited (fun j => o+(sites j).val))
    (he : 0 < ε) (coupling : |γ| ≤ ε^19) {η : ℝ} (η0 : 0 ≤ η) (η2 : η < 2)
    (col : ColumnV (fun ω k => (snapshot γ ω o L N (extended ε) k).energy) γ ε o K sites rows good η)
    (c rad : S → ℝ) (hr : ∀ u, 0 ≤ rad u) :
    law P {ω | passing γ ω o L N ε K ∧ ∀ u,
      |stepGap (snapshot γ ω o L N physical (stage u)).energy sites rows (J u) - c u| ≤ rad u} ≤
      ∏ u : S, ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (rad u/(2-η))) :=
  law_rectangle P S (fun ω k => (snapshot γ ω o L N (extended ε) k).energy)
    (fun ω k => (snapshot γ ω o L N physical k).energy) {ω | passing γ ω o L N ε K} γ ε o K
    sites rows J stage piv stages lam inj nested owns priv address good usable once
    (fun k s => (snapshot_measurable γ o ε L N k).1 s) (fiber_smooth γ o ε L N)
    (fun ω h k hk => by rw [snapshot_agrees γ o he ω L N k (passing_before γ o ε ω L N hk h)])
    η0 η2 col coupling c rad hr

/-- E2a, target 3, moment half: joint inverse-gap fractional moment of the
selected installed gap sums on the interval-graded pass event, given (V). -/
theorem law_gap_moment (P : DisorderLaw) (S : Finset ℤ) (ε : ℝ) (L N K : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (piv : S → Fin n)
    (stages : ∀ u, stage u ≤ K)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) (inj : Function.Injective J)
    (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (owns : ∀ e, piv e ∈ J e) (priv : ∀ e w, J w ⊂ J e → piv e ∉ J w)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (good : Finset ℤ) (usable : ∀ e : S, e.val ∈ good)
    (once : ∀ e : S, e.val ∈ onceVisited (fun j => o+(sites j).val))
    (he : 0 < ε) (coupling : |γ| ≤ ε^19) {η : ℝ} (η0 : 0 ≤ η) (η2 : η < 2)
    (col : ColumnV (fun ω k => (snapshot γ ω o L N (extended ε) k).energy) γ ε o K sites rows good η)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∫⁻ ω in {ω | passing γ ω o L N ε K}, ∏ u : S, ENNReal.ofReal
      ((|stepGap (snapshot γ ω o L N physical (stage u)).energy sites rows (J u)|⁻¹) ^ p) ∂law P) ≤
      (cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) p) ^ S.card :=
  law_moment P S (fun ω k => (snapshot γ ω o L N (extended ε) k).energy)
    (fun ω k => (snapshot γ ω o L N physical k).energy) {ω | passing γ ω o L N ε K}
    (passing_measurable γ o ε he L N K) γ ε o K
    sites rows J stage piv stages lam inj nested owns priv address good usable once
    (fun k s => (snapshot_measurable γ o ε L N k).1 s) (fiber_smooth γ o ε L N)
    (fun ω h k hk => by rw [snapshot_agrees γ o he ω L N k (passing_before γ o ε ω L N hk h)])
    η0 η2 col coupling hp0 hp1

/-- Rectangle law for the actual installed endpoint gaps of a spin path on
the interval-graded pass event, given (V). -/
theorem law_endpoint_rectangle (P : DisorderLaw) (S : Finset ℤ) (ε : ℝ) (L N K : ℕ)
    (sites : Fin n → Fin L) (σ : ℕ → Config L) (path : ∀ j : Fin n, flip (σ j.val) (sites j) = σ (j.val+1))
    (lo hi stage : S → ℕ) (ordered : ∀ e, lo e ≤ hi e) (fits : ∀ e, hi e ≤ n) (piv : S → Fin n)
    (stages : ∀ e, stage e ≤ K) (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (good : Finset ℤ) (usable : ∀ e : S, e.val ∈ good)
    (once : ∀ e : S, e.val ∈ onceVisited (fun j => o+(sites j).val))
    (he : 0 < ε) (coupling : |γ| ≤ ε^19) {η : ℝ} (η0 : 0 ≤ η) (η2 : η < 2)
    (col : ColumnV (fun ω k => (snapshot γ ω o L N (extended ε) k).energy) γ ε o K sites
      (fun j => σ j.val) good η)
    (c rad : S → ℝ) (hr : ∀ u, 0 ≤ rad u) :
    let J := fun u => (Ico (lo u) (hi u)).attachFin (fun _ hj => (mem_Ico.mp hj).2.trans_le (fits u))
    (∀ u w, Disjoint (J u) (J w) ∨ J u ⊆ J w ∨ J w ⊆ J u) → Function.Injective J →
    (∀ u w, J u ⊂ J w → stage u ≤ stage w) → (∀ e, piv e ∈ J e) →
    (∀ e w, J w ⊂ J e → piv e ∉ J w) →
    law P {ω | passing γ ω o L N ε K ∧ ∀ u,
      let E := (snapshot γ ω o L N physical (stage u)).energy
      |(E (σ (hi u)) - E (σ (lo u))) - c u| ≤ rad u} ≤
      ∏ u : S, ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (rad u/(2-η))) := by
  intro J lam inj nested owns priv
  have bound := law_gap_rectangle γ o P S ε L N K sites (fun j => σ j.val) J stage piv
    stages lam inj nested owns priv address good usable once he coupling η0 η2 col c rad hr
  have eq (E : Config L → ℝ) (u : S) : stepGap E sites (fun j => σ j.val) (J u) =
      E (σ (hi u)) - E (σ (lo u)) := stepGap_interval E sites σ path _ _ (ordered u) (fits u)
  simpa only [eq] using bound

/-- Joint inverse-gap moment for the actual installed endpoint gaps of a spin
path on the interval-graded pass event, given (V). -/
theorem law_endpoint_moment (P : DisorderLaw) (S : Finset ℤ) (ε : ℝ) (L N K : ℕ)
    (sites : Fin n → Fin L) (σ : ℕ → Config L) (path : ∀ j : Fin n, flip (σ j.val) (sites j) = σ (j.val+1))
    (lo hi stage : S → ℕ) (ordered : ∀ e, lo e ≤ hi e) (fits : ∀ e, hi e ≤ n) (piv : S → Fin n)
    (stages : ∀ e, stage e ≤ K) (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (good : Finset ℤ) (usable : ∀ e : S, e.val ∈ good)
    (once : ∀ e : S, e.val ∈ onceVisited (fun j => o+(sites j).val))
    (he : 0 < ε) (coupling : |γ| ≤ ε^19) {η : ℝ} (η0 : 0 ≤ η) (η2 : η < 2)
    (col : ColumnV (fun ω k => (snapshot γ ω o L N (extended ε) k).energy) γ ε o K sites
      (fun j => σ j.val) good η)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let J := fun u => (Ico (lo u) (hi u)).attachFin (fun _ hj => (mem_Ico.mp hj).2.trans_le (fits u))
    (∀ u w, Disjoint (J u) (J w) ∨ J u ⊆ J w ∨ J w ⊆ J u) → Function.Injective J →
    (∀ u w, J u ⊂ J w → stage u ≤ stage w) → (∀ e, piv e ∈ J e) →
    (∀ e w, J w ⊂ J e → piv e ∉ J w) →
    (∫⁻ ω in {ω | passing γ ω o L N ε K}, ∏ u : S,
      let E := (snapshot γ ω o L N physical (stage u)).energy
      ENNReal.ofReal ((|E (σ (hi u)) - E (σ (lo u))|⁻¹) ^ p) ∂law P) ≤
      (cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) p) ^ S.card := by
  intro J lam inj nested owns priv
  have bound := law_gap_moment γ o P S ε L N K sites (fun j => σ j.val) J stage piv
    stages lam inj nested owns priv address good usable once he coupling η0 η2 col hp0 hp1
  have eq (E : Config L → ℝ) (u : S) : stepGap E sites (fun j => σ j.val) (J u) =
      E (σ (hi u)) - E (σ (lo u)) := stepGap_interval E sites σ path _ _ (ordered u) (fits u)
  simpa only [eq] using bound

end Run

/-- Sanity check of the generic interface: the old run's joint moment
`law_physical_gap_moment_nonzero` is recovered from `law_moment` and
`old_columnV`. -/
theorem old_law_gap_moment (P : DisorderLaw) (S : Finset ℤ) (γ ε : ℝ) (o : ℤ) (N K : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (piv : S → Fin n)
    (stages : ∀ u, stage u ≤ K)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) (inj : Function.Injective J)
    (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (owns : ∀ e, piv e ∈ J e) (priv : ∀ e w, J w ⊂ J e → piv e ∉ J w)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (he : 0 < ε) (small : ε ≤ 1) (coupling : |γ| ≤ ε^19)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let t := 22*countBase*ε^17
    let r := 1568*t
    let η := 198*(r/(1-r))
    let v := fun j => o+(sites j).val
    r < 1/100 → (∀ e : S, e.val ∈ onceVisited v \ overloadedWith v
      (kernel (cut K) (fun m => 24*m^5) t) (r/(1-r)) 32) →
    (∫⁻ ω in {ω | passingNonzero γ ω o L N ε K}, ∏ u : S, ENNReal.ofReal
      ((|stepGap (GraphRotation.snapshot γ ω o L N physical (stage u)).energy sites rows (J u)|⁻¹) ^ p)
        ∂law P) ≤
      (cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) p) ^ S.card := by
  classical
  intro t r η v room good
  have cb := countBase_one_le
  have rpos : 0 ≤ r := by dsimp [r,t]; positivity
  have η0 : 0 ≤ η := mul_nonneg (by norm_num) (div_nonneg rpos (by linarith))
  have smooth : ∀ (S : Finset ℤ) (ω : Disorder) k s, ContDiff ℝ 1 (fun x : S → ℝ =>
      (GraphRotation.snapshot γ (replacePivots S ω x) o L N (extended ε) k).energy s) := by
    intro S ω k s
    have f (i : Fin L) : ContDiff ℝ 1 (fun x : S → ℝ => (replacePivots S ω x).1 (o+i.val)) := by
      by_cases h : o+(i.val:ℤ) ∈ S
      · simpa only [replacePivots,Function.updateFinset,h,↓reduceDIte] using
          (contDiff_apply ℝ (fun _ : S => ℝ) ⟨_,h⟩ (n := 1))
      · simp only [replacePivots,Function.updateFinset,h,↓reduceDIte]
        exact contDiff_const
    exact (GraphRotation.snapshot_contDiff γ ε ω o L N (fun x => (replacePivots S ω x).1) f k).1 s
  exact law_moment P S (fun ω k => (GraphRotation.snapshot γ ω o L N (extended ε) k).energy)
    (fun ω k => (GraphRotation.snapshot γ ω o L N physical k).energy) {ω | passingNonzero γ ω o L N ε K}
    (passingNonzero_measurable γ ε he o L N K) γ ε o K sites rows J stage piv stages lam inj nested
    owns priv address _ good (fun e => (mem_sdiff.mp (good e)).1)
    (fun k s => (GraphRotation.snapshot_measurable γ ε o L N k).1 s) smooth
    (fun ω h k hk => by
      rw [snapshot_agrees_nonzero γ ω o L N he k (passingNonzero_before γ ω o L N ε hk h)])
    η0 (GraphFloorResponse.column_lt_two room) (old_columnV γ ε o N K sites rows he small room)
    coupling hp0 hp1

end ImbrieModel.GraphRotation.IntervalGraded.Moment
