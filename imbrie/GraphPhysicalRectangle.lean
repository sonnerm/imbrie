import imbrie.GraphPhysicalJacobian

/-! # Rectangles for the installed energy increments of a passing run -/

noncomputable section
open MBL Finset Matrix MeasureTheory BoundedMBL.Interaction
open scoped ENNReal
namespace ImbrieModel.GraphRotation
open GraphPivotReservation GraphReadWindowColumn GraphTreeJacobian Multiscale Multiscale.JointWindow

variable {L n : ℕ}

/-- Sum energy increments along the selected flip steps at one snapshot. -/
def stepGap (E : Config L → ℝ) (sites : Fin n → Fin L) (rows : Fin n → Config L)
    (I : Finset (Fin n)) := ∑ j ∈ I, (E (flip (rows j) (sites j)) - E (rows j))

theorem row_continuous {ι : Type*} (mask : ι → Config L)
    (g : ι → Config L → Disorder → ℝ) (hg : ∀ i s, Continuous (g i s))
    (a : Config L) (B : Config L → Disorder → ℝ) (hB : ∀ s, Continuous (B s))
    (l : List ι) (s : Config L) :
    Continuous (fun x => GraphRecursion.row a (fun t => B t x)
      (l.map fun i => (mask i, fun t => g i t x)) s) := by
  induction l generalizing s with
  | nil => exact hB s
  | cons i l ih =>
    simp only [List.map_cons, GraphRecursion.row, GraphRecursion.out, List.map_map,
      Function.comp_def]
    exact ((hg i s).mul (ih _)).sub ((ih s).mul (hg i _))

/-- Continuity in all three disorder streams for the extended energy
and each active row of any finite snapshot. -/
theorem snapshot_continuous (γ ε : ℝ) (o : ℤ) (L N k : ℕ) :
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
    let F := families L N k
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

theorem snapshot_measurable (γ ε : ℝ) (o : ℤ) (L N k : ℕ) :
    let X := fun ω => snapshot γ ω o L N (extended ε) k
    (∀ s, Measurable (fun ω => (X ω).energy s)) ∧
      ∀ i s, Measurable (fun ω => (X ω).rows i s) := by
  obtain ⟨E,b⟩ := snapshot_continuous γ ε o L N k
  exact ⟨fun s => (E s).measurable,fun i s => (b i s).measurable⟩

/-- The bare sum on a resampling fiber is affine. Each reserved field
occurs exactly once on the whole path, with the sign of its own flip. -/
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

private theorem transformed_gap (S : Finset ℤ) (γ : ℝ) (ω : Disorder) (o : ℤ) (N : ℕ)
    (div : Division) (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (piv : S → Fin n)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) (inj : Function.Injective J)
    (owns : ∀ e, piv e ∈ J e) (priv : ∀ e w, J w ⊂ J e → piv e ∉ J w)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (once : ∀ e : S, mult (fun j => o+(sites j).val) e.val = 1) (x : S → ℝ) :
    let Ω := replacePivots S ω x
    let E := fun u => (snapshot γ Ω o L N div (stage u)).energy
    let base := treeMatrix J *ᵥ fun u => stepGap (bareEnergy (replacePivots S ω 0) o) sites rows (J u)
    treeMatrix J *ᵥ (fun u => stepGap (E u) sites rows (J u)) = fun e =>
      2 * (-spinSign (rows (piv e) (sites (piv e)))) * x e +
        (base e + pivotRemainder S γ ω o N div sites rows J stage x e) := by
  intro Ω E base
  let bare := bareEnergy Ω o (L := L)
  let shift := fun u s => E u s - bare s
  let val := fun e => 2 * (-spinSign (rows (piv e) (sites (piv e)))) * x e
  have split : (fun u => stepGap (E u) sites rows (J u)) =
      (fun u => stepGap bare sites rows (J u)) + fun u => stepGap (shift u) sites rows (J u) := by
    funext u
    simp only [Pi.add_apply,stepGap,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [shift]
    ring
  have leading : (fun u => stepGap bare sites rows (J u)) =
      (fun u => stepGap (bareEnergy (replacePivots S ω 0) o) sites rows (J u)) +
      fun u => ∑ e : S, if piv e ∈ J u then val e else 0 :=
    funext fun u => bare_stepGap S ω o sites rows piv address once x (J u)
  rw [split,leading,mulVec_add,mulVec_add]
  funext e
  simp only [Pi.add_apply,treeMatrix_bare_diagonal lam inj piv owns priv val]
  exact (add_assoc (base e) (val e) _).trans (add_left_comm _ _ _)

/-- A joint rectangle for the uncapped installed gap sums on passing
samples. Reservation uses the original path for every selected pivot. -/
theorem law_physical_gap_rectangle_nonzero (P : DisorderLaw) (S : Finset ℤ) (γ ε : ℝ) (o : ℤ) (N K : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (piv : S → Fin n)
    (stages : ∀ u, stage u ≤ K)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) (inj : Function.Injective J)
    (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (owns : ∀ e, piv e ∈ J e) (priv : ∀ e w, J w ⊂ J e → piv e ∉ J w)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (he : 0 < ε) (small : ε ≤ 1) (coupling : |γ| ≤ ε^19)
    (c rad : S → ℝ) (hr : ∀ u, 0 ≤ rad u) :
    let t := 22*countBase*ε^17
    let r := 1568*t
    let η := 198*(r/(1-r))
    let v := fun j => o+(sites j).val
    r < 1/100 → (∀ e : S, e.val ∈ onceVisited v \ overloadedWith v
      (kernel (cut K) (fun m => 24*m^5) t) (r/(1-r)) 32) →
    law P {ω | passingNonzero γ ω o L N ε K ∧ ∀ u,
      |stepGap (snapshot γ ω o L N physical (stage u)).energy sites rows (J u) - c u| ≤ rad u} ≤
      ∏ u : S, ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (rad u/(2-η))) := by
  classical
  intro t r η v room good
  let E := fun (ω : Disorder) (u : S) => (snapshot γ ω o L N (extended ε) (stage u)).energy
  let gaps := fun (ω : Disorder) (u : S) => stepGap (E (clipTransverse ω) u) sites rows (J u)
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
    exact ((snapshot_measurable γ ε o L N (stage u)).1 _).comp clipTransverse_measurable |>.sub
      (((snapshot_measurable γ ε o L N (stage u)).1 _).comp clipTransverse_measurable)
  have incl : law P {ω | passingNonzero γ ω o L N ε K ∧ ∀ u,
      |stepGap (snapshot γ ω o L N physical (stage u)).energy sites rows (J u) - c u| ≤ rad u} ≤
      law P G := by
    apply measure_mono_ae
    filter_upwards [clipTransverse_ae P] with ω clip h
    intro u
    change |stepGap (snapshot γ (clipTransverse ω) o L N (extended ε) (stage u)).energy
      sites rows (J u) - c u| ≤ rad u
    rw [clip,snapshot_agrees_nonzero γ ω o L N he _ (passingNonzero_before γ ω o L N ε (stages u) h.1)]
    exact h.2 u
  let base := fun ω => treeMatrix J *ᵥ fun u =>
    stepGap (bareEnergy (replacePivots S (clipTransverse ω) 0) o) sites rows (J u)
  let R := fun ω => pivotRemainder S γ (clipTransverse ω) o N (extended ε) sites rows J stage
  have seed (ω : Disorder) (i : Fin L) : |γ * transverse (clipTransverse ω) (o+i.val)| ≤ ε^19 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (clipTransverse_bound ..)).trans coupling
  have cb := countBase_one_le
  have rpos : 0 ≤ r := by dsimp [r,t]; positivity
  have ηpos : 0 ≤ η := by
    dsimp [η]
    exact mul_nonneg (by norm_num) (div_nonneg rpos (by linarith))
  apply incl.trans
  apply law_column_budget_rectangle P S G mG (fun _ => treeMatrix J)
    (fun ω x => gaps (replacePivots S ω x)) (fun ω x => base ω + R ω x)
    (fun ω x => fderiv ℝ (R ω) x) (fun _ e => -spinSign (rows (piv e) (sites (piv e))))
    c rad hr ηpos (GraphFloorResponse.column_lt_two room)
  · intro ω
    simp [treeMatrix_det_eq_one]
  · intro ω e
    by_cases h : rows (piv e) (sites (piv e)) = 0 <;> simp [spinSign,h]
  · intro ω x
    exact transformed_gap S γ (clipTransverse ω) o N (extended ε) sites rows J stage piv lam inj
      owns priv address (fun e => (mem_filter.mp (mem_sdiff.mp (good e)).1).2) x
  · intro ω x
    exact (((pivotRemainder_smooth S γ ε (clipTransverse ω) o N sites rows J stage).differentiable
      (by norm_num) x).hasFDerivAt).const_add (base ω)
  · intro ω x e
    exact (physical_jacobian_column S γ ε (clipTransverse ω) o N K sites rows J stage
      stages lam inj nested he small (seed ω) x e room (good e)).2.1
  · exact fun _ _ h => h

/-- The all-label event is contained in the event testing nonzero rows. The event `passing` is null in large boxes (`law_passing_two_zero`); use the `_nonzero` version. -/
theorem law_physical_gap_rectangle (P : DisorderLaw) (S : Finset ℤ) (γ ε : ℝ) (o : ℤ) (N K : ℕ)
    (sites : Fin n → Fin L) (rows : Fin n → Config L) (J : S → Finset (Fin n))
    (stage : S → ℕ) (piv : S → Fin n)
    (stages : ∀ u, stage u ≤ K)
    (lam : ∀ u v, Disjoint (J u) (J v) ∨ J u ⊆ J v ∨ J v ⊆ J u) (inj : Function.Injective J)
    (nested : ∀ u v, J u ⊂ J v → stage u ≤ stage v)
    (owns : ∀ e, piv e ∈ J e) (priv : ∀ e w, J w ⊂ J e → piv e ∉ J w)
    (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (he : 0 < ε) (small : ε ≤ 1) (coupling : |γ| ≤ ε^19)
    (c rad : S → ℝ) (hr : ∀ u, 0 ≤ rad u) :
    let t := 22*countBase*ε^17
    let r := 1568*t
    let η := 198*(r/(1-r))
    let v := fun j => o+(sites j).val
    r < 1/100 → (∀ e : S, e.val ∈ onceVisited v \ overloadedWith v
      (kernel (cut K) (fun m => 24*m^5) t) (r/(1-r)) 32) →
    law P {ω | passing γ ω o L N ε K ∧ ∀ u,
      |stepGap (snapshot γ ω o L N physical (stage u)).energy sites rows (J u) - c u| ≤ rad u} ≤
      ∏ u : S, ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (rad u/(2-η))) := by

  intro t r η v room good
  refine le_trans ?_ (law_physical_gap_rectangle_nonzero P S γ ε o N K sites rows J stage piv
    stages lam inj nested owns priv address he small coupling c rad hr room good)
  exact measure_mono fun ω h => ⟨passing_nonzero_of_passing γ ω o L N ε K h.1,h.2⟩

/-- On a spin path the sum in a half-open interval telescopes at the
interval's own snapshot, including for an interval ending at step count n. -/
theorem stepGap_interval (E : Config L → ℝ) (sites : Fin n → Fin L) (σ : ℕ → Config L)
    (path : ∀ j : Fin n, flip (σ j.val) (sites j) = σ (j.val+1))
    (lo hi : ℕ) (ordered : lo ≤ hi) (fits : hi ≤ n) :
    stepGap E sites (fun j => σ j.val)
      ((Ico lo hi).attachFin (fun _ hj => (mem_Ico.mp hj).2.trans_le fits)) = E (σ hi) - E (σ lo) := by
  let I := (Ico lo hi).attachFin (fun _ hj => (mem_Ico.mp hj).2.trans_le fits)
  simp only [stepGap,path]
  have reindex := sum_map I Fin.valEmbedding (fun j => E (σ (j+1)) - E (σ j))
  rw [show I.map Fin.valEmbedding = Ico lo hi from map_valEmbedding_attachFin ..] at reindex
  change (∑ j ∈ Ico lo hi, (E (σ (j+1)) - E (σ j))) =
    ∑ j ∈ I, (E (σ (j.val+1)) - E (σ j.val)) at reindex
  rw [← reindex, sum_Ico_eq_sub _ ordered, sum_range_sub (fun j => E (σ j)),
    sum_range_sub (fun j => E (σ j))]
  ring

/-- Rectangle law for the actual installed endpoint gaps of a spin path. -/
theorem law_physical_endpoint_rectangle_nonzero (P : DisorderLaw) (S : Finset ℤ) (γ ε : ℝ) (o : ℤ) (N K : ℕ)
    (sites : Fin n → Fin L) (σ : ℕ → Config L) (path : ∀ j : Fin n, flip (σ j.val) (sites j) = σ (j.val+1))
    (lo hi stage : S → ℕ) (ordered : ∀ e, lo e ≤ hi e) (fits : ∀ e, hi e ≤ n) (piv : S → Fin n)
    (stages : ∀ e, stage e ≤ K) (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (he : 0 < ε) (small : ε ≤ 1) (coupling : |γ| ≤ ε^19)
    (c rad : S → ℝ) (hr : ∀ u, 0 ≤ rad u) :
    let J := fun u => (Ico (lo u) (hi u)).attachFin (fun _ hj => (mem_Ico.mp hj).2.trans_le (fits u))
    let t := 22*countBase*ε^17
    let r := 1568*t
    let η := 198*(r/(1-r))
    let v := fun j => o+(sites j).val
    (∀ u w, Disjoint (J u) (J w) ∨ J u ⊆ J w ∨ J w ⊆ J u) → Function.Injective J →
    (∀ u w, J u ⊂ J w → stage u ≤ stage w) → (∀ e, piv e ∈ J e) →
    (∀ e w, J w ⊂ J e → piv e ∉ J w) →
    r < 1/100 → (∀ e : S, e.val ∈ onceVisited v \ overloadedWith v
      (kernel (cut K) (fun m => 24*m^5) t) (r/(1-r)) 32) →
    law P {ω | passingNonzero γ ω o L N ε K ∧ ∀ u,
      let E := (snapshot γ ω o L N physical (stage u)).energy
      |(E (σ (hi u)) - E (σ (lo u))) - c u| ≤ rad u} ≤
      ∏ u : S, ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (rad u/(2-η))) := by
  intro J t r η v lam inj nested owns priv room good
  have bound := law_physical_gap_rectangle_nonzero P S γ ε o N K sites (fun j => σ j.val) J stage piv
    stages lam inj nested owns priv address he small coupling c rad hr room good
  have eq (E : Config L → ℝ) (u : S) : stepGap E sites (fun j => σ j.val) (J u) =
      E (σ (hi u)) - E (σ (lo u)) := stepGap_interval E sites σ path _ _ (ordered u) (fits u)
  simpa only [eq] using bound

/-- The all-label event is contained in the event testing nonzero rows. The event `passing` is null in large boxes (`law_passing_two_zero`); use the `_nonzero` version. -/
theorem law_physical_endpoint_rectangle (P : DisorderLaw) (S : Finset ℤ) (γ ε : ℝ) (o : ℤ) (N K : ℕ)
    (sites : Fin n → Fin L) (σ : ℕ → Config L) (path : ∀ j : Fin n, flip (σ j.val) (sites j) = σ (j.val+1))
    (lo hi stage : S → ℕ) (ordered : ∀ e, lo e ≤ hi e) (fits : ∀ e, hi e ≤ n) (piv : S → Fin n)
    (stages : ∀ e, stage e ≤ K) (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (he : 0 < ε) (small : ε ≤ 1) (coupling : |γ| ≤ ε^19)
    (c rad : S → ℝ) (hr : ∀ u, 0 ≤ rad u) :
    let J := fun u => (Ico (lo u) (hi u)).attachFin (fun _ hj => (mem_Ico.mp hj).2.trans_le (fits u))
    let t := 22*countBase*ε^17
    let r := 1568*t
    let η := 198*(r/(1-r))
    let v := fun j => o+(sites j).val
    (∀ u w, Disjoint (J u) (J w) ∨ J u ⊆ J w ∨ J w ⊆ J u) → Function.Injective J →
    (∀ u w, J u ⊂ J w → stage u ≤ stage w) → (∀ e, piv e ∈ J e) →
    (∀ e w, J w ⊂ J e → piv e ∉ J w) →
    r < 1/100 → (∀ e : S, e.val ∈ onceVisited v \ overloadedWith v
      (kernel (cut K) (fun m => 24*m^5) t) (r/(1-r)) 32) →
    law P {ω | passing γ ω o L N ε K ∧ ∀ u,
      let E := (snapshot γ ω o L N physical (stage u)).energy
      |(E (σ (hi u)) - E (σ (lo u))) - c u| ≤ rad u} ≤
      ∏ u : S, ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (rad u/(2-η))) := by

  intro J t r η v lam inj nested owns priv room good
  refine le_trans ?_ (law_physical_endpoint_rectangle_nonzero P S γ ε o N K sites σ path
    lo hi stage ordered fits piv stages address he small coupling c rad hr lam inj nested owns priv room good)
  exact measure_mono fun ω h => ⟨passing_nonzero_of_passing γ ω o L N ε K h.1,h.2⟩

end ImbrieModel.GraphRotation
