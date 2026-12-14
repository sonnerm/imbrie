import imbrie.ContractedExterior
import imbrie.ScaleSeed
import imbrie.CollarPrice
import imbrie.RepairTail
import imbrie.ParallelRepair
import imbrie.FirstObservable

/-! # The repaired first scale of Imbrie's chain

The installed energies include the exact bare repair at every isolated
rejected spin. Rejected spins with adjacent rejected neighbours, and all
nonlinear terms internal to a paid collar component, remain pending.
-/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone MeasureTheory Matrix BoundedMBL
open BoundedMBL.Multiscale ImbrieModel.ParallelRepair
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale
variable {L : ℕ}

def firstBad (ε : ℝ) (o : ℤ) (L : ℕ) (ω : ImbrieModel.Disorder) :=
  (regularSites L o ε ω)ᶜ

theorem mem_firstBad {ε : ℝ} {o : ℤ} {ω : ImbrieModel.Disorder} {i : Fin L} :
    i ∈ firstBad ε o L ω ↔ SiteResonant ε ω (o + (i.val : ℤ)) := by
  simp [firstBad, regularSites]

def firstInstalledEnergy (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (s : Config L) : ℝ :=
  (bareInstalled γ o ω (isolated (firstBad ε o L ω)) s s).re

private theorem bareShift_herm (γ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (j : Fin L) :
    (bareShift γ o ω j).IsHermitian := by
  have form := (bareGate_spec γ o ω j).2.2.2
  have eq : bareShift γ o ω j =
      inEigenbasis (bareGate γ o ω j) (bareDiagonal ω o L + flipTerm γ ω o j) - bareDiagonal ω o L := by
    rw [form]; abel
  rw [eq]
  exact (isHermitian_inEigenbasis ((bareDiagonal_isHermitian ω o L).add (flipTerm_isHermitian ..))).sub
    (bareDiagonal_isHermitian ω o L)

theorem firstInstalled_diagonal (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (L : ℕ) :
    bareInstalled γ o ω (isolated (firstBad ε o L ω)) =
      diagonal (fun s => (firstInstalledEnergy γ ε o ω s : ℂ)) := by
  let C := isolated (firstBad ε o L ω)
  have herm : (bareInstalled γ o ω C).IsHermitian := by
    apply (bareDiagonal_isHermitian ω o L).add
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (bareShift_herm γ o ω j).eq
  have diag := (bareFamily_form γ o ω (firstBad ε o L ω)).1
  ext s u
  by_cases eq : s = u
  · subst u
    rw [diagonal_apply_eq]
    exact (herm.coe_re_apply_self s).symm
  · rw [diagonal_apply_ne _ eq]
    exact diag eq

theorem measurable_firstInstalledEnergy (γ ε : ℝ) (o : ℤ) (s : Config L) :
    Measurable (fun ω => firstInstalledEnergy γ ε o ω s) := by
  have center (j : Fin L) : MeasurableSet {ω | j ∈ isolated (firstBad ε o L ω)} := by
    have eq : {ω | j ∈ isolated (firstBad ε o L ω)} =
        {ω | SiteResonant ε ω (o + (j.val : ℤ))} ∩
        ⋂ k ∈ (ball j 1).erase j, {ω | ¬ SiteResonant ε ω (o + (k.val : ℤ))} := by
      ext ω
      simp [isolated, Finset.disjoint_left, mem_firstBad]
      grind
    rw [eq]
    exact (measurable_site_resonant ..).inter (MeasurableSet.iInter (fun k =>
      MeasurableSet.iInter (fun _ => (measurable_site_resonant ε (o + (k.val : ℤ))).compl)))
  let C (ω : ImbrieModel.Disorder) := isolated (firstBad ε o L ω)
  have m : Measurable fun ω => bareInstalled γ o ω (C ω) := by
    have eq (ω : ImbrieModel.Disorder) : bareInstalled γ o ω (C ω) =
        bareDiagonal ω o L + ∑ j : Fin L, if j ∈ C ω then bareShift γ o ω j else 0 := by
      simp only [bareInstalled, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [eq]
    exact (bareDiagonal_continuous o L).measurable.add (Finset.measurable_sum _ fun j _ =>
      (bareShift_measurable γ o j).ite (center j) measurable_const)
  change Measurable (fun ω => (bareInstalled γ o ω (C ω) s s).re)
  have evaluate : Continuous (fun A : Op L => (A s s).re) := by fun_prop
  exact evaluate.measurable.comp m

private theorem not_bad_of_clear {ε : ℝ} {o : ℤ} {ω : ImbrieModel.Disorder} {i : Fin L}
    (clear : Clear (firstCollarComponents ε o L ω) i) : i ∉ firstBad ε o L ω := by
  intro hi
  obtain ⟨I,hI,hiI⟩ := firstCollarComponents_cover_resonant (mem_firstBad.mp hi)
  exact clear I hI hiI

/-- On two clear slices the full rejected set, the repair list and its
local data agree, so the installed gap has exactly its bare response. -/
theorem firstInstalled_response (γ ε : ℝ) (o : ℤ) (L : ℕ) {η : ℝ} (hn : 0 ≤ η) :
    GapResponse o (firstCollarComponents ε o L) (firstInstalledEnergy γ ε o) η := by
  intro ω s u i _ x y
  dsimp only
  intro cx cy
  let n := o + (i.val : ℤ)
  let X := vary ω n x
  let Y := vary ω n y
  have ix : i ∉ firstBad ε o L X := not_bad_of_clear cx
  have iy : i ∉ firstBad ε o L Y := not_bad_of_clear cy
  have different (j : Fin L) (h : j ≠ i) : o + (j.val : ℤ) ≠ n := by
    intro e
    apply h
    apply Fin.ext
    dsimp only [n] at e
    omega
  have bad : firstBad ε o L X = firstBad ε o L Y := by
    ext j
    by_cases h : j=i
    · subst j; simp [ix,iy]
    · simp only [mem_firstBad, SiteResonant, field, X,Y,vary, Function.update_of_ne (different j h)]
  let C := isolated (firstBad ε o L X)
  have same (j : Fin L) (hj : j ∈ C) :
      BareSiteData X (o + (j.val : ℤ)) = BareSiteData Y (o + (j.val : ℤ)) := by
    have h : j ≠ i := fun h => ix (h ▸ (Finset.mem_filter.mp hj).1)
    simp only [BareSiteData,field,transverse,bond,X,Y,vary,Function.update_of_ne (different j h)]
  have diff := bareInstalled_response γ o X Y C same
  have entry (v : Config L) :
      firstInstalledEnergy γ ε o X v - firstInstalledEnergy γ ε o Y v =
        bareEnergy X o v - bareEnergy Y o v := by
    have e := congrArg (fun M : Op L => (M v v).re) diff
    simp only [Matrix.sub_apply, Complex.sub_re, bareDiagonal, Matrix.diagonal_apply_eq,
      Complex.ofReal_re] at e
    simpa only [firstInstalledEnergy, ← bad, C] using e
  change |((firstInstalledEnergy γ ε o X s - firstInstalledEnergy γ ε o X u) -
      (bareEnergy X o s-bareEnergy X o u)) -
    ((firstInstalledEnergy γ ε o Y s - firstInstalledEnergy γ ε o Y u) -
      (bareEnergy Y o s-bareEnergy Y o u))| ≤ _
  rw [abs_le]
  constructor <;> linarith only [entry s, entry u, mul_nonneg hn (abs_nonneg (x-y))]

def waiting (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (L : ℕ) : Interaction L (Fin L) :=
  let B := firstBad ε o L ω
  (bareFlips γ ω o L).select (fun j => j ∈ B \ isolated B)

theorem waiting_total (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (L : ℕ) :
    let B := firstBad ε o L ω
    (waiting γ ε o ω L).total = ∑ j ∈ B \ isolated B, flipTerm γ ω o j := by
  intro B
  change (∑ j : Fin L, if j ∈ B \ isolated B then flipTerm γ ω o j else 0) = _
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The deferred bare flips carry no diagonal energy. -/
theorem waiting_diagonal (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (s : Config L) :
    (waiting γ ε o ω L).total s s = 0 := by
  rw [waiting_total, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  change (((γ * transverse ω (o+(i.val:ℤ)) : ℝ) : ℂ) • siteOp i (pauli 0)) s s = 0
  rw [FirstRotation.transverse_entry]
  have ne : s ≠ Function.update s i (1 - s i) := by
    intro eq
    have e := congrFun eq i
    rw [Function.update_self] at e
    generalize s i = b at e
    fin_cases b <;> norm_num at e
  simp [ne]

private theorem waiting_reserved (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (i : Fin L)
    (hn : (waiting γ ε o ω L).term i ≠ 0) :
    ∃ I ∈ firstCollarComponents ε o L ω, (waiting γ ε o ω L).region i ⊆ I := by
  let B := firstBad ε o L ω
  have h : i ∈ B \ isolated B := by
    by_contra no
    exact hn (by simp [waiting, Interaction.select, B] at no ⊢; tauto)
  obtain ⟨I,hI,hi⟩ := firstCollarComponents_cover_resonant (mem_firstBad.mp (Finset.mem_sdiff.mp h).1)
  exact ⟨I,hI, Finset.singleton_subset_iff.mpr hi⟩

abbrev FirstIndex (L : ℕ) := Finset (Fin L) ⊕ Finset (Fin L)

/-- Construct the first class with an explicit ordinary repair interaction
and frame. Its remainder is the actual exterior selection of that interaction. -/
def firstRepairedClass (P : DisorderLaw) (γ t ε : ℝ) (p : Prices t) (o : ℤ) (L : ℕ)
    (ht : 0 ≤ t) (weight : p.κ 1*t ≤ t/40) (b : ℝ) (strength : 2*b ≤ p.strength 1)
    (E : ImbrieModel.Disorder → Config L → ℝ)
    (mE : ∀ s, Measurable (fun ω => E ω s))
    (response : GapResponse o (firstCollarComponents ε o L) E (p.slope 1))
    (hull : ∀ i : Fin L, ∀ m, law P {ω | ∃ I ∈ firstCollarComponents ε o L ω,
      NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m)
    (V : ImbrieModel.Disorder → Frame L)
    (G : ImbrieModel.Disorder → Interaction L (FirstIndex L))
    (good : ∀ᵐ ω ∂law P,
      inEigenbasis (V ω) (boxHam γ ω o L) =
        diagonal (fun s => (E ω s : ℂ)) + (waiting γ ε o ω L).total + (G ω).total ∧
      (G ω).Intervals ∧ (G ω).Bounded (t/40) b ∧
      ∀ i a r, ClearAt (firstCollarComponents ε o L ω) i r →
        tail (V ω) i a r ≤ p.exteriorFactor * Real.exp (-p.exteriorRate*t*r)) :
    ScaleClass P γ t p o L 1 := by
  classical
  let B := firstCollarComponents ε o L
  let R ω := (G ω).select (fun h => ¬ Internal (B ω) (G ω) h)
  let C ω := (waiting γ ε o ω L).append ((G ω).select (Internal (B ω) (G ω)))
  refine { RIndex := FirstIndex L, CIndex := Fin L ⊕ FirstIndex L,
            U := V, energy := E, active := B, paid := B,
            pending := C, remainder := R, form := ?_, measurable_energy := mE,
            geometry := fun ω => contiguousComponents_geometry _, covered := fun _ I hi => ⟨I,hi,fun _ h => h⟩,
            reserved := ?_, response := response,
            residual := ?_, hull_law := hull, exterior := good.mono fun _ h => h.2.2.2 }
  · filter_upwards [good] with ω h
    have form := h.1
    dsimp only [R,C]
    rw [form, (reserve_split (B ω) (G ω)).1, Interaction.append_total]
    abel
  · apply Filter.Eventually.of_forall
    intro ω j hn
    cases j with
    | inl i => exact waiting_reserved γ ε o ω i hn
    | inr h => exact (reserve_split (B ω) (G ω)).2 h hn
  · filter_upwards [good] with ω h
    have hμ : 0 ≤ p.κ 1*t := mul_nonneg (p.floor_pos.le.trans (p.floor_le 1)) ht
    refine ⟨Interaction.intervals_select h.2.1 _, ?_⟩
    exact fun i => (contractedBound_select_exterior (contiguousComponents_geometry _)
      (G ω) h.2.1 hμ (h.2.2.1.weaken weight) i).trans strength


/-- Numerical inputs for the first repaired class. The form and tail must
hold for the same physical frame and transported nonlinear remainder. -/
theorem firstClass_of_repair_with_energy_and_frame (P : DisorderLaw) (γ t ε : ℝ) (p : Prices t) (o : ℤ) (L : ℕ)
    (ht : 0 ≤ t) (weight : p.κ 1*t ≤ t/40) (b : ℝ) (strength : 2*b ≤ p.strength 1)
    (E : ImbrieModel.Disorder → Config L → ℝ)
    (mE : ∀ s, Measurable (fun ω => E ω s))
    (response : GapResponse o (firstCollarComponents ε o L) E (p.slope 1))
    (hull : ∀ i : Fin L, ∀ m, law P {ω | ∃ I ∈ firstCollarComponents ε o L ω,
      NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m)
    (frameOK : ImbrieModel.Disorder → Frame L → Prop)
    (physical : ∀ᵐ ω ∂law P, ∃ (V : Frame L) (G : Interaction L (FirstIndex L)),
      frameOK ω V ∧ inEigenbasis V (boxHam γ ω o L) =
        diagonal (fun s => (E ω s : ℂ)) + (waiting γ ε o ω L).total + G.total ∧
      G.Intervals ∧ G.Bounded (t/40) b ∧
      ∀ i a r, ClearAt (firstCollarComponents ε o L ω) i r →
        tail V i a r ≤ p.exteriorFactor * Real.exp (-p.exteriorRate*t*r)) :
    ∃ x : ScaleClass P γ t p o L 1,
      x.energy = E ∧ x.paid = firstCollarComponents ε o L ∧
      x.active = x.paid ∧ ∀ᵐ ω ∂law P, frameOK ω (x.U ω) := by
  classical
  let B := firstCollarComponents ε o L
  let cert (ω : ImbrieModel.Disorder) (V : Frame L) (G : Interaction L (FirstIndex L)) :=
    frameOK ω V ∧ inEigenbasis V (boxHam γ ω o L) =
        diagonal (fun s => (E ω s : ℂ)) + (waiting γ ε o ω L).total + G.total ∧
      G.Intervals ∧ G.Bounded (t/40) b ∧
      ∀ i a r, ClearAt (B ω) i r →
        tail V i a r ≤ p.exteriorFactor * Real.exp (-p.exteriorRate*t*r)
  have choices (ω : ImbrieModel.Disorder) :
      ∃ V G, (∃ U T, cert ω U T) → cert ω V G := by
    by_cases h : ∃ U T, cert ω U T
    · obtain ⟨U,T,h⟩ := h
      exact ⟨U,T,fun _ => h⟩
    · exact ⟨1,⟨fun _ => ∅,fun _ => 0,fun _ _ _ _ => Commute.zero_right _⟩,fun h' => (h h').elim⟩
  choose V G ok using choices
  have good : ∀ᵐ ω ∂law P, cert ω (V ω) (G ω) := physical.mono fun ω h => ok ω h
  exact ⟨firstRepairedClass P γ t ε p o L ht weight b strength E mE response hull V G
    (good.mono fun _ h => h.2),rfl,rfl,rfl,good.mono fun _ h => h.1⟩

theorem firstClass_of_repair_with_frame (P : DisorderLaw) (γ t ε : ℝ) (p : Prices t) (o : ℤ) (L : ℕ)
    (ht : 0 ≤ t) (weight : p.κ 1*t ≤ t/40) (b : ℝ) (strength : 2*b ≤ p.strength 1)
    (mE : ∀ s : Config L, Measurable (fun ω => firstInstalledEnergy γ ε o ω s))
    (hull : ∀ i : Fin L, ∀ m, law P {ω | ∃ I ∈ firstCollarComponents ε o L ω,
      NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m)
    (frameOK : ImbrieModel.Disorder → Frame L → Prop)
    (physical : ∀ᵐ ω ∂law P, ∃ (V : Frame L) (G : Interaction L (FirstIndex L)),
      frameOK ω V ∧ inEigenbasis V (boxHam γ ω o L) =
        bareInstalled γ o ω (isolated (firstBad ε o L ω)) + (waiting γ ε o ω L).total + G.total ∧
      G.Intervals ∧ G.Bounded (t/40) b ∧
      ∀ i a r, ClearAt (firstCollarComponents ε o L ω) i r →
        tail V i a r ≤ p.exteriorFactor * Real.exp (-p.exteriorRate*t*r)) :
    ∃ x : ScaleClass P γ t p o L 1,
      x.energy = firstInstalledEnergy γ ε o ∧ x.paid = firstCollarComponents ε o L ∧
      x.active = x.paid ∧ ∀ᵐ ω ∂law P, frameOK ω (x.U ω) := by
  apply firstClass_of_repair_with_energy_and_frame P γ t ε p o L ht weight b strength
    (firstInstalledEnergy γ ε o) mE (firstInstalled_response γ ε o L (p.slope_nn 1)) hull frameOK
  filter_upwards [physical] with ω h
  simpa only [firstInstalled_diagonal] using h

theorem firstClass_of_repair (P : DisorderLaw) (γ t ε : ℝ) (p : Prices t) (o : ℤ) (L : ℕ)
    (ht : 0 ≤ t) (weight : p.κ 1*t ≤ t/40) (b : ℝ) (strength : 2*b ≤ p.strength 1)
    (mE : ∀ s : Config L, Measurable (fun ω => firstInstalledEnergy γ ε o ω s))
    (hull : ∀ i : Fin L, ∀ m, law P {ω | ∃ I ∈ firstCollarComponents ε o L ω,
      NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m)
    (physical : ∀ᵐ ω ∂law P, ∃ (V : Frame L) (G : Interaction L (FirstIndex L)),
      inEigenbasis V (boxHam γ ω o L) =
        bareInstalled γ o ω (isolated (firstBad ε o L ω)) + (waiting γ ε o ω L).total + G.total ∧
      G.Intervals ∧ G.Bounded (t/40) b ∧
      ∀ i a r, ClearAt (firstCollarComponents ε o L ω) i r →
        tail V i a r ≤ p.exteriorFactor * Real.exp (-p.exteriorRate*t*r)) :
    ∃ x : ScaleClass P γ t p o L 1,
      x.energy = firstInstalledEnergy γ ε o ∧ x.paid = firstCollarComponents ε o L ∧
      x.active = x.paid := by
  obtain ⟨x,energy,paid,active,_⟩ := firstClass_of_repair_with_frame P γ t ε p o L ht
    weight b strength mE hull (fun _ _ => True) (physical.mono fun _ ⟨V,G,h⟩ => ⟨V,G,trivial,h⟩)
  exact ⟨x,energy,paid,active⟩

def firstLieRatio (t : ℝ) : ℝ :=
  4*Real.exp 1*(3*Real.exp (3*(t/20))*(Real.exp (-t)/Real.exp (-t/20))) / (t/20-t/40)

def firstObservationFactor (t : ℝ) : ℝ :=
  2 * Real.exp (t/20) / (1 - firstLieRatio t)

def firstFrameFactor (t : ℝ) : ℝ :=
  (2 + 4*firstObservationFactor t/(1-Real.exp (-(t/40)))) * Real.exp (2*(t/40))

/-- The frame in the physical first repair, expressed in the seed basis. -/
def firstRepairFrameValue (γ t : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (L : ℕ) : Op L :=
  let ε := Real.exp (-t/20)
  (((isolated (firstBad ε o L ω)).toList.map (bareGate γ o ω)).prod : Frame L).val *
    NormedSpace.exp (∑ i ∈ regularSites L o ε ω,
      swGenerator (bareEnergy ω o) (flipTerm γ ω o i))

/-- The physical repaired operator, before installing its ordinary residual diagonal. -/
theorem physical_first_repair_with_frame (P : DisorderLaw) (γ t : ℝ) (p : Prices t)
    (o : ℤ) (L : ℕ) (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (exteriorFactor : firstFrameFactor t ≤ p.exteriorFactor) (exteriorRate : p.exteriorRate ≤ 1/40) :
    let ε := Real.exp (-t/20)
    ∀ᵐ ω ∂law P, ∃ (V : Frame L) (G : Interaction L (FirstIndex L)),
      V.val = firstRepairFrameValue γ t o ω L ∧
      inEigenbasis V (boxHam γ ω o L) =
        bareInstalled γ o ω (isolated (firstBad ε o L ω)) + (waiting γ ε o ω L).total + G.total ∧
      G.Intervals ∧ G.Bounded (t/40) (Real.exp (-(11*t/8))) ∧
      ∀ i a r, ClearAt (firstCollarComponents ε o L ω) i r →
        tail V i a r ≤ p.exteriorFactor * Real.exp (-p.exteriorRate*t*r) := by
  intro ε
  have ht0 : 0 ≤ t := by linarith
  have hν : 0 < t/40 := by linarith
  filter_upwards [first_step_observables_with_frame_ae P γ t ht size] with ω start
  let B := firstBad ε o L ω
  let C := isolated B
  let g := bareGate γ o ω (L := L)
  let S := (C.toList.map g).prod
  obtain ⟨W, F, form, fi, fb, obs, _, Wframe⟩ := start o L
  obtain ⟨G, _, repaired, _, gi, gb⟩ := bare_parallel_repair γ o ω B W F hν.le
    (Real.exp_pos _).le fi fb form
  refine ⟨S*W,G,?_,?_,gi,fun j => (gb j).trans (padded_price t ht),?_⟩
  · exact congrArg (fun A => S.val * A) Wframe
  · rw [waiting_total]
    exact repaired
  · intro i a r _
    have ctrl (j : Fin L) : ControlledOn {j} (ball j 1) (g j).val := (bareGate_spec γ o ω j).1
    have comm (j : Fin L) (hj : j ∈ C.toList) (k : Fin L) (hk : k ∈ C.toList) :
        Commute (g j) (g k) := by
      by_cases ne : j=k
      · subst k; exact Commute.refl _
      · have hjc := Finset.mem_toList.mp hj
        have hkc := Finset.mem_toList.mp hk
        exact gates_commute (ctrl j) (ctrl k)
          (far hkc (Finset.mem_filter.mp hjc).1 ne)
          (far hjc (Finset.mem_filter.mp hkc).1 (Ne.symm ne))
    have qlt : firstLieRatio t < 1 := (first_scale_prices t ht).1
    have hF : 0 ≤ firstObservationFactor t :=
      div_nonneg (by positivity) (sub_nonneg.mpr qlt.le)
    have hden : 0 ≤ 1-Real.exp (-(t/40)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hK : 0 ≤ firstFrameFactor t := by unfold firstFrameFactor; positivity
    have decay : Real.exp (-(t/40)*(r:ℝ)) ≤ Real.exp (-p.exteriorRate*t*r) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right exteriorRate ht0
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg r)
      linarith
    exact (repaired_tail W C.toList g (fun j _ => ctrl j) comm hF hν
      (fun j d l => (obs j d l).2) i a r).trans
      (mul_le_mul exteriorFactor decay (Real.exp_pos _).le (hK.trans exteriorFactor))

/-- Physical class member after one positive-coupling scale. The listed
inequalities compare scalar prices; the field response, exceptional law
and frame estimates are proved from the random Hamiltonian. -/
theorem physical_scale_one_with_frame (P : DisorderLaw) (γ t : ℝ) (p : Prices t) (o : ℤ) (L : ℕ)
    (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (weight : p.κ 1*t ≤ t/40) (strength : 2*Real.exp (-(11*t/8)) ≤ p.strength 1)
    (density : 24 * (P.densityBound : ℝ) ≤ Real.exp (t/40))
    (hullFactor : 24 ≤ p.hullFactor) (hullRate : p.hullRate ≤ 1/1200)
    (exteriorFactor : firstFrameFactor t ≤ p.exteriorFactor) (exteriorRate : p.exteriorRate ≤ 1/40) :
    ∃ x : ScaleClass P γ t p o L 1,
      x.energy = firstInstalledEnergy γ (Real.exp (-t/20)) o ∧
      x.paid = firstCollarComponents (Real.exp (-t/20)) o L ∧ x.active = x.paid ∧
      ∀ᵐ ω ∂law P, (x.U ω).val =
        (((isolated (firstBad (Real.exp (-t/20)) o L ω)).toList.map (bareGate γ o ω)).prod : Frame L).val *
          NormedSpace.exp (∑ i ∈ regularSites L o (Real.exp (-t/20)) ω,
            swGenerator (bareEnergy ω o) (flipTerm γ ω o i)) := by
  let ε := Real.exp (-t/20)
  have ht0 : 0 ≤ t := by linarith
  apply firstClass_of_repair_with_frame P γ t ε p o L ht0 weight _ strength
    (measurable_firstInstalledEnergy γ ε o)
    (law_first_collar_hullPrice P p (by linarith) density hullFactor hullRate o)
    (fun ω V => V.val = _)
  exact physical_first_repair_with_frame P γ t p o L ht size exteriorFactor exteriorRate

theorem physical_scale_one (P : DisorderLaw) (γ t : ℝ) (p : Prices t) (o : ℤ) (L : ℕ)
    (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (weight : p.κ 1*t ≤ t/40) (strength : 2*Real.exp (-(11*t/8)) ≤ p.strength 1)
    (density : 24 * (P.densityBound : ℝ) ≤ Real.exp (t/40))
    (hullFactor : 24 ≤ p.hullFactor) (hullRate : p.hullRate ≤ 1/1200)
    (exteriorFactor : firstFrameFactor t ≤ p.exteriorFactor) (exteriorRate : p.exteriorRate ≤ 1/40) :
    ∃ x : ScaleClass P γ t p o L 1,
      x.energy = firstInstalledEnergy γ (Real.exp (-t/20)) o ∧
      x.paid = firstCollarComponents (Real.exp (-t/20)) o L ∧ x.active = x.paid := by
  obtain ⟨x,energy,paid,active,_⟩ := physical_scale_one_with_frame P γ t p o L ht size
    weight strength density hullFactor hullRate exteriorFactor exteriorRate
  exact ⟨x,energy,paid,active⟩

end ImbrieModel.Multiscale
