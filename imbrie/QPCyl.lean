import imbrie.AJGood

/-! # QPCyl · events that depend only on blocks of sites; cylinder hulls; the null member

Round QA (2026-12-07), designer DP, prefix `QP` (the probabilistic half on the run). Design:
`QP_design.md` §2.1; log `QP_DP_log.md`.

Sources. `machine_readout_run.md` (MR) §2.1, §3 (blocks, `Unit_Q`, cylinders, the hull `cyl_Q`,
member (N)); `cover_lemma.md` (CC) D1 and 7.3 ("a cover without a price is free");
`CP2_Event_Prices.md` §2 (a set with the global unit restriction is not itself a cylinder; its
hull is); `CP2_Cylinders.md` (M1 for arbitrary cylinders).

*Block* `x` is the triple `field ω x`, `transverse ω x`, `bond ω x`; `bond ω x` couples the sites
`x` and `x + 1` (`Model.bareEnergy`). `DepOn E T`: membership in `E` does not change when the
coordinates of the blocks outside `T` change. This is MR's "cylinder over `T`" `π_T⁻¹(E')` with
an arbitrary, possibly non-measurable, base `E'`; it is the hypothesis under which the product
bound of agent M1 (`QM*`) applies.

Everything here is proved; nothing is a hypothesis. Non-degenerate instances: `nullEv_ne_univ`,
`mem_nullEv_of`, `cylHull_ne_self` (the hull of a set with the global unit restriction is strictly
larger: CP2 prices §2's correction, as a theorem). -/

set_option autoImplicit false

noncomputable section
open MeasureTheory ImbrieModel

namespace QPCyl

/-! ## Agreement on blocks -/

/-- `ω` and `ω'` have the same three coordinates at every block of `T`. -/
def BlockEq (T : Finset ℤ) (ω ω' : Disorder) : Prop :=
  ∀ x ∈ T, field ω x = field ω' x ∧ transverse ω x = transverse ω' x ∧ bond ω x = bond ω' x

theorem BlockEq.refl (T : Finset ℤ) (ω : Disorder) : BlockEq T ω ω :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

theorem BlockEq.trans {T : Finset ℤ} {ω ω' ω'' : Disorder} (h : BlockEq T ω ω')
    (h' : BlockEq T ω' ω'') : BlockEq T ω ω'' :=
  fun x hx => ⟨(h x hx).1.trans (h' x hx).1, (h x hx).2.1.trans (h' x hx).2.1,
    (h x hx).2.2.trans (h' x hx).2.2⟩

theorem BlockEq.mono {T T' : Finset ℤ} (hT : T' ⊆ T) {ω ω' : Disorder} (h : BlockEq T ω ω') :
    BlockEq T' ω ω' :=
  fun x hx => h x (hT hx)

/-! ## Events that depend only on the blocks of `T` -/

/-- `E` depends only on the blocks of `T` (MR §3: a cylinder over `T`). -/
def DepOn (E : Set Disorder) (T : Finset ℤ) : Prop :=
  ∀ ⦃ω ω' : Disorder⦄, BlockEq T ω ω' → ω ∈ E → ω' ∈ E

namespace DepOn

variable {E F : Set Disorder} {T T' : Finset ℤ}

theorem empty (T : Finset ℤ) : DepOn ∅ T := fun _ _ _ h => h

theorem union (hE : DepOn E T) (hF : DepOn F T) : DepOn (E ∪ F) T :=
  fun _ _ h hm => hm.elim (fun m => Or.inl (hE h m)) (fun m => Or.inr (hF h m))

theorem iUnion {ι : Sort*} {G : ι → Set Disorder} (h : ∀ i, DepOn (G i) T) :
    DepOn (⋃ i, G i) T := by
  intro ω ω' hω hm
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
  exact Set.mem_iUnion.mpr ⟨i, h i hω hi⟩

theorem mono (hE : DepOn E T') (hT : T' ⊆ T) : DepOn E T :=
  fun _ _ h hm => hE (h.mono hT) hm

/-- A set given by a function of the disorder that is determined by the blocks of `T`. -/
theorem of_fun {β : Type*} (g : Disorder → β) (s : Set β)
    (hg : ∀ ω ω' : Disorder, BlockEq T ω ω' → g ω = g ω') : DepOn (g ⁻¹' s) T := by
  intro ω ω' h hm
  change g ω' ∈ s
  rw [← hg ω ω' h]
  exact hm

end DepOn

/-! ## The cylinder hull -/

/-- **The cylinder hull** `cyl_T(A) = π_T⁻¹(π_T(A))` over the blocks of `T` (MR §3). -/
def cylHull (T : Finset ℤ) (A : Set Disorder) : Set Disorder :=
  {ω' | ∃ ω ∈ A, BlockEq T ω ω'}

theorem subset_cylHull (T : Finset ℤ) (A : Set Disorder) : A ⊆ cylHull T A :=
  fun ω h => ⟨ω, h, BlockEq.refl T ω⟩

theorem cylHull_depOn (T : Finset ℤ) (A : Set Disorder) : DepOn (cylHull T A) T := by
  rintro ω ω' h ⟨ω₀, h₀, e⟩
  exact ⟨ω₀, h₀, e.trans h⟩

/-- **The hull is the least `T`-local set containing `A`.** This is how the price of a hull is
reduced to the price of an explicit catalogue: if the catalogue event `C` is `T`-local and covers
`A`, then it covers the hull (CC 7.3: the content is in the price of the *same* sets). -/
theorem cylHull_subset {T : Finset ℤ} {A C : Set Disorder} (hC : DepOn C T) (hA : A ⊆ C) :
    cylHull T A ⊆ C := by
  rintro ω' ⟨ω, h, e⟩
  exact hC e (hA h)

/-- The price of a hull is at most the price of any `T`-local superset of its base. -/
theorem law_cylHull_le (P : DisorderLaw) {T : Finset ℤ} {A C : Set Disorder} (hC : DepOn C T)
    (hA : A ⊆ C) : law P (cylHull T A) ≤ law P C :=
  measure_mono (cylHull_subset hC hA)

/-! ## The unit box of a block and the null member -/

/-- The three coordinates of block `x` lie in `[-1, 1]`. -/
def BlockUnit (ω : Disorder) (x : ℤ) : Prop :=
  |field ω x| ≤ 1 ∧ |transverse ω x| ≤ 1 ∧ |bond ω x| ≤ 1

/-- **The null member** `𝓝_T = (Unit_T)ᶜ` (MR §3 (N)): some block of `T` leaves the unit box. It
is empty when `T` is empty. -/
def nullEv (T : Finset ℤ) : Set Disorder := {ω | ∃ x ∈ T, ¬ BlockUnit ω x}

theorem nullEv_depOn (T : Finset ℤ) : DepOn (nullEv T) T := by
  rintro ω ω' h ⟨x, hx, hu⟩
  refine ⟨x, hx, fun hu' => hu ?_⟩
  obtain ⟨e1, e2, e3⟩ := h x hx
  exact ⟨e1 ▸ hu'.1, e2 ▸ hu'.2.1, e3 ▸ hu'.2.2⟩

theorem mem_nullEv_of {T : Finset ℤ} {ω : Disorder} {x : ℤ} (hx : x ∈ T)
    (h : ¬ BlockUnit ω x) : ω ∈ nullEv T :=
  ⟨x, hx, h⟩

/-- A sample outside the global unit box (`AJGood.UnitBox`) has a block outside it. -/
theorem exists_not_blockUnit {ω : Disorder} (h : ¬ AJGood.UnitBox ω) : ∃ x, ¬ BlockUnit ω x := by
  by_contra hc
  push Not at hc
  exact h ⟨fun z => (hc z).2.1, fun x => (hc x).1, fun x => (hc x).2.2⟩

theorem unitBox_blockUnit {ω : Disorder} (h : AJGood.UnitBox ω) (x : ℤ) : BlockUnit ω x :=
  ⟨h.2.1 x, h.1 x, h.2.2 x⟩

theorem nullEv_disjoint_unitBox {T : Finset ℤ} {ω : Disorder} (h : AJGood.UnitBox ω) :
    ω ∉ nullEv T := by
  rintro ⟨x, -, hx⟩
  exact hx (unitBox_blockUnit h x)

/-! ## Non-degenerate instances -/

/-- The sample with every coordinate equal to `c`. -/
def constSample (c : ℝ) : Disorder := (fun _ => c, (fun _ => c, fun _ => c))

theorem constSample_unitBox : AJGood.UnitBox (constSample 0) :=
  ⟨fun _ => by simp [transverse, constSample], fun _ => by simp [field, constSample],
    fun _ => by simp [bond, constSample]⟩

/-- `𝓝_{{0}}` is not everything (it misses the zero sample) and not empty (it contains the sample
with every coordinate `2`). -/
theorem nullEv_ne_univ : constSample 0 ∉ nullEv {0} :=
  nullEv_disjoint_unitBox constSample_unitBox

theorem mem_nullEv_two : constSample 2 ∈ nullEv {0} := by
  refine mem_nullEv_of (Finset.mem_singleton_self 0) ?_
  rintro ⟨h, -, -⟩
  simp only [field, constSample] at h
  norm_num at h

/-- **CP2 prices §2's correction, as a theorem.** With the global unit restriction, the hull over
`{0}` of the unit samples strictly contains them: the sample `2` off block `0` with the zero block
`0` lies in the hull but not in the set. -/
theorem cylHull_ne_self :
    cylHull {0} {ω | AJGood.UnitBox ω} ≠ {ω | AJGood.UnitBox ω} := by
  intro h
  let ω₁ : Disorder := (fun x => if x = 0 then 0 else 2, (fun x => if x = 0 then 0 else 2,
    fun x => if x = 0 then 0 else 2))
  have hmem : ω₁ ∈ cylHull {0} {ω | AJGood.UnitBox ω} := by
    refine ⟨constSample 0, constSample_unitBox, ?_⟩
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    simp [field, transverse, bond, constSample, ω₁]
  rw [h] at hmem
  have h1 := hmem.2.1 1
  simp [field, ω₁] at h1

end QPCyl
