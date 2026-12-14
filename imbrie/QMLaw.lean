import imbrie.Model
import imbrie.QMSigma

/-!
# QMLaw: Lemma M1 for the project's disorder law `ImbrieModel.law P`

Core of **Lemma M1** of `imbrie/machine_readout_run.md` (§4, line 231 at `17a2a67`) for the actual
law of `imbrie/Model.lean` (`law P = streamLaw P 0 ⊗ (streamLaw P 1 ⊗ streamLaw P 2)`, each
`streamLaw P a = Measure.infinitePi (fun x => P.marginal (x, a))`), in the exact form of
`imbrie/CP2_Cylinders.md` (lines 7–9) and of the draft `cp2_ref/CP2_ModelLaw.lean`, which was not
connected to `Model.lean`. The paper supplies: `law P` is the product of the marginals over
`ℤ × Fin 3`; each event is a cylinder over its coordinate set; the sets are pairwise disjoint.

* `toDisorder : ((ℤ × Fin 3) → ℝ) ≃ᵐ Disorder`, `coord ω (x, 0) = field ω x`,
  `coord ω (x, 1) = transverse ω x`, `coord ω (x, 2) = bond ω x` (all `rfl`).
* `law_preserving`: `MeasurePreserving toDisorder (Measure.infinitePi P.marginal) (law P)`, so
  `law_apply`: `law P s = infinitePi P.marginal (toDisorder ⁻¹' s)` for EVERY set `s`.
* `DependsOnCoords E T`: two disorders with the same coordinates on `T` are both in `E` or both
  outside.
* **`law_iInter_eq_prod`** (headline): `law P (⋂ i ∈ S, E i) = ∏ i ∈ S, law P (E i)` for a finset
  `S`, pairwise disjoint `T i` (`i ∈ S`) and `DependsOnCoords (E i) (T i)`: an EQUALITY of outer
  measures, with no measurability of any `E i` (the draft's exact form survives).
  `law_iInter_le_prod` is the inequality.

Hypotheses hold for every `DisorderLaw P` (no density or support condition is used; only that
the marginals are probability measures).
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory ImbrieModel

namespace QMLaw

/-- The three channels of a disorder from a function of `Fin 3`. -/
def splitThree : (Fin 3 → (ℤ → ℝ)) ≃ᵐ (ℤ → ℝ) × ((ℤ → ℝ) × (ℤ → ℝ)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => (ℤ → ℝ)) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℤ → ℝ)) MeasurableEquiv.finTwoArrow)

theorem splitThree_preserving (v : Fin 3 → Measure (ℤ → ℝ)) [∀ i, IsProbabilityMeasure (v i)] :
    MeasurePreserving splitThree (Measure.pi v) ((v 0).prod ((v 1).prod (v 2))) := by
  have h1 := measurePreserving_piFinSuccAbove v 0
  have h2 := measurePreserving_finTwoArrow_vec (v 1) (v 2)
  have h2' : MeasurePreserving MeasurableEquiv.finTwoArrow
      (Measure.pi (fun j : Fin 2 => v ((0 : Fin 3).succAbove j))) ((v 1).prod (v 2)) := by
    convert h2 using 2
    funext j
    fin_cases j <;> rfl
  exact ((MeasurePreserving.id (v 0)).prod h2').comp h1

/-- Disorders as functions of the coordinates `(x, c)`, `c = 0` field, `1` transverse, `2` bond. -/
def toDisorder : ((ℤ × Fin 3) → ℝ) ≃ᵐ Disorder :=
  ((MeasurableEquiv.piCongrLeft (fun _ : ℤ × Fin 3 => ℝ)
    (Equiv.prodComm (Fin 3) ℤ)).symm.trans (MeasurableEquiv.curry (Fin 3) ℤ ℝ)).trans splitThree

/-- The coordinates of a disorder. -/
def coord (ω : Disorder) : ℤ × Fin 3 → ℝ := toDisorder.symm ω

@[simp] theorem coord_zero (ω : Disorder) (x : ℤ) : coord ω (x, 0) = field ω x := rfl
@[simp] theorem coord_one (ω : Disorder) (x : ℤ) : coord ω (x, 1) = transverse ω x := rfl
@[simp] theorem coord_two (ω : Disorder) (x : ℤ) : coord ω (x, 2) = bond ω x := rfl

@[simp] theorem coord_toDisorder (f : (ℤ × Fin 3) → ℝ) : coord (toDisorder f) = f :=
  toDisorder.symm_apply_apply f

theorem field_toDisorder (f : (ℤ × Fin 3) → ℝ) (x : ℤ) : field (toDisorder f) x = f (x, 0) := by
  rw [← coord_zero, coord_toDisorder]

theorem transverse_toDisorder (f : (ℤ × Fin 3) → ℝ) (x : ℤ) :
    transverse (toDisorder f) x = f (x, 1) := by
  rw [← coord_one, coord_toDisorder]

theorem bond_toDisorder (f : (ℤ × Fin 3) → ℝ) (x : ℤ) : bond (toDisorder f) x = f (x, 2) := by
  rw [← coord_two, coord_toDisorder]

/-- `law P` is the image of the product of the marginals over all coordinates. -/
theorem law_preserving (P : DisorderLaw) :
    MeasurePreserving toDisorder (Measure.infinitePi P.marginal) (law P) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : ℤ × Fin 3 => ℝ) (Equiv.prodComm (Fin 3) ℤ)
  have he : MeasurePreserving e
      (Measure.infinitePi (fun p : Fin 3 × ℤ => P.marginal (p.2, p.1)))
      (Measure.infinitePi P.marginal) :=
    ⟨e.measurable, Measure.infinitePi_map_piCongrLeft P.marginal (Equiv.prodComm (Fin 3) ℤ)⟩
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin 3) ℤ ℝ)
      (Measure.infinitePi (fun p : Fin 3 × ℤ => P.marginal (p.2, p.1)))
      (Measure.pi (streamLaw P)) := by
    refine ⟨(MeasurableEquiv.curry (Fin 3) ℤ ℝ).measurable, ?_⟩
    rw [Measure.infinitePi_map_curry (fun a x => P.marginal (x, a))]
    exact Measure.infinitePi_eq_pi (streamLaw P)
  exact (splitThree_preserving (streamLaw P)).comp (hc.comp (he.symm e))

/-- Every set, measurable or not: `law P s` is the outer measure of its preimage. -/
theorem law_apply (P : DisorderLaw) (s : Set Disorder) :
    law P s = Measure.infinitePi P.marginal (toDisorder ⁻¹' s) :=
  ((law_preserving P).measure_preimage_equiv s).symm

/-- `E` depends only on the coordinates in `T`. -/
def DependsOnCoords (E : Set Disorder) (T : Set (ℤ × Fin 3)) : Prop :=
  ∀ ⦃ω ω' : Disorder⦄, (∀ k ∈ T, coord ω k = coord ω' k) → ω ∈ E → ω' ∈ E

namespace DependsOnCoords

variable {E : Set Disorder} {T : Set (ℤ × Fin 3)}

theorem iff (h : DependsOnCoords E T) {ω ω' : Disorder}
    (hω : ∀ k ∈ T, coord ω k = coord ω' k) : ω ∈ E ↔ ω' ∈ E :=
  ⟨h hω, h fun k hk => (hω k hk).symm⟩

/-- The same notion on the product space of coordinates, as Mathlib's `DependsOn`. -/
theorem dependsOn_preimage (h : DependsOnCoords E T) :
    DependsOn (· ∈ toDisorder ⁻¹' E) T := by
  intro f g hfg
  have hc : ∀ k ∈ T, coord (toDisorder f) k = coord (toDisorder g) k := by
    intro k hk
    rw [coord_toDisorder, coord_toDisorder]
    exact hfg k hk
  exact propext (h.iff hc)

end DependsOnCoords

/-- **M1 for `law P`** (finset form, exact). -/
theorem law_iInter_eq_prod (P : DisorderLaw) {ι : Type*} (S : Finset ι)
    (T : ι → Set (ℤ × Fin 3)) (E : ι → Set Disorder)
    (hT : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (T i) (T j))
    (hE : ∀ i ∈ S, DependsOnCoords (E i) (T i)) :
    law P (⋂ i ∈ S, E i) = ∏ i ∈ S, law P (E i) := by
  rw [law_apply, Set.preimage_iInter₂,
    QMSigma.dependsOn_outer_product P.marginal S T (fun i => toDisorder ⁻¹' E i) hT
      (fun i hi => (hE i hi).dependsOn_preimage)]
  exact Finset.prod_congr rfl fun i _ => (law_apply P (E i)).symm

/-- The inequality form. -/
theorem law_iInter_le_prod (P : DisorderLaw) {ι : Type*} (S : Finset ι)
    (T : ι → Set (ℤ × Fin 3)) (E : ι → Set Disorder)
    (hT : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (T i) (T j))
    (hE : ∀ i ∈ S, DependsOnCoords (E i) (T i)) :
    law P (⋂ i ∈ S, E i) ≤ ∏ i ∈ S, law P (E i) :=
  (law_iInter_eq_prod P S T E hT hE).le

end QMLaw
