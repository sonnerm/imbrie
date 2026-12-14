import imbrie.ext.bounded_mbl.WindowBasis
import imbrie.ext.bounded_mbl.MatchedGapTree
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

/-! # Borel choice of a controlled local eigenbasis including at degeneracies -/

open MBL Matrix MBL.Imbrie MeasureTheory Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL

theorem compact_selector {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (R : Set (X × Y)) (closed : IsClosed R) (exists' : ∀ x, ∃ y, (x,y)∈R) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (x,f x)∈R := by
  obtain ⟨π,cont,onto⟩ := exists_nat_bool_continuous_surjective_of_compact Y
  let φ := π ∘ cantorSetHomeomorphNatToBool
  have hc : Continuous φ := cont.comp cantorSetHomeomorphNatToBool.continuous
  have sur : Function.Surjective φ := onto.comp cantorSetHomeomorphNatToBool.surjective
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let fiber (x : X) : Set cantorSet := {t | (x,φ t)∈R}
  have non (x) : (fiber x).Nonempty := by
    obtain ⟨y,hy⟩ := exists' x
    obtain ⟨t,rfl⟩ := sur y
    exact ⟨t,hy⟩
  have least (x) := ((closed.preimage (continuous_const.prodMk hc)).isCompact :
    IsCompact (fiber x)).exists_isLeast (non x)
  choose t ht using least
  have meas : Measurable (fun x => ((t x : cantorSet):ℝ)) := by
    apply measurable_of_Iic; intro a
    let P := {z : X × cantorSet | (z.1,φ z.2)∈R ∧ (z.2:ℝ)≤a}
    have hp : IsClosed P := (closed.preimage (continuous_fst.prodMk (hc.comp continuous_snd))).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
    have eq : (fun x => ((t x : cantorSet):ℝ)) ⁻¹' Iic a = Prod.fst '' P := by
      ext x; constructor
      · exact fun h => ⟨(x,t x),⟨(ht x).1,h⟩,rfl⟩
      · rintro ⟨⟨x,u⟩,⟨hu,ha⟩,rfl⟩
        exact le_trans (show ((t x):ℝ)≤u from (ht x).2 hu) ha
    rw [eq]; exact (isClosedMap_fst_of_compactSpace _ hp).measurableSet
  exact ⟨φ ∘ t,hc.measurable.comp meas.subtype_mk,fun x => (ht x).1⟩

/-- A closed constraint on a compact target has a Borel selector on its
feasible matrices, with the designated value on the complement. -/
theorem compact_selector_partial {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (R : Set (X × Y)) (closed : IsClosed R) (fallback : Y) :
    ∃ f : X → Y,Measurable f ∧ (∀ x,(∃ y,(x,y)∈R) → (x,f x)∈R) ∧
      ∀ x,(¬∃ y,(x,y)∈R) → f x=fallback := by
  classical
  let F := {x | ∃ y,(x,y)∈R}
  have fc : IsClosed F := by
    have same : F=Prod.fst '' R := by
      ext x
      exact ⟨fun ⟨y,h⟩ => ⟨(x,y),h,rfl⟩,fun ⟨⟨_,y⟩,h,rfl⟩ => ⟨y,h⟩⟩
    rw [same]
    exact isClosedMap_fst_of_compactSpace _ closed
  let R' := {p : F × Y | (p.1.val,p.2)∈R}
  have rc : IsClosed R' := closed.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨g,mg,sel⟩ := compact_selector R' rc (fun x => x.property)
  let f (x : X) := if h : x∈F then g ⟨x,h⟩ else fallback
  refine ⟨f,measurable_of_restrict_of_restrict_compl fc.measurableSet ?_ ?_,?_,?_⟩
  · change Measurable fun x : F => f x.val
    have on (x : F) : f x.val=g x := dite_eq_left x.property
    simpa only [on] using mg
  · change Measurable fun x : ↥(Fᶜ) => f x.val
    have off (x : ↥(Fᶜ)) : f x.val=fallback := dite_eq_right x.property
    simpa only [off] using (measurable_const : Measurable fun _ : ↥(Fᶜ) => fallback)
  · intro x h
    have on : f x=g ⟨x,h⟩ := dite_eq_left h
    rw [on]
    exact sel ⟨x,h⟩
  · exact fun x h => dite_eq_right (show x∉F from h)

/-- One Borel function of the local operator supplies a unitary with prescribed
support and flip set. Identical input operators get identical gates. -/
theorem measurable_controlled_diagonalizer {L : ℕ} (F W : Finset (Fin L)) :
    let X := {A : Op L // ControlledOn F W A ∧ A.IsHermitian}
    ∃ f : X → unitaryGroup (Config L) ℂ, Measurable f ∧ ∀ A,
      ControlledOn F W (f A).val ∧ (inEigenbasis (f A) A.val).IsDiag := by
  intro X
  let G := unitaryGroup (Config L) ℂ
  have compact : IsCompact (G : Set (Op L)) :=
    (isCompact_closedBall (0 : Op L) 1).of_isClosed_subset isClosed_unitary (by
      intro Y hY
      simpa [Metric.mem_closedBall] using (CStarRing.norm_coe_unitary (⟨Y,hY⟩ : unitary (Op L))).le)
  let : CompactSpace G := isCompact_iff_compactSpace.mp compact
  let gate (p : X × G) : Op L := p.2.val
  have ug : Continuous gate := continuous_subtype_val.comp continuous_snd
  have dc : Continuous (fun p : X × G => inEigenbasis p.2 p.1.val) :=
    (ug.mul (continuous_subtype_val.comp continuous_fst)).mul ug.star
  apply compact_selector (R := {p : X × G | ControlledOn F W (gate p) ∧ (inEigenbasis p.2 p.1.val).IsDiag})
  · have fl : IsClosed {p : X × G | FlipsIn F (gate p)} := by
      simp only [FlipsIn,Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_eq (ug.matrix_elem s t) continuous_const
    have sp : IsClosed {p : X × G | MFI.SupportedOn W (gate p)} := by
      simp only [MFI.SupportedOn,Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun P =>
        isClosed_eq (continuous_const.mul ug) (ug.mul continuous_const)
    have di : IsClosed {p : X × G | (inEigenbasis p.2 p.1.val).IsDiag} := by
      simp only [Matrix.IsDiag,Pairwise,Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_eq (dc.matrix_elem s t) continuous_const
    have eq : {p : X × G | ControlledOn F W (gate p)} =
        {p | FlipsIn F (gate p)} ∩ {p | MFI.SupportedOn W (gate p)} := by
      ext p; exact ⟨fun h => ⟨h.flips,h.support⟩,fun h => ⟨h.1,h.2⟩⟩
    exact (eq ▸ fl.inter sp).inter di
  · intro A
    obtain ⟨u,hu,ud⟩ := @exists_controlled_diagonalizer L F W A.val A.property.1 A.property.2
    exact ⟨u,hu,ud⟩

end BoundedMBL
