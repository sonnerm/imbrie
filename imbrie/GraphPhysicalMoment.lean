import imbrie.GraphPhysicalRectangle

/-! # Joint inverse-gap moment of the installed energy increments of a passing run

The rectangle law `law_physical_gap_rectangle_nonzero` is applied to every subfamily
of pivots and fed into `law_tree_moment_of_hereditary_rectangles`. The event
`passingNonzero` is measurable: on it the physical snapshots coincide with the
measurable extended ones, so it is cut out by the extended pass tests. -/

noncomputable section
open MBL Finset Matrix MeasureTheory BoundedMBL.Interaction BoundedMBL.DressedWindowMoment
open scoped ENNReal
namespace ImbrieModel.GraphRotation
open GraphPivotReservation GraphReadWindowColumn GraphTreeJacobian Multiscale Multiscale.JointWindow

variable {L n : ℕ}

theorem passNonzero_measurable (ε : ℝ) (F : Family L) (hi : ℕ)
    (E : Disorder → Config L → ℝ) (b : Disorder → Rows F)
    (mE : ∀ s, Measurable fun ω => E ω s) (mb : ∀ i s, Measurable fun ω => b ω i s) :
    MeasurableSet {ω | PassNonzero ε F hi (E ω) (b ω)} := by
  classical
  simp only [PassNonzero, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun s => ?_
  have mg : Measurable fun ω => gap (E ω) (F.flip i.val) s :=
    (mE s).sub (mE _)
  have set_eq : {ω | b ω i.val s ≠ 0 → ε^(F.degree i.val) ≤ |gap (E ω) (F.flip i.val) s| ∧
      |b ω i.val s / gap (E ω) (F.flip i.val) s| ≤ ε^(19*F.degree i.val)} =
      {ω | b ω i.val s = 0} ∪ ({ω | ε^(F.degree i.val) ≤ |gap (E ω) (F.flip i.val) s|} ∩
        {ω | |b ω i.val s / gap (E ω) (F.flip i.val) s| ≤ ε^(19*F.degree i.val)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    tauto
  rw [set_eq]
  exact (measurableSet_eq_fun (mb _ _) measurable_const).union
    ((measurableSet_le measurable_const mg.abs).inter
      (measurableSet_le ((mb _ _).div mg).abs measurable_const))

/-- The event testing only nonzero physical rows is measurable. -/
theorem passingNonzero_measurable (γ ε : ℝ) (he : 0 < ε) (o : ℤ) (L N K : ℕ) :
    MeasurableSet {ω | passingNonzero γ ω o L N ε K} := by
  induction K with
  | zero => simp [passingNonzero]
  | succ k ih =>
    have eq : {ω | passingNonzero γ ω o L N ε (k+1)} = {ω | passingNonzero γ ω o L N ε k} ∩
        {ω | let X := snapshot γ ω o L N (extended ε) k
          PassNonzero ε (families L N k) (cut (k+1)) X.energy X.rows} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, passingNonzero]
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨h1, by rw [snapshot_agrees_nonzero γ ω o L N he k h1]; exact h2⟩
      · rintro ⟨h1,h2⟩
        exact ⟨h1, by rw [← snapshot_agrees_nonzero γ ω o L N he k h1]; exact h2⟩
    rw [eq]
    exact ih.inter (passNonzero_measurable ε _ _ _ _ (snapshot_measurable γ ε o L N k).1
      (snapshot_measurable γ ε o L N k).2)

/-- Joint inverse-gap fractional moment for the uncapped installed gap sums
on the event testing nonzero physical rows. Every subfamily of the pivots
inherits the hypotheses of `law_physical_gap_rectangle_nonzero`, which gives
the hereditary rectangle bound at scale one. -/
theorem law_physical_gap_moment_nonzero (P : DisorderLaw) (S : Finset ℤ) (γ ε : ℝ) (o : ℤ) (N K : ℕ)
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
      ((|stepGap (snapshot γ ω o L N physical (stage u)).energy sites rows (J u)|⁻¹) ^ p) ∂law P) ≤
      (cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) p) ^ S.card := by
  classical
  intro t r η v room good
  have η2 : η < 2 := GraphFloorResponse.column_lt_two room
  let F : Set Disorder := {ω | passingNonzero γ ω o L N ε K}
  let gaps := fun (u : S) (ω : Disorder) =>
    stepGap (snapshot γ ω o L N (extended ε) (stage u)).energy sites rows (J u)
  have agree (ω : Disorder) (h : ω ∈ F) (u : S) :
      gaps u ω = stepGap (snapshot γ ω o L N physical (stage u)).energy sites rows (J u) := by
    simp only [gaps]
    rw [snapshot_agrees_nonzero γ ω o L N he _ (passingNonzero_before γ ω o L N ε (stages u) h)]
  have mg (u : S) : Measurable (gaps u) :=
    Finset.measurable_fun_sum _ fun j _ =>
      ((snapshot_measurable γ ε o L N (stage u)).1 _).sub
        ((snapshot_measurable γ ε o L N (stage u)).1 _)
  have rect : RectangleBound (law P) gaps F 1
      ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) Finset.univ := by
    intro T _ rad
    by_cases neg : ∃ i ∈ T, rad i < 0
    · obtain ⟨i,hi,lt⟩ := neg
      have empty : F ∩ {ω | ∀ i ∈ T, |gaps i ω| ≤ rad i} = ∅ := by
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
    have bound := law_physical_gap_rectangle_nonzero P S' γ ε o N K sites rows (J ∘ ι)
      (stage ∘ ι) (piv ∘ ι) (fun u => stages _) (fun u w => lam _ _) (inj.comp ιinj)
      (fun u w => nested _ _) (fun e => owns _) (fun e w => priv _ _) (fun e => address _)
      he small coupling 0 (rad ∘ ι) (fun u => neg _ (ιmem u)) room (fun e => good (ι e))
    refine le_trans (measure_mono ?_) (bound.trans_eq ?_)
    · rintro ω ⟨hF,hw⟩
      refine ⟨hF, fun u => ?_⟩
      simp only [Function.comp_apply, Pi.zero_apply, sub_zero]
      rw [← agree ω hF]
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
  have moment := law_tree_moment_of_hereditary_rectangles P gaps mg Finset.univ F η2 hp0 hp1 rect
  rw [Finset.card_univ, Fintype.card_coe] at moment
  refine le_trans (le_of_eq ?_) moment
  refine setLIntegral_congr_fun (passingNonzero_measurable γ ε he o L N K) fun ω hω => ?_
  exact Finset.prod_congr rfl fun u _ => by rw [agree ω hω u]

/-- Joint inverse-gap moment for the actual installed endpoint gaps of a spin
path, on the event testing nonzero physical rows. -/
theorem law_physical_endpoint_moment_nonzero (P : DisorderLaw) (S : Finset ℤ) (γ ε : ℝ) (o : ℤ) (N K : ℕ)
    (sites : Fin n → Fin L) (σ : ℕ → Config L) (path : ∀ j : Fin n, flip (σ j.val) (sites j) = σ (j.val+1))
    (lo hi stage : S → ℕ) (ordered : ∀ e, lo e ≤ hi e) (fits : ∀ e, hi e ≤ n) (piv : S → Fin n)
    (stages : ∀ e, stage e ≤ K) (address : ∀ e, o+((sites (piv e)).val : ℤ) = e.val)
    (he : 0 < ε) (small : ε ≤ 1) (coupling : |γ| ≤ ε^19)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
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
    (∫⁻ ω in {ω | passingNonzero γ ω o L N ε K}, ∏ u : S,
      let E := (snapshot γ ω o L N physical (stage u)).energy
      ENNReal.ofReal ((|E (σ (hi u)) - E (σ (lo u))|⁻¹) ^ p) ∂law P) ≤
      (cost ((2*(P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1/(2-η))) p) ^ S.card := by
  intro J t r η v lam inj nested owns priv room good
  have bound := law_physical_gap_moment_nonzero P S γ ε o N K sites (fun j => σ j.val) J stage piv
    stages lam inj nested owns priv address he small coupling hp0 hp1 room good
  have eq (E : Config L → ℝ) (u : S) : stepGap E sites (fun j => σ j.val) (J u) =
      E (σ (hi u)) - E (σ (lo u)) := stepGap_interval E sites σ path _ _ (ordered u) (fits u)
  simpa only [eq] using bound

end ImbrieModel.GraphRotation
