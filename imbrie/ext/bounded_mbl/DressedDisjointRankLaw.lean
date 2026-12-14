import imbrie.ext.bounded_mbl.SupportRankResponse
import imbrie.ext.bounded_mbl.L1GapWindow

/-! # Original-law joint windows for dressed gaps with disjoint flips -/

open MBL MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace BoundedMBL.SupportRankResponse
open Multiscale
variable {L n : ℕ}

private theorem fiber_at_pivot (p : Fin n → Fin L) (inj : Function.Injective p)
    (ω : Disorder) (x : Fin n → ℝ) (j : Fin n) : fiber p ω x (p j).val=x j := by
  have hit : ∃ k, (p k).val=(p j).val := ⟨j,rfl⟩
  simp [fiber,hit,inj (Fin.ext hit.choose_spec)]

private theorem measurable_fiber (p : Fin n → Fin L) :
    Measurable (fun z : Disorder × (Fin n → ℝ) => fiber p z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hit : ∃ i, (p i).val=j
  · have eq : (fun z : Disorder × (Fin n → ℝ) => fiber p z.1 z.2 j) = (fun z => z.2 hit.choose) := by
      funext z
      simp [fiber,hit]
    rw [eq]
    exact (measurable_pi_apply hit.choose).comp measurable_snd
  · have eq : (fun z : Disorder × (Fin n → ℝ) => fiber p z.1 z.2 j) = (fun z => z.1 j) := by
      funext z
      simp [fiber,hit]
    rw [eq]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Replacing all distinct pivots by independent draws preserves the common
infinite field law. The draws are indexed in the order of the tested rows. -/
theorem law_map_pivot_fiber (p : Fin n → Fin L) (inj : Function.Injective p) :
    (law.prod (Measure.pi fun _ : Fin n => WeakLink.unif)).map
      (fun z => fiber p z.1 z.2)=law := by
  classical
  let P := Finset.univ.image (fun i : Fin n => (p i).val)
  have memP (j : ℕ) : j∈P ↔ ∃ i, (p i).val=j := by simp [P]
  unfold law
  refine Measure.eq_infinitePi _ fun T W mW => ?_
  rw [Measure.map_apply (measurable_fiber p) (MeasurableSet.pi T.countable_toSet fun i _ => mW i)]
  have pre : (fun z : Disorder × (Fin n → ℝ) => fiber p z.1 z.2) ⁻¹' Set.pi (↑T) W =
      Set.pi (↑(T \ P)) W ×ˢ Set.pi Set.univ (fun i : Fin n => if (p i).val∈T then W (p i).val else Set.univ) := by
    ext ⟨ω,x⟩
    simp only [Set.mem_preimage,Set.mem_pi,Finset.mem_coe,Set.mem_prod,Set.mem_univ,
      forall_const,Finset.mem_sdiff]
    constructor
    · intro h
      refine ⟨fun j hj => ?_,fun i => ?_⟩
      · have off : ¬∃ i, (p i).val=j := fun hi => hj.2 ((memP j).mpr hi)
        simpa [fiber,off] using h j hj.1
      · by_cases yes : (p i).val∈T
        · simpa only [fiber_at_pivot p inj,yes,ite_eq_left] using h (p i).val yes
        · simp [yes]
    · rintro ⟨left,right⟩ j hj
      by_cases hit : ∃ i, (p i).val=j
      · obtain ⟨i,rfl⟩ := hit
        simpa only [fiber_at_pivot p inj,hj,ite_eq_left] using right i
      · simpa [fiber,hit] using left j ⟨hj,fun hp => hit ((memP j).mp hp)⟩
  let selected := (Finset.univ : Finset (Fin n)).filter fun i => (p i).val∈T
  have eq : selected.image (fun i => (p i).val)=T∩P := by
    ext j
    simp only [selected,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,memP]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨hi,i,rfl⟩
    · rintro ⟨hj,i,rfl⟩
      exact ⟨i,hj,rfl⟩
  have prod : (∏ i : Fin n, WeakLink.unif (if (p i).val∈T then W (p i).val else Set.univ))=
      ∏ j ∈ T∩P,WeakLink.unif (W j) := by
    calc
      _ = ∏ i : Fin n, if (p i).val∈T then WeakLink.unif (W (p i).val) else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases yes : (p i).val∈T <;> simp [yes]
      _ = _ := by
        rw [← eq,Finset.prod_image (fun i _ j _ h => inj (Fin.ext h)),← Finset.prod_filter]
  rw [pre,Measure.prod_prod,Measure.infinitePi_pi _ (fun i _ => mW i),Measure.pi_pi,prod,
    mul_comm,Finset.prod_inter_mul_prod_sdiff]

/-- Integrate a conditional finite-dimensional probability bound without
conditioning on an event that uses any of the current pivot fields. -/
theorem law_pivot_fibers_le (p : Fin n → Fin L) (inj : Function.Injective p)
    (A E : Set Disorder) (mA : MeasurableSet A) (mE : MeasurableSet E)
    (prior : ∀ ω x, fiber p ω x∈A ↔ ω∈A) (c : ℝ≥0∞)
    (bound : ∀ ω∈A, (Measure.pi fun _ : Fin n => WeakLink.unif) {x | fiber p ω x∈E}≤c) :
    law (A∩E)≤law A*c := by
  let upd := fun z : Disorder × (Fin n → ℝ) => fiber p z.1 z.2
  calc
    law (A∩E) = ∫⁻ ω, (Measure.pi fun _ : Fin n => WeakLink.unif) {x | fiber p ω x∈A∩E} ∂law := by
      conv_lhs => rw [← law_map_pivot_fiber p inj]
      rw [Measure.map_apply (measurable_fiber p) (mA.inter mE),Measure.prod_apply (measurable_fiber p (mA.inter mE))]
      rfl
    _ ≤ ∫⁻ ω, A.indicator (fun _ => c) ω ∂law := by
      apply lintegral_mono
      intro ω
      by_cases yes : ω∈A
      · rw [Set.indicator_of_mem yes]
        exact (measure_mono fun _ h => h.2).trans (bound ω yes)
      · rw [Set.indicator_of_notMem yes]
        have empty : {x | fiber p ω x∈A∩E}=∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun x hx => yes ((prior ω x).mp hx.1)
        change (Measure.pi fun _ : Fin n => WeakLink.unif) {x | fiber p ω x ∈ A∩E} ≤ 0
        rw [empty,measure_empty]
    _ = _ := by rw [lintegral_indicator_const mA,mul_comm]

/-- A fiberwise inverse secant gives a joint window bound under the
original infinite field law, with any invariant prior event factored out. -/
theorem law_windows_of_fiber_inverse (p : Fin n → Fin L) (inj : Function.Injective p)
    (A F : Set Disorder) (mA : MeasurableSet A) (mF : MeasurableSet F)
    (prior : ∀ ω x, fiber p ω x∈A ↔ ω∈A)
    (gap : Disorder → Fin n → ℝ) (mg : ∀ i, Measurable fun ω => gap ω i)
    (center r : Fin n → ℝ) {K : ℝ≥0}
    (inv : ∀ base∈A, ∀ x y : Fin n → ℝ, fiber p base x ∈ F → fiber p base y ∈ F →
      (∑ i, |x i-y i|) ≤ K*(∑ i, |gap (fiber p base x) i-gap (fiber p base y) i|)) :
    law (A∩(F∩{ω | ∀ i, |gap ω i-center i|≤r i}))≤law A*
      ((K:ℝ≥0∞)^n*∏ i, ENNReal.ofReal (r i)) := by
  have mW : MeasurableSet {ω | ∀ i, |gap ω i-center i|≤r i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le ((mg i).sub_const _).abs measurable_const
  apply law_pivot_fibers_le p inj _ _ mA (mF.inter mW) prior
  intro base hbase
  let G (x : Fin n → ℝ) := gap (fiber p base x)
  let E := {x | fiber p base x∈ F∩{ω | ∀ i, |gap ω i-center i|≤r i}}
  have h := l1_cube_window G E center r (K:=K)
    (fun x hx y hy => inv base hbase x y hx.1 hy.1) (fun x hx i => hx.2 i)
  simpa only [Fintype.card_fin] using h

private theorem law_windows_of_fiber_lower (p : Fin n → Fin L) (inj : Function.Injective p)
    (A F : Set Disorder) (mA : MeasurableSet A) (mF : MeasurableSet F)
    (prior : ∀ ω x, fiber p ω x∈A ↔ ω∈A)
    (gap : Disorder → Fin n → ℝ) (mg : ∀ i, Measurable fun ω => gap ω i)
    (center r : Fin n → ℝ) {γ : ℝ} (pos : 0<γ)
    (lower : ∀ base∈A, ∀ x y : Fin n → ℝ, fiber p base x ∈ F → fiber p base y ∈ F →
      γ*(∑ i, |x i-y i|) ≤ ∑ i, |gap (fiber p base x) i-gap (fiber p base y) i|) :
    law (A∩(F∩{ω | ∀ i, |gap ω i-center i|≤r i}))≤law A*
      ((ENNReal.ofReal γ⁻¹)^n*∏ i, ENNReal.ofReal (r i)) := by
  let K : ℝ≥0 := ⟨γ⁻¹,inv_nonneg.mpr pos.le⟩
  have k : (K:ℝ≥0∞) = ENNReal.ofReal γ⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [← k]
  apply law_windows_of_fiber_inverse p inj A F mA mF prior gap mg center r
  intro base hb x y hx hy
  rw [show (K:ℝ)=γ⁻¹ from rfl,mul_comm,← div_eq_mul_inv]
  apply (le_div_iff₀ pos).mpr
  rw [mul_comm]
  exact lower base hb x y hx hy

private theorem response_energy_measurable {ι : Type} [Fintype ι] {H : Disorder → Hulls L}
    {R : Disorder → Interaction L ι} {μ q : ℝ} (control : RemainderResponse H R μ q) (u : Config L) :
    Measurable fun ω => (R ω).energy u := by
  simp only [Interaction.energy]
  exact Finset.measurable_sum _ fun j _ => Complex.measurable_re.comp (control.term_measurable j u u)

/-- Gaps after installing the diagonal of a supportwise responsive
interaction. The values are the actual corrected bare energies. -/
def installedGap {ι : Type} [Fintype ι] (Δ : ℝ) (R : Disorder → Interaction L ι)
    (s t : Fin n → Config L) (ω : Disorder) (a : Fin n) : ℝ :=
  (bareEnergy Δ ω 0 L (s a)+(R ω).energy (s a))-
    (bareEnergy Δ ω 0 L (t a)+(R ω).energy (t a))

theorem installedGap_measurable {ι : Type} [Fintype ι] {H : Disorder → Hulls L}
    {R : Disorder → Interaction L ι} {μ q : ℝ} (control : RemainderResponse H R μ q)
    (Δ : ℝ) (s t : Fin n → Config L) (a : Fin n) :
    Measurable fun ω => installedGap Δ R s t ω a := by
  exact ((measurable_bareEnergy Δ 0 (s a)).add (response_energy_measurable control (s a))).sub
    ((measurable_bareEnergy Δ 0 (t a)).add (response_energy_measurable control (t a)))

/-- Joint dressed-gap windows for pairwise disjoint flip sets. Clearance is
required at every intermediate corner used for the coordinate interpolation
of two points in the chosen fiber domain. The constant per row is independent
of the box size, the number of rows, and the unresampled fields. -/
theorem installed_disjoint_windows_law {ι : Type} [Fintype ι] {H : Disorder → Hulls L}
    {R : Disorder → Interaction L ι} {μ q : ℝ} (hμ : 0<μ) (small : q/μ<2)
    (control : RemainderResponse H R μ q) (Δ : ℝ)
    (s t : Fin n → Config L) (sep : ∀ j a b, s a j≠t a j → s b j≠t b j → a=b)
    (p : Fin n → Fin L) (inj : Function.Injective p) (flip : ∀ a, s a (p a)≠t a (p a))
    (A F : Set Disorder) (mA : MeasurableSet A) (mF : MeasurableSet F)
    (prior : ∀ ω x, fiber p ω x∈A ↔ ω∈A)
    (corners : ∀ base∈A, ∀ x y : Fin n → ℝ, fiber p base x∈F → fiber p base y∈F → HybridClear H p base x y)
    (center r : Fin n → ℝ) :
    law (A∩(F∩{ω | ∀ a, |installedGap Δ R s t ω a-center a|≤r a}))≤law A*
      ((ENNReal.ofReal ((2-q/μ)⁻¹))^n*∏ a, ENNReal.ofReal (r a)) := by
  apply law_windows_of_fiber_lower p inj A F mA mF prior (installedGap Δ R s t)
    (installedGap_measurable control Δ s t) center r (sub_pos.mpr small)
  intro base hb x y hx hy
  exact installed_inverse hμ control Δ s t sep p inj flip base y x (corners base hb y x hy hx)

/-- Finite histories of actual diagonal installations obey the same joint
law, with the sum of their column costs reserved in the lower margin. -/
theorem history_disjoint_windows_law {idx : ℕ → Type} [∀ k, Fintype (idx k)]
    (Δ : ℝ) (m : ℕ) (μ q : ℕ → ℝ) (H : ℕ → Disorder → Hulls L)
    (R : (k : ℕ) → Disorder → Interaction L (idx k)) (E : ℕ → Disorder → Config L → ℝ)
    (start : ∀ ω u, E 0 ω u=bareEnergy Δ ω 0 L u)
    (step : ∀ k < m, ∀ ω u, E (k+1) ω u=E k ω u+(R k ω).energy u)
    (hμ : ∀ k < m, 0<μ k) (control : ∀ k < m, RemainderResponse (H k) (R k) (μ k) (q k))
    (small : (∑ k∈Finset.range m, q k/μ k)<2)
    (s t : Fin n → Config L) (sep : ∀ j a b, s a j≠t a j → s b j≠t b j → a=b)
    (p : Fin n → Fin L) (inj : Function.Injective p) (flip : ∀ a, s a (p a)≠t a (p a))
    (A F : Set Disorder) (mA : MeasurableSet A) (mF : MeasurableSet F)
    (prior : ∀ ω x, fiber p ω x∈A ↔ ω∈A)
    (corners : ∀ base∈A, ∀ x y : Fin n → ℝ, fiber p base x∈F → fiber p base y∈F →
      ∀ k < m, HybridClear (H k) p base x y)
    (center r : Fin n → ℝ) :
    law (A∩(F∩{ω | ∀ a, |(E m ω (s a)-E m ω (t a))-center a|≤r a})) ≤ law A*
      ((ENNReal.ofReal ((2-∑ k∈Finset.range m,q k/μ k)⁻¹))^n*∏ a, ENNReal.ofReal (r a)) := by
  have meas (k : ℕ) (hk : k ≤ m) (u : Config L) : Measurable fun ω => E k ω u := by
    induction k with
    | zero => simpa only [start] using measurable_bareEnergy Δ 0 u
    | succ k ih =>
      have lt : k < m := Nat.lt_of_succ_le hk
      simp only [step k lt]
      exact (ih lt.le).add (response_energy_measurable (control k lt) u)
  apply law_windows_of_fiber_lower p inj A F mA mF prior
    (fun ω a => E m ω (s a)-E m ω (t a)) (fun a => (meas m le_rfl (s a)).sub (meas m le_rfl (t a)))
    center r (sub_pos.mpr small)
  intro base hb x y hx hy
  exact history_inverse Δ m μ q H R E start step hμ control s t sep p inj flip base y x
    (corners base hb y x hy hx)

/-- Joint windows for the exact diagonal of the globally rotated physical
XXZ Hamiltonian after its first ratio-screened sweep. -/
theorem physical_sweep_disjoint_windows_law :
    ∃ δ K : ℝ, 0<δ ∧ 0<K ∧ ∀ {J x : ℝ}, 0<x → x≤δ → |J|=x^2 →
      ∀ (Δ : ℝ) (L n : ℕ) (s t : Fin n → Config L),
      (∀ j a b, s a j≠t a j → s b j≠t b j → a=b) →
      ∀ (p : Fin n → Fin L), Function.Injective p → (∀ a, s a (p a)≠t a (p a)) →
      ∀ (A F : Set Disorder), MeasurableSet A → MeasurableSet F →
      (∀ ω v, fiber p ω v∈A ↔ ω∈A) →
      (∀ base∈A, ∀ v w : Fin n → ℝ, fiber p base v∈F → fiber p base w∈F →
        HybridClear (PhysicalRatioLookahead.hulls J Δ x) p base v w) →
      ∀ center r : Fin n → ℝ,
      let gap (ω : Disorder) (a : Fin n) :=
        ((PhysicalRatioLookahead.rotated J Δ x ω) (s a) (s a)).re-
          ((PhysicalRatioLookahead.rotated J Δ x ω) (t a) (t a)).re
      law (A∩(F∩{ω | ∀ a, |gap ω a-center a|≤r a}))≤law A*
        ((ENNReal.ofReal ((2-K*|J|)⁻¹))^n*∏ a, ENNReal.ofReal (r a)) := by
  obtain ⟨δ,K,hδ,hK,run⟩ := PhysicalRatioLookahead.scaled_diagonal_response
  refine ⟨δ,K,hδ,hK,?_⟩
  intro J x hx small hop Δ L n s t sep p inj flip A F mA mF prior corners center r gap
  obtain ⟨cap,response,diag⟩ := run hx small hop Δ L
  have allowance : K*x^2/1<2 := by linarith
  have est := installed_disjoint_windows_law (by norm_num : (0:ℝ)<1) allowance
    response Δ s t sep p inj flip A F mA mF prior corners center r
  simpa only [installedGap,← diag,gap,div_one,hop] using est

/-- When the tested pivots are separated by more than the first comparison
window diameter, physical endpoint clearance already guarantees all the
intermediate clear corners. -/
theorem physical_sweep_separated_windows_law :
    ∃ δ K : ℝ, 0<δ ∧ 0<K ∧ ∀ {J x : ℝ}, 0<x → x≤δ → |J|=x^2 →
      ∀ (Δ : ℝ) (L n : ℕ) (s t : Fin n → Config L),
      (∀ j a b, s a j≠t a j → s b j≠t b j → a=b) →
      ∀ (p : Fin n → Fin L),
      (∀ a b, a≠b → (p a).val+12 < (p b).val ∨ (p b).val+12 < (p a).val) →
      (∀ a, s a (p a)≠t a (p a)) →
      ∀ A : Set Disorder, MeasurableSet A → (∀ ω v, fiber p ω v∈A ↔ ω∈A) →
      ∀ center r : Fin n → ℝ,
      let gap (ω : Disorder) (a : Fin n) :=
        ((PhysicalRatioLookahead.rotated J Δ x ω) (s a) (s a)).re-
          ((PhysicalRatioLookahead.rotated J Δ x ω) (t a) (t a)).re
      law (A∩{ω | (∀ a, ∀ I∈PhysicalRatioLookahead.hulls J Δ x ω, ¬NearHull (p a) I) ∧
        ∀ a, |gap ω a-center a|≤r a}) ≤ law A*
        ((ENNReal.ofReal ((2-K*|J|)⁻¹))^n*∏ a, ENNReal.ofReal (r a)) := by
  obtain ⟨δ,K,hδ,hK,run⟩ := physical_sweep_disjoint_windows_law
  refine ⟨δ,K,hδ,hK,?_⟩
  intro J x hx small hop Δ L n s t sep p spaced flip A mA prior center r gap
  have inj : Function.Injective p := by
    intro a b same
    by_contra ne
    obtain h|h := spaced a b ne <;> simp only [same] at h <;> omega
  let F := {ω : Disorder | ∀ a, ∀ I∈PhysicalRatioLookahead.hulls J Δ x ω, ¬NearHull (p a) I}
  have mF : MeasurableSet F := measurable_mask_property J Δ x (L:=L)
    (fun M => ∀ a, ∀ I∈firstFootprints M, ¬NearHull (p a) I)
  have corners (base : Disorder) (_ : base∈A) (v w : Fin n → ℝ)
      (hv : fiber p base v∈F) (hw : fiber p base w∈F) :
      HybridClear (PhysicalRatioLookahead.hulls J Δ x) p base v w :=
    physical_hybrid_clear J Δ x p spaced base v w hv hw
  exact run hx small hop Δ L n s t sep p inj flip A F mA mF prior corners center r

end BoundedMBL.SupportRankResponse
