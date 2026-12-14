import imbrie.RepairedLieField
import imbrie.TransverseRepresentative
import imbrie.CorrectedStartup
import imbrie.Regular

/-! # The first repaired bank and its grouped clear-field response -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FirstField
open ParallelRepair
variable {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem padded_piece (F G : Interaction L ι) (S : Frame L)
    (reg : ∀ j, G.region j = pad 2 (F.region j))
    (terms : ∀ j, G.term j = inEigenbasis S (F.term j)) (W : Region L) :
    G.piece W = ∑ U : Region L, if pad 2 U = W then inEigenbasis S (F.piece U) else 0 := by
  unfold Interaction.piece
  calc
    _ = ∑ j, if pad 2 (F.region j) = W then inEigenbasis S (F.term j) else 0 := by
      simp only [reg,terms]
    _ = ∑ j, ∑ U : Region L, if pad 2 U = W then
        (if F.region j = U then inEigenbasis S (F.term j) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (F.region j)]
      · simp
      · intro U _ h
        simp [Ne.symm h]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U _
      by_cases active : pad 2 U = W
      · simp only [active,ite_true,inEigenbasis,Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        by_cases eq : F.region j = U <;> simp [eq]
      · simp [active]

/-- Compare the two transported banks *after* grouping their coefficients
on identical supports. Padding may merge several old supports, which costs
only the triangle inequality. One top-level unitary is used at both ends. -/
theorem padded_response (F : Interaction L ι) (F' : Interaction L κ)
    (G : Interaction L ι) (G' : Interaction L κ) (S : Frame L)
    (fi : F.Intervals) (fi' : F'.Intervals)
    (reg : ∀ j, G.region j = pad 2 (F.region j))
    (reg' : ∀ j, G'.region j = pad 2 (F'.region j))
    (terms : ∀ j, G.term j = inEigenbasis S (F.term j))
    (terms' : ∀ j, G'.term j = inEigenbasis S (F'.term j))
    {ν : ℝ} (hn : 0 ≤ ν) :
    responseMass ν G G' ≤ Real.exp (4*ν)*responseMass ν F F' := by
  unfold responseMass
  calc
    _ ≤ ∑ W : Region L, ∑ U : Region L,
        if pad 2 U = W then Real.exp (ν*W.card)*‖F.piece U-F'.piece U‖ else 0 := by
      apply Finset.sum_le_sum
      intro W _
      rw [padded_piece F G S reg terms, padded_piece F' G' S reg' terms', ← Finset.sum_sub_distrib]
      apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.exp_pos _).le).trans
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro U _
      by_cases eq : pad 2 U = W
      · simp only [eq,ite_true,← inEigenbasis_sub,norm_inEigenbasis,le_refl]
      · simp [eq]
    _ = ∑ U : Region L, Real.exp (ν*(pad 2 U).card)*‖F.piece U-F'.piece U‖ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U _
      rw [Finset.sum_eq_single (pad 2 U)]
      · simp
      · intro W _ h
        simp [Ne.symm h]
      · simp
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro U _
      by_cases z : F.piece U-F'.piece U = 0
      · simp [z]
      have U_interval : ∀ i ∈ U, ∀ j ∈ U, Finset.Icc i j ⊆ U := by
        by_cases nz : F.piece U = 0
        · have nz' : F'.bySupport.term U ≠ 0 := fun eq => z (by
            change F'.piece U = 0 at eq
            simp [nz,eq])
          obtain ⟨j,hj,hj'⟩ := F'.bySupport_witness U nz'
          exact hj ▸ fi' j hj'
        · obtain ⟨j,hj,hj'⟩ := F.bySupport_witness U nz
          exact hj ▸ fi j hj'
      have card : ((pad 2 U).card : ℝ) ≤ (U.card : ℝ)+4 := by exact_mod_cast pad_card U_interval 2
      rw [← mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left card hn])) (norm_nonneg _)

private theorem gates_local (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (L : ℕ) :
    ∀ j ∈ (isolated (firstBad ε o L ω)).toList,
      MFI.SupportedOn (ball j 1) (bareGate γ o ω j).val :=
  fun j _ => (bareGate_spec γ o ω j).1.support

private theorem isolated_gates_commute (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (L : ℕ) :
    ∀ j ∈ (isolated (firstBad ε o L ω)).toList,
      ∀ k ∈ (isolated (firstBad ε o L ω)).toList, Commute (bareGate γ o ω j) (bareGate γ o ω k) := by
  intro j hj k hk
  by_cases eq : j=k
  · subst k
    exact Commute.refl _
  have cj := Finset.mem_toList.mp hj
  have ck := Finset.mem_toList.mp hk
  exact gates_commute (bareGate_spec γ o ω j).1 (bareGate_spec γ o ω k).1
    (far ck (Finset.mem_filter.mp cj).1 eq) (far cj (Finset.mem_filter.mp ck).1 (Ne.symm eq))

/-- The ordinary nonlinear interaction in the actual first repaired frame,
with a deterministic radius-two padding of every support. -/
def repairedBank (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (L : ℕ) :
    Interaction L (FirstIndex L) where
  region j := pad 2 ((lie γ ε o ω L).region j)
  term j := inEigenbasis (repairFrame γ ε o ω) ((lie γ ε o ω L).term j)
  supported j := product_supported _ _ (gates_local γ ε o ω L)
    (isolated_gates_commute γ ε o ω L) ((lie γ ε o ω L).supported j)

theorem repairedBank_total (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (L : ℕ) :
    (repairedBank γ ε o ω L).total = inEigenbasis (repairFrame γ ε o ω) (lie γ ε o ω L).total := by
  simp only [repairedBank,Interaction.total,inEigenbasis,Finset.mul_sum,Finset.sum_mul]

theorem repairedBank_bounds (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (L : ℕ)
    {ν b : ℝ} (hn : 0 ≤ ν) (hb : 0 ≤ b) (intervals : (lie γ ε o ω L).Intervals)
    (bound : (lie γ ε o ω L).Bounded ν b) :
    (repairedBank γ ε o ω L).Intervals ∧ (repairedBank γ ε o ω L).Bounded ν (5*Real.exp (4*ν)*b) := by
  obtain ⟨G,reg,terms,_,gi,gb⟩ := parallel_transport _ _ (gates_local γ ε o ω L)
    (isolated_gates_commute γ ε o ω L) (lie γ ε o ω L) intervals hn hb bound
  have eq : G = repairedBank γ ε o ω L := by
    obtain ⟨r,F,s⟩ := G
    have R := funext reg
    have T := funext terms
    dsimp only at R T
    subst r F
    rfl
  rw [← eq]
  exact ⟨gi,gb⟩

theorem repairedBank_measurable (γ ε : ℝ) (o : ℤ) (L : ℕ) :
    ClearDiagonalField.MeasurableBank (fun ω => repairedBank γ ε o ω L) := by
  have m := (generator_bank γ ε o L).correction (bareFlips_bank γ o L) (accepted_bank γ ε o L)
  have S := repairFrame_measurable γ ε o L
  constructor
  · intro j
    change Measurable fun ω => inEigenbasis (repairFrame γ ε o ω) ((lie γ ε o ω L).term j)
    unfold inEigenbasis
    exact ((continuous_subtype_val.measurable.comp S).mul (m.term j)).mul
      (continuous_star.measurable.comp (continuous_subtype_val.measurable.comp S))
  · rintro (j|j) W <;> exact MeasurableSet.const (pad 2 j = W)

theorem repairedBank_response (γ ε : ℝ) (o : ℤ) (X Y : ImbrieModel.Disorder) (L : ℕ)
    {ν : ℝ} (hn : 0 ≤ ν)
    (same : repairFrame (L:=L) γ ε o X = repairFrame γ ε o Y)
    (ix : (lie γ ε o X L).Intervals) (iy : (lie γ ε o Y L).Intervals) :
    responseMass ν (repairedBank γ ε o X L) (repairedBank γ ε o Y L) ≤
      Real.exp (4*ν)*responseMass ν (lie γ ε o X L) (lie γ ε o Y L) := by
  apply padded_response _ _ _ _ (repairFrame γ ε o Y) ix iy (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) hn
  intro j
  exact congrArg (fun W => inEigenbasis W ((lie γ ε o X L).term j)) same

/-- Clipping changes the bank only on a null set and makes clear secants
available at every longitudinal fiber, including null disorder samples. -/
def startupBank (γ ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (L : ℕ) :
    Interaction L (FirstIndex L) :=
  let G := (repairedBank γ ε o (clipTransverse ω) L).offPart
  G.select (fun j => ¬Internal (firstCollarComponents ε o L ω) G j)

theorem startupBank_measurable (γ ε : ℝ) (o : ℤ) (L : ℕ) :
    ClearDiagonalField.MeasurableBank (fun ω => startupBank γ ε o ω L) := by
  apply ClearRemainderField.measurable_exterior
  · intro I
    exact measurable_firstCollarComponents_property ε o L (I ∈ ·)
  · apply ClearRemainderField.measurable_offPart
    constructor
    · intro j
      exact ((repairedBank_measurable γ ε o L).term j).comp clipTransverse_measurable
    · intro j S
      exact ((repairedBank_measurable γ ε o L).region j S).preimage clipTransverse_measurable

private theorem hulls_vary (ε : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (i : Fin L) (u v : ℝ)
    (hu : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) u) (o+(i.val:ℤ)))
    (hv : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) v) (o+(i.val:ℤ))) :
    firstCollarComponents ε o L (vary ω (o+(i.val:ℤ)) u) =
      firstCollarComponents ε o L (vary ω (o+(i.val:ℤ)) v) := by
  let X := vary ω (o+(i.val:ℤ)) u
  let Y := vary ω (o+(i.val:ℤ)) v
  have mask : firstBad ε o L X = firstBad ε o L Y := congrArg (·ᶜ) (mask_eq ε o ω i u v hu hv)
  have res (j : Fin L) : SiteResonant ε X (o+(j.val:ℤ)) ↔ SiteResonant ε Y (o+(j.val:ℤ)) := by
    rw [← mem_firstBad (i:=j), ← mem_firstBad (i:=j), mask]
  change contiguousComponents (firstCollarMask ε o L X) = contiguousComponents (firstCollarMask ε o L Y)
  congr 1
  ext j
  simp only [firstCollarMask,Finset.mem_filter,Finset.mem_univ,true_and]
  exact exists_congr fun k => and_congr (res k) Iff.rfl

/-- The actual transported nonlinear bank has the same physical ordinary
bound as the first-scale witness, pointwise after clipping. -/
theorem clipped_repairedBank_bounds (γ t : ℝ) (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ) (ω : ImbrieModel.Disorder) :
    let ε := Real.exp (-t/20)
    let G := repairedBank γ ε o (clipTransverse ω) L
    G.Intervals ∧ G.Bounded (t/40) (Real.exp (-(11*t/8))) := by
  intro ε G
  obtain ⟨_,ints,bd⟩ := bulk_form_with_bounds γ t ht size o L (clipTransverse ω) (clipTransverse_bound ω)
  obtain ⟨gi,gb⟩ := repairedBank_bounds γ ε o (clipTransverse ω) L
    (show 0 ≤ t/40 by linarith) (Real.exp_pos _).le ints bd
  exact ⟨gi,fun j => (gb j).trans (padded_price t ht)⟩

theorem startupBank_bound (γ t : ℝ) (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ) (ω : ImbrieModel.Disorder) :
    let R := startupBank γ (Real.exp (-t/20)) o ω L
    R.Intervals ∧ R.Bounded (t/40) (2*Real.exp (-(11*t/8))) := by
  intro R
  obtain ⟨gi,gb⟩ := clipped_repairedBank_bounds γ t ht size o L ω
  exact ⟨Interaction.intervals_select ((repairedBank ..).part_intervals gi).2 _,
    Interaction.bounded_select _ ((repairedBank ..).offPart_bound gb)⟩

/-- The complete exterior startup remainder has a volume-independent
grouped secant at any fixed nonnegative spatial weight. The same theorem
holds at every longitudinal point after choosing the bounded representative. -/
theorem startupBank_secant (ν : ℝ) (hn : 0 ≤ ν) :
    ∃ z₀ C : ℝ, 0 < z₀ ∧ 0 < C ∧ ∀ (γ t : ℝ), 1000 ≤ t → |γ| = Real.exp (-t) →
      let ε := Real.exp (-t/20)
      |γ|/ε ≤ z₀ → ∀ (ω : ImbrieModel.Disorder) (o : ℤ) (L : ℕ) (i : Fin L) (u v : ℝ),
        let f := vary ω (o+(i.val:ℤ))
        Clear (firstCollarComponents ε o L (f u)) i → Clear (firstCollarComponents ε o L (f v)) i →
        responseMass ν (startupBank γ ε o (f u) L) (startupBank γ ε o (f v) L) ≤
          C*(|γ|^2/ε^3)*|u-v| := by
  obtain ⟨z₀,D,hz₀,hD,lieResp⟩ := lie_response_at ν hn
  refine ⟨z₀,2*Real.exp (4*ν)*D,hz₀,by positivity,?_⟩
  intro γ t ht size ε small ω o L i u v f hu hv
  let X := clipTransverse (f u)
  let Y := clipTransverse (f v)
  let G := repairedBank γ ε o X L
  let H := repairedBank γ ε o Y L
  have ru := nonresonant_of_clear hu
  have rv := nonresonant_of_clear hv
  have pay := hulls_vary ε o ω i u v ru rv
  have same := repairFrame_vary γ ε o (clipTransverse ω) i u v ru rv
  have ix := (bulk_form_with_bounds γ t ht size o L X (clipTransverse_bound _)).2.1
  have iy := (bulk_form_with_bounds γ t ht size o L Y (clipTransverse_bound _)).2.1
  have z : 0 < |γ| := size ▸ Real.exp_pos _
  have smallCut : ε ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have cost := lieResp z (Real.exp_pos _) smallCut small (clipTransverse ω) (clipTransverse_bound ω)
    o L i u v ru rv
  have g := repairedBank_response γ ε o X Y L hn same ix iy
  have h := ClearRemainderField.offPart_response_le G H ν
  have selec := ClearRemainderField.exterior_response_le (firstCollarComponents ε o L (f u))
    (firstCollarComponents ε o L (f v)) G.offPart H.offPart ν (fun _ => by rw [pay])
  exact selec.trans (h.trans ((mul_le_mul_of_nonneg_left
    (g.trans (mul_le_mul_of_nonneg_left cost (Real.exp_pos _).le)) (by norm_num)).trans_eq (by ring)))

open RegularWeights in
/-- Startup with the actual corrected diagonal and the concrete exterior
interaction, at fixed rates that are independent of the box. -/
theorem attained_regular_first_transition (P : DisorderLaw) :
    ∃ T : ℝ, ∀ (γ t : ℝ), T ≤ t → |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
      let p := firstPrices t (firstFrameFactor t)
      let ε := Real.exp (-t/20)
      ∃ (seed : ScaleClass P γ t p o L 0) (x : ScaleClass P γ t p o L 1),
        x.energy = (fun ω s => installed γ ε o ω s) ∧ x.paid = firstCollarComponents ε o L ∧
        Regular x 1 (1/4) (Real.exp (-t)) ∧ Nonempty (ScaleStep seed x) := by
  have wpos : 0 ≤ weight 1 := by norm_num [weight]
  obtain ⟨zg,Cg,hzg,hCg,gap⟩ := physical_gap_secant
  obtain ⟨zb,Cb,hzb,hCb,bank⟩ := startupBank_secant (weight 1) wpos
  let T₀ := max 1000 (960*(P.densityBound:ℝ))
  let Tg := max (2/zg) (2*Cg)
  let Tb := max (2/zb) (2*Cb)
  refine ⟨max T₀ (max Tg Tb),?_⟩
  intro γ t high size o L p ε
  have ht₀ : T₀ ≤ t := (le_max_left ..).trans high
  have ht : 1000 ≤ t := (le_max_left ..).trans ht₀
  have ht' : max Tg Tb ≤ t := (le_max_right ..).trans high
  obtain ⟨smallG,feeG⟩ := response_prices hzg hCg ((le_max_left ..).trans ht') size
  obtain ⟨smallB,feeB⟩ := response_prices hzb hCb ((le_max_right ..).trans ht') size
  let E (ω : ImbrieModel.Disorder) (s : Config L) := installed γ ε o ω s
  let G (ω : ImbrieModel.Disorder) := repairedBank γ ε o (clipTransverse ω) L
  let V (ω : ImbrieModel.Disorder) := physicalFrame (L:=L) γ ε o (clipTransverse ω)
  have resp : GapResponse o (firstCollarComponents ε o L) E (Real.exp (-t)) := by
    intro ω s u i _ x y
    dsimp only
    intro hx hy
    have est := gap γ t ht size smallG (clipTransverse ω) (clipTransverse_bound ω) o L i x y s u hx hy
    exact est.trans (mul_le_mul_of_nonneg_right feeG (abs_nonneg _))
  have half : Real.exp (-t) ≤ p.slope 1 := by
    change Real.exp (-t) ≤ 1/2
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp t])
  have cap : GapResponse o (firstCollarComponents ε o L) E (p.slope 1) := by
    intro ω s u i ne x y
    dsimp only
    intro hx hy
    exact (resp ω s u i ne x y hx hy).trans (mul_le_mul_of_nonneg_right half (abs_nonneg _))
  have cost : 2*(2*Real.exp (-(11*t/8))) ≤ p.strength 1 := by
    have fee : 4 ≤ Real.exp (t/4) := by linarith [Real.add_one_le_exp (t/4)]
    rw [← mul_assoc,show (2:ℝ)*2=4 by norm_num]
    refine (mul_le_mul_of_nonneg_right fee (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; norm_num [p,firstPrices]; ring
  have siteWeight : p.κ 1*t ≤ t/40 := by norm_num [p,firstPrices]; linarith
  have density : 24*(P.densityBound:ℝ) ≤ Real.exp (t/40) := by
    have hd := (le_max_right ..).trans ht₀
    linarith [Real.add_one_le_exp (t/40)]
  have hull := law_first_collar_hullPrice P p (by linarith) density (by rfl) (by rfl) o (L:=L)
  have good : ∀ᵐ ω ∂law P,
      inEigenbasis (V ω) (boxHam γ ω o L) =
        diagonal (fun s => (E ω s : ℂ)) + (waiting γ ε o ω L).total + (G ω).offPart.total ∧
      (G ω).offPart.Intervals ∧ (G ω).offPart.Bounded (t/40) (2*Real.exp (-(11*t/8))) ∧
      ∀ i a r, ClearAt (firstCollarComponents ε o L ω) i r →
        tail (V ω) i a r ≤ p.exteriorFactor * Real.exp (-p.exteriorRate*t*r) := by
    filter_upwards [physical_first_repair_with_frame P γ t p o L ht size (by rfl) (by rfl),
      clipTransverse_ae P] with ω physical clip
    obtain ⟨W,_,frame,_,_,_,ext⟩ := physical
    have sameFrame : V ω = W := Subtype.ext (by
      dsimp only [V]
      rw [clip,physicalFrame_value]
      exact frame.symm)
    obtain ⟨gi,gb⟩ := clipped_repairedBank_bounds γ t ht size o L ω
    refine ⟨?_,((G ω).part_intervals gi).2,(G ω).offPart_bound gb,by simpa only [sameFrame] using ext⟩
    have amp : ∀ j, |transverse ω j| ≤ 1 := by simpa only [clip] using clipTransverse_bound ω
    have form := physicalFrame_form γ t ht size o L ω amp
    have gtotal : (G ω).total = inEigenbasis (repairFrame γ ε o ω) (lie γ ε o ω L).total := by
      dsimp only [G]
      rw [clip,repairedBank_total]
    have orig : inEigenbasis (V ω) (boxHam γ ω o L) =
        diagonal (fun s => (firstInstalledEnergy γ ε o ω s : ℂ)) + (waiting γ ε o ω L).total +
        (G ω).total := by
      dsimp only [V]
      rw [clip,form,firstInstalled_diagonal,waiting_total,gtotal]
    have en : E ω = residualInstalledEnergy (firstInstalledEnergy γ ε o) G ω := by
      funext s
      change physicalEnergy γ ε o (clipTransverse ω) s = _
      rw [clip,physicalEnergy_eq_corrected γ t ht size o ω amp]
      simp only [correctedEnergy,repairedShift,residualInstalledEnergy,gtotal,ε]
    rw [en]
    exact orig.trans (residualInstalled_form (firstInstalledEnergy γ ε o) G ω _)
  let x := firstRepairedClass P γ t ε p o L (by linarith) siteWeight _ cost E
    (fun s => (physicalEnergy_measurable γ ε o s).comp clipTransverse_measurable) cap hull V
    (fun ω => (G ω).offPart) good
  have regular : Regular x 1 (1/4) (Real.exp (-t)) := by
    have m : 1 ≤ budget 1 (1/4) t 1 := by norm_num [budget,decay]
    refine ⟨resp,fun I => measurable_firstCollarComponents_property ε o L (I ∈ ·),?_⟩
    change RegularBank o (firstCollarComponents ε o L) (fun ω => startupBank γ ε o ω L)
      (weight 1) (budget 1 (1/4) t 1*Real.exp (-2*(1/4)*t*((1:ℕ):ℝ))) (budget 1 (1/4) t 1)
    simp only [Nat.cast_one]
    refine ⟨startupBank_measurable γ ε o L,?_,?_⟩
    · intro ω _ _ j
      apply (((startupBank_bound γ t ht size o L ω).2.weaken
        (show weight 1 ≤ t/40 by norm_num [weight]; linarith)) j).trans
      have two : 2 ≤ Real.exp (7*t/8) := by linarith [Real.add_one_le_exp (7*t/8)]
      calc
        _ ≤ Real.exp (7*t/8)*Real.exp (-(11*t/8)) :=
          mul_le_mul_of_nonneg_right two (Real.exp_pos _).le
        _ = Real.exp (-2*(1/4)*t*1) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le m
    · intro ω i u v f hu hv
      have est := bank γ t ht size smallB ω o L i u v hu hv
      have one : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact est.trans (mul_le_mul_of_nonneg_right (feeB.trans (one.trans m)) (abs_nonneg _))
  have frame : ∀ᵐ ω ∂law P, (x.U ω).val = firstRepairFrameValue γ t o ω L := by
    filter_upwards [clipTransverse_ae P] with ω clip
    change (V ω).val = _
    rw [show V ω = physicalFrame γ ε o ω by simp only [V,clip],physicalFrame_value]
  exact ⟨initialClass P γ t ht size o L,x,rfl,rfl,regular,
    first_transition_of_frame P γ t ht₀ size o L x rfl frame⟩

end ImbrieModel.Multiscale.FirstField
