import imbrie.ext.bounded_mbl.ChargeSpectrum

/-! # Block-shift windows on a disorder history -/

open MBL MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL

private def feasible (S : Finset ℕ) (h : ℝ) : Set Disorder :=
  {ω | ∀ j ∈ S,ω j+h ∈ Set.Icc (-1:ℝ) 1}

private theorem measurable_feasible (S : Finset ℕ) (h : ℝ) : MeasurableSet (feasible S h) := by
  rw [show feasible S h=⋂ j ∈ S,(fun ω : Disorder => ω j+h) ⁻¹' Set.Icc (-1:ℝ) 1 by ext; simp [feasible]]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ((show Measurable (fun ω : Disorder => ω j+h) by fun_prop) measurableSet_Icc)

private theorem resample_law (j : ℕ) (A : Set Disorder) (ma : MeasurableSet A) :
    law A=(law.prod WeakLink.unif) ((fun p : Disorder × ℝ => Function.update p.1 j p.2) ⁻¹' A) := by
  conv_lhs => rw [← show (law.prod WeakLink.unif).map (fun p : Disorder × ℝ => Function.update p.1 j p.2)=law
    from Anderson.map_update_disorderLaw WeakLink.unif j]
  exact Measure.map_apply measurable_update' ma

private theorem single_move (j : ℕ) (h : ℝ) (A : Set Disorder) (ma : MeasurableSet A) :
    law (feasible {j} h ∩ shiftFields {j} h ⁻¹' A) ≤ law A := by
  let I := Set.Icc (-1:ℝ) 1
  let E := feasible {j} h ∩ shiftFields {j} h ⁻¹' A
  have hm : MeasurableSet E := (measurable_feasible ..).inter (measurable_shiftFields _ _ ma)
  rw [resample_law j _ hm,resample_law j A ma,Measure.prod_apply (measurable_update' hm),Measure.prod_apply (measurable_update' ma)]
  apply lintegral_mono
  intro ω
  let F := Function.update ω j ⁻¹' A
  have mf : MeasurableSet F := measurable_update _ ma
  have hs (x : ℝ) : shiftFields {j} h (Function.update ω j x)=Function.update ω j (x+h) := by
    funext k; by_cases e : k=j <;> simp [e,shiftFields,Function.update_of_ne]
  change WeakLink.unif {x | Function.update ω j x ∈ E} ≤ WeakLink.unif F
  rw [WeakLink.unif,Measure.smul_apply,Measure.smul_apply,Measure.restrict_apply mf]
  simp only [smul_eq_mul]
  apply mul_le_mul_right
  apply (Measure.restrict_le_self (s := I) _).trans
  refine (measure_mono (t := (· + h) ⁻¹' (F ∩ I)) ?_).trans_eq (measure_preimage_add_right volume h _)
  intro x hx
  obtain ⟨b,inA⟩ := hx
  exact ⟨by simpa only [Set.mem_preimage,hs,F] using inA,by simpa [I] using b j (Finset.mem_singleton_self _)⟩

/-- Restricting to translations that stay inside the disorder cube
removes the additive total-variation error. -/
private theorem move_inside (S : Finset ℕ) (h : ℝ) (A : Set Disorder) (ma : MeasurableSet A) :
    law (feasible S h ∩ shiftFields S h ⁻¹' A) ≤ law A := by
  induction S using Finset.induction_on generalizing A with
  | empty => simp [feasible,show shiftFields ∅ h=id by funext ω k; simp [shiftFields]]
  | @insert j S hj ih =>
    let E := feasible S h ∩ shiftFields S h ⁻¹' A
    have hm : MeasurableSet E := (measurable_feasible ..).inter (measurable_shiftFields _ _ ma)
    refine (measure_mono (t := feasible {j} h ∩ shiftFields {j} h ⁻¹' E) ?_).trans
      ((single_move j h E hm).trans (ih A ma))
    rintro ω ⟨bound,hit⟩
    refine ⟨fun i hi => bound i (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hi))),?_,?_⟩
    · intro k hk
      have ne : k ≠ j := fun e => hj (e ▸ hk)
      simpa [shiftFields,ne] using bound k (Finset.mem_insert_of_mem hk)
    · have eq : shiftFields S h (shiftFields {j} h ω)=shiftFields (insert j S) h ω := by
        funext k
        by_cases e : k=j <;> by_cases b : k ∈ S <;> simp_all [shiftFields]
      change shiftFields S h (shiftFields {j} h ω) ∈ A
      rw [eq]; exact hit

/-- Start with coordinate j on the lower face of the cube and translate
the whole block until this coordinate is y. -/
private def fromFace (S : Finset ℕ) (j : ℕ) (ω : Disorder) (y : ℝ) :=
  shiftFields S (y+1) (Function.update ω j (-1))

private theorem measurable_fromFace (S : Finset ℕ) (j : ℕ) :
    Measurable (fun p : Disorder × ℝ => fromFace S j p.1 p.2) := by
  apply Measurable.of_eval
  intro k
  by_cases a : k ∈ S <;> by_cases b : k=j <;>
    simp [fromFace,shiftFields,a,b,Function.update_of_ne] <;> fun_prop

private def minimumAt (S : Finset ℕ) (j : ℕ) : Set Disorder :=
  {ω | ∀ k ∈ S,ω j ≤ ω k}

private theorem measurable_minimumAt (S : Finset ℕ) (j : ℕ) : MeasurableSet (minimumAt S j) := by
  rw [show minimumAt S j=⋂ k ∈ S,{ω : Disorder | ω j ≤ ω k} by ext; simp [minimumAt]]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply k)

private theorem face_covers_minimum (S : Finset ℕ) (j : ℕ) (hj : j ∈ S) (E : Set Disorder)
    (me : MeasurableSet E) :
    law (minimumAt S j ∩ E) ≤ ∫⁻ ω,WeakLink.unif {y | fromFace S j ω y ∈ E} ∂law := by
  let A := minimumAt S j ∩ E
  have ma : MeasurableSet A := (measurable_minimumAt ..).inter me
  let F := (fun p : Disorder × ℝ => fromFace S j p.1 p.2) ⁻¹' E
  have mf : MeasurableSet F := measurable_fromFace S j me
  rw [resample_law j A ma,Measure.prod_apply_symm (measurable_update' ma)]
  change _ ≤ ∫⁻ ω,WeakLink.unif (Prod.mk ω ⁻¹' F) ∂law
  rw [← Measure.prod_apply mf,Measure.prod_apply_symm mf]
  apply lintegral_mono_ae
  have ybound : ∀ᵐ y ∂WeakLink.unif,|y| ≤ 1 := by
    rw [ae_iff]; exact WeakLink.unif_abs_gt_one
  filter_upwards [ybound] with y hy
  let H := {ω | fromFace S j ω y ∈ E}
  have mh : MeasurableSet H := measurable_prodMk_right mf
  refine (measure_mono_ae ?_).trans (move_inside (S.erase j) (-(y+1)) H mh)
  filter_upwards [ae_fields_bounded] with ω bounded
  intro hit
  change Function.update ω j y ∈ A at hit
  obtain ⟨lo,inE⟩ := hit
  constructor
  · intro k hk
    obtain ⟨ne,kS⟩ := Finset.mem_erase.mp hk
    have low := lo k kS
    simp only [Function.update_self,Function.update_of_ne ne] at low
    exact ⟨by linarith,by linarith [(abs_le.mp (bounded k)).2,(abs_le.mp hy).1]⟩
  · change fromFace S j (shiftFields (S.erase j) (-(y+1)) ω) y ∈ E
    suffices eq : fromFace S j (shiftFields (S.erase j) (-(y+1)) ω) y=Function.update ω j y by simpa only [eq]
    funext k
    by_cases eq : k=j
    · subst k; simp [fromFace,shiftFields,hj]
    · by_cases kS : k ∈ S <;> simp [fromFace,shiftFields,kS,eq,Function.update_of_ne]
      ring

/-- A shift coordinate has the uniform law on [-1,1]. A window may be a
union of intervals as long as its total probability on every line is bounded. -/
def ShiftSlice (S : Finset ℕ) (W : Set Disorder) (r : ℝ≥0∞) : Prop :=
  ∀ ω, WeakLink.unif {y | shiftFields S (y+1) ω ∈ W} ≤ r

theorem law_slice_on_faces (S : Finset ℕ) (nonempty : S.Nonempty) (A : Set Disorder)
    (ma : MeasurableSet A) (inv : ∀ ω h,shiftFields S h ω ∈ A ↔ ω ∈ A)
    (W : Set Disorder) (mw : MeasurableSet W) (r : ℝ≥0∞) (slice : ShiftSlice S W r) :
    law (A ∩ W) ≤ r * ∑ j ∈ S, law {ω | Function.update ω j (-1) ∈ A} := by
  let E := A ∩ W
  have me : MeasurableSet E := ma.inter mw
  have cover : E ⊆ ⋃ j ∈ S,minimumAt S j ∩ E := by
    intro ω hit
    obtain ⟨j,hj,lo⟩ := Finset.exists_min_image S ω nonempty
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,lo,hit⟩⟩
  refine (measure_mono cover).trans ((measure_biUnion_finset_le S _).trans ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  let P := {ω | Function.update ω j (-1) ∈ A}
  have mP : MeasurableSet P := (show Measurable (fun ω : Disorder => Function.update ω j (-1:ℝ)) from measurable_update'.comp (measurable_id.prodMk measurable_const)) ma
  apply (face_covers_minimum S j hj E me).trans
  calc
    _ ≤ ∫⁻ ω,P.indicator (fun _ => r) ω ∂law := by
      apply lintegral_mono
      intro ω
      by_cases good : ω ∈ P
      · rw [Set.indicator_of_mem good]
        exact (measure_mono (fun _ hit => hit.2 : {y | fromFace S j ω y ∈ E} ⊆
          {y | fromFace S j ω y ∈ W})).trans (slice _)
      · rw [Set.indicator_of_notMem good]
        change WeakLink.unif {y | fromFace S j ω y ∈ E} ≤ 0
        suffices empty : {y | fromFace S j ω y ∈ E}=∅ by rw [empty,measure_empty]
        exact Set.eq_empty_iff_forall_notMem.mpr fun y hit => good ((inv _ _).mp hit.1)
    _ = _ := lintegral_indicator_const mP _

theorem secant_slice (S : Finset ℕ) (f : Disorder → ℝ) {k : ℝ} (hk : k ≠ 0)
    (sec : ∀ ω h, f (shiftFields S h ω) = f ω + k*h) (c ε : ℝ) :
    ShiftSlice S {ω | |f ω-c| ≤ ε} (ENNReal.ofReal (ε/|k|)) := by
  intro ω
  apply unif_le_of_diameter
  intro x hx y hy
  have bx := abs_le.mp (show |f (shiftFields S (x+1) ω)-c| ≤ ε from hx)
  have by' := abs_le.mp (show |f (shiftFields S (y+1) ω)-c| ≤ ε from hy)
  rw [sec] at bx by'
  have diff : |k*(x-y)| ≤ 2*ε := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,mul_comm] at diff
  calc _ ≤ (2*ε)/|k| := (le_div_iff₀ (abs_pos.mpr hk)).mpr diff
       _ = _ := by ring

/-- A block gap on an invariant history is paid for against a sum of
lower-face laws. The other coordinates retain their independent uniform
law in each summand. No lower bound on the cube-fibre length is needed. -/
theorem law_window_on_faces (S : Finset ℕ) (nonempty : S.Nonempty) (A : Set Disorder)
    (ma : MeasurableSet A) (inv : ∀ ω h,shiftFields S h ω ∈ A ↔ ω ∈ A)
    (f : Disorder → ℝ) (mf : Measurable f) {k : ℝ} (hk : k ≠ 0)
    (sec : ∀ ω h,f (shiftFields S h ω)=f ω+k*h) (c ε : ℝ) :
    law (A ∩ {ω | |f ω-c| ≤ ε}) ≤ ENNReal.ofReal (ε/|k|) *
      ∑ j ∈ S,law {ω | Function.update ω j (-1) ∈ A} := by
  exact law_slice_on_faces S nonempty A ma inv _ (measurableSet_le (mf.sub measurable_const).abs
    measurable_const) _ (secant_slice S f hk sec c ε)

/-- A fixed pair of exact cut-Hamiltonian labels, tested jointly with any
measurable history invariant under the same block shift. -/
theorem law_exact_charge_gap_on_faces {L : ℕ} (J Δ : ℝ) (o : ℕ)
    (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S) (s t : Config L)
    (ne : blockCharge S s ≠ blockCharge S t) (A : Set Disorder)
    (ma : MeasurableSet A) (inv : ∀ ω h, shiftFields (regionFields o S) h ω ∈ A ↔ ω ∈ A)
    (c ε : ℝ) :
    law (A ∩ {ω | |chargeEnergy J Δ o S i ω s - chargeEnergy J Δ o S i ω t - c| ≤ ε}) ≤
      ENNReal.ofReal (ε/|blockCharge S s - blockCharge S t|) *
        ∑ j ∈ regionFields o S, law {ω | Function.update ω j (-1) ∈ A} := by
  apply law_window_on_faces _ ⟨_, (mem_regionFields o S i).mpr hi⟩ A ma inv
    (fun ω => chargeEnergy J Δ o S i ω s - chargeEnergy J Δ o S i ω t)
    ((measurable_chargeEnergy ..).sub (measurable_chargeEnergy ..)) (sub_ne_zero.mpr ne)
  intro ω h
  rw [chargeEnergy_shift J Δ o S i hi ω h s,chargeEnergy_shift J Δ o S i hi ω h t]
  ring

end BoundedMBL
