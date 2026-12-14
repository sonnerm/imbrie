import imbrie.ext.bounded_mbl.DiagonalResponse
import imbrie.ext.bounded_mbl.RatioPath

/-! # Sharp ratio windows for a supportwise short diagonal -/

open MBL Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Multiscale
open Interaction
variable {L : ℕ}

/-- A support cutoff either keeps a whole support coefficient or deletes it. -/
theorem piece_short {ι : Type*} [Fintype ι] (A : Interaction L ι) (d : ℕ) (S : Region L) :
    (A.short d).piece S = if S.card<d then A.piece S else 0 := by
  classical
  by_cases hS : S.card<d
  · simp only [hS,ite_true,piece,short,select]
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : A.region j=S <;> simp [eq,hS]
  · simp only [hS,ite_false,piece,short,select]
    apply Finset.sum_eq_zero
    intro j _
    by_cases eq : A.region j=S <;> simp [eq,hS]

theorem responseMass_short_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (μ : ℝ) (A : Interaction L ι) (B : Interaction L κ) (d : ℕ) :
    responseMass μ (A.short d) (B.short d) ≤ responseMass μ A B := by
  unfold responseMass
  apply Finset.sum_le_sum
  intro S _
  by_cases h : S.card<d
  · rw [piece_short,piece_short,ite_eq_left h,ite_eq_left h]
  · rw [piece_short,piece_short,ite_eq_right h,ite_eq_right h,sub_self,norm_zero,mul_zero]
    positivity

/-- The same response allowance is valid when each sample is projected onto
short supports. Support labels may differ between the samples. -/
theorem RemainderResponse.short {ι : Type} [Fintype ι] {H : Disorder → Hulls L}
    {R : Disorder → Interaction L ι} {μ a : ℝ} (h : RemainderResponse H R μ a) (d : ℕ) :
    RemainderResponse H (fun ω => (R ω).short d) μ a where
  region_measurable := h.region_measurable
  term_measurable := by
    classical
    intro j s t
    let T := (Finset.univ : Finset (Region L)).filter fun S => S.card<d
    have eq : {ω | ((R ω).region j).card < d} = ⋃ S ∈ T, {ω | (R ω).region j=S} := by
      ext ω
      simp [T,eq_comm]
    have m : MeasurableSet {ω | ((R ω).region j).card < d} := by
      rw [eq]
      exact MeasurableSet.biUnion T.countable_toSet fun S _ => h.region_measurable j S
    have m' : Measurable fun ω => if ((R ω).region j).card<d then (R ω).term j s t else 0 :=
      Measurable.ite m (h.term_measurable j s t) measurable_const
    convert m' using 1
    funext ω
    by_cases keep : ((R ω).region j).card < d <;> simp [Interaction.short,Interaction.select,keep]
  secant := fun i ω x y hx hy => (responseMass_short_le _ _ _ d).trans (h.secant i ω x y hx hy)

private theorem short_energy_by_piece {ι : Type*} [Fintype ι] (A : Interaction L ι) (d : ℕ) (s : Config L) :
    (A.short d).energy s = ∑ S : Region L, if S.card<d then (A.piece S s s).re else 0 := by
  have eq : (A.short d).energy s = (((A.short d).bySupport).total s s).re := by
    rw [bySupport_total]
    simp [Interaction.energy,Interaction.total,Matrix.sum_apply,Complex.re_sum]
  rw [eq]
  simp only [Interaction.total,Matrix.sum_apply,Complex.re_sum,Interaction.bySupport,piece_short]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : S.card<d <;> simp [h]

private theorem bare_short_energy (Δ : ℝ) (ω : Disorder) (d : ℕ) (hd : 3<d) (s : Config L) :
    ((Interaction.physical 0 Δ ω 0 L).short d).energy s = bareEnergy Δ ω 0 L s := by
  have all (j : Fin L) : ((Interaction.physical 0 Δ ω 0 L).region j).card<d :=
    (MFI.card_ball_le j 1).trans_lt hd
  have eq : ((Interaction.physical 0 Δ ω 0 L).short d).energy s =
      ((Interaction.physical 0 Δ ω 0 L).total s s).re := by
    simp [Interaction.energy,Interaction.total,Matrix.sum_apply,Complex.re_sum,Interaction.short,Interaction.select,all]
  rw [eq]
  rfl

private theorem grouped_piece {ι : Type} [Fintype ι] (D : Interaction L ι) (S : Region L) :
    D.bySupport.piece S=D.piece S := by
  change (∑ T : Region L, if T=S then D.piece T else 0)=_
  rw [Finset.sum_eq_single S] <;> simp_all

/-- Installing the real diagonal and regrouping does not move any diagonal
coefficient between physical supports. -/
theorem installed_diagonal_piece {ι κ : Type} [Fintype ι] [Fintype κ]
    (D : Interaction L ι) (R : Interaction L κ) (S : Region L) (s : Config L) :
    ((((D.append R.diagPart).bySupport).piece S) s s).re =
      (D.piece S s s).re+(R.piece S s s).re := by
  have add : (D.append R.diagPart).piece S = D.piece S+R.diagPart.piece S := by
    simp only [Interaction.piece,Interaction.append,Fintype.sum_sum_type]
    rfl
  rw [grouped_piece,add,Matrix.add_apply,Complex.add_re]
  congr 1
  simp only [Interaction.piece,Matrix.sum_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : R.region j=S <;> simp [Interaction.diagPart,realDiag,h]

/-- The support identity of a finite sequence of direct diagonal
installations follows from its actual updates. -/
theorem installed_history_pieces {κ : Type} [Fintype κ] (Δ : ℝ) (n : ℕ)
    (D : ℕ → Disorder → Interaction L (Region L)) (R : ℕ → Disorder → Interaction L κ)
    (base : ∀ ω, D 0 ω=(Interaction.physical 0 Δ ω 0 L).bySupport)
    (step : ∀ k<n, ∀ ω, D (k+1) ω=((D k ω).append (R k ω).diagPart).bySupport)
    (ω : Disorder) (S : Region L) (s : Config L) :
    ((D n ω).piece S s s).re = (((Interaction.physical 0 Δ ω 0 L).piece S) s s).re +
      ∑ k : Fin n, ((R k.val ω).piece S s s).re := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ((R k ω).piece S s s).re) n]
  have history (k : ℕ) (hk : k≤n) :
      ((D k ω).piece S s s).re = (((Interaction.physical 0 Δ ω 0 L).piece S) s s).re +
        ∑ j ∈ Finset.range k, ((R j ω).piece S s s).re := by
    induction k with
    | zero => rw [base,grouped_piece]; simp
    | succ k ih =>
      rw [step k (by omega),installed_diagonal_piece,ih (by omega),Finset.sum_range_succ,add_assoc]
  exact history n le_rfl

/-- A finite history can spend its field allowances on the actual short
energy when each installation has a response on physical support pieces.
The support identity is required also after any core repair included in the
history. A full-energy identity alone does not provide that identity. -/
theorem short_fields_of_installations {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Δ : ℝ) (d : ℕ) (hd : 3<d) (H : Disorder → Hulls L)
    (Hstep : ι → Disorder → Hulls L) (D : Disorder → Interaction L κ)
    (R : ι → Disorder → Interaction L (Region L)) (budget μ : ι → ℝ)
    (scale : ∀ a, 0≤μ a) (response : ∀ a, RemainderResponse (Hstep a) (R a) (μ a) (budget a))
    (keep : ∀ a ω (i : Fin L), (∀ I ∈ H ω, ¬NearHull i I) → ∀ I ∈ Hstep a ω, ¬NearHull i I)
    (clear : ∀ i, MeasurableSet {ω | ∀ I ∈ H ω, ¬NearHull i I})
    (pieces : ∀ ω (S : Region L) (s : Config L), ((D ω).piece S s s).re =
      (((Interaction.physical 0 Δ ω 0 L).piece S) s s).re + ∑ a, ((R a ω).piece S s s).re) :
    FieldControl Δ H (fun ω s => ((D ω).short d).energy s) (∑ a,budget a) := by
  classical
  let P := fun a ω => (R a ω).short d
  let E := fun a ω (s : Config L) => ((P a ω).total s s).re
  have sr (a : ι) : RemainderResponse (Hstep a) (P a) (μ a) (budget a) := (response a).short d
  have pieceEnergy (ω : Disorder) (s : Config L) :
      ((D ω).short d).energy s=bareEnergy Δ ω 0 L s + ∑ a,E a ω s := by
    rw [← bare_short_energy Δ ω d hd,short_energy_by_piece,short_energy_by_piece]
    have e (a : ι) : E a ω s = ∑ S : Region L, if S.card<d then ((R a ω).piece S s s).re else 0 := by
      change (((R a ω).short d).total s s).re = _
      rw [← short_energy_by_piece]
      simp [Interaction.energy,Interaction.total,Matrix.sum_apply,Complex.re_sum]
    simp_rw [e]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι)),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hs : S.card<d <;> simp [hs,pieces]
  refine ⟨?_,clear,?_⟩
  · intro s
    simp_rw [pieceEnergy]
    apply (measurable_bareEnergy Δ 0 s).add
    apply Finset.measurable_sum
    intro a _
    apply Complex.measurable_re.comp
    simp only [Interaction.total,Matrix.sum_apply]
    exact Finset.measurable_sum _ (fun j _ => (sr a).term_measurable j s s)
  · intro i s ω x y
    dsimp only
    intro hx hy
    let u := Function.update ω i.val
    simp_rw [pieceEnergy,add_sub_cancel_left,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    have h := (sr a).secant i ω x y (keep a _ i hx) (keep a _ i hy)
    have entry := entry_le_norm ((P a (u x)).total-(P a (u y)).total) s s
    exact (Complex.abs_re_le_norm _).trans (entry.trans ((responseMass_total (scale a) _ _).trans h))

private theorem gap_le_of_ratio_failure {v δ threshold amp : ℝ} (ht : 0<threshold)
    (ha : |v|≤amp) (fail : ratioPass v δ threshold=false) : |δ|≤amp/threshold := by
  apply (le_div_iff₀ ht).mpr
  have h : threshold*|δ| < |v| := lt_of_not_ge fun le => by
    rw [ratioPass_eq_true.mpr le] at fail
    contradiction
  exact (mul_comm ..).le.trans (h.le.trans ha)

/-- The actual comparison failure implies a sharp window on the short gap.
The selected numerator may vary arbitrarily along the field fiber, subject
to the displayed pointwise amplitude limit. -/
theorem FieldControl.ratio_failure_window {Δ q : ℝ} {H : Disorder → Hulls L} {E}
    (ctl : FieldControl Δ H E q) (hq : q<2) (i : Fin L) {s t : Config L} (flip : s i≠t i)
    (num : Disorder → ℝ) (c amp : ℝ) {threshold : ℝ} (ht : 0<threshold) (ω : Disorder) :
    WeakLink.unif {z | let u := Function.update ω i.val z
      (∀ I ∈ H u, ¬NearHull i I) ∧ |num u|≤amp ∧ ratioPass (num u) (E u s-E u t-c) threshold=false} ≤
      ENNReal.ofReal ((amp/threshold)/(2-q)) := by
  refine (measure_mono ?_).trans (ctl.sharp_window hq i flip c (amp/threshold) ω)
  rintro z ⟨clear,ha,fail⟩
  exact ⟨clear,gap_le_of_ratio_failure ht ha fail⟩

/-- The same sharp charge can be multiplied by an earlier event that is
invariant under the root field resampling. -/
theorem FieldControl.ratio_failure_law {Δ q : ℝ} {H : Disorder → Hulls L} {E}
    (ctl : FieldControl Δ H E q) (hq : q<2) (i : Fin L) {s t : Config L} (flip : s i≠t i)
    (num : Disorder → ℝ) (c amp : ℝ) {threshold : ℝ} (ht : 0<threshold)
    {A : Set Disorder} (ma : MeasurableSet A) (fresh : ∀ ω z, Function.update ω i.val z ∈ A ↔ ω ∈ A) :
    law (A ∩ {ω | (∀ I ∈ H ω, ¬NearHull i I) ∧ |num ω|≤amp ∧
      ratioPass (num ω) (E ω s-E ω t-c) threshold=false}) ≤
      law A * ENNReal.ofReal ((amp/threshold)/(2-q)) := by
  refine (measure_mono ?_).trans (ctl.sharp_law_window hq i flip c (amp/threshold) ma fresh)
  rintro ω ⟨hA,clear,ha,fail⟩
  exact ⟨hA,clear,gap_le_of_ratio_failure ht ha fail⟩

end BoundedMBL.Multiscale
