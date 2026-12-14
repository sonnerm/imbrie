import imbrie.FirstRepair
import imbrie.SingletonFamily
import imbrie.MeasurableUpdate
import imbrie.ext.bounded_mbl.SecondIslandRepair

/-! # Simultaneous repairs at nonadjacent resonant spins -/

open MBL Matrix MBL.Imbrie MBL.LightCone BoundedMBL MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace ImbrieModel.ParallelRepair

variable {L : ℕ} {ι : Type} [Fintype ι]

private theorem comp (U V : unitaryGroup (Config L) ℂ) (X : Op L) :
    inEigenbasis (U * V) X = inEigenbasis U (inEigenbasis V X) := by
  simp only [inEigenbasis, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

/-- Gates centered at nonadjacent sites can share a frozen neighbor. -/
theorem gates_commute {g : Fin L → unitaryGroup (Config L) ℂ} {i j : Fin L}
    (ci : ControlledOn {i} (ball i 1) (g i).val) (cj : ControlledOn {j} (ball j 1) (g j).val)
    (ij : i ∉ ball j 1) (ji : j ∉ ball i 1) : Commute (g i) (g j) := by
  apply Subtype.ext
  exact (ci.commute cj (by simpa using ij) (by simpa using ji)).eq

/-- Any local observable grows by at most two sites in each direction
under the whole commuting product. A gate outside its original support
can be moved past all the others before it acts. -/
theorem product_supported (ls : List (Fin L)) (g : Fin L → unitaryGroup (Config L) ℂ)
    (loc : ∀ i ∈ ls, MFI.SupportedOn (ball i 1) (g i).val)
    (comm : ∀ i ∈ ls, ∀ j ∈ ls, Commute (g i) (g j))
    {C : Finset (Fin L)} {X : Op L} (supp : MFI.SupportedOn C X) :
    MFI.SupportedOn (pad 2 C) (inEigenbasis (ls.map g).prod X) := by
  induction ls with
  | nil =>
    simp only [List.map_nil, List.prod_nil, inEigenbasis, OneMemClass.coe_one, star_one, one_mul, mul_one]
    apply supp.mono
    exact fun j hj => Finset.mem_biUnion.mpr ⟨j, hj, by simp [ball]⟩
  | cons i xs ih =>
    have hi := loc i List.mem_cons_self
    have tail := ih (fun j hj => loc j (List.mem_cons_of_mem _ hj))
      (fun j hj k hk => comm j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons, List.prod_cons]
    by_cases away : Disjoint (ball i 1) C
    · have sw : Commute (g i) (xs.map g).prod := by
        apply Commute.list_prod_right
        intro u hu
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
        exact comm i List.mem_cons_self j (List.mem_cons_of_mem _ hj)
      have fixed : inEigenbasis (g i) X = X := by
        rw [inEigenbasis, (commute_supported_disjoint hi supp away).eq, Matrix.mul_assoc,
          show (g i).val * star (g i).val = 1 from Unitary.coe_mul_star_self _, mul_one]
      rwa [sw.eq, comp, fixed]
    · obtain ⟨z, zi, zC⟩ := Finset.not_disjoint_iff.mp away
      rw [comp]
      apply supported_conjugate hi tail (Or.inl ?_)
      intro y yi
      apply Finset.mem_biUnion.mpr
      refine ⟨z, zC, ?_⟩
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at zi yi ⊢
      omega

/-- Sitewise interval mass after an arbitrary number of commuting radius-one
gates. The factor five counts original centers near the observation site. -/
theorem parallel_transport (ls : List (Fin L)) (g : Fin L → unitaryGroup (Config L) ℂ)
    (loc : ∀ i ∈ ls, MFI.SupportedOn (ball i 1) (g i).val)
    (comm : ∀ i ∈ ls, ∀ j ∈ ls, Commute (g i) (g j))
    (F : Interaction L ι) (ints : F.Intervals) {ν f : ℝ} (hn : 0 ≤ ν) (hf : 0 ≤ f)
    (bound : F.Bounded ν f) :
    ∃ G : Interaction L ι, (∀ x, G.region x = pad 2 (F.region x)) ∧
      (∀ x, G.term x = inEigenbasis (ls.map g).prod (F.term x)) ∧
      G.total = inEigenbasis (ls.map g).prod F.total ∧ G.Intervals ∧
      G.Bounded ν (5 * Real.exp (4*ν) * f) := by
  classical
  let P := (ls.map g).prod
  let G : Interaction L ι := ⟨fun x => pad 2 (F.region x), fun x => inEigenbasis P (F.term x),
    fun x => product_supported ls g loc comm (F.supported x)⟩
  have source (x) (hx : G.term x ≠ 0) : F.term x ≠ 0 := fun z => hx (by simp [G, z, inEigenbasis])
  refine ⟨G, fun _ => rfl, fun _ => rfl, ?_, fun x hx => pad_interval (ints x (source x hx)) 2, ?_⟩
  · simp [G, P, Interaction.total, inEigenbasis, Finset.mul_sum, Finset.sum_mul]
  · intro i
    have mass := Interaction.touch_sum bound (ball i 2)
    have card : ((ball i 2).card : ℝ) ≤ 5 := by exact_mod_cast MFI.card_ball_le i 2
    have cost := mul_le_mul_of_nonneg_left (mass.trans (mul_le_mul_of_nonneg_right card hf))
      (Real.exp_pos (4*ν)).le
    apply le_trans _ (cost.trans_eq (by ring))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases hit : i ∈ pad 2 (F.region x)
    · obtain ⟨k, hk, ik⟩ := Finset.mem_biUnion.mp hit
      have meet : ¬ Disjoint (ball i 2) (F.region x) :=
        Finset.not_disjoint_iff.mpr ⟨k, by simpa [ball, and_comm] using ik, hk⟩
      simp only [G, hit, ite_true, meet, ite_false, Interaction.weight, norm_inEigenbasis]
      by_cases zero : F.term x = 0
      · simp [zero]
      rw [← mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (norm_nonneg _)
      have size : ((pad 2 (F.region x)).card : ℝ) ≤ (F.region x).card + 4 := by
        exact_mod_cast pad_card (ints x zero) 2
      linarith only [mul_le_mul_of_nonneg_left size hn]
    · simp only [G, hit, ite_false]
      split_ifs <;> first | simp | exact mul_nonneg (Real.exp_pos _).le (Interaction.weight_nonneg ..)

/-- All resonant centers with no other rejected spin in their one-site collar. -/
def isolated (bad : Finset (Fin L)) : Finset (Fin L) :=
  bad.filter fun i => Disjoint (bad.erase i) (ball i 1)

theorem far {bad : Finset (Fin L)} {i j : Fin L} (hi : i ∈ isolated bad)
    (hj : j ∈ bad) (ne : j ≠ i) : j ∉ ball i 1 := fun h =>
  Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2 (Finset.mem_erase.mpr ⟨ne, hj⟩) h

open scoped Classical in
/-- A compatible correction label is assigned to a single core even when
its action is diagonal on several adjacent collars. -/
def owner (C : Finset (Fin L)) (F : Interaction L ι) (x : ι) : Option (Fin L) :=
  if h : ∃ i ∈ C, FirstRepair.Eligible i F x then some h.choose else none

omit [Fintype ι] in
private theorem owner_spec {C : Finset (Fin L)} {F : Interaction L ι} {x : ι} {i : Fin L}
    (h : owner C F x = some i) : i ∈ C ∧ FirstRepair.Eligible i F x := by
  classical
  unfold owner at h
  split at h
  next hex => exact (Option.some.inj h) ▸ hex.choose_spec
  next => contradiction

open scoped Classical in
def assigned (C : Finset (Fin L)) (F : Interaction L ι) (u : Option (Fin L)) : Interaction L ι :=
  F.hermitianPart.select fun x => owner C F x = u

theorem assigned_core {C : Finset (Fin L)} (F : Interaction L ι) (i : Fin L) :
    ControlledOn {i} (ball i 1) (assigned C F (some i)).total ∧
    (assigned C F (some i)).total.IsHermitian := by
  classical
  have each (x : ι) : ControlledOn {i} (ball i 1) ((assigned C F (some i)).term x) ∧
      ((assigned C F (some i)).term x).IsHermitian := by
    by_cases h : owner C F x = some i
    · simp only [assigned, Interaction.select, h, ite_true]
      exact ⟨(owner_spec h).2, F.hermitianPart_term x⟩
    · simp only [assigned, Interaction.select, h, ite_false]
      exact ⟨⟨fun _ _ _ => rfl, fun _ _ _ => Commute.zero_right _⟩, Matrix.isHermitian_zero⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s u h
    simp only [Interaction.total, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun x _ => (each x).1.flips s u h
  · intro j hj P
    exact Commute.sum_right _ _ _ fun x _ => (each x).1.support j hj P
  · unfold Interaction.total Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun x _ => (each x).2.eq

private theorem sum_assigned (C : Finset (Fin L)) (F : Interaction L ι) (herm : F.total.IsHermitian) :
    (∑ i ∈ C, (assigned C F (some i)).total) + (assigned C F none).total = F.total := by
  classical
  have sa : IsSelfAdjoint F.total := herm.star_eq
  have eq : F.hermitianPart.total = F.total := by
    rw [Interaction.hermitianPart_total, sa.coe_selfAdjointPart_apply ℝ]
  rw [← eq, Interaction.total, Interaction.total]
  change (∑ i ∈ C, ∑ x, (assigned C F (some i)).term x) + (∑ x, (assigned C F none).term x) = _
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h : owner C F x with
  | none => simp [assigned, Interaction.select, h]
  | some i =>
    have hi := (owner_spec h).1
    simp [assigned, Interaction.select, h, hi]

private theorem product_fixes_others (γ : ℝ) (ω : ImbrieModel.Disorder) (o : ℤ)
    (ls : List (Fin L)) (g : Fin L → unitaryGroup (Config L) ℂ)
    (ctrl : ∀ i ∈ ls, ControlledOn {i} (ball i 1) (g i).val) (T : Finset (Fin L))
    (away : ∀ i ∈ ls, Disjoint T (ball i 1)) :
    inEigenbasis (ls.map g).prod (∑ j ∈ T, flipTerm γ ω o j) = ∑ j ∈ T, flipTerm γ ω o j := by
  induction ls with
  | nil => simp [inEigenbasis]
  | cons i xs ih =>
    rw [List.map_cons, List.prod_cons, comp, ih (fun j hj => ctrl j (List.mem_cons_of_mem _ hj))
      (fun j hj => away j (List.mem_cons_of_mem _ hj))]
    exact FirstRepair.fixed_exterior_flips γ ω o i T (away i List.mem_cons_self) (g i) (ctrl i List.mem_cons_self)

/-- The installed diagonal differs from the bare diagonal by operators on
the repaired collars. The support is in spin space. The coefficients can
depend on the disorder outside the collars. -/
def CollarUpdates (ω : ImbrieModel.Disorder) (o : ℤ) (C : Finset (Fin L)) (D : Op L) : Prop :=
  ∃ E : Fin L → Op L, (∀ i ∈ C, MFI.SupportedOn (ball i 1) (E i) ∧ (E i).IsDiag) ∧
    D = bareDiagonal ω o L + ∑ i ∈ C, E i

/-- For two labels agreeing on every repaired collar the full installed gap
is exactly bare, independently of how the correction coefficients were chosen. -/
theorem CollarUpdates.clear_gap {ω : ImbrieModel.Disorder} {o : ℤ} {C : Finset (Fin L)} {D : Op L}
    (updates : CollarUpdates ω o C D) (s t : Config L)
    (agree : ∀ i ∈ C, ∀ j ∈ ball i 1, s j = t j) :
    D s s - D t t = ((bareEnergy ω o s - bareEnergy ω o t : ℝ) : ℂ) := by
  obtain ⟨E, supp, rfl⟩ := updates
  have same (i) (hi : i ∈ C) : E i s s = E i t t :=
    fixed_apply_congr (WeakLink.localize_eq_of_commute _ _ fun j hj M => ((supp i hi).1 j hj M).symm)
      (agree i hi) (agree i hi) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [Matrix.add_apply, Matrix.sum_apply, bareDiagonal, Matrix.diagonal_apply_eq, Complex.ofReal_sub]
  rw [Finset.sum_congr rfl same]
  abel

theorem padded_price (t : ℝ) (ht : 1000 ≤ t) :
    5 * Real.exp (4 * (t/40)) * Real.exp (-(3*t/2)) ≤ Real.exp (-(11*t/8)) := by
  have five : 5 ≤ Real.exp (t/40) := by linarith [Real.add_one_le_exp (t/40)]
  calc
    _ ≤ Real.exp (t/40) * Real.exp (4 * (t/40)) * Real.exp (-(3*t/2)) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Almost surely every isolated resonant site is repaired in one frame.
The installed diagonal contains the correction labels that can be assigned
to a singleton. The other resonant spins remain in the explicit linear sum.
The action on the nonlinear remainder is bounded once for the entire family. -/
theorem first_parallel_repair_ae (P : DisorderLaw) (γ t : ℝ) (ht : 1000 ≤ t)
    (size : |γ| = Real.exp (-t)) :
    ∀ᵐ ω ∂law P, ∀ (o : ℤ) (L : ℕ),
      let bad := (regularSites L o (Real.exp (-t/20)) ω)ᶜ
      let C := isolated bad
      ∃ (W : unitaryGroup (Config L) ℂ) (F : Interaction L (Finset (Fin L) ⊕ Finset (Fin L)))
          (gates : Fin L → unitaryGroup (Config L) ℂ) (G : Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
        inEigenbasis W (boxHam γ ω o L) = bareDiagonal ω o L + (∑ i ∈ bad, flipTerm γ ω o i) + F.total ∧
        (∀ i ∈ C, ControlledOn {i} (ball i 1) (gates i).val) ∧
        let S := (C.toList.map gates).prod
        let D := inEigenbasis S (bareDiagonal ω o L +
          ∑ i ∈ C, (flipTerm γ ω o i + (assigned C F (some i)).total))
        D.IsDiag ∧ inEigenbasis (S * W) (boxHam γ ω o L) =
          D + (∑ i ∈ bad \ C, flipTerm γ ω o i) + G.total ∧
        (∀ x, G.term x = inEigenbasis S ((assigned C F none).term x)) ∧
        G.Intervals ∧ G.Bounded (t/40) (Real.exp (-(11*t/8))) ∧ CollarUpdates ω o C D := by
  classical
  filter_upwards [first_step_ae P γ t ht size] with ω hω
  intro o L bad C
  obtain ⟨W, F, form, ints, bound⟩ := hω o L
  let I (i : Fin L) := (assigned C F (some i)).total
  let v (i : Fin L) := flipTerm γ ω o i
  let H := boxHam γ ω o L
  let B := bareDiagonal ω o L
  have form' : inEigenbasis W H = B + (∑ i ∈ bad, v i) + F.total := form
  have sub : C ⊆ bad := Finset.filter_subset _ _
  have sep (i) (hi : i ∈ C.toList) (j) (hj : j ∈ C.toList) (ne : i ≠ j) : i ∉ ball j 1 :=
    far (Finset.mem_toList.mp hj) (sub (Finset.mem_toList.mp hi)) ne
  obtain ⟨g, gc, E, eLocal, installed, diag⟩ := exists_bare_single_site_family_updates γ ω o C.toList C.nodup_toList sep I
    (fun i _ => (assigned_core F i).1) (fun i _ => (assigned_core F i).2)
  let S := (C.toList.map g).prod
  have comm (i) (hi : i ∈ C.toList) (j) (hj : j ∈ C.toList) : Commute (g i) (g j) := by
    by_cases h : i = j
    · subst j; exact Commute.refl _
    · exact gates_commute (gc i hi) (gc j hj) (sep i hi j hj h) (sep j hj i hi (Ne.symm h))
  have fb : (assigned C F none).Bounded (t/40) (Real.exp (-(3*t/2))) :=
    Interaction.bounded_select _ bound.hermitianPart
  have ib : (assigned C F none).Intervals := Interaction.intervals_select ints.hermitianPart _
  obtain ⟨G, _, terms, total, gi, gb⟩ := parallel_transport C.toList g (fun i hi => (gc i hi).support)
    comm (assigned C F none) ib (show 0 ≤ t/40 by linarith) (Real.exp_pos _).le fb
  have splitv := Finset.sum_sdiff sub (f := v)
  have hermV : (∑ j ∈ bad, v j).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (flipTerm_isHermitian γ ω o j).eq
  have herm : F.total.IsHermitian := by
    rw [show F.total = inEigenbasis W H - (B + ∑ j ∈ bad, v j) by rw [form']; abel]
    exact (isHermitian_inEigenbasis (boxHam_isHermitian γ ω o L)).sub ((bareDiagonal_isHermitian ..).add hermV)
  have sumI := sum_assigned C F herm
  let localH := B + ∑ i ∈ C, (v i + I i)
  have regroup : inEigenbasis W H = localH + (∑ i ∈ bad \ C, v i) + (assigned C F none).total := by
    rw [form', ← splitv, ← sumI]
    dsimp only [localH, I]
    rw [Finset.sum_add_distrib]
    abel
  have fixed : inEigenbasis S (∑ i ∈ bad \ C, v i) = ∑ i ∈ bad \ C, v i := by
    apply product_fixes_others γ ω o C.toList g gc
    intro i hi
    apply Finset.disjoint_left.mpr
    intro j hj
    have inc := Finset.mem_toList.mp hi
    have ne : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ inc)
    exact far inc (Finset.mem_sdiff.mp hj).1 ne
  have add (X Y : Op L) : inEigenbasis S (X + Y) = inEigenbasis S X + inEigenbasis S Y := by
    simp only [inEigenbasis, mul_add, add_mul]
  refine ⟨W, F, g, G, form, fun i hi => gc i (Finset.mem_toList.mpr hi), ?_, ?_, terms, gi, ?_, ?_⟩
  · simpa only [Finset.sum_map_toList] using diag
  · change inEigenbasis (S * W) H = inEigenbasis S localH + _ + G.total
    rw [comp, regroup, add, add, fixed, total]
  · intro j
    refine (gb j).trans ?_
    exact padded_price t ht

  · refine ⟨E, fun i hi => eLocal i (Finset.mem_toList.mpr hi), ?_⟩
    simpa only [Finset.sum_map_toList] using installed

/-- Four physical inputs at a given singleton determine the bare-only gate
and the installed two-level energy increment with a common choice of labels. -/
def BareSiteData (ω : ImbrieModel.Disorder) (x : ℤ) : ℝ × ℝ × ℝ × ℝ :=
  (field ω x, transverse ω x, bond ω (x-1), bond ω x)

private def embedData (x : ℤ) (v : ℝ × ℝ × ℝ × ℝ) : ImbrieModel.Disorder :=
  (fun j => if j=x then v.1 else 0, fun j => if j=x then v.2.1 else 0,
    fun j => if j=x then v.2.2.2 else if j=x-1 then v.2.2.1 else 0)

theorem bareDiagonal_continuous (o : ℤ) (L : ℕ) :
    Continuous (fun ω : ImbrieModel.Disorder => bareDiagonal ω o L) := by
  apply continuous_matrix
  intro s u
  by_cases eq : s = u
  · subst u
    simp only [bareDiagonal, Matrix.diagonal_apply_eq, bareEnergy, field, bond]
    fun_prop
  · simp only [bareDiagonal, Matrix.diagonal_apply_ne _ eq]
    exact continuous_const

private theorem embedData_continuous (x : ℤ) : Continuous (embedData x) := by
  unfold embedData
  apply Continuous.prodMk
  · apply continuous_pi; intro j
    by_cases eq : j = x <;> simp only [eq, ite_true, ite_false] <;> fun_prop
  · apply Continuous.prodMk
    · apply continuous_pi; intro j
      by_cases eq : j = x <;> simp only [eq, ite_true, ite_false] <;> fun_prop
    · apply continuous_pi; intro j
      by_cases eq : j = x
      · simp only [eq, ite_true]; fun_prop
      · simp only [ite_eq_right eq]
        by_cases el : j = x-1 <;> simp only [el, ite_true, ite_false] <;> fun_prop

theorem bareSiteData_measurable (x : ℤ) : Measurable (fun ω => BareSiteData ω x) := by
  unfold BareSiteData field transverse bond
  fun_prop

/-- The same bare-only gate and diagonal increment work for every extension
of the four local coefficients, including arbitrary changes of exterior fields. -/
theorem bare_gate_on_data (γ : ℝ) (o : ℤ) (i : Fin L) :
    ∃ (gate : ℝ × ℝ × ℝ × ℝ → unitaryGroup (Config L) ℂ)
        (shift : ℝ × ℝ × ℝ × ℝ → Op L), Measurable gate ∧ Measurable shift ∧ ∀ ω : ImbrieModel.Disorder,
      let d := BareSiteData ω (o + (i.val : ℤ))
      ControlledOn {i} (ball i 1) (gate d).val ∧ MFI.SupportedOn (ball i 1) (shift d) ∧
        (shift d).IsDiag ∧ inEigenbasis (gate d) (bareDiagonal ω o L + flipTerm γ ω o i) =
          bareDiagonal ω o L + shift d := by
  classical
  let x := o + (i.val : ℤ)
  have zero : ControlledOn {i} (ball i 1) (0 : Op L) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => Commute.zero_right _⟩
  have localGate (d : ℝ × ℝ × ℝ × ℝ) :=
    exists_bare_single_site_diagonal_update γ (embedData x d) o i zero Matrix.isHermitian_zero
  let D (d : ℝ × ℝ × ℝ × ℝ) := bareDiagonal (embedData x d) o L
  let H (d : ℝ × ℝ × ℝ × ℝ) := D d + flipTerm γ (embedData x d) o i
  have dCont : Continuous D := (bareDiagonal_continuous o L).comp (embedData_continuous x)
  have vCont : Continuous (fun d => flipTerm γ (embedData x d) o i) := by
    change Continuous (fun d : ℝ × ℝ × ℝ × ℝ =>
      ((γ * (if x=x then d.2.1 else 0) : ℝ) : ℂ) • siteOp i (pauli 0))
    simp only [ite_true]; fun_prop
  have hCont : Continuous H := dCont.add vCont
  have can (d) : ∃ U : unitaryGroup (Config L) ℂ, ControlledOn {i} (ball i 1) U.val ∧
      MFI.SupportedOn (ball i 1) (inEigenbasis U (H d) - D d) ∧ (inEigenbasis U (H d) - D d).IsDiag := by
    obtain ⟨U, uh, E, eh, ed, form⟩ := localGate d
    have eq : inEigenbasis U (H d) = D d + E := by simpa only [add_zero] using form
    refine ⟨U, uh, ?_⟩
    simpa only [eq, add_sub_cancel_left] using And.intro eh ed
  obtain ⟨U, meas, cert⟩ := measurable_controlled_diagonal_update {i} (ball i 1) D H dCont hCont can
  let E (d : ℝ × ℝ × ℝ × ℝ) := inEigenbasis (U d) (H d) - D d
  have mU := measurable_subtype_coe.comp meas
  have mE : Measurable E := ((mU.mul hCont.measurable).mul (continuous_star.measurable.comp mU)).sub dCont.measurable
  refine ⟨U, E, meas, mE, ?_⟩
  intro ω d
  let η := embedData x d
  have data : BareSiteData η x = BareSiteData ω x := by
    have ne : x-1 ≠ x := by omega
    simp [BareSiteData, η, embedData, field, transverse, bond, d, x, ne]
  have fields : field η x = field ω x := congrArg Prod.fst data
  have bondsL : bond η (x-1) = bond ω (x-1) := congrArg (fun w => w.2.2.1) data
  have bondsR : bond η x = bond ω x := congrArg (fun w => w.2.2.2) data
  have amp : transverse η x = transverse ω x := congrArg (fun w => w.2.1) data
  have transverseSame : flipTerm γ η o i = flipTerm γ ω o i := by
    change ((γ * transverse η x : ℝ) : ℂ) • _ = ((γ * transverse ω x : ℝ) : ℂ) • _
    rw [amp]
  let extra (s : Config L) := bareEnergy ω o s - bareEnergy η o s
  have point (s : Config L) : extra s = extra (flip s i) := by
    have same : bareEnergy η o s - bareEnergy η o (flip s i) =
        bareEnergy ω o s - bareEnergy ω o (flip s i) := by
      rw [bareEnergy_flip_sub, bareEnergy_flip_sub]
      change 2 * spinSign (s i) * (field η x + bond η (x-1) * _ + bond η x * _) = _
      rw [fields, bondsL, bondsR]
    dsimp [extra]; linarith
  have invariant (s u : Config L) (same : ∀ j ∉ ({i} : Finset (Fin L)), s j = u j) :
      (extra s : ℂ) = (extra u : ℂ) := by
    apply congrArg Complex.ofReal
    apply eq_of_core_flip_invariant (e := extra) {i} _ s u same
    intro j hj a
    rw [Finset.mem_singleton.mp hj]
    exact (point a).symm
  let B : Op L := diagonal (fun s => (extra s : ℂ))
  have split : bareDiagonal ω o L = bareDiagonal η o L + B := by
    ext s u
    by_cases eq : s = u
    · subst u
      simp only [B, bareDiagonal, Matrix.add_apply, Matrix.diagonal_apply_eq, extra, Complex.ofReal_sub]
      abel
    · simp [B, bareDiagonal, Matrix.diagonal_apply_ne _ eq]
  have fixed : inEigenbasis (U d) B = B :=
    fixed_diagonal_background (U d) (cert d).1 _ invariant
  have main : inEigenbasis (U d) (bareDiagonal η o L + flipTerm γ η o i) =
      bareDiagonal η o L + E d := by
    change inEigenbasis (U d) (H d) = D d + (inEigenbasis (U d) (H d) - D d)
    abel
  refine ⟨(cert d).1, (cert d).2.1, (cert d).2.2, ?_⟩
  rw [split, ← transverseSame, add_right_comm (bareDiagonal η o L) B]
  have add (X Y : Op L) : inEigenbasis (U d) (X+Y) = inEigenbasis (U d) X + inEigenbasis (U d) Y := by
    simp only [inEigenbasis, mul_add, add_mul]
  rw [add, main, fixed]
  abel

private def dataGate (γ : ℝ) (o : ℤ) (i : Fin L) :=
  (bare_gate_on_data γ o i).choose

private def dataShift (γ : ℝ) (o : ℤ) (i : Fin L) :=
  (bare_gate_on_data γ o i).choose_spec.choose

def bareGate (γ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (i : Fin L) :=
  dataGate γ o i (BareSiteData ω (o + (i.val : ℤ)))

def bareShift (γ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (i : Fin L) :=
  dataShift γ o i (BareSiteData ω (o + (i.val : ℤ)))

theorem bareGate_measurable (γ : ℝ) (o : ℤ) (i : Fin L) :
    Measurable (fun ω : ImbrieModel.Disorder => bareGate γ o ω i) :=
  (bare_gate_on_data γ o i).choose_spec.choose_spec.1.comp (bareSiteData_measurable _)

theorem bareShift_measurable (γ : ℝ) (o : ℤ) (i : Fin L) :
    Measurable (fun ω : ImbrieModel.Disorder => bareShift γ o ω i) :=
  (bare_gate_on_data γ o i).choose_spec.choose_spec.2.1.comp (bareSiteData_measurable _)

theorem bareGate_spec (γ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (i : Fin L) :
    let U := bareGate γ o ω i
    let E := bareShift γ o ω i
    ControlledOn {i} (ball i 1) U.val ∧ MFI.SupportedOn (ball i 1) E ∧ E.IsDiag ∧
      inEigenbasis U (bareDiagonal ω o L + flipTerm γ ω o i) = bareDiagonal ω o L + E :=
  (bare_gate_on_data γ o i).choose_spec.choose_spec.2.2 ω

/-- Installed diagonal in the bare-only convention. The first nonlinear
correction is transported in full into the next remainder. -/
def bareInstalled (γ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (C : Finset (Fin L)) : Op L :=
  bareDiagonal ω o L + ∑ i ∈ C, bareShift γ o ω i

/-- With the same repaired set, every change of the exterior disorder that
fixes the four data at each repaired center has exactly the bare response.
The matrix identity holds for all spin labels. -/
theorem bareInstalled_response (γ : ℝ) (o : ℤ) (ω η : ImbrieModel.Disorder) (C : Finset (Fin L))
    (same : ∀ i ∈ C, BareSiteData ω (o + (i.val : ℤ)) = BareSiteData η (o + (i.val : ℤ))) :
    bareInstalled γ o ω C - bareInstalled γ o η C = bareDiagonal ω o L - bareDiagonal η o L := by
  have eq := Finset.sum_congr rfl (fun i hi => congrArg (dataShift γ o i) (same i hi))
  unfold bareInstalled bareShift
  rw [eq]
  abel

theorem bareFamily_form (γ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder) (bad : Finset (Fin L)) :
    let C := isolated bad
    let g := bareGate γ o ω (L := L)
    let S := (C.toList.map g).prod
    (bareInstalled γ o ω C).IsDiag ∧
      inEigenbasis S (bareDiagonal ω o L + ∑ i ∈ bad, flipTerm γ ω o i) =
        bareInstalled γ o ω C + ∑ i ∈ bad \ C, flipTerm γ ω o i := by
  classical
  intro C g S
  let v := flipTerm γ ω o (L := L)
  let e := bareShift γ o ω (L := L)
  have sub : C ⊆ bad := Finset.filter_subset _ _
  have sep {i j : Fin L} (hi : i ∈ C.toList) (hj : j ∈ C.toList) (ne : i ≠ j) : i ∉ ball j 1 :=
    far (Finset.mem_toList.mp hj) (sub (Finset.mem_toList.mp hi)) ne
  have cert (i : Fin L) := bareGate_spec γ o ω i
  have fixedV (i) (hi : i ∈ C.toList) (j) (hj : j ∈ C.toList) (ne : i ≠ j) :
      inEigenbasis (g i) (v j) = v j :=
    conj_eq_of_disjoint_flips _ (cert i).1 (controlled_flipTerm γ ω o j)
      (by simpa using ne) (by simpa using sep hj hi (Ne.symm ne))
  have fixedE (i) (hi : i ∈ C.toList) (j) (hj : j ∈ C.toList) (ne : i ≠ j) :
      inEigenbasis (g i) (e j) = e j := by
    have noflip : FlipsIn ∅ (e j) := by
      rintro s u ⟨k, _, hk⟩
      exact (cert j).2.2.1 (fun h => hk (congrFun h k))
    exact conj_eq_of_disjoint_flips _ (cert i).1 ⟨noflip, (cert j).2.1⟩
      (by simpa using sep hi hj ne) (by simp)
  have form := rotate_independent_updates C.toList C.nodup_toList (bareDiagonal ω o L) g v e
    (fun i _ => (cert i).2.2.2) fixedV fixedE
  have inside : inEigenbasis S (bareDiagonal ω o L + ∑ i ∈ C, v i) = bareInstalled γ o ω C := by
    simpa only [Finset.sum_map_toList, bareInstalled, S, v, e] using form
  have outside : inEigenbasis S (∑ i ∈ bad \ C, v i) = ∑ i ∈ bad \ C, v i := by
    apply product_fixes_others γ ω o C.toList g (fun i _ => (cert i).1)
    intro i hi
    apply Finset.disjoint_left.mpr
    intro j hj
    have inc := Finset.mem_toList.mp hi
    exact far inc (Finset.mem_sdiff.mp hj).1 (fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ inc))
  constructor
  · intro s u ne
    simp only [bareInstalled, Matrix.add_apply, bareDiagonal, Matrix.diagonal_apply_ne _ ne,
      zero_add, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (cert i).2.2.1 ne
  · change inEigenbasis S (bareDiagonal ω o L + ∑ i ∈ bad, v i) = _
    rw [← Finset.sum_sdiff sub (f := v), add_comm (∑ i ∈ bad \ C, v i), ← add_assoc]
    have add (X Y : Op L) : inEigenbasis S (X + Y) = inEigenbasis S X + inEigenbasis S Y := by
      simp only [inEigenbasis, mul_add, add_mul]
    rw [add, inside, outside]

/-- Compose the bare-only repair with any supplied first frame and interval
remainder. This preserves additional certificates attached to that same frame. -/
theorem bare_parallel_repair (γ : ℝ) (o : ℤ) (ω : ImbrieModel.Disorder)
    (bad : Finset (Fin L)) (W : unitaryGroup (Config L) ℂ) (F : Interaction L ι)
    {ν f : ℝ} (hn : 0 ≤ ν) (hf : 0 ≤ f) (fi : F.Intervals) (fb : F.Bounded ν f)
    (form : inEigenbasis W (boxHam γ ω o L) =
      bareDiagonal ω o L + (∑ i ∈ bad, flipTerm γ ω o i) + F.total) :
    let C := isolated bad
    let S := (C.toList.map (bareGate γ o ω)).prod
    ∃ G : Interaction L ι, (bareInstalled γ o ω C).IsDiag ∧
      inEigenbasis (S * W) (boxHam γ ω o L) =
        bareInstalled γ o ω C + (∑ j ∈ bad \ C, flipTerm γ ω o j) + G.total ∧
      (∀ x, G.term x = inEigenbasis S (F.term x)) ∧ G.Intervals ∧
      G.Bounded ν (5 * Real.exp (4*ν) * f) := by
  classical
  intro C S
  let g := bareGate γ o ω (L := L)
  have sub : C ⊆ bad := Finset.filter_subset _ _
  have sup (i : Fin L) := (bareGate_spec γ o ω i).1
  have comm (i) (hi : i ∈ C.toList) (j) (hj : j ∈ C.toList) : Commute (g i) (g j) := by
    by_cases ne : i = j
    · subst j; exact Commute.refl _
    · have hci := Finset.mem_toList.mp hi
      have hcj := Finset.mem_toList.mp hj
      exact gates_commute (sup i) (sup j) (far hcj (sub hci) ne) (far hci (sub hcj) (Ne.symm ne))
  obtain ⟨G, _, terms, total, gi, gb⟩ := parallel_transport C.toList g (fun i _ => (sup i).support)
    comm F fi hn hf fb
  obtain ⟨diag, bare⟩ := bareFamily_form γ o ω bad
  refine ⟨G, diag, ?_, terms, gi, gb⟩
  rw [comp, form, total]
  have add (X Y : Op L) : inEigenbasis S (X + Y) = inEigenbasis S X + inEigenbasis S Y := by
    simp only [inEigenbasis, mul_add, add_mul]
  rw [add, bare]

/-- A second installation convention with explicit local disorder dependence:
the nonlinear first remainder is transported intact through the family frame. -/
theorem bare_parallel_repair_ae (P : DisorderLaw) (γ t : ℝ) (ht : 1000 ≤ t)
    (size : |γ| = Real.exp (-t)) :
    ∀ᵐ ω ∂law P, ∀ (o : ℤ) (L : ℕ),
      let bad := (regularSites L o (Real.exp (-t/20)) ω)ᶜ
      let C := isolated bad
      let S := (C.toList.map (bareGate γ o ω)).prod
      ∃ (W : unitaryGroup (Config L) ℂ) (F G : Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
        inEigenbasis W (boxHam γ ω o L) = bareDiagonal ω o L + (∑ i ∈ bad, flipTerm γ ω o i) + F.total ∧
        (bareInstalled γ o ω C).IsDiag ∧
        inEigenbasis (S * W) (boxHam γ ω o L) =
          bareInstalled γ o ω C + (∑ i ∈ bad \ C, flipTerm γ ω o i) + G.total ∧
        (∀ x, G.term x = inEigenbasis S (F.term x)) ∧ G.Intervals ∧
        G.Bounded (t/40) (Real.exp (-(11*t/8))) := by
  classical
  filter_upwards [first_step_ae P γ t ht size] with ω step
  intro o L bad C S
  obtain ⟨W, F, form, fi, fb⟩ := step o L
  obtain ⟨G, hd, eq, terms, gi, gb⟩ := bare_parallel_repair γ o ω bad W F
    (show 0 ≤ t/40 by linarith) (Real.exp_pos _).le fi fb form
  exact ⟨W, F, G, form, hd, eq, terms, gi, fun j => (gb j).trans (padded_price t ht)⟩

end ImbrieModel.ParallelRepair
