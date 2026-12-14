import imbrie.SingletonFamily
import imbrie.ext.bounded_mbl.LocalSweepStep
import imbrie.ext.bounded_mbl.SweepObservables

/-! # Exact diagonalization at separated terminal cores

A core may read spectators in its window. The windows may overlap at
spectator sites, provided no core can flip a spin in another window.
-/

noncomputable section

open MBL Matrix MBL.Imbrie MBL.LightCone BoundedMBL
open scoped Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.TerminalCoreRepair

variable {L : ℕ} {ι : Type*}

private theorem rotate_mul (U V : unitaryGroup (Config L) ℂ) (X : Op L) :
    inEigenbasis (U * V) X = inEigenbasis U (inEigenbasis V X) := by
  simp only [inEigenbasis, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

/-- Only gate windows meeting the original support need to be included.
Commuting gates can be moved before any intersecting gate acts. -/
theorem product_supported (cores : List ι) (W : ι → Finset (Fin L))
    (gates : ι → unitaryGroup (Config L) ℂ)
    (gate_support : ∀ i ∈ cores, MFI.SupportedOn (W i) (gates i : Op L))
    (commute : ∀ i ∈ cores, ∀ j ∈ cores, Commute (gates i) (gates j))
    {C Z : Finset (Fin L)} {X : Op L} (support : MFI.SupportedOn C X) (inside : C ⊆ Z)
    (windows : ∀ i ∈ cores, ¬ Disjoint (W i) C → W i ⊆ Z) :
    MFI.SupportedOn Z (inEigenbasis (cores.map gates).prod X) := by
  induction cores with
  | nil =>
    simpa [inEigenbasis] using support.mono inside
  | cons i tail ih =>
    have mem_i : i ∈ i :: tail := List.mem_cons_self
    have tail_mem (j) : j ∈ tail → j ∈ i :: tail := List.mem_cons_of_mem _
    have own := gate_support i mem_i
    have tail_support := ih (fun j hj => gate_support j (tail_mem j hj))
      (fun j hj k hk => commute j (tail_mem j hj) k (tail_mem k hk))
      (fun j hj => windows j (tail_mem j hj))
    simp only [List.map_cons, List.prod_cons]
    by_cases disjoint : Disjoint (W i) C
    · have pass_tail : Commute (gates i) (tail.map gates).prod := by
        apply Commute.list_prod_right
        intro u hu
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
        exact commute i mem_i j (tail_mem j hj)
      have fixed : inEigenbasis (gates i) X = X := by
        rw [inEigenbasis, (commute_supported_disjoint own support disjoint).eq, Matrix.mul_assoc,
          show (gates i : Op L) * star (gates i : Op L) = 1 from Unitary.coe_mul_star_self _, mul_one]
      rwa [pass_tail.eq, rotate_mul, fixed]
    · rw [rotate_mul]
      exact supported_conjugate own tail_support (Or.inl (windows i mem_i disjoint))

open scoped Classical in
/-- The support of a residual term after adjoining every gate window that
meets its original support. -/
def enlargedWindow (cores : List ι) (W : ι → Finset (Fin L)) (C : Finset (Fin L)) :
    Finset (Fin L) :=
  C ∪ (cores.toFinset.filter fun j => ¬ Disjoint (W j) C).biUnion W

/-- Transport the residual term by term through the common gate product,
with its global norm and every term norm preserved. -/
theorem transport {κ : Type*} [Fintype κ] (cores : List ι) (W : ι → Finset (Fin L))
    (gates : ι → unitaryGroup (Config L) ℂ)
    (gate_support : ∀ j ∈ cores, MFI.SupportedOn (W j) (gates j : Op L))
    (commute : ∀ j ∈ cores, ∀ k ∈ cores, Commute (gates j) (gates k))
    (R : Interaction L κ) :
    ∃ R' : Interaction L κ,
      (∀ j, R'.region j = enlargedWindow cores W (R.region j)) ∧
      (∀ j, R'.term j = inEigenbasis (cores.map gates).prod (R.term j) ∧ ‖R'.term j‖ = ‖R.term j‖) ∧
      R'.total = inEigenbasis (cores.map gates).prod R.total ∧ ‖R'.total‖ = ‖R.total‖ := by
  classical
  let U := (cores.map gates).prod
  let R' : Interaction L κ := {
    region := fun j => enlargedWindow cores W (R.region j)
    term := fun j => inEigenbasis U (R.term j)
    supported := fun j => by
      refine product_supported cores W gates gate_support commute (R.supported j)
        (Z := enlargedWindow cores W (R.region j)) Finset.subset_union_left ?_
      intro i hi touch x hx
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, ?_, hx⟩)
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, touch⟩ }
  have total : R'.total = inEigenbasis U R.total := by
    simp [R', Interaction.total, inEigenbasis, Finset.mul_sum, Finset.sum_mul]
  exact ⟨R', fun _ => rfl, fun j => ⟨rfl, norm_inEigenbasis _ _⟩, total,
    total ▸ norm_inEigenbasis _ _⟩

/-- The dressed spin stays in any region containing the site and all gate
windows that read it, even when several gates share that spectator. -/
theorem lbit_supported (cores : List ι) (F W : ι → Finset (Fin L))
    (gates : ι → unitaryGroup (Config L) ℂ)
    (controlled : ∀ j ∈ cores, ControlledOn (F j) (W j) (gates j : Op L))
    (commute : ∀ j ∈ cores, ∀ k ∈ cores, Commute (gates j) (gates k))
    (i : Fin L) (a : Fin 3) {Z : Finset (Fin L)} (inside : i ∈ Z)
    (windows : ∀ j ∈ cores, i ∈ W j → W j ⊆ Z) :
    MFI.SupportedOn Z (lbit (cores.map gates).prod i a) := by
  have onsite : MFI.SupportedOn {i} (siteOp i (pauli a)) := by
    intro j hj P
    exact Anderson.siteOp_commute (by simpa using hj) P (pauli a)
  have rotate : lbit (cores.map gates).prod i a =
      inEigenbasis ((cores.map gates).prod⁻¹) (siteOp i (pauli a)) := by
    rw [← Unitary.star_eq_inv, inEigenbasis, Unitary.coe_star, star_star, lbit]
  rw [rotate, List.prod_inv_reverse, List.map_map, ← List.map_reverse]
  refine product_supported cores.reverse W (fun j => (gates j)⁻¹) ?_ ?_ onsite
    (Finset.singleton_subset_iff.mpr inside) ?_
  · intro j hj
    simpa only [← Unitary.star_eq_inv, Unitary.coe_star] using
      (controlled j (List.mem_reverse.mp hj)).star.support
  · intro j hj k hk
    exact (commute j (List.mem_reverse.mp hj) k (List.mem_reverse.mp hk)).inv_inv
  · intro j hj meets
    obtain ⟨k, hk, ki⟩ := Finset.not_disjoint_iff.mp meets
    exact windows j (List.mem_reverse.mp hj) (by simpa only [Finset.mem_singleton.mp ki] using hk)

/-- Gate windows included in paid intervals obey the corresponding
dressed-spin radius bound. The paid intervals may overlap. -/
theorem lbit_supported_paid (cores : List ι) (F W : ι → Finset (Fin L))
    (gates : ι → unitaryGroup (Config L) ℂ)
    (controlled : ∀ j ∈ cores, ControlledOn (F j) (W j) (gates j : Op L))
    (commute : ∀ j ∈ cores, ∀ k ∈ cores, Commute (gates j) (gates k))
    (paid : Finset (Finset (Fin L)))
    (interval : ∀ I ∈ paid, ∀ j ∈ I, ∀ k ∈ I, Finset.Icc j k ⊆ I)
    (covered : ∀ j ∈ cores, ∃ I ∈ paid, W j ⊆ I)
    (i : Fin L) (a : Fin 3) (m : ℕ) (size : ∀ I ∈ paid, i ∈ I → I.card ≤ m) :
    MFI.SupportedOn (ball i m) (lbit (cores.map gates).prod i a) := by
  apply lbit_supported cores F W gates controlled commute i a (by simp [ball])
  intro j hj hi k hk
  obtain ⟨I, hI, sub⟩ := covered j hj
  have il := Finset.card_le_card (interval I hI i (sub hi) k (sub hk))
  have kl := Finset.card_le_card (interval I hI k (sub hk) i (sub hi))
  rw [Fin.card_Icc] at il kl
  have cap := size I hI (sub hi)
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- A supported unitary can be applied directly to a whole normal-form
core, including the diagonal terms assigned to it. The remaining diagonal
background is constant as each core's mobile spins vary. -/
theorem settle (cores : List ι) (nodup : cores.Nodup)
    (F W : ι → Finset (Fin L)) (A : ι → Op L) (background : Config L → ℂ)
    (controlled : ∀ i ∈ cores, ControlledOn (F i) (W i) (A i))
    (hermitian : ∀ i ∈ cores, (A i).IsHermitian)
    (separate : ∀ i ∈ cores, ∀ j ∈ cores, i ≠ j → Disjoint (F i) (W j))
    (constant : ∀ i ∈ cores, ∀ s t, (∀ j ∉ F i, s j = t j) → background s = background t) :
    ∃ gates : ι → unitaryGroup (Config L) ℂ,
      (∀ i ∈ cores, ControlledOn (F i) (W i) (gates i : Op L)) ∧
      (∀ i ∈ cores, ∀ j ∈ cores, Commute (gates i) (gates j)) ∧
      ∃ D : Op L, D.IsDiag ∧ ∀ R : Op L,
        let U := (cores.map gates).prod
        inEigenbasis U (diagonal background + (cores.map A).sum + R) =
          D + inEigenbasis U R ∧ ‖inEigenbasis U R‖ = ‖R‖ := by
  classical
  have pick (i : ι) : ∃ U : unitaryGroup (Config L) ℂ,
      i ∈ cores → ControlledOn (F i) (W i) (U : Op L) ∧ (inEigenbasis U (A i)).IsDiag := by
    by_cases mem : i ∈ cores
    · obtain ⟨U, support, diag⟩ := exists_controlled_diagonalizer (controlled i mem) (hermitian i mem)
      exact ⟨U, fun _ => ⟨support, diag⟩⟩
    · exact ⟨1, fun hi => (mem hi).elim⟩
  choose gates gate using pick
  let E (i : ι) := inEigenbasis (gates i) (A i)
  have Ectrl (i : ι) (hi : i ∈ cores) : ControlledOn ∅ (W i) (E i) := by
    refine ⟨?_, supported_conjugate (gate i hi).1.support (controlled i hi).support (Or.inl le_rfl)⟩
    rintro s t ⟨j, _, ne⟩
    exact (gate i hi).2 (fun eq => ne (congrFun eq j))
  have update (i : ι) (hi : i ∈ cores) :
      inEigenbasis (gates i) (diagonal background + A i) = diagonal background + E i := by
    simpa only [E, inEigenbasis, Matrix.mul_add, Matrix.add_mul] using
      congrArg (· + E i) (fixed_diagonal_background (gates i) (gate i hi).1 background (constant i hi))
  have fixedA (i : ι) (hi : i ∈ cores) (j : ι) (hj : j ∈ cores) (ne : i ≠ j) :
      inEigenbasis (gates i) (A j) = A j :=
    conj_eq_of_disjoint_flips (gates i) (gate i hi).1 (controlled j hj)
      (separate i hi j hj ne) (separate j hj i hi ne.symm)
  have fixedE (i : ι) (hi : i ∈ cores) (j : ι) (hj : j ∈ cores) (ne : i ≠ j) :
      inEigenbasis (gates i) (E j) = E j :=
    conj_eq_of_disjoint_flips (gates i) (gate i hi).1 (Ectrl j hj) (separate i hi j hj ne) (by simp)
  have settlement := rotate_independent_updates cores nodup (diagonal background)
    gates A E update fixedA fixedE
  have diag_sum (S : List ι) (mem : ∀ i ∈ S, i ∈ cores) : (S.map E).sum.IsDiag := by
    induction S with
    | nil => exact isDiag_zero
    | cons i S ih =>
      exact ((gate i (mem i List.mem_cons_self)).2).add
        (ih fun j hj => mem j (List.mem_cons_of_mem _ hj))
  have diag_background : (diagonal background).IsDiag := fun _ _ ne => diagonal_apply_ne _ ne
  refine ⟨gates, fun i hi => (gate i hi).1, ?_, diagonal background + (cores.map E).sum,
    diag_background.add (diag_sum cores fun _ hi => hi),
    fun R => ⟨?_, norm_inEigenbasis _ _⟩⟩
  · intro i hi j hj
    by_cases same : i = j
    · subst j
      exact Commute.refl _
    · apply Subtype.ext
      exact ((gate i hi).1.commute (gate j hj).1 (separate i hi j hj same)
        (separate j hj i hi (Ne.symm same))).eq
  · exact (show inEigenbasis (cores.map gates).prod (diagonal background + (cores.map A).sum + R) =
      inEigenbasis (cores.map gates).prod (diagonal background + (cores.map A).sum) +
        inEigenbasis (cores.map gates).prod R by simp [inEigenbasis, Matrix.mul_add, Matrix.add_mul]).trans
      (congrArg (· + inEigenbasis (cores.map gates).prod R) settlement)

/-- A terminal dressed Z has commutator defect at most twice the residual
strength times the size of its support in the incoming frame. -/
theorem lbit_defect {κ : Type*} [Fintype κ] (U : unitaryGroup (Config L) ℂ)
    (H D : Op L) (R : Interaction L κ) (i : Fin L) {Z : Finset (Fin L)} {b : ℝ}
    (form : inEigenbasis U H = D + inEigenbasis U R.total) (diag : D.IsDiag)
    (support : MFI.SupportedOn Z (lbit U i 2)) (strength : R.Bounded 0 b) :
    ‖H * lbit U i 2 - lbit U i 2 * H‖ ≤ 2 * Z.card * b := by
  classical
  let X := lbit U i 2
  have fixed : inEigenbasis U X = siteOp i (pauli 2) :=
    (Unitary.conjStarAlgAut ℂ (Op L) U).apply_symm_apply _
  have diagonal_comm : Commute D (siteOp i (pauli 2)) := by
    rw [← diag.diagonal_diag, Anderson.siteOp_pauli_two]
    exact Matrix.commute_diagonal _ _
  have h_comm : Commute (H - R.total) X := by
    show (H - R.total) * X = X * (H - R.total)
    apply (Unitary.conjStarAlgAut ℂ (Op L) U).injective
    change inEigenbasis U ((H - R.total) * X) = inEigenbasis U (X * (H - R.total))
    simpa only [inEigenbasis_mul, inEigenbasis_sub, form, add_sub_cancel_right, fixed]
      using diagonal_comm.eq
  have equal : H * X - X * H = R.total * X - X * R.total := by
    calc
      _ = ((H - R.total) * X - X * (H - R.total)) + (R.total * X - X * R.total) := by
        rw [sub_mul, mul_sub]
        abel
      _ = _ := by rw [h_comm.eq, sub_self, zero_add]
  have mass : (∑ j ∈ Finset.univ.filter (fun j => ¬Disjoint (R.region j) Z), ‖R.term j‖) ≤ Z.card * b := by
    rw [Finset.sum_filter]
    simpa [Interaction.weight, disjoint_comm, ite_not] using R.touch_sum strength Z
  have bound := norm_commutator_sum_touching R.term R.region R.supported support
  rw [equal]
  change ‖R.total * X - X * R.total‖ ≤ _
  calc
    _ ≤ (2 * ∑ j ∈ Finset.univ.filter (fun j => ¬Disjoint (R.region j) Z), ‖R.term j‖) * ‖X‖ := bound
    _ ≤ (2 * ∑ j ∈ Finset.univ.filter (fun j => ¬Disjoint (R.region j) Z), ‖R.term j‖) * 1 :=
      mul_le_mul_of_nonneg_left (WeakLink.norm_lbit_le_one U i 2) (by positivity)
    _ ≤ _ := by nlinarith only [mass]

end ImbrieModel.Multiscale.TerminalCoreRepair
