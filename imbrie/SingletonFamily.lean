import imbrie.SmallBlock

/-! # Exact common frames for separated singleton cores -/

open MBL Matrix BoundedMBL MBL.Imbrie

noncomputable section
namespace ImbrieModel

variable {L : ℕ}

private theorem rotate_add (U : unitaryGroup (Config L) ℂ) (X Y : Op L) :
    inEigenbasis U (X + Y) = inEigenbasis U X + inEigenbasis U Y := by
  simp [inEigenbasis, Matrix.mul_add, Matrix.add_mul]

private theorem rotate_mul (U V : unitaryGroup (Config L) ℂ) (X : Op L) :
    inEigenbasis (U * V) X = inEigenbasis U (inEigenbasis V X) := by
  simp [inEigenbasis, star_mul, Matrix.mul_assoc]

private theorem rotate_product_fixed {ι : Type*} (U : ι → unitaryGroup (Config L) ℂ)
    (S : List ι) (X : Op L) (fixed : ∀ j ∈ S, inEigenbasis (U j) X = X) :
    inEigenbasis (S.map U).prod X = X := by
  induction S with
  | nil => simp [inEigenbasis]
  | cons j S ih =>
    rw [List.map_cons, List.prod_cons, rotate_mul, ih (fun k hk => fixed k (List.mem_cons_of_mem _ hk)),
      fixed j (List.mem_cons_self)]

private theorem rotate_sum_fixed {ι : Type*} (U : unitaryGroup (Config L) ℂ)
    (S : List ι) (X : ι → Op L) (fixed : ∀ j ∈ S, inEigenbasis U (X j) = X j) :
    inEigenbasis U (S.map X).sum = (S.map X).sum := by
  induction S with
  | nil => simp [inEigenbasis]
  | cons j S ih =>
    rw [List.map_cons, List.sum_cons, rotate_add, fixed j List.mem_cons_self,
      ih (fun k hk => fixed k (List.mem_cons_of_mem _ hk))]

/-- Local exact updates assemble into one frame whenever each gate fixes
every other core's incoming term and every other core's diagonal increment. -/
theorem rotate_independent_updates {ι : Type*}
    (S : List ι) (nodup : S.Nodup) (D : Op L)
    (U : ι → unitaryGroup (Config L) ℂ) (V E : ι → Op L)
    (update : ∀ i ∈ S, inEigenbasis (U i) (D + V i) = D + E i)
    (fixedV : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → inEigenbasis (U i) (V j) = V j)
    (fixedE : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → inEigenbasis (U i) (E j) = E j) :
    inEigenbasis (S.map U).prod (D + (S.map V).sum) = D + (S.map E).sum := by
  induction S with
  | nil => simp [inEigenbasis]
  | cons i S ih =>
    have hn := List.nodup_cons.mp nodup
    have im : i ∈ i :: S := List.mem_cons_self
    have sub (j) (h : j ∈ S) : j ∈ i :: S := List.mem_cons_of_mem _ h
    have ne (j) (h : j ∈ S) : i ≠ j := fun hj => hn.1 (hj ▸ h)
    have tail := ih hn.2 (fun j hj => update j (sub j hj))
      (fun j hj k hk => fixedV j (sub j hj) k (sub k hk))
      (fun j hj k hk => fixedE j (sub j hj) k (sub k hk))
    have v := rotate_product_fixed U S (V i) (fun j hj => fixedV j (sub j hj) i im (ne j hj).symm)
    have e := rotate_sum_fixed (U i) S E (fun j hj => fixedE i im j (sub j hj) (ne j hj))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [rotate_mul, show D + (V i + (S.map V).sum) = (D + (S.map V).sum) + V i by abel,
      rotate_add, tail, v, show (D + (S.map E).sum) + V i = (D + V i) + (S.map E).sum by abel,
      rotate_add, update i im, e, add_assoc]

private theorem diagonal_list_sum {ι : Type*} (S : List ι) (E : ι → Op L)
    (diag : ∀ j ∈ S, (E j).IsDiag) : (S.map E).sum.IsDiag := by
  induction S with
  | nil => exact Matrix.isDiag_zero
  | cons j S ih =>
    exact (diag j List.mem_cons_self).add (ih fun k hk => diag k (List.mem_cons_of_mem _ hk))

/-- A family of finite bare cores admits one exact frame. A collar can
overlap another collar provided it contains no site of the other core.
Each source can include all transverse terms and corrections inside its core. -/
theorem exists_bare_core_family {ι : Type*} (ω : Disorder) (o : ℤ)
    (S : List ι) (nodup : S.Nodup) (F W : ι → Finset (Fin L))
    (collar : ∀ i ∈ S, ∀ j ∈ F i, ball j 1 ⊆ W i)
    (separate : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (F i) (W j))
    (V : ι → Op L) (ctrl : ∀ i ∈ S, ControlledOn (F i) (W i) (V i))
    (herm : ∀ i ∈ S, (V i).IsHermitian) :
    ∃ gates : ι → unitaryGroup (Config L) ℂ,
      (∀ i ∈ S, ControlledOn (F i) (W i) (gates i : Op L)) ∧
      ∃ E : ι → Op L,
        (∀ i ∈ S, MFI.SupportedOn (W i) (E i) ∧ (E i).IsDiag) ∧
        inEigenbasis (S.map gates).prod (bareDiagonal ω o L + (S.map V).sum) =
          bareDiagonal ω o L + (S.map E).sum ∧
        (inEigenbasis (S.map gates).prod (bareDiagonal ω o L + (S.map V).sum)).IsDiag := by
  classical
  have choose_gate (i : ι) :
      ∃ (U : unitaryGroup (Config L) ℂ) (E : Op L), i ∈ S →
        ControlledOn (F i) (W i) (U : Op L) ∧ MFI.SupportedOn (W i) E ∧ E.IsDiag ∧
          inEigenbasis U (bareDiagonal ω o L + V i) = bareDiagonal ω o L + E := by
    by_cases mem : i ∈ S
    · obtain ⟨U, uh, E, es, ed, form⟩ :=
        exists_bare_core_diagonal_update ω o (F i) (W i) (collar i mem) (ctrl i mem) (herm i mem)
      exact ⟨U, E, fun _ => ⟨uh, es, ed, form⟩⟩
    · exact ⟨1, 0, fun hi => (mem hi).elim⟩
  choose U E gate using choose_gate
  have ectrl (j : ι) (hj : j ∈ S) : ControlledOn ∅ (W j) (E j) := by
    refine ⟨?_, (gate j hj).2.1⟩
    rintro s t ⟨k, _, ne⟩
    exact (gate j hj).2.2.1 (fun eq => ne (congrFun eq k))
  have fixedV (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (ne : i ≠ j) :
      inEigenbasis (U i) (V j) = V j :=
    conj_eq_of_disjoint_flips (U i) (gate i hi).1 (ctrl j hj)
      (separate i hi j hj ne) (separate j hj i hi ne.symm)
  have fixedE (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (ne : i ≠ j) :
      inEigenbasis (U i) (E j) = E j :=
    conj_eq_of_disjoint_flips (U i) (gate i hi).1 (ectrl j hj) (separate i hi j hj ne) (by simp)
  have eq := rotate_independent_updates S nodup (bareDiagonal ω o L) U V E
    (fun i hi => (gate i hi).2.2.2) fixedV fixedE
  refine ⟨U, fun i hi => (gate i hi).1, E,
    (fun i hi => ⟨(gate i hi).2.1, (gate i hi).2.2.1⟩), eq, ?_⟩
  rw [eq]
  have diagD : (bareDiagonal ω o L).IsDiag := fun _ _ ne => Matrix.diagonal_apply_ne _ ne
  exact diagD.add (diagonal_list_sum S E fun i hi => (gate i hi).2.2.1)

/-- Simultaneously diagonalize a family of bare singleton cores. The gates
may share spectator spins, but no center can lie in another center's collar.
Each core may include a Hermitian correction that acts within its collar and
flips only its center. -/
theorem exists_bare_single_site_family_updates (γ : ℝ) (ω : Disorder) (o : ℤ)
    (S : List (Fin L)) (nodup : S.Nodup)
    (separate : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i ∉ ball j 1)
    (I : Fin L → Op L)
    (ctrl : ∀ i ∈ S, ControlledOn {i} (ball i 1) (I i))
    (herm : ∀ i ∈ S, (I i).IsHermitian) :
    ∃ gates : Fin L → unitaryGroup (Config L) ℂ,
      (∀ i ∈ S, ControlledOn {i} (ball i 1) (gates i : Op L)) ∧
      ∃ E : Fin L → Op L,
        (∀ i ∈ S, MFI.SupportedOn (ball i 1) (E i) ∧ (E i).IsDiag) ∧
        inEigenbasis (S.map gates).prod
          (bareDiagonal ω o L + (S.map fun i => flipTerm γ ω o i + I i).sum) =
          bareDiagonal ω o L + (S.map E).sum ∧
        (inEigenbasis (S.map gates).prod
          (bareDiagonal ω o L + (S.map fun i => flipTerm γ ω o i + I i).sum)).IsDiag := by
  let V (j : Fin L) := flipTerm γ ω o j + I j
  have vctrl (j : Fin L) (hj : j ∈ S) : ControlledOn {j} (ball j 1) (V j) := by
    have contained : ({j} : Finset (Fin L)) ⊆ ball j 1 := by simp [ball]
    have term := (controlled_flipTerm γ ω o j).mono (Finset.Subset.refl _) contained
    exact ⟨term.flips.add (ctrl j hj).flips, fun k hk P =>
      (term.support k hk P).add_right ((ctrl j hj).support k hk P)⟩
  refine exists_bare_core_family ω o S nodup (fun i => {i}) (fun i => ball i 1) ?_ ?_ V vctrl ?_
  · intro i _ j hj
    have h : j = i := Finset.mem_singleton.mp hj
    subst j
    exact Finset.Subset.refl _
  · intro i hi j hj ne
    simpa using separate i hi j hj ne
  · intro i hi
    exact (flipTerm_isHermitian γ ω o i).add (herm i hi)

theorem exists_bare_single_site_family (γ : ℝ) (ω : Disorder) (o : ℤ)
    (S : List (Fin L)) (nodup : S.Nodup)
    (separate : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i ∉ ball j 1)
    (I : Fin L → Op L)
    (ctrl : ∀ i ∈ S, ControlledOn {i} (ball i 1) (I i))
    (herm : ∀ i ∈ S, (I i).IsHermitian) :
    ∃ gates : Fin L → unitaryGroup (Config L) ℂ,
      (∀ i ∈ S, ControlledOn {i} (ball i 1) (gates i : Op L)) ∧
      (inEigenbasis (S.map gates).prod
        (bareDiagonal ω o L + (S.map fun i => flipTerm γ ω o i + I i).sum)).IsDiag := by
  obtain ⟨gates, support, _, _, _, diag⟩ :=
    exists_bare_single_site_family_updates γ ω o S nodup separate I ctrl herm
  exact ⟨gates, support, diag⟩

end ImbrieModel
