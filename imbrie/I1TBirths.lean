import imbrie.I1FRun

/-!
# I1TBirths: several births of one clock, applied in sequence on the interface (worker T5)

Source: `I1FRun.Birth.apply`, `Birth.K`, `Birth.OK` (the interface of `imbrie/I1F_log.md` §1);
`formal_run.md` 5.2 ("at a recorded birth"; the births of one clock read the same state, RS G6:
"commit all candidates simultaneously"). Log: `imbrie/I1T_log.md` §2.

The Lean step (`I1OpStep.opStep`) commits all births of a clock on the same intermediate state,
while the interface applies one `Birth` at a time. This file shows that the two agree when the
births of the clock have pairwise disjoint guards and no atom is assigned to two of them:

* `K_apply`: after a birth `b`, the matrix `K` of a later birth `b'` is the one read on the state
  before `b` (its assigned atoms and absorbed cores are untouched by `b`);
* `ok_apply`: the side conditions `Birth.OK` of `b'` survive the birth `b`;
* **`run_applyL`**: applying a list of births, each satisfying `Birth.OK` at the START state `s`,
  gives a run whose atoms are those of `s` assigned to no birth, whose cores are those of `s`
  absorbed by no birth followed by the new cores in list order, each new core with the matrix read
  on `s`; records, generators and `U` unchanged.

Pure interface facts; no hypothesis carries a paper statement.
-/

set_option autoImplicit false

noncomputable section

namespace I1TBirths

open I1FRun

variable {L : ℕ}

/-- Apply a list of births in list order. -/
def applyL : List (Birth L) → St L → St L
  | [], s => s
  | b :: bl, s => applyL bl (b.apply s)

theorem core_def (b : Birth L) (s : St L) : b.core s = ⟨b.B, b.S, b.K s, b.g, b.χ⟩ := rfl

theorem mem_atoms_apply {b : Birth L} {s : St L} {a : Atom L} (h : a ∈ atoms (b.apply s)) :
    a ∈ atoms s := by
  rw [atoms_apply, List.mem_filter] at h
  exact h.1

theorem disj_of_sub {b b' : Birth L} (hS : Disjoint b.S b'.S) (hBS' : b'.B ⊆ b'.S) :
    Disjoint b.S b'.B :=
  Finset.disjoint_of_subset_right hBS' hS

/-- **The matrix of a later birth is unchanged by an earlier one** (disjoint guards, no shared
atom). -/
theorem K_apply {b b' : Birth L} {s : St L} (hS : Disjoint b.S b'.S) (hBS : b.B ⊆ b.S)
    (hBS' : b'.B ⊆ b'.S) (hasg : ∀ a ∈ atoms s, b'.asg a = true → b.asg a = false)
    (habs : ∀ P ∈ cores s, ¬ Disjoint P.S b'.B → P.S ⊆ b'.S) :
    b'.K (b.apply s) = b'.K s := by
  unfold Birth.K
  rw [atoms_apply, cores_apply]
  have h1 : ((atoms s).filter (fun a => !b.asg a)).filter b'.asg = (atoms s).filter b'.asg := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a ha
    cases h : b'.asg a
    · simp
    · simp [hasg a ha h]
  have h2 : ((cores s).filter (fun P => decide (Disjoint P.S b.B)) ++ [b.core s]).filter
      (fun P => !decide (Disjoint P.S b'.B)) =
      (cores s).filter (fun P => !decide (Disjoint P.S b'.B)) := by
    rw [List.filter_append, List.filter_filter]
    have e1 : [b.core s].filter (fun P => !decide (Disjoint P.S b'.B)) = [] := by
      rw [List.filter_singleton]
      have : Disjoint (b.core s).S b'.B := disj_of_sub hS hBS'
      simp [this]
    rw [e1, List.append_nil]
    apply List.filter_congr
    intro P hP
    by_cases hd : Disjoint P.S b'.B
    · simp [hd]
    · have hsub := habs P hP hd
      have : Disjoint P.S b.B :=
        Finset.disjoint_of_subset_left hsub (Finset.disjoint_of_subset_right hBS hS.symm)
      simp [hd, this]
  rw [h1, h2]

/-- **The side conditions of a later birth survive an earlier one.** -/
theorem ok_apply {par : Params} {b b' : Birth L} {s : St L} (hb : b.OK s par) (hb' : b'.OK s par)
    (hS : Disjoint b.S b'.S) (hasg : ∀ a ∈ atoms s, b'.asg a = true → b.asg a = false) :
    b'.OK (b.apply s) par := by
  have hK : b'.K (b.apply s) = b'.K s :=
    K_apply hS hb.sub hb'.sub hasg fun P hP hd => (hb'.absorbed P hP hd).2
  have hdis : Disjoint b.S b'.B := disj_of_sub hS hb'.sub
  refine ⟨hb'.sub, hb'.ne, hb'.g_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP hd
    rw [cores_apply, List.mem_append, List.mem_filter, List.mem_singleton] at hP
    rcases hP with ⟨hP, -⟩ | rfl
    · exact hb'.absorbed P hP hd
    · exact absurd hdis hd
  · intro P hP hd
    rw [cores_apply, List.mem_append, List.mem_filter, List.mem_singleton] at hP
    rcases hP with ⟨hP, -⟩ | rfl
    · exact hb'.surviving P hP hd
    · exact Or.inr hS
  · intro a ha hasg'
    exact hb'.asg_in a (mem_atoms_apply ha) hasg'
  · intro a ha hasg'
    exact hb'.unasg_out a (mem_atoms_apply ha) hasg'
  · intro R hR
    exact hb'.pend R hR
  · have e : b'.core (b.apply s) = b'.core s := by
      rw [core_def, core_def, hK]
    rw [e]
    exact hb'.gate

theorem all_cons_bool {α : Type*} (b : α) (bl : List α) (f : α → Bool) :
    (b :: bl).all f = (f b && bl.all f) := rfl

/-- **Births of one clock applied in sequence** (the interface side of RS G6). Each birth satisfies
`Birth.OK` at the start state `s`; the guards are pairwise disjoint; no atom of `s` is assigned to
two of them. Then the sequence is a run; its atoms are the atoms of `s` assigned to no birth, its
cores are the cores of `s` absorbed by no birth followed by the new cores in list order (each with
the matrix read on `s`); records, generators and `U` are those of `s`. -/
theorem run_applyL {par : Params} : ∀ (bl : List (Birth L)) (s : St L), Run par s →
    (∀ b ∈ bl, b.OK s par) →
    bl.Pairwise (fun b b' => Disjoint b.S b'.S) →
    bl.Pairwise (fun b b' => ∀ a ∈ atoms s, b'.asg a = true → b.asg a = false) →
    Run par (applyL bl s) ∧
      atoms (applyL bl s) = (atoms s).filter (fun a => bl.all (fun b => !b.asg a)) ∧
      cores (applyL bl s) = (cores s).filter (fun P => bl.all (fun b => decide (Disjoint P.S b.B))) ++
        bl.map (fun b => b.core s) ∧
      (applyL bl s).recs = s.recs ∧ (applyL bl s).gens = s.gens ∧ (applyL bl s).U = s.U := by
  intro bl
  induction bl with
  | nil =>
    intro s hs _ _ _
    refine ⟨hs, ?_, ?_, rfl, rfl, rfl⟩
    · show atoms s = _
      simp
    · show cores s = _
      simp
  | cons b bl ih =>
    intro s hs hok hS hA
    have hb : b.OK s par := hok b List.mem_cons_self
    rw [List.pairwise_cons] at hS hA
    set s1 := b.apply s with hs1
    have hs1run : Run par s1 := Run.birth hs b hb
    have hok1 : ∀ b' ∈ bl, b'.OK s1 par := fun b' hb' =>
      ok_apply hb (hok b' (List.mem_cons_of_mem _ hb')) (hS.1 b' hb') (hA.1 b' hb')
    have hA1 : bl.Pairwise (fun b b' => ∀ a ∈ atoms s1, b'.asg a = true → b.asg a = false) :=
      hA.2.imp fun h a ha => h a (mem_atoms_apply ha)
    obtain ⟨hr, ha, hc, hrec, hgen, hU⟩ := ih s1 hs1run hok1 hS.2 hA1
    have hcore : ∀ b' ∈ bl, b'.core s1 = b'.core s := by
      intro b' hb'
      have hb'ok := hok b' (List.mem_cons_of_mem _ hb')
      rw [core_def, core_def, K_apply (hS.1 b' hb') hb.sub hb'ok.sub (hA.1 b' hb')
        fun P hP hd => (hb'ok.absorbed P hP hd).2]
    refine ⟨hr, ?_, ?_, hrec, hgen, hU⟩
    · show atoms (applyL bl s1) = _
      rw [ha, hs1, atoms_apply, List.filter_filter]
      apply List.filter_congr
      intro a _
      rw [all_cons_bool, Bool.and_comm]
    · show cores (applyL bl s1) = _
      rw [hc, hs1, cores_apply, List.filter_append, List.filter_filter, List.map_cons,
        List.map_congr_left hcore]
      have e : [b.core s].filter (fun P => bl.all (fun b' => decide (Disjoint P.S b'.B))) =
          [b.core s] := by
        rw [List.filter_singleton]
        have : bl.all (fun b' => decide (Disjoint (b.core s).S b'.B)) = true := by
          rw [List.all_eq_true]
          intro b' hb'
          exact decide_eq_true (disj_of_sub (hS.1 b' hb') (hok b' (List.mem_cons_of_mem _ hb')).sub)
        rw [this]
        rfl
      rw [e]
      have e2 : (cores s).filter (fun P => bl.all (fun b' => decide (Disjoint P.S b'.B)) &&
          decide (Disjoint P.S b.B)) =
          (cores s).filter (fun P => (b :: bl).all (fun b' => decide (Disjoint P.S b'.B))) := by
        apply List.filter_congr
        intro P _
        rw [all_cons_bool, Bool.and_comm]
      rw [e2, List.append_assoc]
      rfl

end I1TBirths
