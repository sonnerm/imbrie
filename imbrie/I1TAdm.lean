import imbrie.I1TStep
import imbrie.I1OpStep

/-!
# I1TAdm: the register clauses of `ClockOK` from an admissible history (worker T5, A-2, part 1)

Sources: `I1Geom` (F1/L4: `Adm`, `fReg`, `fwf`, `guards_disjoint`, `core_of_guard_meets`, `guard_in_cell`,
`cores_disjoint`), `I1UBirth.guard_sub_of_meets`, `wRun_F` (T4), `RSPart` (`partOf_stored`,
`partOf_cases`, `partOf_refines`). Log: `imbrie/I1T_log.md` §6.

* `clockH_of_adm`: the register clauses `ClockH` ((A0), (G1), (G2), (A2′), (K3), cores disjoint) of
  every clock, for the formal register of an admissible history.
* `guard_mem_commitBs`, `commitBs_cells_sub`: after the commits of a clock, every guard of the clock is
  a stored cell, and every old stored cell lies in a stored cell.
* `cellS_of_adm`, `coarsen_of_adm`, `gcell_of_adm`: the new cell of a birth is its guard; the old
  partition refines the new one ((S1)); every current guard lies in one cell ((G1)) — given that the
  partition of the state is the one of the stored cells (`PartOK`, `StoredOK`; true along `𝔚` after
  clock `0`, and at a start with singleton cells and no stored cell).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1TAdm

open ImbrieModel PX PX.RS I1OpStep I1TStep

variable {L : ℕ}
variable {F : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}

/-! ## The births of a clock of an admissible history -/

theorem mem_birthsAt {H : I1Hist.Hist} {j : ℕ} {q : PP.Iv × PP.Iv × PP.Iv} :
    q ∈ I1OpRun.birthsAt H j ↔ ∃ β ∈ H, β.k = j ∧ q = (β.C, β.B, β.S) := by
  unfold I1OpRun.birthsAt
  rw [List.mem_map]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [List.mem_filter, decide_eq_true_iff] at hβ
    exact ⟨β, hβ.1, hβ.2, rfl⟩
  · rintro ⟨β, hβ, hk, rfl⟩
    exact ⟨β, List.mem_filter.mpr ⟨hβ, decide_eq_true hk⟩, rfl⟩

/-- **The register clauses of every clock** of the formal register of an admissible history. -/
theorem clockH_of_adm {par : PP.RegParams} {H : I1Hist.Hist} (hH : I1Geom.Adm par H) (j : ℕ) :
    ClockH (I1Geom.fReg par H j) (I1OpRun.birthsAt H j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨β, hβ, -, rfl⟩ := mem_birthsAt.mp hq
    exact (hH.2.2 β hβ).BS
  · intro i i' hii'
    set l := H.filter (fun β => decide (β.k = j)) with hl
    have hb : I1OpRun.birthsAt H j = l.map (fun β => (β.C, β.B, β.S)) := rfl
    have hlen : (I1OpRun.birthsAt H j).length = l.length := by rw [hb, List.length_map]
    have hnd : l.Nodup := hH.2.1.filter _
    have hget : ∀ x : Fin (I1OpRun.birthsAt H j).length, (I1OpRun.birthsAt H j).get x =
        (fun β : I1Geom.BirthRec => (β.C, β.B, β.S)) (l[x.1]'(hlen ▸ x.2)) := by
      intro x
      rw [List.get_eq_getElem]
      simp only [hb, List.getElem_map]
    rw [hget i, hget i']
    have hm : ∀ x : Fin (I1OpRun.birthsAt H j).length,
        l[x.1]'(hlen ▸ x.2) ∈ H ∧ (l[x.1]'(hlen ▸ x.2)).k = j := by
      intro x
      have h1 : l[x.1]'(hlen ▸ x.2) ∈ H.filter (fun β => decide (β.k = j)) := List.getElem_mem _
      rw [List.mem_filter, decide_eq_true_iff] at h1
      exact h1
    have hne : l[i.1]'(hlen ▸ i.2) ≠ l[i'.1]'(hlen ▸ i'.2) := by
      intro h
      apply hii'
      exact Fin.ext ((hnd.getElem_inj_iff).mp h)
    exact I1Geom.guards_disjoint hH (hm i).1 (hm i').1 hne ((hm i).2.trans (hm i').2.symm)
  · intro q hq Pc hPc hm
    obtain ⟨β, hβ, hk, rfl⟩ := mem_birthsAt.mp hq
    subst hk
    exact I1Geom.core_of_guard_meets hH hβ Pc hPc hm
  · intro q hq Pc hPc hm
    obtain ⟨β, hβ, hk, rfl⟩ := mem_birthsAt.mp hq
    subst hk
    exact I1UBirth.guard_sub_of_meets hH hβ hPc hm
  · intro Pc hPc
    exact ((I1Geom.fwf hH j).k3 Pc hPc).1
  · exact I1Geom.cores_disjoint hH j


/-! ## Stored cells after the commits of a clock -/

theorem commitOne_cells (c : PP.StepCfg) (R : PP.Reg) (C B S : PP.Iv) :
    (R.commitOne c C B S).cells = R.cells.filter (fun d => !decide (d.Sub S)) ++ [S] := rfl

/-- A stored cell that no later guard contains stays stored. -/
theorem mem_commitBs_cells (c : PP.StepCfg) : ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (R : PP.Reg)
    (d : PP.Iv), d ∈ R.cells → (∀ q ∈ bs, ¬ d.Sub q.2.2) → d ∈ (commitBs c R bs).cells := by
  intro bs
  induction bs with
  | nil => intro R d h _; exact h
  | cons q bs ih =>
    intro R d h hn
    rw [I1TStepAux.commitBs_cons]
    refine ih _ d ?_ fun q' hq' => hn q' (List.mem_cons_of_mem _ hq')
    rw [commitOne_cells]
    refine List.mem_append_left _ (List.mem_filter.mpr ⟨h, ?_⟩)
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    exact hn q List.mem_cons_self

/-- **Every guard of the clock is a stored cell after the commits** (no guard of the clock lies in a
later one). -/
theorem guard_mem_commitBs (c : PP.StepCfg) : ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (R : PP.Reg),
    bs.Pairwise (fun q q' => ¬ q.2.2.Sub q'.2.2) → ∀ q ∈ bs, q.2.2 ∈ (commitBs c R bs).cells := by
  intro bs
  induction bs with
  | nil => intro _ _ q hq; exact absurd hq List.not_mem_nil
  | cons q0 bs ih =>
    intro R hp q hq
    rw [List.pairwise_cons] at hp
    rw [I1TStepAux.commitBs_cons]
    rcases List.mem_cons.mp hq with rfl | hq'
    · refine mem_commitBs_cells c bs _ _ ?_ hp.1
      rw [commitOne_cells]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact ih _ hp.2 q hq'

/-- **Every old stored cell lies in a stored cell after the commits** ((S1) for the register). -/
theorem commitBs_cells_sub (c : PP.StepCfg) : ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (R : PP.Reg)
    (d : PP.Iv), d ∈ R.cells → ∃ d' ∈ (commitBs c R bs).cells, d.Sub d' := by
  intro bs
  induction bs with
  | nil => intro R d h; exact ⟨d, h, ⟨le_rfl, le_rfl⟩⟩
  | cons q bs ih =>
    intro R d h
    rw [I1TStepAux.commitBs_cons]
    by_cases hs : d.Sub q.2.2
    · obtain ⟨d', hd', hsub⟩ := ih (R.commitOne c q.1 q.2.1 q.2.2) q.2.2 (by
        rw [commitOne_cells]
        exact List.mem_append_right _ (List.mem_singleton_self _))
      exact ⟨d', hd', I1VFrame.iv_sub_trans hs hsub⟩
    · refine ih _ d ?_
      rw [commitOne_cells]
      refine List.mem_append_left _ (List.mem_filter.mpr ⟨h, ?_⟩)
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      exact hs

theorem guards_notSub (hR : ClockH F bs) : bs.Pairwise (fun q q' => ¬ q.2.2.Sub q'.2.2) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij hsub
  have h1 := hR.BS _ (List.getElem_mem hi)
  have hm : (bs.get ⟨i, hi⟩).2.2.Meets (bs.get ⟨j, hj⟩).2.2 :=
    iv_meets_of_sub (I1VFrame.iv_sub_trans h1 ⟨le_rfl, le_rfl⟩) (I1VFrame.iv_sub_trans h1 hsub)
  exact hR.apart ⟨i, hi⟩ ⟨j, hj⟩ (fun e => by simp [Fin.ext_iff] at e; omega) hm

/-! ## The partition of the state against the stored cells -/

/-- Every cell of a partition is the clip of a stored cell of `F` or a single site. -/
def PartOKp (Q : Partition L) (F : PP.Reg) : Prop :=
  ∀ c, (∃ d ∈ F.cells, Q.cell c = clip L d) ∨ ∃ i, Q.cell c = {i}

/-- The cell of a site of a stored cell of `F` is the clip of that cell. -/
def StoredOKp (Q : Partition L) (F : PP.Reg) : Prop :=
  ∀ d ∈ F.cells, ∀ i ∈ clip L d, Q.cell (Q.cellOf i) = clip L d

/-- The partition of a state against the stored cells. -/
abbrev PartOK (X : State L) (F : PP.Reg) : Prop := PartOKp X.part F

abbrev StoredOK (X : State L) (F : PP.Reg) : Prop := StoredOKp X.part F

theorem partOK_partOf (F : PP.Reg) (hd : F.cells.Pairwise (fun c c' => ¬ c.Meets c')) :
    PartOKp (partOf L F.cells) F ∧ StoredOKp (partOf L F.cells) F := by
  refine ⟨fun c => ?_, fun d hd' i hi => partOf_stored L F.cells hd d hd' i hi⟩
  rcases partOf_cases L F.cells hd c with ⟨-, d, hd', he⟩ | ⟨-, i, hi, -⟩
  · exact Or.inl ⟨d, hd', he⟩
  · exact Or.inr ⟨i, hi⟩

/-- **(S1) for the step**: the partition of the state refines the one of the stored cells after the
commits. -/
theorem coarsen_of {Z : PX.PW.GState L} {F : PP.Reg} {c : PP.StepCfg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (hP : PartOK Z.st F) (hd' : (commitBs c F bs).cells.Pairwise (fun c c' => ¬ c.Meets c')) :
    I1VCompose.Coarsen Z (cc (commitBs c F bs)) :=
  partOf_refines L F.cells (commitBs c F bs).cells hd' (fun d hd => commitBs_cells_sub c bs F d hd)
    Z.st.part hP

/-- **The new cell of a birth is its guard.** -/
theorem cellS_of {F : PP.Reg} {c : PP.StepCfg} {bs : List (PP.Iv × PP.Iv × PP.Iv)} (hR : ClockH F bs)
    (hd' : (commitBs c F bs).cells.Pairwise (fun c c' => ¬ c.Meets c')) (τ : TIx L bs) :
    (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ) :=
  I1VCompose.cell_eq_clipS (cc (commitBs c F bs)) bs hd' τ
    (guard_mem_commitBs c bs F (guards_notSub hR) _ (List.get_mem _ _))
    (clip_mono (hR.BS _ (List.get_mem _ _)))

/-- **(G1) for the pass**: every guard of a core meeting `Λ` lies in one cell of the state. -/
theorem gcell_of {X : State L} {F : PP.Reg} (hS : StoredOK X F)
    (hg : ∀ Pc ∈ F.cores, ∃ d ∈ F.cells, Pc.guard.Sub d) (hK3 : ∀ Pc ∈ F.cores, Pc.iv.Sub Pc.guard) :
    ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ X.part.cell c := by
  intro Pc hPc hne
  obtain ⟨d, hd, hsub⟩ := hg Pc hPc
  obtain ⟨i, hi⟩ := hne
  refine ⟨X.part.cellOf i, ?_⟩
  rw [hS d hd i (clip_mono (I1VFrame.iv_sub_trans (hK3 Pc hPc) hsub) hi)]
  exact clip_mono hsub

end I1TAdm
