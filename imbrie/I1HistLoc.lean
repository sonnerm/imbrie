import imbrie.I1Hist
import imbrie.I1Geom

/-!
# I1HistLoc: the restriction of a history to a box (tier 1)

Source: `imbrie/formal_run.md` Definition 7.1 (local history), the paragraph (X1) of 7.2
("Cells … Units …", register part), and §11 tier L1 (`Hist.restrict (Q : Iv)`).

* `Hist.restrict H Q` (`I1Hist.Hist.restrict`): the records whose guard `S` meets the box `Q`, in their
  order (`PX.FH.Hist.restrict`, argument order kept as an alias).
* `fReg_restrict` (and `fReg_restrict_eq`): for an admissible history, at every clock, the formal
  register of the restriction is the formal register of the history seen through `Q`, as lists: its
  cores are the current cores whose guard meets `Q`, its stored cells the stored cells meeting `Q`.
  This is the register part of (X1) of `formal_run.md` 7.2 and of (HL-E) 1 of `type1_comparison.md` 3.2.
* `pairwise_two`: a symmetric pairwise relation holds between any two distinct list members.
-/

set_option autoImplicit false

namespace I1Hist

/-- `H|_Q`: the records of `H` whose guard meets the box `Q`, in their order (`formal_run.md`
Definition 7.1; the mask part `μ ∩ Q` is operator data): **upstream's** `PX.FH.Hist.restrict`, with the
arguments in the round's order (`H.restrict Q` reads the same either way). -/
def Hist.restrict (H : Hist) (Q : PP.Iv) : Hist := PX.FH.Hist.restrict Q H

end I1Hist

namespace I1HistLoc

open PP I1Geom I1Hist

theorem mem_restrict {H : Hist} {Q : Iv} {β : BirthRec} :
    β ∈ H.restrict Q ↔ β ∈ H ∧ β.S.Meets Q := by
  unfold Hist.restrict PX.FH.Hist.restrict
  simp only [List.mem_filter, decide_eq_true_eq]

/-- The records of clocks `< k` of the restriction are the restriction of the records of clocks `< k`. -/
theorem restrict_below (H : Hist) (Q : Iv) (k : ℕ) :
    (H.restrict Q).filter (fun β => decide (β.k < k)) =
      (H.filter (fun β => decide (β.k < k))).filter (fun β => decide (β.S.Meets Q)) := by
  unfold Hist.restrict PX.FH.Hist.restrict
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro β _
  rw [Bool.and_comm]

/-! ## The formal register of the restriction -/

/-- A current core of the register after a prefix `l ++ [β]` of an admissible history, minus `β`, that
lies in `β.B` has its guard inside `β.S`. (`β.S` contains every stored cell meeting `β.B`, the guard of a
current core lies in a stored cell, and two records of one clock are far apart.) -/
theorem guard_sub_of_absorbed {par : RegParams} {H : Hist} (hH : Adm par H) {l : List BirthRec}
    {β : BirthRec} (h : l ++ [β] <+: H) {P : Core} (hP : P ∈ (l.foldl (commitRec par) reg0).cores)
    (hsub : P.iv.Sub β.B) : P.guard.Sub β.S := by
  have hβ : β ∈ H := h.subset (by simp)
  have hA := hH.2.2 β hβ
  obtain ⟨t, ht, htm⟩ := prefix_data (par := par) hH.1 hH.2.1 h
  rw [ht] at hP
  rcases mem_fold_cores par t _ P hP with ⟨h1, _⟩ | ⟨β', hβ', hPβ⟩
  · have hI := inv_fReg hH β.k
    obtain ⟨c, hc, hgc⟩ := hI.gc P h1
    have hPc : P.iv.Sub c := A2.sub_trans (hI.k3 P h1).1 hgc
    have hcB : c.Meets β.B := A4d.meets_of_common hPc hsub
    have hcS : c.Meets β.S := A2.meets_symm (meets_of_sub_of_meets hA.BS (A2.meets_symm hcB))
    exact A2.sub_trans hgc (hA.guard c hc hcS)
  · exfalso
    obtain ⟨h1, h2, h3⟩ := htm β' hβ'
    have hap := (hH.2.2 β' h1).apart β hβ (Ne.symm h2) h3.symm
    rw [hPβ] at hsub
    exact A4c.not_sub_of_gap hap hsub

/-- **The restriction commutes with the formal register** along every prefix of an admissible
history: the commits of the records whose guard meets `Q` give the cores whose guard meets `Q` and
the stored cells meeting `Q` of the commits of all records, as lists. -/
theorem restrict_fold {par : RegParams} {H : Hist} (hH : Adm par H) (Q : Iv) :
    ∀ l : List BirthRec, l <+: H →
      ((l.filter (fun β => decide (β.S.Meets Q))).foldl (commitRec par) reg0).cores =
        (l.foldl (commitRec par) reg0).cores.filter (fun P => decide (P.guard.Meets Q)) ∧
      ((l.filter (fun β => decide (β.S.Meets Q))).foldl (commitRec par) reg0).cells =
        (l.foldl (commitRec par) reg0).cells.filter (fun c => decide (c.Meets Q)) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; exact ⟨rfl, rfl⟩
  | append_singleton l β ih =>
    intro h
    have hl : l <+: H := (List.prefix_append l [β]).trans h
    obtain ⟨ihc, ihd⟩ := ih hl
    rw [List.filter_append, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hp : β.S.Meets Q
    · have e : [β].filter (fun β => decide (β.S.Meets Q)) = [β] := by simp [hp]
      rw [e, List.foldl_cons, List.foldl_nil]
      constructor
      · rw [commitRec_cores, commitRec_cores, ihc, List.filter_append]
        have e2 : [coreOf par β].filter (fun P => decide (P.guard.Meets Q)) = [coreOf par β] := by
          simp [coreOf, hp]
        rw [e2, List.filter_filter, List.filter_filter]
        congr 1
        apply List.filter_congr
        intro P _
        rw [Bool.and_comm]
      · rw [commitRec_cells, commitRec_cells, ihd, List.filter_append]
        have e2 : [β.S].filter (fun c => decide (c.Meets Q)) = [β.S] := by simp [hp]
        rw [e2, List.filter_filter, List.filter_filter]
        congr 1
        apply List.filter_congr
        intro c _
        rw [Bool.and_comm]
    · have e : [β].filter (fun β => decide (β.S.Meets Q)) = [] := by simp [hp]
      rw [e, List.foldl_nil]
      constructor
      · rw [ihc, commitRec_cores, List.filter_append]
        have e2 : [coreOf par β].filter (fun P => decide (P.guard.Meets Q)) = [] := by
          simp [coreOf, hp]
        rw [e2, List.append_nil, List.filter_filter]
        apply List.filter_congr
        intro P hP
        by_cases hPQ : P.guard.Meets Q
        · have hns : ¬ P.iv.Sub β.B := fun hs =>
            hp (meets_of_sub_of_meets (guard_sub_of_absorbed hH h hP hs) hPQ)
          simp [hPQ, hns]
        · simp [hPQ]
      · rw [ihd, commitRec_cells, List.filter_append]
        have e2 : [β.S].filter (fun c => decide (c.Meets Q)) = [] := by simp [hp]
        rw [e2, List.append_nil, List.filter_filter]
        apply List.filter_congr
        intro c _
        by_cases hcQ : c.Meets Q
        · have hns : ¬ c.Sub β.S := fun hs => hp (meets_of_sub_of_meets hs hcQ)
          simp [hcQ, hns]
        · simp [hcQ]

/-- **The formal register of the restriction** (`formal_run.md` 7.2 (X1), register part): at every
clock, for an admissible history, its cores are the current cores whose guard meets `Q` and its stored
cells are the stored cells meeting `Q`, in the order of the formal register of the history. -/
theorem fReg_restrict {par : RegParams} {H : Hist} (hH : Adm par H) (Q : Iv) (k : ℕ) :
    (fReg par (H.restrict Q) k).cores =
        (fReg par H k).cores.filter (fun P => decide (P.guard.Meets Q)) ∧
      (fReg par (H.restrict Q) k).cells =
        (fReg par H k).cells.filter (fun c => decide (c.Meets Q)) := by
  unfold fReg
  rw [restrict_below]
  exact restrict_fold hH Q _ (filter_prefix H hH.1 k)

/-- The same, with the register written out (no waiting object, no origin). -/
theorem fReg_restrict_eq {par : RegParams} {H : Hist} (hH : Adm par H) (Q : Iv) (k : ℕ) :
    fReg par (H.restrict Q) k =
      ⟨[], (fReg par H k).cores.filter (fun P => decide (P.guard.Meets Q)),
        (fReg par H k).cells.filter (fun c => decide (c.Meets Q)), []⟩ := by
  obtain ⟨h1, h2⟩ := fReg_restrict hH Q k
  have h3 := I1Geom.fReg_waiting par (H.restrict Q) k
  have h4 := I1Geom.fReg_origins par (H.restrict Q) k
  cases hR : fReg par (H.restrict Q) k with
  | mk w co ce og =>
    rw [hR] at h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    rw [h1, h2, h3, h4]

/-- A pairwise relation that is symmetric holds between any two distinct members. -/
theorem pairwise_two {α : Type} {R : α → α → Prop} (hR : ∀ {a b}, R a b → R b a) {l : List α}
    (hl : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact hl.1 b hb'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact hR (hl.1 a ha')
      · exact ih hl.2 ha' hb'

end I1HistLoc
