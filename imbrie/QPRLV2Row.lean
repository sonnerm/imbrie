import imbrie.QLRun
import imbrie.QPRLT2
import imbrie.I1RLDefs
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2RL
import imbrie.QPT2Cover

/-! # QPRLV2Row · adapter for `Remaining3.t2_rl.row_loc` (package RLV, part 2)

Log `QP_RLV2_log.md` §3.

`QPRLT2.RLT2Hyp.row_loc` compares `rowVal` (the class's formal run `frun` at `ext Q ω`) with
`fullRow` (the formal run `fullRun` at `ω`, horizon `j`). Both are `FC.wRunPC … (F.D L) …`: the same
oracle. A kept row reads `Weak.eref` (the diagonal of the sum of all atoms) at two labels that differ
only on the window `I_h`.

* `eref_diff`: if two states are `LocEq K` (same names and values inside `K`), every atom meeting the
  window lies in `K` (on both sides) and atoms are supported on their supports, then the difference of
  `eref` at two labels differing only on the window is the same in both states (labels compared on
  `K`).
* `RowLocIn`: the hypothesis that remains (values-locality of the two **completed** runs at clock
  `t_h` on a box closing the window), and `row_loc_of`: `RowLocIn ⇒ RLT2Hyp.row_loc`.
What `RowLocIn` needs from part 1 is listed in the log (transfer `opRunF → wRunPC`, start values,
the `safeDataZ` fallback, `ValSt.rq` at `RT.withRq`, two histories with the same restriction). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QPRLV2Row

open MBL ImbrieModel PX PX.PW I1RLDefs QLRun QPT2Cat QPT2RL QPT2Cover

variable {L : ℕ}

/-- The sites of a window. -/
def winSites (L : ℕ) (I : PP.Iv) : Finset (Fin L) :=
  Finset.univ.filter fun i : Fin L => I.lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ I.hi

/-- **The atoms meeting the window `Iw` lie in `K`, and every atom is supported on its support.** -/
structure WinClos (K Iw : Finset (Fin L)) (Y : GState L) : Prop where
  asup : ∀ j, MFI.SupportedOn (aSupp Y j) (Y.st.atom j).op
  clos : ∀ j, ¬ Disjoint (aSupp Y j) Iw → aSupp Y j ⊆ K

theorem D_apply (X : State L) (s : Config L) : X.D s s = ∑ j, (X.atom j).op s s := by
  unfold State.D
  rw [Matrix.sum_apply]

/-- The `eref` difference reads only the atoms meeting the window. -/
theorem diff_near {K Iw : Finset (Fin L)} {Y : GState L} (hc : WinClos K Iw Y) {s1 s2 : Config L}
    (h12 : ∀ i, i ∉ Iw → s1 i = s2 i) :
    Y.st.D s1 s1 - Y.st.D s2 s2 =
      ∑ j ∈ Finset.univ.filter (fun j => ¬ Disjoint (aSupp Y j) Iw),
        ((Y.st.atom j).op s1 s1 - (Y.st.atom j).op s2 s2) := by
  rw [D_apply, D_apply, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_filter_of_ne fun j _ hne => ?_
  intro hd
  apply hne
  rw [CrowdedRun.diagonal_reads (hc.asup j) s1 s2 fun i hi =>
    h12 i fun hw => Finset.disjoint_left.1 hd hi hw, sub_self]

/-- **The kept-row difference is local.** -/
theorem eref_diff {K Iw : Finset (Fin L)} {Y Y' : GState L} (h : LocEq K Y Y') (hc : WinClos K Iw Y)
    (hc' : WinClos K Iw Y') {s1 s2 s1' s2' : Config L} (h12 : ∀ i, i ∉ Iw → s1 i = s2 i)
    (h12' : ∀ i, i ∉ Iw → s1' i = s2' i) (h1 : ∀ i ∈ K, s1' i = s1 i) (h2 : ∀ i ∈ K, s2' i = s2 i) :
    Weak.eref Y'.st s1' - Weak.eref Y'.st s2' = Weak.eref Y.st s1 - Weak.eref Y.st s2 := by
  obtain ⟨e, hv⟩ := h
  unfold Weak.eref
  rw [← Complex.sub_re, ← Complex.sub_re, diff_near hc' h12', diff_near hc h12]
  congr 1
  symm
  refine Finset.sum_bij' (fun j hj => (e.ea ⟨j, hc.clos j (Finset.mem_filter.1 hj).2⟩).1)
    (fun j' hj' => (e.ea.symm ⟨j', hc'.clos j' (Finset.mem_filter.1 hj').2⟩).1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [e.aSupp_ea]
    exact (Finset.mem_filter.1 hj).2
  · intro j' hj'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have := e.aSupp_ea (e.ea.symm ⟨j', hc'.clos j' (Finset.mem_filter.1 hj').2⟩)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    exact (Finset.mem_filter.1 hj').2
  · intro j hj
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  · intro j' hj'
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
  · intro j hj
    have hK := hc.clos j (Finset.mem_filter.1 hj).2
    rw [hv.atom ⟨j, hK⟩]
    have hK' : aSupp Y j ⊆ K := hK
    rw [CrowdedRun.diagonal_reads (hc.asup j) s1 s1' fun i hi => (h1 i (hK' hi)).symm,
      CrowdedRun.diagonal_reads (hc.asup j) s2 s2' fun i hi => (h2 i (hK' hi)).symm]

/-- Two labels on the same window agree off the window. -/
theorem lab_off {I : PP.Iv} {plus : Config L} (z z' : Finset ℤ) (i : Fin L)
    (hi : i ∉ winSites L I) : lab z I plus i = lab z' I plus i := by
  unfold lab
  have : ¬ (I.lo ≤ (i : ℤ) ∧ (i : ℤ) ≤ I.hi) := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  split_ifs with h1 h2 h2
  · exact absurd ⟨h1.1, h1.2.1⟩ this
  · exact absurd ⟨h1.1, h1.2.1⟩ this
  · exact absurd ⟨h2.1, h2.2.1⟩ this
  · rfl

theorem lab_plus {I : PP.Iv} {plus plus' : Config L} (z : Finset ℤ) (i : Fin L) (h : plus' i = plus i) :
    lab z I plus' i = lab z I plus i := by
  unfold lab
  rw [h]

variable {T : T2Par} {F : QPRun.RuleFam} {γ : ℝ}

/-- **The remaining hypothesis of `row_loc`**: at every admissible kept row, the two completed runs
at clock `t_h` have the same names and values on a box `K` closing the window (every atom meeting
`I_h` inside `K`, both sides). Not vacuous: it is a statement about the actual states of two
different runs (different samples, masks, histories, parameters `RT.withRq`); not trivially true:
`LocEq` fails as soon as an atom meeting the window has a different operator in the two runs. -/
def RowLocIn (T : T2Par) (F : QPRun.RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      QPRLT2.LocData F γ L ω j (key F γ ω L j i) c → ∀ r : KRow, QPRLT2.RowOK F γ L ω j i r →
        ∃ K : Finset (Fin L),
          LocEq K (fullRun T F γ L ω j r.t).Y
            (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) r.t).Y ∧
          WinClos K (winSites L r.I) (fullRun T F γ L ω j r.t).Y ∧
          WinClos K (winSites L r.I)
            (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) r.t).Y

/-- **`row_loc` from `RowLocIn`.** -/
theorem row_loc_of (h : RowLocIn T F γ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
        QPRLT2.LocData F γ L ω j (key F γ ω L j i) c → ∀ r : KRow, QPRLT2.RowOK F γ L ω j i r →
          rowVal T F γ L (Qu (key F γ ω L j i)) c r (ext (QuC (key F γ ω L j i)) ω) =
            fullRow T F γ L ω j r := by
  intro L ω j i t hf c hc r hr
  obtain ⟨K, hK, hw, hw'⟩ := h L ω j i t hf c hc r hr
  obtain ⟨e, hv⟩ := hK
  unfold rowVal fullRow
  exact eref_diff ⟨e, hv⟩ hw hw' (fun i hi => lab_off _ _ i hi)
    (fun i hi => lab_off _ _ i hi) (fun i hi => lab_plus _ i (e.plus i hi))
    (fun i hi => lab_plus _ i (e.plus i hi))

end QPRLV2Row
