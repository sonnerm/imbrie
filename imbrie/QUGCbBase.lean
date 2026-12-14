import imbrie.QUGCbStmt
import imbrie.I1OpStep
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.DTS3

/-! # QUGCbBase · the base case of the chain: a ring birth at the last clock before the row's is inert

Round of 2026-12-07 19:00, row `QUGCb`. Log: `imbrie/QU_GCB_log.md` §2.

The inertness of ring births (`QUGCbStmt.RingInertStmt`) is proved on paper by a count of the reads
(log §1). This file proves the base case in Lean, on the actual run: a ring birth of the LAST clock
before the row's (history clock `jOf − 1`) has no pass after it before the row's state, so its frame can
reach `Fe` only through the new tables of that step; every new table is `T_B K_B T_B*` of its own birth
(`PX.DT.Ftab_eq`: the other cell rotations miss its cell), and the ring table lives in its own cell,
which misses the changed sites. Records conjugated by the ring rotation are not read by `Fe`.

* `ftab_supp`: a new table is supported on its new cell ((BL), (BS));
* `erefDiff_step_eq`: two rules that agree on the good births of a step give the same `E(u) − E(v)`
  after it, when the new cell of every other birth carries no changed site;
* **`ringInert_lastClock`**: if a rule `D'` agrees with `F.D L` on every block of the births of the
  clocks before the last one and on the tested births, then `FeD D' = Fe`, given (BL), (BS) at the
  last step (statements about the run that do not read the rule) and that the new cell of every ring
  birth of the last clock misses the changed sites;
* `phys_sub_ctxG`, **`ringCell_disjoint_chg`**: the last hypothesis from the geometry, at a point of
  `Dr''` of a witnessed row, when the new cell of each birth is the clip of its guard (`cellS`);
* **`ringInert_lastClock_Dr`**: the two together, at a point of `Dr''`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep

namespace QUGCbBase
open QPT1Price QPRLT1 QPRLK QUGCbStmt

/-! ## A step's output -/

section Out
variable {L : ℕ}

/-- **A new table is supported on its new cell** ((BL), (BS)). -/
theorem ftab_supp (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (hl : I1VFrame.BirthLoc P Z R' bs)
    (hs : I1VFrame.BirthSep P Z R' bs) (τ : TIx L bs) :
    MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) ((stepData P D Z R' bs).Ftab τ) := by
  have hA : MFI.SupportedOn ((sPart L R').phys {sCell R' bs τ}) ((stepData P D Z R' bs).Atab τ) := by
    rw [Partition.phys_singleton, I1VFrame.Atab_eq P D Z R' bs hs τ]
    exact (hl τ).2
  have h := I1MStep.conj_Tall_supp P D Z R' bs hl {sCell R' bs τ} hA
  rw [Partition.phys_singleton] at h
  exact h

/-- A table supported on a cell that misses the changed sites contributes nothing to `E(u) − E(v)`. -/
theorem diag_sub_eq_zero {A : Op L} {S : Finset (Fin L)} (hA : MFI.SupportedOn S A) {u v : Config L}
    (huv : ∀ y ∈ S, u y = v y) : (A u u).re - (A v v).re = 0 := by
  rw [CrowdedRun.diagonal_reads hA u v huv, sub_self]

/-- **Two rules that agree on the good births of a step give the same `E(u) − E(v)` after it, when the
new cell of every other birth carries no changed site.** The unassigned atoms do not read the rule; a
good birth has the same rotation, hence the same table `T_B K_B T_B*` (`PX.DT.Ftab_eq`); the table of
any other birth lives in its new cell (`ftab_supp`), where `u = v`. -/
theorem erefDiff_step_eq (W : I1WRun.WPar) (D D' : Diag L) (c : PP.StepCfg) (Z : GState L)
    (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (hl : I1VFrame.BirthLoc W.P Z (cc (commitBs c F bs)) bs)
    (hs : I1VFrame.BirthSep W.P Z (cc (commitBs c F bs)) bs) (u v : Config L)
    (good : (PP.Iv × PP.Iv × PP.Iv) → Prop)
    (hgood : ∀ τ : TIx L bs, good (bs.get τ.1) → D'.U (clip L (tB τ)) = D.U (clip L (tB τ)))
    (hbad : ∀ τ : TIx L bs, ¬ good (bs.get τ.1) →
      ∀ y ∈ (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ), u y = v y) :
    Weak.eref (I1TStep.gS W D' c Z F bs).out.st u - Weak.eref (I1TStep.gS W D' c Z F bs).out.st v =
      Weak.eref (I1TStep.gS W D c Z F bs).out.st u - Weak.eref (I1TStep.gS W D c Z F bs).out.st v := by
  have hsplit : ∀ D0 : Diag L,
      Weak.eref (stepData W.P D0 Z (cc (commitBs c F bs)) bs).out.st u -
        Weak.eref (stepData W.P D0 Z (cc (commitBs c F bs)) bs).out.st v =
      Finset.sum Finset.univ
        (fun j : {j : Z.st.aIdx // (if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then
            some (Classical.choose h) else none) = none} =>
          (((Z.st.atom j.1).op u u).re - ((Z.st.atom j.1).op v v).re)) +
      Finset.sum Finset.univ
        (fun τ : TIx L bs =>
          (((stepData W.P D0 Z (cc (commitBs c F bs)) bs).Ftab τ u u).re -
            ((stepData W.P D0 Z (cc (commitBs c F bs)) bs).Ftab τ v v).re)) := fun D0 => by
    rw [PN.eref_eq_sum, PN.eref_eq_sum, ← Finset.sum_sub_distrib]
    exact Fintype.sum_sum_type _
  rw [hsplit D', hsplit D]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun τ _ => ?_)
  by_cases hg : good (bs.get τ.1)
  · have e1 := PX.DT.Ftab_eq (W := W) D' hl hs τ
    have e2 := PX.DT.Ftab_eq (W := W) D hl hs τ
    have hrot := sRot_congr W.P Z (tC τ) (tB τ) (hgood τ hg)
    have e : (I1TStep.gS W D' c Z F bs).Ftab τ = (I1TStep.gS W D c Z F bs).Ftab τ := by
      rw [e1, e2, hrot]
    rw [e]
  · rw [diag_sub_eq_zero (ftab_supp W.P D' Z _ bs hl hs τ) (hbad τ hg),
      diag_sub_eq_zero (ftab_supp W.P D Z _ bs hl hs τ) (hbad τ hg)]

end Out

/-! ## The base case -/

section Base
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- The state of the local run after the completed pass of clock `j` (it does not read the rule). -/
abbrev passL (x : coords e → ℝ) (j : ℕ) : GState L :=
  FC.wPassC par' (QPT1Def.WT F par' γ (ofBox e x)) (runL F par' γ L e r x j)

/-- The register after the commits of clock `j` of the local run. -/
abbrev regL (x : coords e → ℝ) (j : ℕ) : PP.Reg :=
  cc (commitBs (cfg (QPT1Def.WT F par' γ (ofBox e x)).par (runL F par' γ L e r x j).Y.st.k)
    (runL F par' γ L e r x j).F (I1OpRun.birthsAt (decH r.1) j))

/-- The state of the local run at clock `j + 1` with the rule `D`, as the output of the step datum. -/
theorem runLD_succ_st (D : Diag L) (x : coords e → ℝ) (j : ℕ)
    (hpre : runLD F par' γ L e r D x j = runL F par' γ L e r x j) :
    (runLD F par' γ L e r D x (j + 1)).Y.st =
      (stepData (F.Pr γ (ofBox e x)) D (passL F par' γ L e r x j) (regL F par' γ L e r x j)
        (I1OpRun.birthsAt (decH r.1) j)).out.st := by
  unfold runLD FC.wRunPC
  rw [FC.wRunC_succ]
  unfold runLD FC.wRunPC at hpre
  rw [hpre]
  rfl

/-- **The base case of the chain (Lean).** Let the row's clock be `jOf = M + 1`, and let a rule `D'`
agree with `F.D L` on every block of the births of the clocks `< M` and on every tested birth. Suppose
(BL), (BS) hold at the step of clock `M` (statements about the run that do not read the rule) and the
new cell of every ring birth of clock `M` misses the changed sites. Then `FeD D' x = Fe x`: the frames
of the ring births of the last clock do not reach the row function. -/
theorem ringInert_lastClock (x : coords e → ℝ) (M : ℕ) (hM : jOf F.par e = M + 1) (D' : Diag L)
    (hpre : ∀ j < M, ∀ q ∈ I1OpRun.birthsAt (decH r.1) j,
      D'.U (clip L q.2.1) = (F.D L).U (clip L q.2.1))
    (hag : TestedAgree F γ L e r x (F.D L) D')
    (hl : I1VFrame.BirthLoc (F.Pr γ (ofBox e x)) (passL F par' γ L e r x M)
      (regL F par' γ L e r x M) (I1OpRun.birthsAt (decH r.1) M))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (passL F par' γ L e r x M)
      (regL F par' γ L e r x M) (I1OpRun.birthsAt (decH r.1) M))
    (hfar : ∀ τ : TIx L (I1OpRun.birthsAt (decH r.1) M),
      Ring F γ L e r x M ((I1OpRun.birthsAt (decH r.1) M).get τ.1) →
      Disjoint ((sPart L (regL F par' γ L e r x M)).cell
        (sCell (regL F par' γ L e r x M) (I1OpRun.birthsAt (decH r.1) M) τ)) (chg r)) :
    FeD F par' γ L e r D' x = QUT1Ref.Fe F par' γ L e r x := by
  -- the runs agree up to clock `M`
  have hrunM : runLD F par' γ L e r D' x M = runL F par' γ L e r x M := by
    unfold runLD FC.wRunPC
    exact wRunC_congr _ _ _ _ _ _ _ _ hpre
  have hrunM0 : runLD F par' γ L e r (F.D L) x M = runL F par' γ L e r x M := rfl
  -- the two states at the row's clock are outputs of the step datum of clock `M`
  have h1 := runLD_succ_st F par' γ L e r D' x M hrunM
  have h0 := runLD_succ_st F par' γ L e r (F.D L) x M hrunM0
  rw [← FeD_self F par' γ L e r x]
  unfold FeD
  rw [hM, h1, h0]
  refine erefDiff_step_eq (QPT1Def.WT F par' γ (ofBox e x)) (F.D L) D' _ _ _ _ hl hs _ _
    (Tested F γ L e r x M) (fun τ ht => hag M _ ht) (fun τ hnt y hy => ?_)
  have hq : (I1OpRun.birthsAt (decH r.1) M).get τ.1 ∈ I1OpRun.birthsAt (decH r.1) M :=
    List.get_mem _ τ.1
  rcases tested_or_ring F γ L e r x hq (by omega) with ht | hr
  · exact absurd ht hnt
  · by_contra hne
    exact Finset.disjoint_left.1 (hfar τ hr) hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)

end Base

/-! ## The geometric hypothesis of the base case -/

section Geom
variable {L : ℕ}

/-- **The principal's booking lies in `ctxG`.** -/
theorem phys_sub_ctxG (P : Params) {X : State L} (R : PP.Reg) (i : X.ord.idx)
    {y : Fin L} (hy : y ∈ X.part.phys (X.ord.entry i).book) :
    (ctxG P R X i).lo ≤ ((y : ℕ) : ℤ) ∧ ((y : ℕ) : ℤ) ≤ (ctxG P R X i).hi := by
  set S := X.part.phys (X.ord.entry i).book with hSdef
  have hS : S.Nonempty := ⟨y, hy⟩
  have hIlo : (ivOf S).lo = ((S.min' hS : Fin L) : ℤ) := by
    unfold ivOf
    split_ifs
    rfl
  have hIhi : (ivOf S).hi = ((S.max' hS : Fin L) : ℤ) := by
    unfold ivOf
    split_ifs
    rfl
  have hmin : ((S.min' hS : Fin L) : ℤ) ≤ ((y : ℕ) : ℤ) := by
    have := Fin.le_def.1 (S.min'_le y hy); exact_mod_cast this
  have hmax : ((y : ℕ) : ℤ) ≤ ((S.max' hS : Fin L) : ℤ) := by
    have := Fin.le_def.1 (S.le_max' y hy); exact_mod_cast this
  have hctx : ctxG P R X i = PP.preimage R.cells (ivOf S) (12 * P.a X.k) := rfl
  have hsl0 : (PP.snap R.cells (ivOf S)).lo ≤ (ivOf S).lo :=
    PP.foldl_min_le ((R.cells).filter (fun c => decide (c.Meets (ivOf S)))) _
  have hsh0 : (ivOf S).hi ≤ (PP.snap R.cells (ivOf S)).hi :=
    PP.le_foldl_max ((R.cells).filter (fun c => decide (c.Meets (ivOf S)))) _
  have hlo1 : (ctxG P R X i).lo ≤ (PP.snap R.cells (ivOf S)).lo := by
    rw [hctx]; exact PP.iterL_le R.cells _ _
  have hhi1 : (PP.snap R.cells (ivOf S)).hi ≤ (ctxG P R X i).hi := by
    rw [hctx]; exact PP.le_iterR R.cells _ _
  constructor <;> omega

variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {n : ℕ}

/-- **The new cell of a ring birth of the last clock misses the changed sites**, at a point of `Dr''` of
a witnessed row, when the new cell of the birth is the clip of its guard (`cellS`) and the guard meets
the chain. (The changed sites lie in the principal's booking, `QUT1Ref.labDiff_sub_book`; that booking
lies in `ctxG`, `phys_sub_ctxG`; a cell meeting it lies in it; the ring guard has a site of the chain
outside `ctxG`, `QUGCbStmt.chainSite_of_ring`.) -/
theorem ringCell_disjoint_chg (hc : QPDRO1.ClockStmt F γ) {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {x : coords e → ℝ}
    (hx : x ∈ Dr'' F par' γ L e n r) (M : ℕ) (hM : jOf F.par e = M + 1)
    (τ : TIx L (I1OpRun.birthsAt (decH r.1.1) M))
    (hR : Ring F γ L e r.1 x M ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1))
    (hL : 0 < L) (hS1 : ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2.lo ≤ (L : ℤ) - 1)
    (hS2 : 0 ≤ ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2.hi)
    (hcS : (sPart L (regL F par' γ L e r.1 x M)).cell
        (sCell (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M) τ) =
      clip L ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2) :
    Disjoint ((sPart L (regL F par' γ L e r.1 x M)).cell
        (sCell (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M) τ)) (chg r.1) := by
  obtain ⟨-, i, hi⟩ := hx
  obtain ⟨y₀, h01, h02, hout⟩ := chainSite_of_ring hc hR hi.1 hL hS1 hS2
  have h01a : ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2.lo ≤ y₀ := le_of_max_le_left h01
  have h01b : (0 : ℤ) ≤ y₀ := le_of_max_le_right h01
  have h02a : y₀ ≤ ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2.hi := (le_min_iff.1 h02).1
  have h02b : y₀ ≤ (L : ℤ) - 1 := (le_min_iff.1 h02).2
  -- every changed site lies in the principal's booking
  have hchg : ∀ y ∈ chg (L := L) r.1, y ∈ (runL F par' γ L e r.1 x (jOf F.par e)).Y.st.part.phys
      ((runL F par' γ L e r.1 x (jOf F.par e)).Y.st.ord.entry i).book := by
    intro y hych
    have hyB : ((y : ℕ) : ℤ) ∈ r.2 := QUT1Ref.labDiff_sub_book hne y (Finset.mem_filter.1 hych).2
    rw [← hi.2] at hyB
    obtain ⟨y', hy', heq⟩ := Finset.mem_image.1 hyB
    rwa [QPRLK.cast_inj L heq] at hy'
  -- that booking lies in `ctxG`
  have hctx : ∀ w : Fin L, w ∈ (runL F par' γ L e r.1 x (jOf F.par e)).Y.st.part.phys
      ((runL F par' γ L e r.1 x (jOf F.par e)).Y.st.ord.entry i).book →
      (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r.1 x (jOf F.par e)).F
          (runL F par' γ L e r.1 x (jOf F.par e)).Y.st i).lo ≤ ((w : ℕ) : ℤ) ∧
        ((w : ℕ) : ℤ) ≤ (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r.1 x (jOf F.par e)).F
          (runL F par' γ L e r.1 x (jOf F.par e)).Y.st i).hi :=
    fun w hw => phys_sub_ctxG (F.Pr γ (ofBox e x)) _ i hw
  clear hi
  -- the row's clock is `M + 1`: the row's state is the output of the step of clock `M`
  revert i
  rw [hM]
  intro i hout hchg hctx
  -- the chain site of the guard, as a site of `Fin L`, lies in the ring cell
  have hy0L : y₀.toNat < L := by omega
  set z₀ : Fin L := ⟨y₀.toNat, hy0L⟩ with hz₀
  have hz₀v : ((z₀ : ℕ) : ℤ) = y₀ := by simp only [hz₀]; omega
  have hz₀c : z₀ ∈ (sPart L (regL F par' γ L e r.1 x M)).cell
      (sCell (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M) τ) := by
    rw [hcS, mem_clip]
    constructor <;> omega
  rw [Finset.disjoint_left]
  intro y hyc hych
  have hyB := hchg y hych
  have hz0B : z₀ ∈ (runL F par' γ L e r.1 x (M + 1)).Y.st.part.phys
      ((runL F par' γ L e r.1 x (M + 1)).Y.st.ord.entry i).book := by
    rw [Partition.mem_phys] at hyB ⊢
    have e1 : (runL F par' γ L e r.1 x (M + 1)).Y.st.part.cellOf y =
        sCell (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M) τ :=
      Partition.cellOf_eq _ hyc
    have e2 : (runL F par' γ L e r.1 x (M + 1)).Y.st.part.cellOf z₀ =
        sCell (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M) τ :=
      Partition.cellOf_eq _ hz₀c
    rw [e2, ← e1]
    exact hyB
  have hin := hctx z₀ hz0B
  rw [hz₀v] at hin
  omega

/-- **The base case at a point of `Dr''`** (`ringInert_lastClock` with its geometric hypothesis from
`ringCell_disjoint_chg`): at a point of `Dr''` of a witnessed row whose clock is `jOf = M + 1`, a rule
`D'` that agrees with `F.D L` on the blocks of the births of the clocks `< M` and on the tested births
gives the same row value, given (BL), (BS) at the step of clock `M`, the new cell of each birth of that
step being the clip of its guard, and the ring guards meeting the chain. -/
theorem ringInert_lastClock_Dr (hc : QPDRO1.ClockStmt F γ) {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {x : coords e → ℝ}
    (hx : x ∈ Dr'' F par' γ L e n r) (M : ℕ) (hM : jOf F.par e = M + 1) (D' : Diag L)
    (hpre : ∀ j < M, ∀ q ∈ I1OpRun.birthsAt (decH r.1.1) j,
      D'.U (clip L q.2.1) = (F.D L).U (clip L q.2.1))
    (hag : TestedAgree F γ L e r.1 x (F.D L) D')
    (hl : I1VFrame.BirthLoc (F.Pr γ (ofBox e x)) (passL F par' γ L e r.1 x M)
      (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (passL F par' γ L e r.1 x M)
      (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M))
    (hL : 0 < L)
    (hS : ∀ τ : TIx L (I1OpRun.birthsAt (decH r.1.1) M),
      Ring F γ L e r.1 x M ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1) →
      ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2.lo ≤ (L : ℤ) - 1 ∧
        0 ≤ ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2.hi)
    (hcS : ∀ τ : TIx L (I1OpRun.birthsAt (decH r.1.1) M),
      (sPart L (regL F par' γ L e r.1 x M)).cell
          (sCell (regL F par' γ L e r.1 x M) (I1OpRun.birthsAt (decH r.1.1) M) τ) =
        clip L ((I1OpRun.birthsAt (decH r.1.1) M).get τ.1).2.2) :
    FeD F par' γ L e r.1 D' x = QUT1Ref.Fe F par' γ L e r.1 x :=
  ringInert_lastClock F par' γ L e r.1 x M hM D' hpre hag hl hs fun τ hR =>
    ringCell_disjoint_chg hc hne hx M hM τ hR hL (hS τ hR).1 (hS τ hR).2 (hcS τ)

end Geom

end QUGCbBase
