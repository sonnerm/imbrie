import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QPDRO1
import imbrie.QUTreeConn

/-! # QUGCbStmt · ring births are inert for the row function: the statement, the positive atoms, the corollary

Round of 2026-12-07 19:00, row `QUGCb` (Item 2, the inertness route P-ii). Log: `imbrie/QU_GCB_log.md`.

A *ring birth* of a row is a birth of the local history `decH r.1` at a clock before the row's whose box
(read at the PX clock `j + 1` of the state after the completed pass, as in `BirthTestsIn`) is not inside
`Q = resBox e`; `Dr''` does not test its gap (`QPDRO1`, `QU_AUD_DR_log.md` F1). A *tested* birth is one
whose box lies in `Q`.

**1. The statement on the run objects** (`RingInertStmt`). The local run reads the diagonalisation rule
`F.D L` only through the rotations `sRot` of its births (`I1OpStep.stepStrong`); `runLD … D x` is the same
run with any rule `D` (at `F.D L` it is definitionally `runL`), `FeD` its row value (`FeD_self`). The
statement: at every point of `Dr''` of a witnessed row, for every rule `D'` that agrees with `F.D L` on
every block a tested birth reads, `FeD D' = Fe`. In words: replacing the frames of the ring births by any
other diagonalising frames does not change the row function. `FeD_eq_near` reduces `FeD` to the atoms
whose booking meets the changed sites (a subset of the principal's near atoms), so the statement is
"the near atoms read by `Fe` are unchanged". The verdict (log §1): TRUE on paper at `F3`, with a margin,
under the support invariants of the local run; proved here: the positive-atom part and the count.

**2. Positive atoms** (`posNear_in_ctx`, `ring_guard_not_in_ctx`, `chainSite_of_ring`,
`posNear_misses_ring`): a positive atom of the row's state whose booking meets the principal's booking
lies in `ctxG` ((J3), (J4), `QUTreeConn.sites_in_ctx`); the guard of a ring birth is not inside `ctxG`
and has a site of the chain outside it; so, if the ring guard lies in one cell of the row's partition
(no cut), no near positive atom touches it.

**3. The count** is `QUGCbBudget.chain_short_F3` (a chain of reads reaches `< 12 a_K + 1` cells).

**4. The corollary** in the form the late-clock design consumes (`handoff_DRO2.md`):
`gapOK_of_tested` (on `Dr''` every tested birth passes `GapOK`: `GapsOnDr` restricted to the births whose
box lies in `Q` is a clause of `Dr''`), and `pairLip_of_frames_inert` (the root lemma of
`QPDRL.pairLip_of_frames` with per-birth weights, in which the endpoint frame bound is asked only for the
tested births when `Φ` is inert in the others).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QUGCbStmt
open QPT1Price QPRLT1 QPRLK

/-! ## 1. The run with another diagonalisation rule; tested and ring births -/

/-- **The local run of a row with the diagonalisation rule `D`** in place of `F.D L` (`runL` is the case
`D = F.D L`). The run reads `D` only through the rotations of its births. -/
def runLD (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (D : Diag L) (x : coords e → ℝ) : ℕ → I1WRun.WSt L :=
  FC.wRunPC par' (WT F par' γ (ofBox e x)) D (F.n γ) (maskL e r) (ofBox e x) 0 (F.plus L)
    (decH r.1)

/-- **The row value of the run with the rule `D`**: `E_ref(labL u_Q) − E_ref(labL v_Q)` of its state
at the row's clock. -/
def FeD (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (D : Diag L) (x : coords e → ℝ) : ℝ :=
  Weak.eref (runLD F par' γ L e r D x (jOf F.par e)).Y.st (labL r.2.2.1) -
    Weak.eref (runLD F par' γ L e r D x (jOf F.par e)).Y.st (labL r.2.2.2)

theorem FeD_self (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) : FeD F par' γ L e r (F.D L) x = QUT1Ref.Fe F par' γ L e r x :=
  rfl

/-- The box of a birth with guard `S` at history clock `j`, read at the PX clock `j + 1` (the box of
`BirthTestsIn`, `QPRLBox.clock_runT`). -/
def boxAt (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (x : coords e → ℝ) (j : ℕ)
    (q : PP.Iv × PP.Iv × PP.Iv) : Birth.Geometry.Ival :=
  I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (j + 1) q.2.2

/-- **A tested birth**: a birth of the local history at a clock before the row's whose box lies in
`Q`. `Dr''` tests its gap (`gapOK_of_tested`). -/
def Tested (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (x : coords e → ℝ) (j : ℕ)
    (q : PP.Iv × PP.Iv × PP.Iv) : Prop :=
  q ∈ I1OpRun.birthsAt (decH r.1) j ∧ j < jOf F.par e ∧ (boxAt F γ L e x j q).sites ⊆ resBox e

/-- **A ring birth**: a birth of the local history at a clock before the row's whose box is not inside
`Q`. `Dr''` does not test its gap. -/
def Ring (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (x : coords e → ℝ) (j : ℕ)
    (q : PP.Iv × PP.Iv × PP.Iv) : Prop :=
  q ∈ I1OpRun.birthsAt (decH r.1) j ∧ j < jOf F.par e ∧ ¬ (boxAt F γ L e x j q).sites ⊆ resBox e

/-- Every birth that the row's state reads is tested or ring. -/
theorem tested_or_ring (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) {j : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ I1OpRun.birthsAt (decH r.1) j) (hj : j < jOf F.par e) :
    Tested F γ L e r x j q ∨ Ring F γ L e r x j q := by
  by_cases h : (boxAt F γ L e x j q).sites ⊆ resBox e
  · exact Or.inl ⟨hq, hj, h⟩
  · exact Or.inr ⟨hq, hj, h⟩

/-- **`D'` agrees with `D` on every block a tested birth reads** (the rotation of a birth `(C, B, S)` is
`controlled (clip L B)` of `D.U (clip L B)` applied to the slices of its birth matrix). -/
def TestedAgree (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (x : coords e → ℝ)
    (D D' : Diag L) : Prop :=
  ∀ j q, Tested F γ L e r x j q → D'.U (clip L q.2.1) = D.U (clip L q.2.1)

/-- **THE STATEMENT (P-ii, ring births are inert).** At every point of `Dr''` of a witnessed row, the
row value does not change when the frames of the ring births are replaced by any other diagonalising
frames: for every rule `D'` that agrees with `F.D L` on the blocks of the tested births,
`FeD D' x = Fe x`. -/
def RingInertStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
    ∀ x ∈ Dr'' F par' γ L e n r, ∀ D' : Diag L, TestedAgree F γ L e r.1 x (F.D L) D' →
      FeD F par' γ L e r.1 D' x = QUT1Ref.Fe F par' γ L e r.1 x

/-- The statement is not vacuous on the side of the rules: `F.D L` itself agrees with `F.D L`. -/
theorem testedAgree_refl (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) (D : Diag L) : TestedAgree F γ L e r x D D :=
  fun _ _ _ => rfl

/-! ## 1a. The run reads the rule only through the blocks of its births -/

section Congr
variable {L : ℕ}

/-- The rotation of a birth reads the rule only on the block `clip L B`. -/
theorem sRot_congr (P : PX.Params) {D D' : Diag L} (Z : GState L) (C B : PP.Iv)
    (h : D'.U (clip L B) = D.U (clip L B)) :
    I1OpStep.sRot P D' Z C B = I1OpStep.sRot P D Z C B := by
  unfold I1OpStep.sRot
  rw [h]

/-- **The step datum reads the rule only on the blocks of the births of the clock.** -/
theorem stepData_congr (P : PX.Params) {D D' : Diag L} (Z : GState L) (R' : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (h : ∀ q ∈ bs, D'.U (clip L q.2.1) = D.U (clip L q.2.1)) :
    I1OpStep.stepData P D' Z R' bs = I1OpStep.stepData P D Z R' bs := by
  have hT : (fun c' : Fin (I1OpStep.sPart L R').n =>
      if hc : ∃ τ : I1OpStep.TIx L bs, I1OpStep.sCell R' bs τ = c' then
        I1OpStep.sRot P D' Z (I1OpStep.tC (Classical.choose hc)) (I1OpStep.tB (Classical.choose hc))
      else 1) =
      (fun c' : Fin (I1OpStep.sPart L R').n =>
      if hc : ∃ τ : I1OpStep.TIx L bs, I1OpStep.sCell R' bs τ = c' then
        I1OpStep.sRot P D Z (I1OpStep.tC (Classical.choose hc)) (I1OpStep.tB (Classical.choose hc))
      else 1) := by
    funext c'
    split_ifs with hc
    · exact sRot_congr P Z _ _ (h _ (List.get_mem bs (Classical.choose hc).1))
    · rfl
  unfold I1OpStep.stepData I1OpStep.stepStrong
  rw [hT]

/-- **The completed run reads the rule only on the blocks of the births it executes**: two rules that
agree on the block `clip L B` of every birth `(C, B, S)` of the clocks `< N` give the same run up to
clock `N` (the pass and the gates do not read the rule at all). -/
theorem wRunC_congr (par : I1FRun.Params) (W : I1WRun.WPar) {D D' : Diag L} (ω : Disorder)
    (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (N : ℕ)
    (h : ∀ j < N, ∀ q ∈ I1OpRun.birthsAt H j, D'.U (clip L q.2.1) = D.U (clip L q.2.1)) :
    FC.wRunC par W D' ω o Y0 F0 H N = FC.wRunC par W D ω o Y0 F0 H N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [FC.wRunC_succ, FC.wRunC_succ, ih (fun j hj => h j (by omega))]
    unfold FC.wStepC I1OpStep.opStep
    rw [stepData_congr _ _ _ _ (h N (by omega))]

end Congr

/-- **Rows without ring births satisfy the statement trivially**: if every birth of the local history
before the row's clock is tested, a rule that agrees with `F.D L` on the tested blocks gives the same
local run up to the row's clock, hence the same row value. So `RingInertStmt` is exactly a statement
about the ring births. -/
theorem feD_eq_of_noRing (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : RowKey) (x : coords e → ℝ) (hno : ∀ j q, ¬ Ring F γ L e r x j q) (D' : Diag L)
    (hag : TestedAgree F γ L e r x (F.D L) D') :
    FeD F par' γ L e r D' x = QUT1Ref.Fe F par' γ L e r x := by
  have hrun : runLD F par' γ L e r D' x (jOf F.par e) = runLD F par' γ L e r (F.D L) x (jOf F.par e) := by
    unfold runLD FC.wRunPC
    refine wRunC_congr _ _ _ _ _ _ _ _ fun j hj q hq => hag j q ?_
    rcases tested_or_ring F γ L e r x hq hj with ht | hr
    · exact ht
    · exact absurd hr (hno j q)
  unfold FeD
  rw [hrun]
  rfl

/-! ## 1b. The near atoms that `Fe` reads -/

section Near
variable {L : ℕ}

/-- The sites where the labels of the row differ. -/
def chg (r : RowKey) : Finset (Fin L) :=
  Finset.univ.filter fun y => (labL r.2.2.1 : Config L) y ≠ labL r.2.2.2 y

/-- **The contribution of the atoms whose booking meets a set `C` of sites** to `E_ref(u) − E_ref(v)`. -/
def nearD (X : State L) (u v : Config L) (C : Finset (Fin L)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => (X.part.phys (X.atom j).book ∩ C).Nonempty),
    (((X.atom j).op u u).re - ((X.atom j).op v v).re)

/-- **`E_ref(u) − E_ref(v)` reads only the atoms whose booking meets the sites where `u`, `v`
differ** (every atom supported on its booking, `QUT1Ref.AtomSupp`). -/
theorem eref_sub_eq_nearD (X : State L) (hs : QUT1Ref.AtomSupp X) (u v : Config L)
    (C : Finset (Fin L)) (hC : ∀ y ∉ C, u y = v y) :
    Weak.eref X u - Weak.eref X v = nearD X u v C := by
  rw [PN.eref_eq_sum, PN.eref_eq_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => (X.part.phys (X.atom j).book ∩ C).Nonempty)]
  have hfar : ∑ j ∈ Finset.univ.filter
      (fun j => ¬ (X.part.phys (X.atom j).book ∩ C).Nonempty),
      (((X.atom j).op u u).re - ((X.atom j).op v v).re) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := (Finset.mem_filter.1 hj).2
    have hr : ((X.atom j).op u u).re = ((X.atom j).op v v).re := by
      rw [CrowdedRun.diagonal_reads (hs j) u v fun y hy => hC y fun hyC =>
        hj' ⟨y, Finset.mem_inter.2 ⟨hy, hyC⟩⟩]
    rw [hr, sub_self]
  rw [hfar, add_zero]
  rfl

end Near

/-- **`FeD` is the contribution of the atoms meeting the changed sites**, for any rule `D` whose run
has `AtomSupp` at the row's clock. So `RingInertStmt` says: the near atoms read by `Fe` (a subset of
the principal's near atoms, `QUT1Ref.labDiff_sub_book`) contribute the same at `D'` and at `F.D L`. -/
theorem FeD_eq_near (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : RowKey) (D : Diag L) (x : coords e → ℝ)
    (hs : QUT1Ref.AtomSupp (runLD F par' γ L e r D x (jOf F.par e)).Y.st) :
    FeD F par' γ L e r D x =
      nearD (runLD F par' γ L e r D x (jOf F.par e)).Y.st (labL r.2.2.1) (labL r.2.2.2)
        (chg r) := by
  unfold FeD
  refine eref_sub_eq_nearD _ hs _ _ _ fun y hy => ?_
  by_contra hne
  exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)

/-! ## 2. Positive atoms near the principal lie in `ctxG`; ring guards do not -/

section PosAtoms
variable {L : ℕ}

/-- **Item 2, positive atoms.** At a state `X` whose cells are the clips of the register's stored
cells and its free sites (`PCoh`), with disjoint stored cells, a positive atom of grade `p < a_{X.k}`
((J4)) booked on a consecutive set of at most `s·p` cells ((J2), (J3)), `s ≤ 12`, whose booking meets
the principal's booking, has every site in `ctxG` (the preimage of the `12 a_{X.k}` quotient collar). -/
theorem posNear_in_ctx (P : Params) {X : State L} {R : PP.Reg} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hs : P.s ≤ 12) (i : X.ord.idx)
    (hB : X.part.IsBooking (X.ord.entry i).book) (a : X.aIdx) {p : ℕ}
    (hA : X.part.IsBooking (X.atom a).book) (h3 : (X.atom a).book.card ≤ P.s * p)
    (h4 : p < P.a X.k) (hmeet : ∃ c ∈ (X.atom a).book, c ∈ (X.ord.entry i).book)
    {y : Fin L} (hy : y ∈ X.part.phys (X.atom a).book) :
    (ctxG P R X i).lo ≤ ((y : ℕ) : ℤ) ∧ ((y : ℕ) : ℤ) ≤ (ctxG P R X i).hi := by
  have hcard : (X.atom a).book.card ≤ 12 * P.a X.k := h3.trans (Nat.mul_le_mul hs h4.le)
  exact QUTreeConn.sites_in_ctx P hP hd i hB hA hmeet hcard (Finset.mem_image_of_mem _ hy)

/-- **A near positive atom misses every cell that contains a site outside `ctxG`.** If a cell `c` of
`X` contains a site `y₀` outside `ctxG`, the booking of a near positive atom does not contain `c`. -/
theorem posNear_not_cell (P : Params) {X : State L} {R : PP.Reg} (hP : PCoh X R)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hs : P.s ≤ 12) (i : X.ord.idx)
    (hB : X.part.IsBooking (X.ord.entry i).book) (a : X.aIdx) {p : ℕ}
    (hA : X.part.IsBooking (X.atom a).book) (h3 : (X.atom a).book.card ≤ P.s * p)
    (h4 : p < P.a X.k) (hmeet : ∃ c ∈ (X.atom a).book, c ∈ (X.ord.entry i).book)
    {c : Fin X.part.n} {y₀ : Fin L} (hy₀ : y₀ ∈ X.part.cell c)
    (hout : ((y₀ : ℕ) : ℤ) < (ctxG P R X i).lo ∨ (ctxG P R X i).hi < ((y₀ : ℕ) : ℤ)) :
    c ∉ (X.atom a).book := by
  intro hc
  have hin := posNear_in_ctx P hP hd hs i hB a hA h3 h4 hmeet
    (X.part.cell_subset_phys hc hy₀)
  omega

end PosAtoms

/-! ## 2b. The guard of a ring birth -/

section RingGuard

/-- The lower end of a box of sites: `(boxOf 0 L J r).lo = max (J.lo − r) 0`. -/
theorem boxOf_lo (L : ℕ) (J : PP.Iv) (r : ℕ) : (boxOf 0 L J r).lo = max (J.lo - r) 0 := by
  unfold boxOf Birth.Geometry.Ival.clip absIv Birth.Geometry.Ival.ofEnds Birth.Geometry.Ival.pad
  simp only [zero_add]

/-- The upper end of a box of sites is at least `min (J.hi + r) (L − 1)`. -/
theorem le_boxOf_hi (L : ℕ) (J : PP.Iv) (r : ℕ) :
    min (J.hi + r) ((L : ℤ) - 1) ≤ (boxOf 0 L J r).hi := by
  have hJ := J.le
  unfold boxOf Birth.Geometry.Ival.clip absIv Birth.Geometry.Ival.ofEnds Birth.Geometry.Ival.pad
    Birth.Geometry.Ival.hi
  simp only [zero_add]
  push_cast
  omega

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}

/-- **The guard of a ring birth is not inside `ctxG`** of a principal of the row (contrapositive of
`QPDRO1.boxS_sub_boxG`: a guard inside `ctxG` has its box inside `Q`). -/
theorem ring_guard_not_in_ctx (hc : QPDRO1.ClockStmt F γ) {r : RowKey} {x : coords e → ℝ}
    {j : ℕ} {q : PP.Iv × PP.Iv × PP.Iv} (hR : Ring F γ L e r x j q)
    {i : (runL F par' γ L e r x (jOf F.par e)).Y.st.ord.idx}
    (hi : IsPrin F γ (ofBox e x) e n (runL F par' γ L e r x (jOf F.par e)).Y.st
      (runL F par' γ L e r x (jOf F.par e)).F i)
    (hL : 0 < L) (hS1 : q.2.2.lo ≤ (L : ℤ) - 1) (hS2 : 0 ≤ q.2.2.hi) :
    ¬ ((ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r x (jOf F.par e)).F
          (runL F par' γ L e r x (jOf F.par e)).Y.st i).lo ≤ q.2.2.lo ∧
        q.2.2.hi ≤ (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r x (jOf F.par e)).F
          (runL F par' γ L e r x (jOf F.par e)).Y.st i).hi) := by
  rintro ⟨hlo, hhi⟩
  apply hR.2.2
  rw [← QPDRO1.boxG_sites_eq F γ hi]
  have hk2 : (runL F par' γ L e r x (jOf F.par e)).Y.st.k = jOf F.par e + 1 :=
    QPRLBox.clock_runT F par' γ L (ofBox e x) (maskL e r) (decH r.1) (jOf F.par e)
  have hj := hR.2.1
  exact QPDRO1.boxS_sub_boxG F.bp (F.Pr γ (ofBox e x)) _ _ i q.2.2 (by omega)
    (by have := hc.1; omega) (hc.2 _ _) hlo hhi hL hS1 hS2

/-- **The arithmetic of a ring guard.** A site `z` of the box `[max(S.lo − pad, 0), min(S.hi + pad, L − 1)]`
outside `[Glo, Ghi]`, where `Glo = max(J.lo − h − 1, 0)`, `Ghi ≥ min(J.hi + h + 1, L − 1)` and
`pad ≤ h`, forces a site of `[max(S.lo, 0), min(S.hi, L − 1)]` outside `[J.lo, J.hi]`. -/
theorem chainSite_core (L : ℕ) (S J : PP.Iv) (pad h : ℕ) (hpad : pad ≤ h)
    (hS1 : S.lo ≤ (L : ℤ) - 1) (hS2 : 0 ≤ S.hi) (z : ℤ)
    (hz1 : max (S.lo - (pad : ℤ)) 0 ≤ z) (hz2 : z ≤ min (S.hi + (pad : ℤ)) ((L : ℤ) - 1))
    (Glo Ghi : ℤ) (hGlo : Glo = max (J.lo - ((h + 1 : ℕ) : ℤ)) 0)
    (hGhi : min (J.hi + ((h + 1 : ℕ) : ℤ)) ((L : ℤ) - 1) ≤ Ghi) (hzQ : ¬ (Glo ≤ z ∧ z ≤ Ghi)) :
    ∃ y₀ : ℤ, max S.lo 0 ≤ y₀ ∧ y₀ ≤ min S.hi ((L : ℤ) - 1) ∧ (y₀ < J.lo ∨ J.hi < y₀) := by
  have hS0 := S.le
  have hp : (pad : ℤ) ≤ (h : ℤ) := by exact_mod_cast hpad
  have hcast : ((h + 1 : ℕ) : ℤ) = (h : ℤ) + 1 := by push_cast; ring
  rw [hcast] at hGlo hGhi
  rw [max_le_iff] at hz1
  rw [le_min_iff] at hz2
  have hGlo1 := max_choice (J.lo - ((h : ℤ) + 1)) 0
  have hGhi1 := min_choice (J.hi + ((h : ℤ) + 1)) ((L : ℤ) - 1)
  have hGlo2 := le_max_left (J.lo - ((h : ℤ) + 1)) 0
  have hGlo3 := le_max_right (J.lo - ((h : ℤ) + 1)) 0
  have hmid : max S.lo 0 ≤ min S.hi ((L : ℤ) - 1) := by
    rw [max_le_iff, le_min_iff, le_min_iff]
    refine ⟨⟨hS0, hS1⟩, hS2, ?_⟩
    omega
  rcases not_and_or.1 hzQ with hz | hz
  · refine ⟨max S.lo 0, le_rfl, hmid, Or.inl ?_⟩
    rw [max_lt_iff]
    rcases hGlo1 with e | e <;> rw [e] at hGlo <;> constructor <;> omega
  · refine ⟨min S.hi ((L : ℤ) - 1), hmid, le_rfl, Or.inr ?_⟩
    rw [lt_min_iff]
    rcases hGhi1 with e | e <;> rw [e] at hGhi <;> constructor <;> omega

/-- **A ring guard has a site of the chain outside `ctxG`.** From the box leaving `Q` and the pad of
the birth's box being at most the reach of the principal's clock (`QPDRO1.pad_le_reach`): the site is
`max S.lo 0` (box leaving `Q` on the left) or `min S.hi (L − 1)` (on the right). -/
theorem chainSite_of_ring (hc : QPDRO1.ClockStmt F γ) {r : RowKey} {x : coords e → ℝ}
    {j : ℕ} {q : PP.Iv × PP.Iv × PP.Iv} (hR : Ring F γ L e r x j q)
    {i : (runL F par' γ L e r x (jOf F.par e)).Y.st.ord.idx}
    (hi : IsPrin F γ (ofBox e x) e n (runL F par' γ L e r x (jOf F.par e)).Y.st
      (runL F par' γ L e r x (jOf F.par e)).F i)
    (hL : 0 < L) (hS1 : q.2.2.lo ≤ (L : ℤ) - 1) (hS2 : 0 ≤ q.2.2.hi) :
    ∃ y₀ : ℤ, max q.2.2.lo 0 ≤ y₀ ∧ y₀ ≤ min q.2.2.hi ((L : ℤ) - 1) ∧
      (y₀ < (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r x (jOf F.par e)).F
          (runL F par' γ L e r x (jOf F.par e)).Y.st i).lo ∨
        (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r x (jOf F.par e)).F
          (runL F par' γ L e r x (jOf F.par e)).Y.st i).hi < y₀) := by
  obtain ⟨-, -, hlo, hhi⟩ := hi
  have hk2 : (runL F par' γ L e r x (jOf F.par e)).Y.st.k = jOf F.par e + 1 :=
    QPRLBox.clock_runT F par' γ L (ofBox e x) (maskL e r) (decH r.1) (jOf F.par e)
  have hj := hR.2.1
  have hpad := QPDRO1.pad_le_reach F.bp (F.Pr γ (ofBox e x)) (k := j + 1)
    (k' := (runL F par' γ L e r x (jOf F.par e)).Y.st.k) (by omega)
    (by have := hc.1; omega) (hc.2 _ _)
  obtain ⟨z, hzB, hzQ⟩ := Finset.not_subset.1 hR.2.2
  have hzB' : z ∈ (boxOf 0 L q.2.2 (F.bp.Kcmp * (F.Pr γ (ofBox e x)).a (j + 1) +
      (reach F.bp (F.Pr γ (ofBox e x)) (j + 1) + F.bp.Cinv * (F.Pr γ (ofBox e x)).a (j + 1) + 3))).sites :=
    hzB
  rw [QPDRO1.mem_boxOf hL (by omega) (by omega)] at hzB'
  have hGlo := boxOf_lo L (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r x (jOf F.par e)).F
    (runL F par' γ L e r x (jOf F.par e)).Y.st i)
    (reach F.bp (F.Pr γ (ofBox e x)) (runL F par' γ L e r x (jOf F.par e)).Y.st.k + 1)
  have hGhi := le_boxOf_hi L (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r x (jOf F.par e)).F
    (runL F par' γ L e r x (jOf F.par e)).Y.st i)
    (reach F.bp (F.Pr γ (ofBox e x)) (runL F par' γ L e r x (jOf F.par e)).Y.st.k + 1)
  have hlo' : (boxOf 0 L (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r x (jOf F.par e)).F
      (runL F par' γ L e r x (jOf F.par e)).Y.st i)
      (reach F.bp (F.Pr γ (ofBox e x)) (runL F par' γ L e r x (jOf F.par e)).Y.st.k + 1)).lo =
      CD.lo e + 1 := hlo
  have hhi' : (boxOf 0 L (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r x (jOf F.par e)).F
      (runL F par' γ L e r x (jOf F.par e)).Y.st i)
      (reach F.bp (F.Pr γ (ofBox e x)) (runL F par' γ L e r x (jOf F.par e)).Y.st.k + 1)).hi =
      CD.hi e := hhi
  rw [hlo'] at hGlo
  rw [hhi'] at hGhi
  refine chainSite_core L q.2.2 _ _ _ hpad hS1 hS2 z hzB'.1 hzB'.2 (CD.lo e + 1) (CD.hi e) hGlo hGhi ?_
  intro hz
  exact hzQ (Finset.mem_Icc.2 hz)

/-- **Item 2 at the row's state: no positive atom near the principal touches a ring guard.** At a point
of `Dr''` with a principal `i` of the row, let `q` be a ring birth whose guard meets the chain and lies
in one cell `c` of the row's partition (no cut). Then every positive atom of the row's state whose
booking meets the principal's booking ((J2)–(J4), `s ≤ 12`, `PCoh`, disjoint stored cells) has no site
in the guard. -/
theorem posNear_misses_ring (hc : QPDRO1.ClockStmt F γ) {r : RowKey} {x : coords e → ℝ}
    {j : ℕ} {q : PP.Iv × PP.Iv × PP.Iv} (hR : Ring F γ L e r x j q)
    {i : (runL F par' γ L e r x (jOf F.par e)).Y.st.ord.idx}
    (hi : IsPrin F γ (ofBox e x) e n (runL F par' γ L e r x (jOf F.par e)).Y.st
      (runL F par' γ L e r x (jOf F.par e)).F i)
    (hL : 0 < L) (hS1 : q.2.2.lo ≤ (L : ℤ) - 1) (hS2 : 0 ≤ q.2.2.hi)
    (hP : PCoh (runL F par' γ L e r x (jOf F.par e)).Y.st (runL F par' γ L e r x (jOf F.par e)).F)
    (hd : (runL F par' γ L e r x (jOf F.par e)).F.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hs : (F.Pr γ (ofBox e x)).s ≤ 12)
    (hB : (runL F par' γ L e r x (jOf F.par e)).Y.st.part.IsBooking
      ((runL F par' γ L e r x (jOf F.par e)).Y.st.ord.entry i).book)
    {c : Fin (runL F par' γ L e r x (jOf F.par e)).Y.st.part.n}
    (hcut : ∀ y : Fin L, max q.2.2.lo 0 ≤ ((y : ℕ) : ℤ) → ((y : ℕ) : ℤ) ≤ min q.2.2.hi ((L : ℤ) - 1) →
      y ∈ (runL F par' γ L e r x (jOf F.par e)).Y.st.part.cell c)
    (a : (runL F par' γ L e r x (jOf F.par e)).Y.st.aIdx) {p : ℕ}
    (hA : (runL F par' γ L e r x (jOf F.par e)).Y.st.part.IsBooking
      ((runL F par' γ L e r x (jOf F.par e)).Y.st.atom a).book)
    (h3 : ((runL F par' γ L e r x (jOf F.par e)).Y.st.atom a).book.card ≤ (F.Pr γ (ofBox e x)).s * p)
    (h4 : p < (F.Pr γ (ofBox e x)).a (runL F par' γ L e r x (jOf F.par e)).Y.st.k)
    (hmeet : ∃ c' ∈ ((runL F par' γ L e r x (jOf F.par e)).Y.st.atom a).book,
      c' ∈ ((runL F par' γ L e r x (jOf F.par e)).Y.st.ord.entry i).book)
    (y : Fin L) (hy : y ∈ (runL F par' γ L e r x (jOf F.par e)).Y.st.part.phys
      ((runL F par' γ L e r x (jOf F.par e)).Y.st.atom a).book) :
    ¬ (max q.2.2.lo 0 ≤ ((y : ℕ) : ℤ) ∧ ((y : ℕ) : ℤ) ≤ min q.2.2.hi ((L : ℤ) - 1)) := by
  rintro ⟨hy1, hy2⟩
  obtain ⟨y₀, h01, h02, hout⟩ := chainSite_of_ring hc hR hi hL hS1 hS2
  have hy0L : y₀.toNat < L := by omega
  set z₀ : Fin L := ⟨y₀.toNat, hy0L⟩ with hz₀
  have hz₀v : ((z₀ : ℕ) : ℤ) = y₀ := by simp only [hz₀]; omega
  have hcz : z₀ ∈ (runL F par' γ L e r x (jOf F.par e)).Y.st.part.cell c :=
    hcut z₀ (by omega) (by omega)
  have hcy : y ∈ (runL F par' γ L e r x (jOf F.par e)).Y.st.part.cell c := hcut y hy1 hy2
  have hcA : c ∈ ((runL F par' γ L e r x (jOf F.par e)).Y.st.atom a).book := by
    have := (Partition.mem_phys _).1 hy
    rwa [Partition.cellOf_eq _ hcy] at this
  exact posNear_not_cell _ hP hd hs i hB a hA h3 h4 hmeet hcz (by rw [hz₀v]; exact hout) hcA

end RingGuard

/-! ## 4. The corollary in the form the late-clock design consumes -/

section Corollary
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}

/-- **`GapsOnDr` for the tested births is a clause of `Dr''`**: at every point of `Dr''`, every tested
birth passes `GapOK` (`0 < g_B` and every gap of every slice of its birth matrix `≥ 2 g_B`) at the state
of the local run after the completed pass of its clock. -/
theorem gapOK_of_tested {r : RowKey''} {x : coords e → ℝ} (hx : x ∈ Dr'' F par' γ L e n r)
    {j : ℕ} {q : PP.Iv × PP.Iv × PP.Iv} (hq : Tested F γ L e r.1 x j q) :
    I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0
      (FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r.1 x j)) q := by
  have hB := hx.1.2.2
  refine hB j q hq.1 ?_
  have hk : (FC.wPassC par' (WT F par' γ (ofBox e x))
      (runT F par' γ L (ofBox e x) (maskL e r.1) (decH r.1.1) j)).st.k = j + 1 :=
    QPRLBox.clock_runT F par' γ L (ofBox e x) (maskL e r.1) (decH r.1.1) j
  rw [hk]
  exact hq.2.2

end Corollary

section Frames
variable {κ ι Fm : Type*} [PseudoMetricSpace Fm]

/-- **The root of the frame route when the frame tuple is inert off the tested births.** Write the row
function on `D` as `Φ(x, π x)`, `π x b` the frame of birth `b`. If `Φ(·, p)` is pairwise `β`-Lipschitz
for every fixed `p`; `Φ(y, ·)` depends only on the coordinates in `T` (the tested births; inertness of
the others); `Φ(y, ·)` moves by at most `Σ_{b ∈ T} J_b dist(p_b, p'_b)` between tuples that agree off
`T`; and the frames of the TESTED births satisfy the endpoint bound
`dist(π y b, π x b) ≤ M_b ρ(x, y)` (from their gaps, `gapOK_of_tested`, `QPDRL.sinTheta`); then the row
function is pairwise `(β + Σ_{b ∈ T} J_b M_b)`-Lipschitz on `D`. No bound is asked of a ring birth. -/
theorem pairLip_of_frames_inert {A : κ → Set ℝ} {S : Finset κ} {β : κ → ℝ} {D : Set (κ → ℝ)}
    {g : (κ → ℝ) → ℝ} (T : Finset ι) (Φ : (κ → ℝ) → (ι → Fm) → ℝ) (π : (κ → ℝ) → ι → Fm)
    (J M : ι → ℝ) (hJ : ∀ b ∈ T, 0 ≤ J b)
    (hg : ∀ x ∈ D, g x = Φ x (π x))
    (hfro : ∀ p : ι → Fm, QPDRA2.PairLip A S β D (fun x => Φ x p))
    (hinert : ∀ y ∈ D, ∀ p p' : ι → Fm, (∀ b ∈ T, p b = p' b) → Φ y p = Φ y p')
    (hsens : ∀ y ∈ D, ∀ p p' : ι → Fm, (∀ b, b ∉ T → p b = p' b) →
      |Φ y p - Φ y p'| ≤ ∑ b ∈ T, J b * dist (p b) (p' b))
    (hend : ∀ x ∈ D, ∀ y ∈ D, QPDRA2.Rel A S x y → ∀ b ∈ T,
      dist (π y b) (π x b) ≤ M b * QPDRA2.rho S (fun _ => 1) x y) :
    QPDRA2.PairLip A S (fun c => β c + ∑ b ∈ T, J b * M b) D g := by
  intro x hx y hy hr
  set pt : ι → Fm := fun b => if b ∈ T then π y b else π x b with hpt
  have e1 : g y = Φ y pt := by
    rw [hg y hy]
    exact hinert y hy _ _ fun b hb => by simp only [hpt, hb, ↓reduceIte]
  have e2 : |Φ y pt - Φ y (π x)| ≤ (∑ b ∈ T, J b * M b) * QPDRA2.rho S (fun _ => 1) x y := by
    refine (hsens y hy pt (π x) fun b hb => by simp only [hpt, hb, ↓reduceIte]).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    have hd : dist (pt b) (π x b) = dist (π y b) (π x b) := by simp only [hpt, hb, ↓reduceIte]
    rw [hd, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hend x hx y hy hr b hb) (hJ b hb)
  have e3 := hfro (π x) x hx y hy hr
  simp only at e3
  rw [QPDRL.rho_add, QPDRL.rho_const_mul, e1, hg x hx]
  calc |Φ y pt - Φ x (π x)| = |(Φ y pt - Φ y (π x)) + (Φ y (π x) - Φ x (π x))| := by ring_nf
    _ ≤ |Φ y pt - Φ y (π x)| + |Φ y (π x) - Φ x (π x)| := abs_add_le _ _
    _ ≤ (∑ b ∈ T, J b * M b) * QPDRA2.rho S (fun _ => 1) x y + QPDRA2.rho S β x y :=
        add_le_add e2 e3
    _ = QPDRA2.rho S β x y + (∑ b ∈ T, J b * M b) * QPDRA2.rho S (fun _ => 1) x y := by ring

/-- **Non-vacuity of `pairLip_of_frames_inert`**: with no tested birth and a one-point frame space,
the hypotheses reduce to `PairLip` of `g` itself. -/
theorem pairLip_of_frames_inert_trivial {A : κ → Set ℝ} {S : Finset κ} {β : κ → ℝ}
    {D : Set (κ → ℝ)} {g : (κ → ℝ) → ℝ} (h : QPDRA2.PairLip A S β D g) :
    QPDRA2.PairLip A S (fun c => β c + ∑ b ∈ (∅ : Finset ι), (0 : ι → ℝ) b * (0 : ι → ℝ) b) D g :=
  pairLip_of_frames_inert (Fm := Unit) ∅ (fun x _ => g x) (fun _ _ => ()) 0 0
    (fun _ hb => absurd hb (Finset.notMem_empty _)) (fun _ _ => rfl) (fun _ => h)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ hb => absurd hb (Finset.notMem_empty _))

end Frames

end QUGCbStmt
