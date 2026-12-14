import imbrie.QUGCbStmt
import imbrie.I1OpStep
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUDRSupp

/-! # QUGCdStmt · (H1): the births of the local run act on their new cells

Round of 2026-12-07 20:00, row `QUGCd` (Item 2, ring births). Log: `imbrie/QU_GCD_log.md`.

(H1) of `QU_GCB_log.md` (§1, §3), in the form the induction over passes consumes (worker `QUGCe`):

* **the statement** `H1Stmt F par' γ`: at every point of `Dr''` of a witnessed row, for every
  diagonalisation rule `D` (the run `QUGCbStmt.runLD`, so `F.D L` and every `D'` of
  `QUGCbStmt.RingInertStmt`), every state of the local run up to the row's clock carries T7's support
  invariant `I1MPass.SInv` and `QUDRSupp.TabSupp` (`H1State`), and every step before the row's clock
  satisfies T3's (BL) `I1VFrame.BirthLoc` and (BS) `I1VFrame.BirthSep` (`H1Step`);
* **what a step with (BL) does**, from the definitions of the step (`I1OpStep.sRot`, `stepData`),
  for every rule:
  - **`carry_congr`** ("a record is changed by a birth only if its support meets that cell"): two
    steps with the same register and births, each with (BL), conjugate an operator supported on `X`
    identically as soon as their rotations agree on the births whose new cell meets `X`;
* the generic lemma behind `carry_congr`: `conj_nearL` (conjugation by a product of components on
  pairwise disjoint sets equals conjugation by the components whose set meets the support).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS I1OpStep

namespace QUGCdStmt
open QPT1Price QPRLT1 QUGCbStmt

/-! ## 1. Products of components on disjoint sets -/

section Comp
variable {L : ℕ}

/-- Replace by `1` the unitary of every component whose set misses `X`. -/
def nearL (X : Finset (Fin L)) (xs : List (BHComponents.Component L)) :
    List (BHComponents.Component L) :=
  xs.map fun x => if (x.1 ∩ X).Nonempty then x else (x.1, 1)

theorem nearL_cons (X : Finset (Fin L)) (x : BHComponents.Component L)
    (xs : List (BHComponents.Component L)) :
    nearL X (x :: xs) = (if (x.1 ∩ X).Nonempty then x else (x.1, 1)) :: nearL X xs := rfl

theorem conj_cons (x : BHComponents.Component L) (xs : List (BHComponents.Component L)) (A : Op L) :
    (BHComponents.gates (x :: xs) : Op L) * A * star (BHComponents.gates (x :: xs) : Op L) =
      (x.2 : Op L) * ((BHComponents.gates xs : Op L) * A * star (BHComponents.gates xs : Op L)) *
        star (x.2 : Op L) := by
  have eq : (BHComponents.gates (x :: xs) : Op L) =
      (x.2 : Op L) * (BHComponents.gates xs : Op L) := by
    simp [BHComponents.gates]
  rw [eq, star_mul]
  simp only [Matrix.mul_assoc]

/-- **Conjugation by a product of components keeps only the components whose set meets the support.**
Let `A` be supported on `S`, every component supported on its set, the components whose set meets `X`
inside `S` and the others disjoint from `S`. Then conjugating `A` by the product equals conjugating
it by the product in which every component missing `X` is replaced by `1`. -/
theorem conj_nearL (X S : Finset (Fin L)) {A : Op L} (hA : MFI.SupportedOn S A) :
    ∀ xs : List (BHComponents.Component L), BHComponents.Supported xs →
      (∀ x ∈ xs, (x.1 ∩ X).Nonempty → x.1 ⊆ S) →
      (∀ x ∈ xs, ¬ (x.1 ∩ X).Nonempty → Disjoint x.1 S) →
      (BHComponents.gates xs : Op L) * A * star (BHComponents.gates xs : Op L) =
        (BHComponents.gates (nearL X xs) : Op L) * A *
          star (BHComponents.gates (nearL X xs) : Op L)
  | [], _, _, _ => rfl
  | x :: xs, hs, hn, hf => by
    have ih := conj_nearL X S hA xs (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      (fun y hy => hn y (List.mem_cons_of_mem _ hy)) (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    have hsupp : MFI.SupportedOn S ((BHComponents.gates (nearL X xs) : Op L) * A *
        star (BHComponents.gates (nearL X xs) : Op L)) := by
      refine I1MStep.conj_gates_supp S hA (nearL X xs) (fun y hy => ?_) (fun y hy => ?_)
      · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
        by_cases h : (y0.1 ∩ X).Nonempty
        · simp only [h, ↓reduceIte]
          exact hs y0 (List.mem_cons_of_mem _ hy0)
        · simp only [h, ↓reduceIte]
          exact IntervalAverage.supportedOn_one _
      · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
        by_cases h : (y0.1 ∩ X).Nonempty
        · simp only [h, ↓reduceIte]
          exact Or.inl (hn y0 (List.mem_cons_of_mem _ hy0) h)
        · simp only [h, ↓reduceIte]
          exact Or.inr (hf y0 (List.mem_cons_of_mem _ hy0) h)
    rw [conj_cons, ih, nearL_cons, conj_cons]
    by_cases h : (x.1 ∩ X).Nonempty
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      have hc := BoundedMBL.commute_supported_disjoint (hs x List.mem_cons_self) hsupp
        (hf x List.mem_cons_self h)
      rw [hc.eq, Matrix.mul_assoc, x.2.property.2, Matrix.mul_one]
      simp

end Comp

/-! ## 2. One step with (BL), (BS): rotations, tables, carried records -/

section Step
variable {L : ℕ} (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
  (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- The sites of the cells meeting `X` contain `X`. -/
theorem sub_phys_meeting (Q : Partition L) (X : Finset (Fin L)) : X ⊆ Q.phys (Q.meeting X) := by
  intro y hy
  rw [Partition.mem_phys]
  simp only [Partition.meeting, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨y, Finset.mem_inter.2 ⟨Q.mem_cellOf y, hy⟩⟩

/-- The cells of a partition, as components with the unitaries `g`: a cell meeting `X` lies in the
cells meeting `X`; the others are disjoint from them. -/
theorem parts_near (Q : Partition L) (X : Finset (Fin L))
    (g : Fin Q.n → Matrix.unitaryGroup (Config L) ℂ) :
    ∀ x ∈ Q.parts g, (x.1 ∩ X).Nonempty → x.1 ⊆ Q.phys (Q.meeting X) := by
  intro x hx h
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx
  exact Q.cell_subset_phys (by
    simp only [Partition.meeting, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h)

theorem parts_far (Q : Partition L) (X : Finset (Fin L))
    (g : Fin Q.n → Matrix.unitaryGroup (Config L) ℂ) :
    ∀ x ∈ Q.parts g, ¬ (x.1 ∩ X).Nonempty → Disjoint x.1 (Q.phys (Q.meeting X)) := by
  intro x hx h
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx
  refine I1MPass.disj_cell_phys Q fun hc => h ?_
  simp only [Partition.meeting, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact hc

/-- `T = ∏_{c′} T_{c′}` as conjugation by the near cells only. -/
theorem Tall_conj (hl : I1VFrame.BirthLoc P Z R' bs) (X : Finset (Fin L)) {A : Op L}
    (hA : MFI.SupportedOn X A) :
    ((stepData P D Z R' bs).Tall : Op L) * A * star ((stepData P D Z R' bs).Tall : Op L) =
      (BHComponents.gates (nearL X ((sPart L R').parts (stepData P D Z R' bs).T)) : Op L) * A *
        star (BHComponents.gates (nearL X ((sPart L R').parts (stepData P D Z R' bs).T)) : Op L) :=
  conj_nearL X _ (hA.mono (sub_phys_meeting (sPart L R') X)) _
    (Partition.parts_supported _ _ (I1VFrame.T_supp P D Z R' bs hl))
    (parts_near (sPart L R') X _) (parts_far (sPart L R') X _)

/-- **(H1), the carried records: a record is changed by a birth only if its support meets the birth's
new cell.** Two steps with the same register after the step and the same births (any rules `D`, `D'`,
any intermediate states `Z`, `Z'`), each with (BL), conjugate an operator `A` supported on `X`
identically, as soon as their rotations agree on every birth whose new cell meets `X`. -/
theorem carry_congr {D' : Diag L} {Z' : GState L} (hl : I1VFrame.BirthLoc P Z R' bs)
    (hl' : I1VFrame.BirthLoc P Z' R' bs) {X : Finset (Fin L)} {A : Op L}
    (hA : MFI.SupportedOn X A)
    (hag : ∀ τ : TIx L bs, ((sPart L R').cell (sCell R' bs τ) ∩ X).Nonempty →
      sRot P D' Z' (tC τ) (tB τ) = sRot P D Z (tC τ) (tB τ)) :
    ((stepData P D' Z' R' bs).Tall : Op L) * A * star ((stepData P D' Z' R' bs).Tall : Op L) =
      ((stepData P D Z R' bs).Tall : Op L) * A * star ((stepData P D Z R' bs).Tall : Op L) := by
  rw [Tall_conj P D' Z' R' bs hl' X hA, Tall_conj P D Z R' bs hl X hA]
  have e3 : nearL X ((sPart L R').parts (stepData P D' Z' R' bs).T) =
      nearL X ((sPart L R').parts (stepData P D Z R' bs).T) := by
    unfold nearL PX.Partition.parts
    rw [List.map_ofFn, List.map_ofFn]
    congr 1
    funext c
    simp only [Function.comp]
    by_cases h : ((sPart L R').cell c ∩ X).Nonempty
    · simp only [h, ↓reduceIte]
      rw [I1VFrame.T_eq P D' Z' R' bs c, I1VFrame.T_eq P D Z R' bs c]
      split_ifs with hex
      · rw [hag (Classical.choose hex) (by rw [Classical.choose_spec hex]; exact h)]
      · rfl
    · simp only [h, ↓reduceIte]
  rw [e3]

end Step

/-! ## 3. The statement on the local run -/

section Defs
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- The intermediate state of clock `j` of the local run with the rule `D` (after the completed pass). -/
abbrev passD (D : Diag L) (x : coords e → ℝ) (j : ℕ) : GState L :=
  FC.wPassC par' (QPT1Def.WT F par' γ (ofBox e x)) (runLD F par' γ L e r D x j)

/-- The register after the commits of clock `j` of the local run with the rule `D`. -/
abbrev regD (D : Diag L) (x : coords e → ℝ) (j : ℕ) : PP.Reg :=
  cc (commitBs (cfg (QPT1Def.WT F par' γ (ofBox e x)).par (runLD F par' γ L e r D x j).Y.st.k)
    (runLD F par' γ L e r D x j).F (I1OpRun.birthsAt (decH r.1) j))

/-- The births of clock `j` of the local history. -/
abbrev bsL (j : ℕ) : List (PP.Iv × PP.Iv × PP.Iv) := I1OpRun.birthsAt (decH r.1) j

/-- **The state of clock `j + 1` of the local run is the output of the step datum of clock `j`.** -/
theorem runLD_succ_Y (D : Diag L) (x : coords e → ℝ) (j : ℕ) :
    (runLD F par' γ L e r D x (j + 1)).Y =
      (stepData (F.Pr γ (ofBox e x)) D (passD F par' γ L e r D x j) (regD F par' γ L e r D x j)
        (bsL r j)).out :=
  rfl

/-- **(H1) at a state of the local run**: T7's support invariant (records on their bookings, pending
records on their bases, bare and positive atoms on their bookings, (J5), diagonal reference) and every
table on its booking. -/
structure H1State (D : Diag L) (x : coords e → ℝ) (j : ℕ) : Prop where
  sinv : I1MPass.SInv (runLD F par' γ L e r D x j).Y.st
  tab : QUDRSupp.TabSupp (runLD F par' γ L e r D x j).Y.st

/-- **(H1) at a step of the local run**: T3's (BL) (each birth's `B ∩ Λ` and birth matrix inside its
new cell) and (BS) (distinct new cells, each item assigned to one birth, no flip off `B`). -/
structure H1Step (D : Diag L) (x : coords e → ℝ) (j : ℕ) : Prop where
  bl : I1VFrame.BirthLoc (F.Pr γ (ofBox e x)) (passD F par' γ L e r D x j)
    (regD F par' γ L e r D x j) (bsL r j)
  bs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (passD F par' γ L e r D x j)
    (regD F par' γ L e r D x j) (bsL r j)

/-- (H1) at a state gives `AtomSupp` (every atom on its booking), the hypothesis of
`QUGCbStmt.FeD_eq_near` and `QUT1Ref.Fr''_eq_Fe`. -/
theorem H1State.atomSupp {D : Diag L} {x : coords e → ℝ} {j : ℕ}
    (h : H1State F par' γ L e r D x j) :
    QUT1Ref.AtomSupp (runLD F par' γ L e r D x j).Y.st :=
  QUDRSupp.atomSupp_of h.sinv h.tab

end Defs

/-- **THE STATEMENT (H1)** (`QU_GCB_log.md` §1, §3): at every point of `Dr''` of a witnessed row, for
every diagonalisation rule `D`, the local run with the rule `D` has (H1) at every state up to the row's
clock and at every step before it. -/
def H1Stmt (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : QPRLK.RowKey''), (QPRLK.rowBase'' F par' γ L e n r).Nonempty →
    ∀ x ∈ QPRLK.Dr'' F par' γ L e n r, ∀ D : Diag L,
      (∀ j ≤ jOf F.par e, H1State F par' γ L e r.1 D x j) ∧
      (∀ j < jOf F.par e, H1Step F par' γ L e r.1 D x j)

end QUGCdStmt
