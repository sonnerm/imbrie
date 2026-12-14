import imbrie.LRDefs
import imbrie.I1RLRun

/-! # LR3dAux · `MInv` through the strong step, with the two pending clauses it is missing (item LR3d)

Log `LR_LR3d_log.md`. The frozen `LRInv.minv_strong` is **false** (counterexample in `LR3dAuxCE.lean`): a
released pending record becomes an ordinary record, and `MInv` says nothing about pending records beyond
`bb` and (P2). Two clauses fail at an admissible commit:

* `gf` (ordinary records finitely many per grade) needs the pending records **finitely many per grade**;
* `book.ord` (ordinary bookings are bookings) needs every **pending base to be a booking**.

`minv_strong_of` proves the step with these two clauses added as hypotheses, and returns them for the
output, so `MInv ∧ PendBk ∧ PendGF` is carried by the strong step at any `FH.Adm` commits. (G4) is not used:
assigned pending records leave the state, and new tables are not positive.

* `cells_sub_applyRecs`, `oPart_refines`: under `FH.Adm` the partition of `fReg (j+1)` coarsens that of
  `fReg j` (stored cells only grow: a cell inside a new guard `S` is replaced by `S`).
* `minv_opData`: the step at a general register `x` whose partition is coarser than `Z`'s.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.LR

open ImbrieModel PX PX.PW PX.FH

variable {L : ℕ}

/-! ## Coarsening of the register's partition under `FH.Adm` -/

theorem cells_sub_applyRecs (a : ℕ → ℕ) :
    ∀ (l : FH.Hist) (x : CC), ∀ d ∈ x.cells, ∃ d' ∈ (applyRecs a x l).cells, d.Sub d' := by
  intro l
  induction l with
  | nil => intro x d hd; exact ⟨d, hd, le_rfl, le_rfl⟩
  | cons r l ih =>
    intro x d hd
    have h1 : ∃ d1 ∈ (commitCC (a r.k) x r.B r.S).cells, d.Sub d1 := by
      by_cases hs : d.Sub r.S
      · exact ⟨r.S, by simp [commitCC], hs⟩
      · exact ⟨d, by simp [commitCC, hd, hs], le_rfl, le_rfl⟩
    obtain ⟨d1, hd1, hs1⟩ := h1
    obtain ⟨d2, hd2, hs2⟩ := ih _ d1 hd1
    exact ⟨d2, hd2, hs2.1.trans hs1.1, hs1.2.trans hs2.2⟩

/-- **Under `FH.Adm` the partition of `fReg (j+1)` coarsens that of `fReg j`.** -/
theorem oPart_refines {F : FPar} {guard : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
    (hA : Adm F guard hard CC.empty H) (hmono : Monotone F.a)
    (hsep : ∀ k, 2 * F.gl (F.a k) ≤ F.sep (F.a k)) (j : ℕ) :
    (oPart (L := L) (fRegFrom F.a CC.empty H j)).Refines
      (oPart (L := L) (fRegFrom F.a CC.empty H (j + 1))) := by
  have hd : ∀ t, (fRegFrom F.a CC.empty H t).cells.Pairwise (fun c c' => ¬ c.Meets c') :=
    fun t => (adm_fk F guard hard H hA hmono hsep t).cells_disjoint
  have hs : H.Pairwise (fun β β' => β.k ≤ β'.k) :=
    hA.ordered.imp fun h => by rcases h with h | ⟨h, -⟩ <;> omega
  have hsplit : fRegFrom F.a CC.empty H (j + 1) =
      applyRecs F.a (fRegFrom F.a CC.empty H j) (H.filter fun β => decide (β.k = j)) := by
    unfold fRegFrom Hist.before
    rw [I1OpRun.filter_lt_succ hs j, applyRecs_append]
  refine RS.partOf_refines L (fRegFrom F.a CC.empty H j).cells (fRegFrom F.a CC.empty H (j + 1)).cells
    (hd (j + 1)) ?_ _ ?_
  · intro d hd'
    rw [hsplit]
    exact cells_sub_applyRecs F.a _ _ d hd'
  · intro c
    rcases RS.partOf_cases L (fRegFrom F.a CC.empty H j).cells (hd j) c with
      ⟨-, d, hd', he⟩ | ⟨-, i, hi, -⟩
    · exact Or.inl ⟨d, hd', he⟩
    · exact Or.inr ⟨i, hi⟩

/-! ## The step at a general register -/

section Step
variable (P : Params) (D : RS.Diag L) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC)
  (R' : PP.Reg)

/-- The output of the step. -/
local notation "gY" => stripW (GData.out (opData P D Z bs x R'))

theorem gf_opData (hZ : MInv P (P.b Z.st.k) Z) (hpf : PendGF Z) : (gY).st.GradedFinite := by
  intro p
  have h1 : Set.Finite (Sum.inl '' {i | (Z.st.ord.entry i).grade = p} :
      Set (Z.st.ord.idx ⊕ (opData P D Z bs x R').Rel)) := (hZ.gf p).image _
  have h2 : Set.Finite (Sum.inr '' {q : (opData P D Z bs x R').Rel | (Z.st.pend.entry q.1).grade = p} :
      Set (Z.st.ord.idx ⊕ (opData P D Z bs x R').Rel)) :=
    ((hpf p).preimage Subtype.val_injective.injOn).image _
  refine (h1.union h2).subset ?_
  intro i hi
  rcases i with i | q
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨q, hi, rfl⟩

theorem book_opData (hZ : MInv P (P.b Z.st.k) Z) (hpb : PendBk Z) : I1RPShell.Book (gY) := by
  refine ⟨fun i => ?_, fun i => ?_, fun j hj => ?_⟩
  · rcases i with i | ⟨q, -, -⟩
    · exact Z.st.part.rebook_isBooking (hZ.book.ord i)
    · exact Z.st.part.rebook_isBooking (hpb q)
  · rcases i with i | ⟨q, -, -⟩
    · exact Z.st.part.phys_subset_rebook _ _ (hZ.book.anchor i)
    · exact Z.st.part.phys_subset_rebook _ _ ((hZ.p2.sub q) (hZ.p2.anchor q))
  · rcases j with j | τ
    · exact Z.st.part.rebook_isBooking (hZ.book.pos j.1 hj)
    · obtain ⟨p, y, α, I0, h⟩ := hj
      cases h

theorem bb_opData (hZ : MInv P (P.b Z.st.k) Z) :
    ∀ q, ((gY).st.pend.entry q).book ⊆ ((gY).st.pend.entry q).base :=
  fun q => Z.st.part.rebook_mono _ (hZ.bb q.1)

theorem p2_opData (hZ : MInv P (P.b Z.st.k) Z) : PW.P2 (gY) :=
  ⟨fun q => hZ.p2.ival q.1,
    fun q => (hZ.p2.sub q.1).trans (Z.st.part.phys_subset_rebook _ _),
    fun q => hZ.p2.anchor q.1⟩

theorem pendBk_opData (hpb : PendBk Z) : PendBk (gY) :=
  fun q => Z.st.part.rebook_isBooking (hpb q.1)

theorem pendGF_opData (hpf : PendGF Z) : PendGF (gY) := by
  intro p
  exact (hpf p).preimage (Subtype.val_injective (p := fun q =>
    (opData P D Z bs x R').asgQ q = none ∧ (opData P D Z bs x R').rel q = false)).injOn

/-- A positive atom of the output is an unassigned old positive atom, rebooked. -/
theorem pos_opData (j : (gY).st.aIdx) {p : ℕ} {y : Fin L} {α : ℝ} {I0 : Finset (Fin L)}
    (hj : ((gY).st.atom j).kind = .pos p y α I0) :
    ∃ j0 : Z.st.aIdx, (Z.st.atom j0).kind = .pos p y α I0 ∧
      ((gY).st.atom j).book = Z.st.part.rebook (oPart (L := L) x) (Z.st.atom j0).book := by
  rcases j with j | τ
  · exact ⟨j.1, hj, rfl⟩
  · cases hj

/-- **The step carries `MInv`, `PendBk`, `PendGF`** when the old partition refines the new one. -/
theorem minv_opData (hco : Z.st.part.Refines (oPart (L := L) x)) (hZ : MInv P (P.b Z.st.k) Z)
    (hpb : PendBk Z) (hpf : PendGF Z) :
    MInv P (P.a (Z.st.k + 1)) (gY) ∧ PendBk (gY) ∧ PendGF (gY) := by
  refine ⟨⟨gf_opData P D Z bs x R' hZ hpf, book_opData P D Z bs x R' hZ hpb, bb_opData P D Z bs x R' hZ,
    p2_opData P D Z bs x R' hZ, ?_, ?_, ?_, ?_, pendBk_opData P D Z bs x R' hpb,
    pendGF_opData P D Z bs x R' hpf⟩, pendBk_opData P D Z bs x R' hpb,
    pendGF_opData P D Z bs x R' hpf⟩
  · intro j p y α I0 hj
    obtain ⟨j0, hk, hb⟩ := pos_opData P D Z bs x R' j hj
    obtain ⟨hy, hc⟩ := hZ.posCell j0 p y α I0 hk
    refine ⟨hy, fun c' hc' => ?_⟩
    rw [hb] at hc'
    obtain ⟨c, hcb, hcs⟩ := (Z.st.part.mem_rebook_iff hco).1 hc'
    obtain ⟨z, hz⟩ := hc c hcb
    rw [Finset.mem_inter] at hz
    exact ⟨z, Finset.mem_inter.2 ⟨hcs hz.1, hz.2⟩⟩
  · intro j p y α I0 hj
    obtain ⟨j0, hk, -⟩ := pos_opData P D Z bs x R' j hj
    exact hZ.posIv j0 p y α I0 hk
  · intro j p y α I0 hj
    obtain ⟨j0, hk, -⟩ := pos_opData P D Z bs x R' j hj
    exact hZ.posLen j0 p y α I0 hk
  · intro j p y α I0 hj
    obtain ⟨j0, hk, -⟩ := pos_opData P D Z bs x R' j hj
    exact hZ.posGrade j0 p y α I0 hk

end Step

/-- **LR3d, repaired.** The statement of `LRInv.minv_strong` with the two pending clauses `PendBk`, `PendGF`
added on `Z` and returned for the output (`InterOK`, `hk`, `LegalRunHyp` are not needed). -/
theorem minv_strong_of {P : Params} {F : FPar} (D : RS.Diag L) {guard : ℕ → PP.Iv → PP.Iv}
    {hard : ℕ → PP.Iv → Bool} {H : FH.Hist} (hA : Adm F guard hard CC.empty H)
    (hmono : Monotone F.a) (hsep : ∀ k, 2 * F.gl (F.a k) ≤ F.sep (F.a k))
    (j : ℕ) {Z : GState L} (hZ : MInv P (P.b Z.st.k) Z) (hpb : PendBk Z) (hpf : PendGF Z)
    (hpart : Z.st.part = oPart (L := L) (fRegFrom F.a CC.empty H j)) :
    MInv P (P.a (Z.st.k + 1))
        (stripW (opData P D Z (H.trips j) (fRegFrom F.a CC.empty H (j + 1))
          (fRegFrom F.a CC.empty H (j + 1)).toReg).out) ∧
      PendBk (stripW (opData P D Z (H.trips j) (fRegFrom F.a CC.empty H (j + 1))
          (fRegFrom F.a CC.empty H (j + 1)).toReg).out) ∧
      PendGF (stripW (opData P D Z (H.trips j) (fRegFrom F.a CC.empty H (j + 1))
          (fRegFrom F.a CC.empty H (j + 1)).toReg).out) := by
  have hco : Z.st.part.Refines (oPart (L := L) (fRegFrom F.a CC.empty H (j + 1))) := by
    rw [hpart]; exact oPart_refines hA hmono hsep j
  exact minv_opData P D Z _ _ _ hco hZ hpb hpf

/-- **LR3d with the amended `MInv`** (amendment B: `MInv` carries `pendBk`, `pendGF`): the statement of
`LRInv.minv_strong`. `LegalRunHyp`, `hk` and `InterOK` are not used. -/
theorem minv_strong_aux {P : Params} {par : PP.RegParams} {n : Birth.Stage.Numerics} {C θ0 β' : ℝ}
    {K : Count.Consts} (_h : FC.LegalRunHyp P par n C θ0 β' K) (D : RS.Diag L) {guard : ℕ → PP.Iv → PP.Iv}
    {hard : ℕ → PP.Iv → Bool} {H : FH.Hist} (hA : Adm (FPar.ofReg par) guard hard CC.empty H)
    (hmono : Monotone (FPar.ofReg par).a)
    (hsep : ∀ k, 2 * (FPar.ofReg par).gl ((FPar.ofReg par).a k) ≤ (FPar.ofReg par).sep ((FPar.ofReg par).a k))
    (j : ℕ) {Z : GState L} (_hk : Z.st.k = 1 + j) (hZ : MInv P (P.b Z.st.k) Z) (_hI : I1RLRun.InterOK Z)
    (hpart : Z.st.part = oPart (L := L) (fRegFrom (FPar.ofReg par).a CC.empty H j)) :
    MInv P (P.a (Z.st.k + 1))
      (stripW (opData P D Z (H.trips j) (fRegFrom (FPar.ofReg par).a CC.empty H (j + 1))
        (fRegFrom (FPar.ofReg par).a CC.empty H (j + 1)).toReg).out) :=
  (minv_strong_of D hA hmono hsep j hZ hZ.pendBk hZ.pendGF hpart).1

end PX.LR
