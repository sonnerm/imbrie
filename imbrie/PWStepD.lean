import imbrie.PWStep
import imbrie.PXInvStrong9

/-! # PW · gated step, sub-batch D (frozen statements, `PW_workorder.md` batch S-d)

S-6, S-10: (J5) with (P5) under the rotation, and the replay (J9′). The operator algebra.

Model every proof on the corresponding `strong_*` proof (PXInvStrong*). Statements frozen by the
designer; a worker may not change them. If one is false, report it with a counterexample. -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace PX.PW

open MBL ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

section T1S
variable {Z : GState L} (g : GData Z) (hP : P.Valid) (hI : InterWF P ω o Z.inter)
  (hg : IsGated P g)
include hP hI hg

/-- S-6 (J5) after the step, including **(P5) under the rotation**: an unassigned atom commutes
with `T` ((S4)) and, if not inside the rebooked extent, with `F_q` ((J5).pend of `Z`). -/
theorem gstrong_j5 : J5 g.outSt := by
  have hT := fun j (hj : g.asgA j = none) => (hg.strong.comm j hj).symm
  refine ⟨?_, ?_⟩
  · rintro (j | τ) src (i | q) h hn
    · exact commute_conj (hI.j0.atom_herm j.1) (hT j.1 j.2)
        (hI.j5.ord j.1 src i h fun hh =>
          hn (hh.trans (Z.st.part.phys_subset_rebook g.part _)))
    · exact commute_conj (hI.j0.atom_herm j.1) (hT j.1 j.2)
        (hI.j5.pend j.1 src q.1 h fun hh =>
          hn (hh.trans (Z.st.part.phys_subset_rebook g.part _)))
    · change AtomKind.table _ _ = AtomKind.bare src at h
      cases h
    · change AtomKind.table _ _ = AtomKind.bare src at h
      cases h
  · rintro (j | τ) src q h hn
    · exact commute_conj (hI.j0.atom_herm j.1) (hT j.1 j.2)
        (hI.j5.pend j.1 src q.1 h fun hh =>
          hn (hh.trans (Z.st.part.phys_subset_rebook g.part _)))
    · change AtomKind.table _ _ = AtomKind.bare src at h
      cases h

/-- S-10 **(J9′) after the step**: pending records split into assigned (into tables), released
(into the ordinary ledger) and staying; all conjugated by `T`. Summability of the pending sums
comes from `(J9).sum_pend` of `Z` (the index is infinite under W10′). -/
theorem gstrong_j9 : J9 P ω o g.outSt := by
  have hs := hg.strong
  have hf : Summable fun i => (Z.st.ord.entry i).op := summable_of_norm_op hI.j9.sum_ord
  have hgn : Summable fun q => ‖(Z.st.pend.entry q).op‖ := hI.j9.sum_pend
  have hStay : Summable fun q : g.Stay => ‖(Z.st.pend.entry q.1).op‖ := hgn.subtype _
  have hRel : Summable fun q : g.Rel => ‖(Z.st.pend.entry q.1).op‖ := hgn.subtype _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (j | τ)
    · exact hI.j9.diag j.1
    · exact hs.diag τ
  · have key : Summable (Sum.elim (fun i : Z.st.ord.idx => ‖(Z.st.ord.entry i).op‖)
        (fun q : g.Rel => ‖(Z.st.pend.entry q.1).op‖)) :=
      Summable.sum _ hI.j9.sum_ord hRel
    refine key.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    rintro (i | q)
    · exact norm_unitary_conj g.Tall _
    · exact norm_unitary_conj g.Tall _
  · exact hStay.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun q => norm_unitary_conj g.Tall _)
  · have hW : g.outSt.work (boxHam P.γ ω o L) =
        (g.Tall : Op L) * Z.st.work (boxHam P.γ ω o L) * star (g.Tall : Op L) :=
      g.toStrongData.out_work hI.j1 hs _
    have hrep : Z.st.work (boxHam P.γ ω o L) = Z.st.D + ∑' i, (Z.st.ord.entry i).op +
        ∑' q, (Z.st.pend.entry q).op := hI.j9.replay
    have hDs : Z.st.D = (∑ j : {j // g.asgA j = none}, (Z.st.atom j.1).op) +
        ∑ τ, ∑ j ∈ univ.filter (fun j => g.asgA j = some τ), (Z.st.atom j).op :=
      g.toStrongData.D_split
    rw [hW, hrep]
    set T : Op L := (g.Tall : Op L) with hTdef
    set f : Z.st.pend.idx → Op L := fun q => (Z.st.pend.entry q).op with hfdef
    let Sy : Z.st.pend.idx → Op L := fun q => if g.asgQ q = none ∧ g.rel q = false then f q else 0
    let Rl : Z.st.pend.idx → Op L := fun q => if g.asgQ q = none ∧ g.rel q = true then f q else 0
    let Ay : g.tIdx → Z.st.pend.idx → Op L := fun τ q => if g.asgQ q = some τ then f q else 0
    have hgn' : Summable fun q => ‖f q‖ := hgn
    have hSy : Summable Sy := by convert summable_ite_op (f := f) hgn' (fun q => g.asgQ q = none ∧ g.rel q = false)
    have hRl : Summable Rl := by convert summable_ite_op (f := f) hgn' (fun q => g.asgQ q = none ∧ g.rel q = true)
    have hAy : ∀ τ ∈ (univ : Finset g.tIdx), Summable (Ay τ) :=
      fun τ _ => by convert summable_ite_op (f := f) hgn' (fun q => g.asgQ q = some τ)
    have hsplit : ∀ q, f q = Sy q + Rl q + ∑ τ, Ay τ q := by
      intro q
      cases hq : g.asgQ q with
      | some τ0 =>
        have : (∑ τ, Ay τ q) = f q := by
          simp only [Ay, hq, Option.some.injEq]
          rw [Finset.sum_ite_eq]; simp
        simp [Sy, Rl, hq, this]
      | none =>
        cases hr : g.rel q <;> simp [Sy, Rl, Ay, hq, hr]
    have hAs : Summable fun q => ∑ τ, Ay τ q := summable_sum hAy
    have hT1 : ∑' q, f q = ∑' q, Sy q + ∑' q, Rl q + ∑ τ, ∑' q, Ay τ q := by
      rw [tsum_congr hsplit, (hSy.add hRl).tsum_add hAs, hSy.tsum_add hRl,
        Summable.tsum_finsetSum hAy]
    have eS : ∑' q : g.Stay, f q.1 = ∑' q, Sy q :=
      (_root_.tsum_subtype {q | g.asgQ q = none ∧ g.rel q = false} f).trans
        (tsum_congr fun q => by
          unfold Sy; by_cases h : g.asgQ q = none ∧ g.rel q = false <;> simp [h, Set.indicator])
    have eR : ∑' q : g.Rel, f q.1 = ∑' q, Rl q :=
      (_root_.tsum_subtype {q | g.asgQ q = none ∧ g.rel q = true} f).trans
        (tsum_congr fun q => by
          unfold Rl; by_cases h : g.asgQ q = none ∧ g.rel q = true <;> simp [h, Set.indicator])
    have hD' : g.outSt.D = (∑ j : {j // g.asgA j = none}, (Z.st.atom j.1).op) +
        ∑ τ, g.Ftab τ := by
      unfold State.D
      exact Fintype.sum_sum_type _
    have hO : ∑' i, (g.outSt.ord.entry i).op =
        T * (∑' i, (Z.st.ord.entry i).op) * star T + T * (∑' q, Rl q) * star T := by
      have h1 : Summable fun i : Z.st.ord.idx => (g.outSt.ord.entry (Sum.inl i)).op :=
        summable_of_norm_op (hI.j9.sum_ord.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun i => norm_unitary_conj g.Tall _))
      have h2 : Summable fun q : g.Rel => (g.outSt.ord.entry (Sum.inr q)).op :=
        summable_of_norm_op (hRel.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun q => norm_unitary_conj g.Tall _))
      refine (Summable.tsum_sum (f := fun i : Z.st.ord.idx ⊕ g.Rel => (g.outSt.ord.entry i).op)
        h1 h2).trans ?_
      have e1 : ∑' i : Z.st.ord.idx, (g.outSt.ord.entry (Sum.inl i)).op =
          T * (∑' i, (Z.st.ord.entry i).op) * star T := tsum_conj g.Tall hf
      have e2 : ∑' q : g.Rel, (g.outSt.ord.entry (Sum.inr q)).op =
          T * (∑' q : g.Rel, f q.1) * star T :=
        tsum_conj g.Tall (summable_of_norm_op hRel)
      rw [e1, e2, eR]
    have hQ : ∑' q, (g.outSt.pend.entry q).op = T * (∑' q, Sy q) * star T := by
      rw [← eS]
      exact tsum_conj g.Tall (summable_of_norm_op hStay)
    have hDun : ∑ j : {j // g.asgA j = none},
        T * (Z.st.atom j.1).op * star T = ∑ j : {j // g.asgA j = none}, (Z.st.atom j.1).op :=
      Finset.sum_congr rfl fun j _ => conj_of_commute g.Tall (hs.comm j.1 j.2)
    have hF : ∀ τ, g.Ftab τ = (∑ i ∈ univ.filter (fun j => g.asgA j = some τ),
        T * (Z.st.atom i).op * star T) + T * (∑' q, Ay τ q) * star T := by
      intro τ
      unfold StrongData.Ftab StrongData.Atab
      simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      rfl
    rw [hDs, hT1, hD', hO, hQ]
    simp only [hF, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    rw [hDun]
    abel

end T1S

end PX.PW
