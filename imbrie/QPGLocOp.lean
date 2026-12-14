import imbrie.I1RPVal
import imbrie.I1RLDefs
import imbrie.I1WRun
import imbrie.I1RLStep

/-! # QPGLocOp · package GLOC: the birth matrix is local in values

Round QA, package **GLOC**; log `QP_GLOC_log.md`.

The gate of a birth `(C, B, S)` reads the birth matrix `K_B = birthOp P Z C B` only (through the
spectra `I1WRun.lam` of its slices) and box geometry. Here: **two states with the same names and
the same values inside `K` (`LocIso K Z Z'` and `ValAgree`, the conclusion shape of Lemma RL (iv)
in `I1RPVal`/`QLStep`/`QPRLCov`) have the same birth matrix at `(C, B)`, as soon as every item
assigned to `(C, B)` (with a nonzero operator, for pending records) lies in `K` on both sides**
(`birthOp_eq`). Hence equal spectra (`lam_eq`). No eigenvector choice enters: `lam` is a function
of the matrix (Mathlib's ordered eigenvalues).

Nothing about runs here; see `QPGLocRun.lean` for the two consumers. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPGLoc

open MBL PX PX.PW PX.RS I1RLDefs I1RPVal

variable {L : ℕ}

/-- **The items assigned to `(C, B)` lie in `K`**: every atom assigned to `B` has its support in
`K`, and every pending record assigned to `(C, B)` with a nonzero operator has its support in `K`
and a nonempty origin interval (i.e. it is a `PSub K`). Pure metadata, plus `op ≠ 0`. -/
structure AsgIn (P : Params) (K : Finset (Fin L)) (Z : GState L) (C B : PP.Iv) : Prop where
  atom : ∀ j, AsgAtom Z B j → aSupp Z j ⊆ K
  pend : ∀ q, AsgPend P Z C q → (Z.st.pend.entry q).op ≠ 0 →
    pSupp Z q ⊆ K ∧ (Z.ori q).I.Nonempty

/-- **Values-locality of two states at a birth `(C, B)`** (the conclusion shape of Lemma RL (iv),
`I1RPVal.ValAgree`): a set `K`, a name correspondence inside `K` with equal values, and the items
assigned to `(C, B)` inside `K` on both sides. -/
def BirthLoc (P P' : Params) (Z Z' : GState L) (C B : PP.Iv) : Prop :=
  ∃ (K : Finset (Fin L)) (e : LocIso K Z Z'), ValAgree e ∧ AsgIn P K Z C B ∧ AsgIn P' K Z' C B

section Eq
variable {P P' : Params} {K : Finset (Fin L)} {Z Z' : GState L} (e : LocIso K Z Z')

theorem aset_ea (j : ASub K Z) : I1RLStep.aset Z' (e.ea j).1 = I1RLStep.aset Z j.1 := by
  unfold I1RLStep.aset
  rw [e.ea_kind, e.ea_book]

theorem asgAtom_ea (B : PP.Iv) (j : ASub K Z) : AsgAtom Z' B (e.ea j).1 ↔ AsgAtom Z B j.1 := by
  rw [I1RLStep.asgAtom_iff, I1RLStep.asgAtom_iff, aset_ea e]

theorem asgPend_ep (hb : P'.b Z'.st.k = P.b Z.st.k) (C : PP.Iv) (q : PSub K Z) :
    AsgPend P' Z' C (e.ep q).1 ↔ AsgPend P Z C q.1 := by
  unfold AsgPend
  rw [e.ep_grade, e.live_ep, e.ori_ep, hb]

/-- The atom part of the birth matrix. -/
theorem atomSum_eq (hv : ValAgree e) {B : PP.Iv} (h : ∀ j, AsgAtom Z B j → aSupp Z j ⊆ K)
    (h' : ∀ j, AsgAtom Z' B j → aSupp Z' j ⊆ K) :
    (∑ j ∈ Finset.univ.filter (fun j => AsgAtom Z' B j), (Z'.st.atom j).op) =
      ∑ j ∈ Finset.univ.filter (fun j => AsgAtom Z B j), (Z.st.atom j).op := by
  symm
  refine Finset.sum_bij' (fun j hj => (e.ea ⟨j, h j (Finset.mem_filter.1 hj).2⟩).1)
    (fun j' hj' => (e.ea.symm ⟨j', h' j' (Finset.mem_filter.1 hj').2⟩).1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (asgAtom_ea e B _).2 (Finset.mem_filter.1 hj).2⟩
  · intro j' hj'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have := (asgAtom_ea e B (e.ea.symm ⟨j', h' j' (Finset.mem_filter.1 hj').2⟩)).1
    rw [Equiv.apply_symm_apply] at this
    exact this (Finset.mem_filter.1 hj').2
  · intro j hj
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  · intro j' hj'
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
  · intro j hj
    exact (hv.atom ⟨j, h j (Finset.mem_filter.1 hj).2⟩).symm

/-- The pending part of the birth matrix. -/
theorem pendSum_eq (hv : ValAgree e) (hb : P'.b Z'.st.k = P.b Z.st.k) {C : PP.Iv}
    (h : ∀ q, AsgPend P Z C q → (Z.st.pend.entry q).op ≠ 0 → pSupp Z q ⊆ K ∧ (Z.ori q).I.Nonempty)
    (h' : ∀ q, AsgPend P' Z' C q → (Z'.st.pend.entry q).op ≠ 0 →
      pSupp Z' q ⊆ K ∧ (Z'.ori q).I.Nonempty) :
    (∑' q, if AsgPend P' Z' C q then (Z'.st.pend.entry q).op else 0) =
      ∑' q, if AsgPend P Z C q then (Z.st.pend.entry q).op else 0 := by
  set f : Z.st.pend.idx → Op L := fun q => if AsgPend P Z C q then (Z.st.pend.entry q).op else 0
  set f' : Z'.st.pend.idx → Op L :=
    fun q => if AsgPend P' Z' C q then (Z'.st.pend.entry q).op else 0
  have hs : Function.support f ⊆ {q | AsgPend P Z C q ∧ (Z.st.pend.entry q).op ≠ 0} := by
    intro q hq
    simp only [Function.mem_support, f] at hq
    split_ifs at hq with ha
    · exact ⟨ha, hq⟩
    · exact absurd rfl hq
  have hs' : Function.support f' ⊆ {q | AsgPend P' Z' C q ∧ (Z'.st.pend.entry q).op ≠ 0} := by
    intro q hq
    simp only [Function.mem_support, f'] at hq
    split_ifs at hq with ha
    · exact ⟨ha, hq⟩
    · exact absurd rfl hq
  rw [← tsum_subtype_eq_of_support_subset hs, ← tsum_subtype_eq_of_support_subset hs']
  let E := restrictEquiv e.ep
    (U := fun q => AsgPend P Z C q ∧ (Z.st.pend.entry q).op ≠ 0)
    (U' := fun q => AsgPend P' Z' C q ∧ (Z'.st.pend.entry q).op ≠ 0)
    (fun q hq => h q hq.1 hq.2) (fun q hq => h' q hq.1 hq.2) (fun q => by
      rw [asgPend_ep e hb C q, hv.pend q])
  refine (Equiv.tsum_eq E (fun q => f' q.1)).symm.trans ?_
  refine tsum_congr fun q => ?_
  show f' (E q).1 = f q.1
  have hE : (E q).1 = (e.ep ⟨q.1, h q.1 q.2.1 q.2.2⟩).1 := restrictEquiv_apply _ _ _ _ q
  simp only [f, f', hE, asgPend_ep e hb C, hv.pend]

/-- **Equal birth matrices** from values-locality on a set holding the assigned items. -/
theorem birthOp_eq (hv : ValAgree e) (hb : P'.b Z'.st.k = P.b Z.st.k) {C B : PP.Iv}
    (h : AsgIn P K Z C B) (h' : AsgIn P' K Z' C B) : birthOp P' Z' C B = birthOp P Z C B := by
  unfold birthOp
  rw [atomSum_eq e hv h.atom h'.atom, pendSum_eq e hv hb h.pend h'.pend]

end Eq

/-- `b` at the same clock, from equal `a`. -/
theorem b_eq_of {P P' : Params} {Z Z' : GState L} (ha : P'.a = P.a) (hk : Z'.st.k = Z.st.k) :
    P'.b Z'.st.k = P.b Z.st.k := by
  unfold Params.b
  rw [ha, hk]

/-- **The spectra of the birth matrix agree** at a birth where the two states are values-local. -/
theorem lam_eq_of_birthLoc {P P' : Params} {Z Z' : GState L} {C B : PP.Iv} (ha : P'.a = P.a)
    (h : BirthLoc P P' Z Z' C B) (B' S' : Finset (Fin L)) :
    I1WRun.lam (birthOp P' Z' C B) B' S' = I1WRun.lam (birthOp P Z C B) B' S' := by
  obtain ⟨K, e, hv, hA, hA'⟩ := h
  rw [birthOp_eq e hv (b_eq_of ha e.k_eq) hA hA']

/-! ## Non-vacuity -/

/-- **`BirthLoc` holds for a state against itself** (`K = univ`, the identity correspondence) when
its assigned nonzero pending records have nonempty origin intervals (e.g. no pending record): the
hypothesis is satisfiable. -/
theorem birthLoc_refl (P : Params) (Z : GState L) (C B : PP.Iv)
    (hne : ∀ q, AsgPend P Z C q → (Z.st.pend.entry q).op ≠ 0 → (Z.ori q).I.Nonempty) :
    BirthLoc P P Z Z C B := by
  have hA : AsgIn P Finset.univ Z C B :=
    ⟨fun _ _ => Finset.subset_univ _, fun q ha hq => ⟨Finset.subset_univ _, hne q ha hq⟩⟩
  exact ⟨Finset.univ, LocIso.refl _ Z, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, hA, hA⟩

end QPGLoc
