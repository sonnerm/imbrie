import imbrie.QCTab
import imbrie.I1OpStep
import imbrie.QUO2aRun

/-! # QCDesc · the descendants of a pending record (task T2): how a pending record enters the post-state

All statements here are definitional (`rfl` or a case split), for the completed pass `FC.cpassC` and the
provider step `QUO2aRun.outR (stepDataT P Z R' bs t) cn` (any rotations, any table modes).

**The pass** (`FC.wstateZ`, `FC.pendWZ`, `FC.passOrigZ`). The pending ledger of the output is
`(old ⊕ (residuals ⊕ R-words ⊕ Q-words)) ⊕ Z-words` (`pass_pend_cases`):
* (iv-a) an old pending record is kept VERBATIM, same origin (`pass_old`, `pass_old_orig`);
* (iv-b) the residual `R_i` of a selected ordinary record `i` (`pass_res`): grade = the grade of `i`, in
  `[a_k, b_k)` (`res_grade_bounds`): the creation grade of a pending record;
* (iv-c) a Q-word of a pending record `q` (nested commutators of `q.op` with accepted shells): a PENDING
  record with the origin of `q` and grade `p_q + Σ shell grades ≥ p_q` (`pass_qword`, `pass_qword_grade`,
  `pass_qword_grade_ge`, `pass_qword_orig`);
* the ATOMS of the output are the old atoms verbatim and the promoted diagonal parts of selected short
  ORDINARY records (`pass_atom_old`, `pass_atom_new`, `pass_atom_cases`): no pending record enters an atom
  or an ordinary record in a pass.

**The step.** For a pending record `q` of `Z` exactly one of (`step_trichotomy`):
* (i) it STAYS: pending in the output, operator `Tall q Tall*`, same grade, same origin (`stay_op`,
  `stay_grade`, `stay_orig`);
* (ii) it is ASSIGNED to a birth `τ` (`asgQ_some_spec`: grade `< b_K`, live origin, `I_o ⊆ clip L C_τ`): its
  operator is a summand of `Atab τ` (the definition `PX.StrongData.Atab`: the assigned atoms plus the
  assigned pending records), and `Atab τ` is read only by the new table of `τ`
  (`out_atom_new_canon`: `canonTab (clip L B_τ) (Atab τ)`; `out_atom_new_own`: `Tall (Atab τ) Tall*`);
* (iii) it is RELEASED: an ORDINARY record of the output, operator `Tall q Tall*`, same grade, and that grade
  is `≥ b_K` (`rel_op`, `rel_grade`, `rel_grade_ge`).
The atoms of the output are the unassigned old atoms, operator verbatim, and the new tables
(`out_atom_cases`, `out_atom_old`).
**Consequence**: a pending record enters an ATOM of a later state only as a summand of `Atab τ` of a birth
`τ` it (or one of its Q-words) is assigned to, hence with `I_o ⊆ clip L C_τ`; or after a release, as an
ordinary record of grade `≥ b_K` (which the pass may later promote).

**What `Ψ` reads.** `QCTab.psi_eq_rest`: `Ψ = Σ_{j ≠ j₀} (Re (atom_j)_{uu} − Re (atom_j)_{vv})`.
* `blind_of_supported`: an atom whose operator is supported on a set on which the two labels agree has equal
  diagonal entries at the two labels (`CrowdedRun.diagonal_reads`): it contributes `0`.
* `OtherTablesBlind X u v j₀` (NAMED CLAIM of the descendants route): every table atom other than `j₀` has
  equal diagonal entries at `u` and `v`. `rest_eq_nontable`: under it the sum over the other atoms is the sum
  over the other atoms that are NOT tables (bare and positive atoms).
  `otherTablesBlind_of_supp`: it holds when every other table is supported on a set on which `u = v`.
See the report for when the claim holds (the closure test of the history) and for the case where it fails
(a later birth whose guard covers the changed sites without absorbing the core).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QCDesc
open I1OpStep QUO2aRun QCTab

variable {L : ℕ}

/-! ## 1. The pass -/

section Pass
variable (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)

/-- (iv-a) An old pending record is kept verbatim. -/
theorem pass_old (q : Y.st.pend.idx) :
    (PX.FC.cpassC P Y π lng).st.pend.entry (.inl (.inl q)) = Y.st.pend.entry q := rfl

/-- (iv-a) … with its origin. -/
theorem pass_old_orig (q : Y.st.pend.idx) :
    (PX.FC.cpassC P Y π lng).orig (.inl (.inl q)) = .inl (Y.orig q) := rfl

/-- (iv-b) The residual of a selected ordinary record. -/
theorem pass_res (i : {i // i ∈ Weak.sel P Y.st}) :
    (PX.FC.cpassC P Y π lng).st.pend.entry (.inl (.inr (.inl i))) = PX.FC.rRec P Y.st π lng i := rfl

/-- (iv-b) Its grade is the grade of the selected record. -/
theorem pass_res_grade (i : {i // i ∈ Weak.sel P Y.st}) :
    ((PX.FC.cpassC P Y π lng).st.pend.entry (.inl (.inr (.inl i)))).grade =
      (Y.st.ord.entry i.1).grade := rfl

/-- A selected record has grade in `[a_k, b_k)`: the creation grade of a residual. -/
theorem res_grade_bounds (i : {i // i ∈ Weak.sel P Y.st}) :
    P.a Y.st.k ≤ (Y.st.ord.entry i.1).grade ∧ (Y.st.ord.entry i.1).grade < P.b Y.st.k := by
  have hi := i.2
  unfold Weak.sel at hi
  by_cases hf : (Weak.selSet P Y.st).Finite
  · simp only [hf, ↓reduceDIte, Set.Finite.mem_toFinset] at hi
    exact hi
  · simp only [hf, ↓reduceDIte, Finset.notMem_empty] at hi

/-- (iv-c) A Q-word of a pending record `q` is a pending record of the output. -/
theorem pass_qword (w : PX.FC.QWord P Y.st π lng) :
    (PX.FC.cpassC P Y π lng).st.pend.entry (.inl (.inr (.inr (.inr w)))) =
      PX.FC.qRec P Y.st π lng w := rfl

/-- (iv-c) Its grade: the grade of `q` plus the grades of the shells. -/
theorem pass_qword_grade (w : PX.FC.QWord P Y.st π lng) :
    ((PX.FC.cpassC P Y π lng).st.pend.entry (.inl (.inr (.inr (.inr w))))).grade =
      (Y.st.pend.entry w.2.1.1).grade +
        ∑ i, Weak.tGrade P Y.st (w.2.1.2 i).1.1 (w.2.1.2 i).1.2 := rfl

/-- (iv-c) … at least the grade of `q`. -/
theorem pass_qword_grade_ge (w : PX.FC.QWord P Y.st π lng) :
    (Y.st.pend.entry w.2.1.1).grade ≤
      ((PX.FC.cpassC P Y π lng).st.pend.entry (.inl (.inr (.inr (.inr w))))).grade := by
  rw [pass_qword_grade]
  exact Nat.le_add_right _ _

/-- (iv-c) … and the origin of `q`. -/
theorem pass_qword_orig (w : PX.FC.QWord P Y.st π lng) :
    (PX.FC.cpassC P Y π lng).orig (.inl (.inr (.inr (.inr w)))) = .inl (Y.orig w.2.1.1) := rfl

/-- **The pending ledger of the pass output, by cases.** -/
theorem pass_pend_cases (x : (PX.FC.cpassC P Y π lng).st.pend.idx) :
    (∃ q : Y.st.pend.idx, x = .inl (.inl q)) ∨
    (∃ i : {i // i ∈ Weak.sel P Y.st}, x = .inl (.inr (.inl i))) ∨
    (∃ w : PX.FC.RWord P Y.st π lng, x = .inl (.inr (.inr (.inl w)))) ∨
    (∃ w : PX.FC.QWord P Y.st π lng, x = .inl (.inr (.inr (.inr w)))) ∨
    ∃ z : PX.FC.ZWord P Y.st π lng, x = .inr z := by
  rcases x with (q | i | w | w) | z
  · exact Or.inl ⟨q, rfl⟩
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨w, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨z, rfl⟩)))

/-- An old atom is kept verbatim by the pass. -/
theorem pass_atom_old (j : Y.st.aIdx) :
    (PX.FC.cpassC P Y π lng).st.atom (.inl j) = Y.st.atom j := rfl

/-- A new atom of the pass is the promoted diagonal part of a selected short ORDINARY record. -/
theorem pass_atom_new (i : {i // i ∈ PX.FC.short P Y.st π lng}) :
    (PX.FC.cpassC P Y π lng).st.atom (.inr i) = I1WPass.promote Y.st π i.1 := rfl

/-- **The atoms of the pass output, by cases**: no pending record enters an atom in a pass. -/
theorem pass_atom_cases (a : (PX.FC.cpassC P Y π lng).st.aIdx) :
    (∃ j : Y.st.aIdx, a = .inl j) ∨ ∃ i : {i // i ∈ PX.FC.short P Y.st π lng}, a = .inr i := by
  rcases a with j | i
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

end Pass

/-! ## 2. The step -/

section Step
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
  (t : Fin bs.length → unitaryGroup (Config L) ℂ)

/-- **The three fates of a pending record in a step.** -/
theorem step_trichotomy (q : Z.st.pend.idx) :
    (∃ τ, (stepDataT P Z R' bs t).asgQ q = some τ) ∨
    ((stepDataT P Z R' bs t).asgQ q = none ∧ (stepDataT P Z R' bs t).rel q = false) ∨
    ((stepDataT P Z R' bs t).asgQ q = none ∧ (stepDataT P Z R' bs t).rel q = true) := by
  cases ha : (stepDataT P Z R' bs t).asgQ q with
  | some τ => exact Or.inl ⟨τ, rfl⟩
  | none =>
    cases hr : (stepDataT P Z R' bs t).rel q with
    | false => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | true => exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- (ii) An assigned record has grade `< b_K`, a live origin, and `I_o ⊆ clip L C_τ`. -/
theorem asgQ_some_spec {q : Z.st.pend.idx} {τ : TIx L bs}
    (h : (stepDataT P Z R' bs t).asgQ q = some τ) : AsgPend P Z (tC τ) q := by
  have h' : (if hex : ∃ τ : TIx L bs, AsgPend P Z (tC τ) q then some (Classical.choose hex)
      else none) = some τ := h
  by_cases hex : ∃ τ : TIx L bs, AsgPend P Z (tC τ) q
  · simp only [hex, ↓reduceDIte, Option.some.injEq] at h'
    rw [← h']
    exact Classical.choose_spec hex
  · simp only [hex, ↓reduceDIte] at h'
    exact absurd h' (by simp)

section Out
variable (cn : (stepDataT P Z R' bs t).tIdx → Bool)

/-- (i) A staying record is conjugated by `Tall`. -/
theorem stay_op (q : Z.st.pend.idx) (ha : (stepDataT P Z R' bs t).asgQ q = none)
    (hr : (stepDataT P Z R' bs t).rel q = false) :
    ((outR (stepDataT P Z R' bs t) cn).st.pend.entry ⟨q, ha, hr⟩).op =
      ((stepDataT P Z R' bs t).Tall : Op L) * (Z.st.pend.entry q).op *
        star ((stepDataT P Z R' bs t).Tall : Op L) := rfl

/-- (i) … with the same grade. -/
theorem stay_grade (q : Z.st.pend.idx) (ha : (stepDataT P Z R' bs t).asgQ q = none)
    (hr : (stepDataT P Z R' bs t).rel q = false) :
    ((outR (stepDataT P Z R' bs t) cn).st.pend.entry ⟨q, ha, hr⟩).grade =
      (Z.st.pend.entry q).grade := rfl

/-- (i) … and the same origin. -/
theorem stay_orig (q : Z.st.pend.idx) (ha : (stepDataT P Z R' bs t).asgQ q = none)
    (hr : (stepDataT P Z R' bs t).rel q = false) :
    (outR (stepDataT P Z R' bs t) cn).orig ⟨q, ha, hr⟩ = Z.orig q := rfl

/-- (iii) A released record is an ordinary record of the output, conjugated by `Tall`. -/
theorem rel_op (q : Z.st.pend.idx) (ha : (stepDataT P Z R' bs t).asgQ q = none)
    (hr : (stepDataT P Z R' bs t).rel q = true) :
    ((outR (stepDataT P Z R' bs t) cn).st.ord.entry (.inr ⟨q, ha, hr⟩)).op =
      ((stepDataT P Z R' bs t).Tall : Op L) * (Z.st.pend.entry q).op *
        star ((stepDataT P Z R' bs t).Tall : Op L) := rfl

/-- (iii) … with the same grade. -/
theorem rel_grade (q : Z.st.pend.idx) (ha : (stepDataT P Z R' bs t).asgQ q = none)
    (hr : (stepDataT P Z R' bs t).rel q = true) :
    ((outR (stepDataT P Z R' bs t) cn).st.ord.entry (.inr ⟨q, ha, hr⟩)).grade =
      (Z.st.pend.entry q).grade := rfl

/-- **The atoms of the step output, by cases.** -/
theorem out_atom_cases (a : (outR (stepDataT P Z R' bs t) cn).st.aIdx) :
    (∃ j : {j // (stepDataT P Z R' bs t).asgA j = none}, a = .inl j) ∨
      ∃ τ : (stepDataT P Z R' bs t).tIdx, a = .inr τ := by
  rcases a with j | τ
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr ⟨τ, rfl⟩

/-- An unassigned old atom keeps its operator (it is only rebooked). -/
theorem out_atom_old (j : {j // (stepDataT P Z R' bs t).asgA j = none}) :
    ((outR (stepDataT P Z R' bs t) cn).st.atom (.inl j)).op = (Z.st.atom j.1).op := rfl

/-- A new table written canonically: `canonTab (clip L B_τ) (Atab τ)`. -/
theorem out_atom_new_canon (τ : (stepDataT P Z R' bs t).tIdx) (h : cn τ = true) :
    ((outR (stepDataT P Z R' bs t) cn).st.atom (.inr τ)).op =
      canonTab (clip L (tB τ)) ((stepDataT P Z R' bs t).Atab τ) :=
  outAtom_canon P Z R' bs t cn τ h

/-- A new table written by the run: `Tall (Atab τ) Tall*`. -/
theorem out_atom_new_own (τ : (stepDataT P Z R' bs t).tIdx) (h : cn τ = false) :
    ((outR (stepDataT P Z R' bs t) cn).st.atom (.inr τ)).op =
      ((stepDataT P Z R' bs t).Tall : Op L) * (stepDataT P Z R' bs t).Atab τ *
        star ((stepDataT P Z R' bs t).Tall : Op L) := by
  show (cond (cn τ)
      (⟨canonTab ((stepDataT P Z R' bs t).tCore τ) ((stepDataT P Z R' bs t).Atab τ),
        .table ((stepDataT P Z R' bs t).tCore τ) ((stepDataT P Z R' bs t).rho τ),
        {(stepDataT P Z R' bs t).tCell τ}⟩ : Atom L (stepDataT P Z R' bs t).part.n)
      ((stepDataT P Z R' bs t).toStrongData.out.atom (.inr τ))).op = _
  rw [h]
  rfl

end Out

/-- (iii) A released record has grade `≥ b_K`. -/
theorem rel_grade_ge {q : Z.st.pend.idx} (hr : (stepDataT P Z R' bs t).rel q = true) :
    P.b Z.st.k ≤ (Z.st.pend.entry q).grade := by
  have hr' : (decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) && sRet Z bs (Z.orig q)) = true := hr
  rw [Bool.and_eq_true, decide_eq_true_eq] at hr'
  exact hr'.1

end Step

/-! ## 3. What `Ψ` reads -/

section Reads
variable {X : State L}

/-- **An atom supported where the two labels agree is blind to them**: equal diagonal entries. -/
theorem blind_of_supported {A : Op L} {S : Finset (Fin L)} (hS : MFI.SupportedOn S A)
    {u v : Config L} (h : ∀ x ∈ S, u x = v x) : (A u u).re = (A v v).re := by
  rw [CrowdedRun.diagonal_reads hS u v h]

/-- **THE NAMED CLAIM of the descendants route**: every table atom other than `j₀` (the core's table) has
equal diagonal entries at the two labels. -/
def OtherTablesBlind (X : State L) (u v : Config L) (j₀ : X.aIdx) : Prop :=
  ∀ j, j ≠ j₀ → (X.atom j).IsTable → ((X.atom j).op u u).re = ((X.atom j).op v v).re

/-- It holds when every other table is supported on a set on which the two labels agree. -/
theorem otherTablesBlind_of_supp {u v : Config L} {j₀ : X.aIdx}
    (h : ∀ j, j ≠ j₀ → (X.atom j).IsTable →
      ∃ S : Finset (Fin L), MFI.SupportedOn S (X.atom j).op ∧ ∀ x ∈ S, u x = v x) :
    OtherTablesBlind X u v j₀ := by
  intro j hj ht
  obtain ⟨S, hS, hx⟩ := h j hj ht
  exact blind_of_supported hS hx

/-- **Under the claim, the sum over the other atoms (`QCTab.psi_eq_rest`) is the sum over the other atoms
that are not tables.** -/
theorem rest_eq_nontable {u v : Config L} {j₀ : X.aIdx} (h : OtherTablesBlind X u v j₀) :
    ∑ j ∈ Finset.univ.erase j₀, (((X.atom j).op u u).re - ((X.atom j).op v v).re) =
      ∑ j ∈ (Finset.univ.erase j₀).filter (fun j => ¬ (X.atom j).IsTable),
        (((X.atom j).op u u).re - ((X.atom j).op v v).re) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases ht : (X.atom j).IsTable
  · simp only [ht, not_true_eq_false, ↓reduceIte, h j (Finset.ne_of_mem_erase hj) ht, sub_self]
  · simp only [ht, not_false_eq_true, ↓reduceIte]

end Reads

end QCDesc
