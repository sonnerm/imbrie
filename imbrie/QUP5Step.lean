import imbrie.QUO2aRun
import imbrie.QUP5Alg
import imbrie.I1OpStep

/-! # QUP5Step · P5: how the frozen rotations enter ONE step of the provider run (the frame injection)

Round of 2026-12-07 21:00, row `QUP5`. Log: `QU_P5_log.md`.

At a fixed intermediate state `Z` (the state after the completed pass, which does not read the birth
rotations of the clock), the step `QUO2aRun.outR (stepDataT P Z R' bs t) cn` of QUO2a's copy depends on
the rotations `t` only through the product `Tall` of the cell rotations:
* **`tall_sub_le`**: `‖Tall(t) − Tall(t')‖ ≤ Σ_i ‖t i − t' i‖` (one cell per birth of the clock);
* **`ord_inl_sub_le`**: every carried ordinary record moves by `≤ 2 ‖g‖ ‖Tall(t) − Tall(t')‖`;
* `atom_inl_eq`, `atom_inr_canon`, `atom_inr_run`, **`D_sub_le`**: the reference moves ONLY through the
  tables written in the run's mode (`cn τ = false`), by `≤ Σ_{τ, cn τ = false} 2 ‖A_τ‖ ‖Tall(t) − Tall(t')‖`;
  unassigned atoms and canonical tables do not move.
So the frame injection of a birth at its clock is `2 ×` the mass of the items its rotation conjugates
(records; and in the run's-tables route also the tables of that clock, the birth's own table included,
`‖A_b‖` of the order of its spread after centring); in route B (canonical tables on the tested births) the
own table does not enter. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset Matrix

namespace QUP5

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep QUO2aRun

variable {L : ℕ}

section Step
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)

/-- The product of the cell rotations of the step datum, as a matrix. -/
theorem tall_val (t : Fin bs.length → unitaryGroup (Config L) ℂ) :
    ((stepDataT P Z R' bs t).Tall : Op L) =
      (List.ofFn fun j : Fin (sPart L R').n => ((stepStrongT P Z R' bs t).T j : Op L)).prod := by
  show ((BHComponents.gates ((sPart L R').parts (stepStrongT P Z R' bs t).T) :
    unitaryGroup (Config L) ℂ) : Op L) = _
  unfold BHComponents.gates PX.Partition.parts
  rw [List.map_ofFn, Submonoid.coe_list_prod, List.map_ofFn]
  rfl

/-- One cell rotation moves by at most the rotations of the births whose cell it is. -/
theorem cellT_sub_le (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (c' : Fin (sPart L R').n) :
    ‖((stepStrongT P Z R' bs t).T c' : Op L) - ((stepStrongT P Z R' bs t').T c' : Op L)‖ ≤
      ∑ τ ∈ (univ : Finset (TIx L bs)).filter (fun τ => sCell R' bs τ = c'),
        ‖(t τ.1 : Op L) - (t' τ.1 : Op L)‖ := by
  show ‖((if h : ∃ τ : TIx L bs, sCell R' bs τ = c' then t (Classical.choose h).1 else 1 :
      unitaryGroup (Config L) ℂ) : Op L) -
    ((if h : ∃ τ : TIx L bs, sCell R' bs τ = c' then t' (Classical.choose h).1 else 1 :
      unitaryGroup (Config L) ℂ) : Op L)‖ ≤ _
  split_ifs with h
  · exact Finset.single_le_sum (f := fun τ : TIx L bs => ‖(t τ.1 : Op L) - (t' τ.1 : Op L)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_filter.2 ⟨Finset.mem_univ _, Classical.choose_spec h⟩)
  · rw [sub_self, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- **The product of the cell rotations moves by at most the sum of the birth rotations' motions.** -/
theorem tall_sub_le (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) :
    ‖((stepDataT P Z R' bs t).Tall : Op L) - ((stepDataT P Z R' bs t').Tall : Op L)‖ ≤
      ∑ i, ‖(t i : Op L) - (t' i : Op L)‖ := by
  rw [tall_val, tall_val]
  refine (norm_ofFn_prod_sub_le _ _ (fun j => norm_le_one_of_unitary (Subtype.prop _))
    (fun j => norm_le_one_of_unitary (Subtype.prop _))).trans ?_
  refine (Finset.sum_le_sum fun c' _ => cellT_sub_le P Z R' bs t t' c').trans ?_
  rw [Finset.sum_fiberwise (univ : Finset (TIx L bs)) (sCell R' bs)
    (fun τ : TIx L bs => ‖(t τ.1 : Op L) - (t' τ.1 : Op L)‖)]
  rw [← Finset.sum_subtype (p := fun i : Fin bs.length => (clip L (bs.get i).2.1).Nonempty)
    (univ.filter fun i : Fin bs.length => (clip L (bs.get i).2.1).Nonempty)
    (fun i => by simp) (fun i => ‖(t i : Op L) - (t' i : Op L)‖)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => norm_nonneg _)

/-- **A carried ordinary record moves by at most `2 ‖g‖ ‖ΔTall‖`.** -/
theorem ord_inl_sub_le (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : TIx L bs → Bool) (i : Z.st.ord.idx) :
    ‖((outStR (stepDataT P Z R' bs t) cn).ord.entry (Sum.inl i)).op -
        ((outStR (stepDataT P Z R' bs t') cn).ord.entry (Sum.inl i)).op‖ ≤
      2 * ‖(Z.st.ord.entry i).op‖ *
        ‖((stepDataT P Z R' bs t).Tall : Op L) - ((stepDataT P Z R' bs t').Tall : Op L)‖ :=
  norm_conj_sub_le _ (norm_le_one_of_unitary (Subtype.prop _))
    (norm_le_one_of_unitary (Subtype.prop _))

/-- Unassigned atoms do not move. -/
theorem atom_inl_eq (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    (j : {j // (stepDataT P Z R' bs t).asgA j = none}) :
    (outAtom (stepDataT P Z R' bs t) cn (Sum.inl j)).op =
      (outAtom (stepDataT P Z R' bs t') cn (Sum.inl j)).op := rfl

/-- Tables written canonically do not move. -/
theorem atom_inr_canon (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    (τ : TIx L bs) (h : cn τ = true) :
    (outAtom (stepDataT P Z R' bs t) cn (Sum.inr τ)).op =
      (outAtom (stepDataT P Z R' bs t') cn (Sum.inr τ)).op := by
  have h1 : (stepDataT P Z R' bs t).tCore τ = (stepDataT P Z R' bs t').tCore τ := rfl
  have h2 : (stepDataT P Z R' bs t).Atab τ = (stepDataT P Z R' bs t').Atab τ := by
    unfold PX.StrongData.Atab
    rfl
  simp only [outAtom, h, h1, h2]
  show canonTab ((stepDataT P Z R' bs t').tCore τ) ((stepDataT P Z R' bs t').Atab τ) =
    canonTab ((stepDataT P Z R' bs t').tCore τ) ((stepDataT P Z R' bs t').Atab τ)
  rfl

/-- Tables written in the run's mode move by at most `2 ‖A_τ‖ ‖ΔTall‖`. -/
theorem atom_inr_run (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    (τ : TIx L bs) (h : cn τ = false) :
    ‖(outAtom (stepDataT P Z R' bs t) cn (Sum.inr τ)).op -
        (outAtom (stepDataT P Z R' bs t') cn (Sum.inr τ)).op‖ ≤
      2 * ‖(stepDataT P Z R' bs t).Atab τ‖ *
        ‖((stepDataT P Z R' bs t).Tall : Op L) - ((stepDataT P Z R' bs t').Tall : Op L)‖ := by
  simp only [outAtom, h]
  exact norm_conj_sub_le ((stepDataT P Z R' bs t).Atab τ) (norm_le_one_of_unitary (Subtype.prop _))
    (norm_le_one_of_unitary (Subtype.prop _))

/-- **The reference of the step moves only through the tables written in the run's mode**: unassigned
atoms and canonical tables contribute `0`, a table in the run's mode `2 ‖A_τ‖ ‖ΔTall‖` (sum over the
atoms of the output state). -/
theorem D_sub_le (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool) :
    ‖(outStR (stepDataT P Z R' bs t) cn).D - (outStR (stepDataT P Z R' bs t') cn).D‖ ≤
      ∑ a : (outStR (stepDataT P Z R' bs t) cn).aIdx,
        Sum.elim (fun _ => (0 : ℝ))
          (fun τ : TIx L bs => if cn τ then 0 else 2 * ‖(stepDataT P Z R' bs t).Atab τ‖) a *
          ‖((stepDataT P Z R' bs t).Tall : Op L) - ((stepDataT P Z R' bs t').Tall : Op L)‖ := by
  have e : (outStR (stepDataT P Z R' bs t') cn).D =
      ∑ a : (outStR (stepDataT P Z R' bs t) cn).aIdx,
        ((outStR (stepDataT P Z R' bs t') cn).atom a).op := rfl
  rw [e]
  unfold PX.State.D
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rcases a with j | τ
  · show ‖(outAtom (stepDataT P Z R' bs t) cn (Sum.inl j)).op -
        (outAtom (stepDataT P Z R' bs t') cn (Sum.inl j)).op‖ ≤ 0 * _
    rw [atom_inl_eq P Z R' bs t t' cn j, sub_self, norm_zero, zero_mul]
  · show ‖(outAtom (stepDataT P Z R' bs t) cn (Sum.inr τ)).op -
        (outAtom (stepDataT P Z R' bs t') cn (Sum.inr τ)).op‖ ≤
      (if cn τ then 0 else 2 * ‖(stepDataT P Z R' bs t).Atab τ‖) * _
    cases h : cn τ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact atom_inr_run P Z R' bs t t' cn τ h
    · rw [atom_inr_canon P Z R' bs t t' cn τ h, sub_self, norm_zero]
      simp

end Step

end QUP5
