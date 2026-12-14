import imbrie.I1H5Core
import imbrie.I1TStep
import imbrie.I1OpStep

/-!
# I1H5Frame: the frame invariant on the Lean state, through the pass and the birth step, and (H5)
(worker T9, H-1 and H-2 on the state)

Objects: the Lean frame `PX.State.S = ∏_c S_c` (`BHComponents.gates` of the cells and their gates), the
strong step `I1OpStep.opStep` (new gate of a cell `c'` = `T_{c'} · (old gates inside c')`, `T_{c'}` = the
rotation `sRot` of the birth whose cell is `c'`, else `1`), T3's frame facts (`I1VFrame.FA`, `BirthLoc`),
T3's `I1VCompose.S_out` (the frame after the step is `Tall · S`), T5's register clauses `I1TStep.ClockH`.
Log: `imbrie/I1H5_log.md`.

* **`FrameInv X R`** (H-1): `I1H5Core.FrameInvOp X.S R`: the frame is an ordered product of rotations,
  each unitary on its birth's guard, commuting with `Z_i` on `S ∖ B`, sitting inside a current core of
  `R` (or on a single site of the start), the younger to the left when two guards meet.
* Start: `frameInv_gatesOne` (every gate one, e.g. the prefix start `fstart`), `frameInv_single`
  (single-site cells with gates on them: T5's `StartH`).
* **`frameInv_opStep`** (H-1, the step): kept by `opStep` under `ClockH`, (F-a) at the state after the
  pass, (BL), the coarsening (S1) and "the new cell of a birth is its guard" (T5's `StepH` fields
  `toClockH`, `FA`, `loc`, `coarsen`, `cellS`; NOT `ctx`, NOT (BS)). The new factors are the rotations
  `T_B` of the births of the clock meeting `Λ`, one per new cell carrying a birth (`newFacs`,
  `Tall_eq_newFacs`).
* **`ctx_of_frameInv`** (H-2): at every birth `τ` of a clock with `ClockH`, the frame splits as T4's
  `CtxSplit (X.S) (B ∩ Λ) (S ∩ Λ)` — including the nested case (a current core in `S ∖ B`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1H5Frame

open MBL ImbrieModel PX PX.PW PX.RS I1OpStep I1H5Core I1TStep

variable {L : ℕ}

/-- **The invariant (H-1)**: the frame `S` of the state is an ordered product of rotations placed in
the register `R` (`I1H5Core.FrameInvOp`). -/
def FrameInv (X : PX.State L) (R : PP.Reg) : Prop := FrameInvOp (X.S : Op L) R

/-! ## The start -/

/-- **The start, gates one** (the prefix start `I1OpStart.fstart`): the empty product. -/
theorem frameInv_gatesOne (X : PX.State L) (R : PP.Reg) (h : ∀ c, X.gate c = 1) : FrameInv X R := by
  have hS : (X.S : Op L) = 1 := by
    rw [I1VCompose.S_eq_prod]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    rw [h c, OneMemClass.coe_one]
  show FrameInvOp (X.S : Op L) R
  rw [hS]
  exact frameInvOp_one R

/-- The one-point interval. -/
def pt (x : ℤ) : PP.Iv := ⟨x, x, le_rfl⟩

theorem clip_pt (i : Fin L) : clip L (pt (i.val : ℤ)) = {i} := by
  ext j
  rw [mem_clip, Finset.mem_singleton]
  simp only [pt]
  constructor
  · rintro ⟨h1, h2⟩
    apply Fin.ext
    omega
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

/-- **The start's gates as factors** (singleton cells, gates on their cells): the frame is the product of
the single-site gates, each a placed factor on its site, in an ordered list. -/
theorem start_single (X : PX.State L) (R : PP.Reg) (hA : I1VFrame.FA X)
    (hs : ∀ c, ∃ i, X.part.cell c = {i}) :
    ∃ l0 : List (Fac L), (X.S : Op L) = (l0.map Fac.U).prod ∧ ListOK R l0 ∧
      ∀ f ∈ l0, f.B = f.S ∧ f.S.lo = f.S.hi := by
  choose ι hι using hs
  refine ⟨(List.finRange X.part.n).map fun c =>
    (⟨(X.gate c : Op L), pt ((ι c).val : ℤ), pt ((ι c).val : ℤ)⟩ : Fac L), ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [I1VCompose.S_eq_prod, List.map_map]
    rfl
  · intro f hf
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hf
    refine ⟨⟨I1VCompose.isU_coe _, ?_, ?_, ?_, sub_refl _⟩, Or.inr ⟨rfl, rfl⟩⟩
    · show I1FTens.Loc (clip L (pt ((ι c).val : ℤ))) (X.gate c : Op L)
      rw [clip_pt, ← hι c]
      exact hA c
    · intro i hi
      simp only [Finset.sdiff_self, Finset.notMem_empty] at hi
    · show (clip L (pt ((ι c).val : ℤ))).Nonempty
      rw [clip_pt]
      exact Finset.singleton_nonempty _
  · unfold Ordered
    rw [List.pairwise_map]
    refine (List.nodup_finRange _).imp fun {a b} hab hm => absurd ?_ hm
    show Disjoint (clip L (pt ((ι a).val : ℤ))) (clip L (pt ((ι b).val : ℤ)))
    rw [clip_pt, clip_pt, ← hι a, ← hι b]
    exact X.part.cell_disjoint hab
  · intro f hf
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hf
    exact ⟨rfl, rfl⟩

/-- **The start, single-site cells** (T5's `StartH`: singleton cells, gates on their cells): the
product of the single-site gates, each a factor on its site. -/
theorem frameInv_single (X : PX.State L) (R : PP.Reg) (hA : I1VFrame.FA X)
    (hs : ∀ c, ∃ i, X.part.cell c = {i}) : FrameInv X R := by
  obtain ⟨l0, e, h1, -⟩ := start_single X R hA hs
  exact ⟨l0, e, h1.1, h1.2⟩

/-! ## The birth step -/

section Step
variable (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- The factor of a new cell: the rotation `T_B` of the birth whose cell it is (if any), with that
birth's core `B` and guard `S`. -/
def newFac (c' : Fin (sPart L R').n) : Option (Fac L) :=
  if h : ∃ τ : TIx L bs, sCell R' bs τ = c' then
    some ⟨(sRot P D Z (tC (Classical.choose h)) (tB (Classical.choose h)) : Op L),
      tB (Classical.choose h), I1VCompose.tS (Classical.choose h)⟩
  else none

/-- **The rotations of a step**, in cell order: one per new cell carrying a birth. -/
def newFacs : List (Fac L) := (List.finRange (sPart L R').n).filterMap (newFac P D Z R' bs)

theorem newFac_some {c' : Fin (sPart L R').n} {f : Fac L} (h : newFac P D Z R' bs c' = some f) :
    ∃ hex : (∃ τ : TIx L bs, sCell R' bs τ = c'),
      f = ⟨(sRot P D Z (tC (Classical.choose hex)) (tB (Classical.choose hex)) : Op L),
        tB (Classical.choose hex), I1VCompose.tS (Classical.choose hex)⟩ := by
  unfold newFac at h
  by_cases hex : ∃ τ : TIx L bs, sCell R' bs τ = c'
  · simp only [hex, ↓reduceDIte, Option.some.injEq] at h
    exact ⟨hex, h.symm⟩
  · simp only [hex, ↓reduceDIte, reduceCtorEq] at h

theorem Tall_eq_prod {I : PX.Inter L} (s : PX.StrongData I) :
    (s.Tall : Op L) = ((List.finRange s.part.n).map fun c' => (s.T c' : Op L)).prod := by
  show (BHComponents.gates (s.part.parts s.T)).val = _
  unfold BHComponents.gates PX.Partition.parts
  rw [I1VFrame.coe_list_prod, List.map_ofFn, List.map_ofFn, List.ofFn_eq_map]
  rfl

theorem prod_filterMap {β α M : Type*} [Monoid M] (g : β → Option α) (U : α → M) (F : β → M)
    (h0 : ∀ b, g b = none → F b = 1) (h1 : ∀ b a, g b = some a → U a = F b) :
    ∀ l : List β, ((l.filterMap g).map U).prod = (l.map F).prod
  | [] => rfl
  | b :: l => by
    cases hb : g b with
    | none =>
      rw [List.filterMap_cons_none hb, List.map_cons, List.prod_cons, h0 b hb, one_mul]
      exact prod_filterMap g U F h0 h1 l
    | some a =>
      rw [List.filterMap_cons_some hb, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        h1 b a hb, prod_filterMap g U F h0 h1 l]

/-- **`T = ∏_{c'} T_{c'}` is the product of the rotations of the births**, in cell order. -/
theorem Tall_eq_newFacs :
    ((stepData P D Z R' bs).Tall : Op L) = ((newFacs P D Z R' bs).map Fac.U).prod := by
  rw [Tall_eq_prod, newFacs, prod_filterMap (newFac P D Z R' bs) Fac.U
    (fun c' => ((stepData P D Z R' bs).T c' : Op L)) ?_ ?_]
  · rfl
  · intro c' hc'
    have hex : ¬ ∃ τ : TIx L bs, sCell R' bs τ = c' := by
      intro hex
      unfold newFac at hc'
      simp only [hex, ↓reduceDIte, reduceCtorEq] at hc'
    rw [I1VFrame.T_eq]
    simp only [hex, ↓reduceDIte, OneMemClass.coe_one]
  · intro c' f hf
    obtain ⟨hex, rfl⟩ := newFac_some P D Z R' bs hf
    rw [I1VFrame.T_eq]
    simp only [hex, ↓reduceDIte]

/-- **A rotation of a birth is a factor** (unitary, on the guard by (BL) when the new cell is the guard,
controlled off `B`), with the core and guard of its birth. -/
theorem newFac_ok (hl : I1VFrame.BirthLoc P Z R' bs)
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (hBS : ∀ q ∈ bs, q.2.1.Sub q.2.2) {c' : Fin (sPart L R').n} {f : Fac L}
    (h : newFac P D Z R' bs c' = some f) :
    FacOK f ∧ ∃ q ∈ bs, f.B = q.2.1 ∧ f.S = q.2.2 := by
  obtain ⟨hex, rfl⟩ := newFac_some P D Z R' bs h
  refine ⟨⟨I1VCompose.isU_coe _, ?_, ?_, (Classical.choose hex).2, hBS _ (List.get_mem _ _)⟩,
    bs.get (Classical.choose hex).1, List.get_mem _ _, rfl, rfl⟩
  · have h1 := (hl (Classical.choose hex)).1
    have h2 := (hl (Classical.choose hex)).2
    rw [hcell] at h1 h2
    exact I1VFrame.sRot_supp P D Z h1 h2
  · intro i hi
    unfold sRot
    exact controlled_commute_diag (S := {i})
      (Finset.disjoint_singleton_left.2 (Finset.mem_sdiff.1 hi).2) _ _ (I1VFrame.Zs_isDiag i)
      (I1FTens.loc_Zs i)

/-- The guards of the rotations of a step are disjoint in `Λ` (they are distinct new cells). -/
theorem newFacs_disj
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ)) :
    (newFacs P D Z R' bs).Pairwise (fun f g => Disjoint (clip L f.S) (clip L g.S)) := by
  refine List.Pairwise.filterMap (newFac P D Z R' bs) ?_ (List.nodup_finRange _)
  intro a a' hne f hf f' hf'
  obtain ⟨hex, rfl⟩ := newFac_some P D Z R' bs hf
  obtain ⟨hex', rfl⟩ := newFac_some P D Z R' bs hf'
  show Disjoint (clip L (I1VCompose.tS (Classical.choose hex)))
    (clip L (I1VCompose.tS (Classical.choose hex')))
  rw [← hcell, ← hcell, Classical.choose_spec hex, Classical.choose_spec hex']
  exact (sPart L R').cell_disjoint hne

end Step

/-- (G1) of a clock as a pairwise statement. -/
theorem apart_pairwise {F : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)} (hC : ClockH F bs) :
    bs.Pairwise (fun q q' => ¬ q.2.2.Meets q'.2.2) :=
  List.pairwise_iff_get.2 fun i i' h => hC.apart i i' (ne_of_lt h)

/-- **The invariant through the birth step (H-1).** `FrameInv` at the state `Z` after the completed pass
(register `F` before the commits) gives `FrameInv` after `opStep`, under T5's register clauses
`ClockH`, (F-a) at `Z`, (BL), the coarsening (S1) and "the new cell of a birth is its guard". The new
factors are the rotations of the births of the clock (`newFacs`), to the left of the old ones. -/
theorem frameInv_opStep (P : PX.Params) (D : Diag L) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (h : FrameInv Z.st F) (hC : ClockH F bs)
    (hA : I1VFrame.FA Z.st) (hl : I1VFrame.BirthLoc P Z (cc (commitBs c F bs)) bs)
    (hco : I1VCompose.Coarsen Z (cc (commitBs c F bs)))
    (hcell : ∀ τ : TIx L bs,
      (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) =
        clip L (I1VCompose.tS τ)) :
    FrameInv (opStep P D c Z F bs).1.st (opStep P D c Z F bs).2 := by
  have hS := I1VCompose.S_out P D Z (cc (commitBs c F bs)) bs hA hl hco
  have e : ((opStep P D c Z F bs).1.st.S : Op L) =
      ((newFacs P D Z (cc (commitBs c F bs)) bs).map Fac.U).prod * (Z.st.S : Op L) := by
    show ((stepData P D Z (cc (commitBs c F bs)) bs).out.st.S : Op L) = _
    rw [hS, Submonoid.coe_mul, Tall_eq_newFacs]
  show FrameInvOp ((opStep P D c Z F bs).1.st.S : Op L) (commitBs c F bs)
  rw [e]
  exact frameInvOp_step c F bs hC.gsub hC.K3 (apart_pairwise hC) hC.BS h _
    (fun f hf => by
      obtain ⟨c', -, hc'⟩ := List.mem_filterMap.1 hf
      exact newFac_ok P D Z _ bs hl hcell hC.BS hc')
    (newFacs_disj P D Z _ bs hcell)

/-- **What the step of the invariant reads at a clock**: T5's `ClockH`, (F-a) at the state after the
pass, (BL), (S1), and "the new cell of a birth is its guard" — five fields of T5's `StepH`, none of them
(H5). -/
structure FStep (P : PX.Params) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) : Prop where
  clock : ClockH F bs
  FA : I1VFrame.FA Z.st
  loc : I1VFrame.BirthLoc P Z (cc (commitBs c F bs)) bs
  coarsen : I1VCompose.Coarsen Z (cc (commitBs c F bs))
  cellS : ∀ τ : TIx L bs,
    (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ)

theorem frameInv_step_of {P : PX.Params} (D : Diag L) {c : PP.StepCfg} {Z : GState L} {F : PP.Reg}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} (h : FrameInv Z.st F) (hs : FStep P c Z F bs) :
    FrameInv (opStep P D c Z F bs).1.st (opStep P D c Z F bs).2 :=
  frameInv_opStep P D c Z F bs h hs.clock hs.FA hs.loc hs.coarsen hs.cellS

/-! ## (H5) from the invariant (H-2) -/

/-- **(H5) at a birth (H-2).** If the frame of the state `X` after the completed pass satisfies the
invariant for the register `F` before the commits, and the clock satisfies T5's `ClockH`, then at every
birth `τ` of the clock the frame splits as T4's `CtxSplit` at `(B ∩ Λ, S ∩ Λ)`: the rotations of the
cores absorbed by `B` form `W₁`, those of the cores nested in `S ∖ B` form `W₂`, the rest `W₃`. No
condition on the controls (the nested case included). -/
theorem ctx_of_frameInv {X : PX.State L} {F : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (h : FrameInv X F) (hC : ClockH F bs) (τ : TIx L bs) :
    I1UGate.CtxSplit (X.S : Op L) (clip L (tB τ)) (clip L (I1VCompose.tS τ)) :=
  ctxSplit_of_frameInvOp h (hC.BS _ (List.get_mem _ _)) (hC.absorb _ (List.get_mem _ _))
    (hC.gsub _ (List.get_mem _ _))

end I1H5Frame
