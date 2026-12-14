import imbrie.QUP3Gauge
import imbrie.I1OpStep
import imbrie.QUO2aRun
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey

/-! # QUP3Frame · the residuals (AD) and (FL) of `QUP3Gauge` from upstream's frame invariants

Round of 2026-12-07 21:00, row `QUP3`. Log: `QU_P3_log.md`.

* **`diagUnassigned_of_FC`**: (AD) from upstream's (F-c) `I1VFrame.FC` (every atom diagonal) at the local run's
  post-pass state.
* **`S_outT`**: upstream's `I1VCompose.S_out` (`S' = Tall · S` from (F-a), each rotation on its cell, the
  coarsening) for a step of the provider copy with ANY rotations `t` (`QUO2aRun.stepDataT`) and any table modes.
* **`frameLaw_of`**: (FL) of both runs from (F-a) of both post-pass states, the coarsening of both steps and the
  rotations of each run supported on their cells; **`frameLaw_of_BL`**: the same with upstream's (BL)
  `I1VFrame.BirthLoc` for the local run (`I1VFrame.T_supp`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QUP3

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep QUO2aRun
open QPRun QPT1Price QPRLT1 QPRLK

/-- **(AD) from upstream's (F-c)** at the local run's post-pass state. -/
theorem diagUnassigned_of_FC (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : RowKey'') (y : coords e → ℝ) (j : ℕ) (h : I1VFrame.FC (ZAy F par' γ L e r y j).st) :
    DiagUnassigned F par' γ L e r y j :=
  fun a _ => h a

section Frame
variable {L : ℕ} (P : Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
  (t : Fin bs.length → unitaryGroup (Config L) ℂ)

/-- The old gates of a step of the copy multiply to the old frame (upstream's `I1VCompose.prod_oldGates'`, whose
proof does not read the rotations, for the copy). -/
theorem prod_oldGatesT (hA : I1VFrame.FA Z.st) (hco : I1VCompose.Coarsen Z R') :
    (List.ofFn (stepDataT P Z R' bs t).oldGates).prod = Z.st.S := by
  have hS : Z.st.S = (List.ofFn Z.st.gate).prod := by
    unfold State.S BHComponents.gates PX.Partition.parts
    rw [List.map_ofFn]
    rfl
  rw [hS]
  show (List.ofFn fun c' => (((List.finRange Z.st.part.n).filter fun c =>
        decide (Z.st.part.cell c ⊆ (sPart L R').cell c')).map Z.st.gate).prod).prod =
      (List.ofFn Z.st.gate).prod
  have e1 : (List.ofFn fun c' => (((List.finRange Z.st.part.n).filter fun c =>
        Z.st.part.cell c ⊆ (sPart L R').cell c').map Z.st.gate).prod).prod =
      ((List.ofFn fun c' => (List.finRange Z.st.part.n).filter fun c =>
        decide (Z.st.part.cell c ⊆ (sPart L R').cell c')).flatten.map Z.st.gate).prod := by
    rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
    rfl
  rw [e1, List.ofFn_eq_map (f := Z.st.gate)]
  have hperm := PX.perm_flatten_filter (List.finRange Z.st.part.n)
    (fun c' c => decide (Z.st.part.cell c ⊆ (sPart L R').cell c')) (by
      intro c _
      obtain ⟨c', hc'⟩ := hco c
      refine ⟨c', by simpa using hc', ?_⟩
      intro c2 hc2
      have hc3 : Z.st.part.cell c ⊆ (sPart L R').cell c2 := by simpa using hc2
      by_contra hne
      obtain ⟨x, hx⟩ := Z.st.part.cell_nonempty c
      exact Finset.disjoint_left.1 ((sPart L R').cell_disjoint hne) (hc3 hx) (hc' hx))
  refine ((hperm.map Z.st.gate).symm.prod_eq' ?_).symm
  rw [List.pairwise_map]
  refine (List.nodup_finRange _).imp ?_
  intro a b hab
  exact Subtype.ext (BoundedMBL.commute_supported_disjoint (hA a) (hA b)
    (Z.st.part.cell_disjoint hab)).eq

/-- **`S' = Tall · S` for a step of the copy with any rotations on their cells** (upstream's
`I1VCompose.S_out` with the rotations `t`). -/
theorem S_outT (cn : TIx L bs → Bool) (hA : I1VFrame.FA Z.st)
    (hT : ∀ c', MFI.SupportedOn ((sPart L R').cell c') ((stepDataT P Z R' bs t).T c' : Op L))
    (hco : I1VCompose.Coarsen Z R') :
    (outR (stepDataT P Z R' bs t) cn).st.S = (stepDataT P Z R' bs t).Tall * Z.st.S := by
  have h1 : (outR (stepDataT P Z R' bs t) cn).st.S = (List.ofFn fun c' =>
      (stepDataT P Z R' bs t).T c' * (stepDataT P Z R' bs t).oldGates c').prod := by
    unfold State.S BHComponents.gates PX.Partition.parts
    rw [List.map_ofFn]
    rfl
  have h2 : (stepDataT P Z R' bs t).Tall = (List.ofFn (stepDataT P Z R' bs t).T).prod := by
    unfold StrongData.Tall BHComponents.gates PX.Partition.parts
    rw [List.map_ofFn]
    rfl
  have h3 := prod_oldGatesT P Z R' bs t hA hco
  rw [h1, h2, ← h3]
  apply PX.list_prod_ofFn_mul
  intro i j hij
  exact Subtype.ext (BoundedMBL.commute_supported_disjoint
    (I1VFrame.oldGates_supp' Z hA (stepDataT P Z R' bs t).toStrongData i) (hT j)
    ((sPart L R').cell_disjoint hij.ne)).eq

end Frame

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')
  (x y : coords e → ℝ) (cn : TabMode) (j : ℕ)

/-- **(FL) of both runs** from (F-a) of both post-pass states, the coarsening of both steps (to the register of
the local run, which both runs share), and the rotations of each run supported on their cells. -/
theorem frameLaw_of (hAA : I1VFrame.FA (ZAy F par' γ L e r y j).st)
    (hAG : I1VFrame.FA (ZGy F par' γ L e n r x y cn j).st)
    (hcoA : I1VCompose.Coarsen (ZAy F par' γ L e r y j)
      (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)))
    (hcoG : I1VCompose.Coarsen (ZGy F par' γ L e n r x y cn j)
      (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)))
    (hTA : ∀ c', MFI.SupportedOn
      ((sPart L (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j))).cell c')
      ((gAy F par' γ L e r y j).T c' : Op L))
    (hTG : ∀ c', MFI.SupportedOn
      ((sPart L (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j))).cell c')
      ((gGy F par' γ L e n r x y cn j).T c' : Op L)) :
    FrameLaw F par' γ L e n r x y cn j :=
  ⟨congrArg Subtype.val (S_outT (Wy F par' γ e y).P (ZAy F par' γ L e r y j)
      (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)) (bsj r j)
      (fun i => ownAt F γ L e y j ((bsj r j).get i) (ZAy F par' γ L e r y j)) (fun _ => false)
      hAA hTA hcoA),
    congrArg Subtype.val (S_outT (Wy F par' γ e y).P (ZGy F par' γ L e n r x y cn j)
      (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)) (bsj r j)
      (fun i => provG F par' γ L e n r x y j ((bsj r j).get i) (ZGy F par' γ L e n r x y cn j))
      (fun τ => cn j ((bsj r j).get τ.1)) hAG hTG hcoG)⟩

/-- **(FL) with upstream's (BL) for the local run** (`I1VFrame.BirthLoc`, giving its rotations on their cells by
`I1VFrame.T_supp`). -/
theorem frameLaw_of_BL (hAA : I1VFrame.FA (ZAy F par' γ L e r y j).st)
    (hAG : I1VFrame.FA (ZGy F par' γ L e n r x y cn j).st)
    (hcoA : I1VCompose.Coarsen (ZAy F par' γ L e r y j)
      (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)))
    (hcoG : I1VCompose.Coarsen (ZGy F par' γ L e n r x y cn j)
      (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)))
    (hlA : I1VFrame.BirthLoc (F.Pr γ (ofBox e y)) (ZAy F par' γ L e r y j)
      (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)) (bsj r j))
    (hTG : ∀ c', MFI.SupportedOn
      ((sPart L (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j))).cell c')
      ((gGy F par' γ L e n r x y cn j).T c' : Op L)) :
    FrameLaw F par' γ L e n r x y cn j :=
  frameLaw_of F par' γ L e n r x y cn j hAA hAG hcoA hcoG
    (fun c' => I1VFrame.T_supp (F.Pr γ (ofBox e y)) (F.D L) (ZAy F par' γ L e r y j)
      (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)) (bsj r j) hlA c') hTG

end Row

end QUP3
