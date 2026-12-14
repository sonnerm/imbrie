import imbrie.I1MStep
import imbrie.I1WTRun
import imbrie.I1WTSupp
import imbrie.I1FTens

/-!
# GFSP2Split · Lemma T-sup for the corrected split without a cover; `PrimOK` for `compPrimT` (GF SP2)

A cover-based Lemma T-sup asks for a run of the interface only to get, for every core of `coreList`,
the table Hermitian and local on the guard, and `B ⊆ S`. Here these come from the state directly:
W12 (`HermSt`), (X2) (`I1MStep.X2`) with (F-a) (`I1TAdmOp.physLoc_of`), and (G1) (every guard in one
cell). The table is only shown local on the **cell** containing the guard; the core with its guard
replaced by that cell has the same `Tcore` (`Tcore` does not read `S`), so `Tcore_id` applies to it.

* `splitT_suppC`: the corrected split keeps the support on the cells of a booking.
* `primOK_TC`: `PrimOK` for `compPrimT`, given `SInv`'s `PassSupp`, the clauses above and the
  diagonality of the split (`hd`, DT's `gd_diag`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF.SP2

open MBL Matrix ImbrieModel PX.RS I1FTens

variable {L : ℕ}

/-- The physical table of a register core meeting `Λ` is Hermitian. -/
theorem tabSum_herm {X : State L} (hH : I1WHerm.HermSt X) (K : Finset (Fin L)) :
    (I1TCover.tabSum X K).IsHermitian := by
  show (I1TCover.tabSum X K)ᴴ = I1TCover.tabSum X K
  rw [← Matrix.star_eq_conjTranspose]
  unfold I1TCover.tabSum
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← I1VFrame.phys_star, hH.atom j]

/-- The physical table of a register core is local on the cell containing its guard. -/
theorem tabSum_loc {X : State L} {F : PP.Reg} (hA : I1VFrame.FA X) (hx2 : I1MStep.X2 X F)
    {Pc : PP.Core} (hPc : Pc ∈ F.cores) {c : Fin X.part.n} (hc : clip L Pc.guard ⊆ X.part.cell c) :
    Loc (X.part.cell c) (I1TCover.tabSum X (clip L Pc.iv)) := by
  unfold I1TCover.tabSum
  refine IntervalAverage.SupportedOn.sum' _ fun j hj => ?_
  obtain ⟨ρ, hk⟩ := (Finset.mem_filter.mp hj).2
  have h1 : MFI.SupportedOn (X.part.phys {c}) (X.atom j).op := by
    rw [Partition.phys_singleton]
    exact (hx2 j _ ρ hk Pc hPc rfl).mono hc
  have h2 := I1TAdmOp.physLoc_of X hA {c} h1
  rw [Partition.phys_singleton] at h2
  exact h2

/-- **Lemma T-sup for the corrected split, without a cover.** -/
theorem splitT_suppC (par : I1FRun.Params) {X : State L} {F : PP.Reg} (gt : PP.Iv → ℝ × ℝ)
    (hA : I1VFrame.FA X) (hH : I1WHerm.HermSt X) (hx2 : I1MStep.X2 X F)
    (hg : ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ X.part.cell c)
    (hK3 : ∀ Pc ∈ F.cores, Pc.iv.Sub Pc.guard)
    (bk : Finset (Fin X.part.n)) {W : Op L} (hW : Loc (X.part.phys bk) W) :
    Loc (X.part.phys bk) (I1WTRun.splitT par X F gt W) := by
  refine I1WTSupp.loc_of_phys X hA bk ?_
  rw [I1WTRun.phys_splitT]
  unfold I1TCover.TmapL
  have key : ∀ (Ps : List (I1FRun.Core L)), (∀ P ∈ Ps, P ∈ I1TCover.coreList X F gt) → ∀ W : Op L,
      Loc (X.part.phys bk) W → Loc (X.part.phys bk) (I1FRun.Tlist par Ps W) := by
    intro Ps
    induction Ps with
    | nil => intro _ W hW; exact hW
    | cons P Ps ih =>
      intro hPs W hW
      have hP := hPs P List.mem_cons_self
      refine ih (fun P' hP' => hPs P' (List.mem_cons_of_mem _ hP')) _ ?_
      unfold I1TCover.coreList at hP
      obtain ⟨Pc, hPcR, rfl⟩ := List.mem_map.mp hP
      obtain ⟨hPcF, hne⟩ := I1TCover.mem_regIn.mp hPcR
      obtain ⟨c, hc⟩ := hg Pc hPcF hne
      have hKc := tabSum_loc hA hx2 hPcF hc
      by_cases hcb : c ∈ bk
      · exact I1FSplit.Tcore_loc par (I1TCover.coreOfReg X gt Pc)
          (hKc.mono (X.part.cell_subset_phys hcb)) hW
      · have hBS : clip L Pc.iv ⊆ X.part.cell c := (clip_mono (hK3 Pc hPcF)).trans hc
        have e := I1FSplit.Tcore_id par
          ({ I1TCover.coreOfReg X gt Pc with S := X.part.cell c } : I1FRun.Core L)
          (tabSum_herm hH _) hKc hBS (I1MPass.disj_cell_phys X.part hcb) hW
        have e' : I1FRun.Tcore par (I1TCover.coreOfReg X gt Pc) W =
            I1FRun.Tcore par ({ I1TCover.coreOfReg X gt Pc with S := X.part.cell c } : I1FRun.Core L) W := rfl
        rw [e', e]
        exact hW
  exact key _ (fun _ h => h) _ (I1TAdmOp.physLoc_of X hA bk hW).pinch_mem

/-- **`PrimOK` for the corrected primitives** without a cover. -/
theorem primOK_TC (par : I1FRun.Params) (P : PX.Params) {X : State L} {F : PP.Reg}
    (gt : PP.Iv → ℝ × ℝ) (hX : I1MSupp.PassSupp X) (hA : I1VFrame.FA X) (hH : I1WHerm.HermSt X)
    (hx2 : I1MStep.X2 X F)
    (hg : ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ X.part.cell c)
    (hK3 : ∀ Pc ∈ F.cores, Pc.iv.Sub Pc.guard)
    (hd : ∀ i, (I1WTRun.splitT par X F gt (X.ord.entry i).op).IsDiag) :
    I1MSupp.PrimOK X (I1WTRun.compPrimT par P F gt X) :=
  ⟨fun _ h => splitT_suppC par gt hA hH hx2 hg hK3 _ h, hd,
    (I1MSupp.compPrim_ok P (I1WPrim.coreUnits F gt) hX).A_supp,
    (I1MSupp.compPrim_ok P (I1WPrim.coreUnits F gt) hX).A_comm⟩

/-- The corrected split of a Hermitian record is Hermitian. -/
theorem splitT_herm_ord (par : I1FRun.Params) {X : State L} {F : PP.Reg} (gt : PP.Iv → ℝ × ℝ)
    (hH : I1WHerm.HermSt X) (i : X.ord.idx) :
    star (I1WTRun.splitT par X F gt (X.ord.entry i).op) =
      I1WTRun.splitT par X F gt (X.ord.entry i).op :=
  I1WTRun.splitT_herm par X F gt (hH.ord i)

end PX.GF.SP2
