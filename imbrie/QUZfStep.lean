import imbrie.I1FTens
import imbrie.I1OpStep
import imbrie.I1TCover
import imbrie.I1TStep
import imbrie.I1WRun
import imbrie.QUSvZone
import imbrie.QUZpSplit

/-! # QUZfStep · the support-level frame clauses `FrS` through the pass and the strong step (worker QUZ)

Round of 2026-12-08 00:25. Plan: `imbrie/QU_PLAN_COLLAR.md` F6 (the part the SUPPORT pass reads). Log:
`imbrie/QU_Z_log.md` §5.

`QUZp.PassZ` (the hypotheses of the pass in zone form) asks `QUZp.FrS Z X F`: (F-a) in zone form and the
tables in zone form. Here `FrS` is carried along a clock, with no operator hypothesis beyond the zone
invariant `QUSv.ZInv` itself:

* **`frs_pass`**: the completed pass keeps `FrS` (gates and tables are carried; `PX.DT.wtab_cpassC`);
* `T_zone`: the rotation of a new cell is supported on the cell plus the outside of the value box, and on
  the cell itself when the cell lies in the zone after the step (the case analysis of QUSv's
  `gateDich_of`, in the monotone form `FAZ` needs);
* **`frs_step`**: the strong step maps `FrS Z` of the state after the pass (with `ZInv Z`, the booking
  clauses `QUSv.GuardSepZ` at the value box `V ⊆ Z`, T5's register clauses `ClockH`, the coarsening, the
  new cells being the guards) to `FrS (zoneStep V bs)` of the state after the step: zone (F-a) from
  `T_zone` and the old gates; the tables from upstream's bookkeeping `PX.DT.regIn_after`, `wtab_keep`,
  `wtab_new` (which read `ClockH` only) and the zone invariant after the step
  (`QUSv.zinv_step_box`: a new table is the atom `.inr τ`, booked on its new cell). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZf

open MBL PX PX.PW PX.RS I1OpStep I1WRun I1FTens I1TCover PX.DT I1TStep QUZp

variable {L : ℕ}

/-! ## The pass -/

/-- **The completed pass keeps the support-level frame clauses** (any primitives, any refusal). -/
theorem frs_pass (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    {Z : Finset (Fin L)} {F : PP.Reg} (h : FrS Z Y.st F)
    (hH : I1WHerm.HermSt (FC.cpassC P Y π lng).st) : FrS Z (FC.cpassC P Y π lng).st F := by
  refine ⟨h.fa, hH, ?_, ?_, h.gcell, h.k3⟩
  · intro Pc hPc hin
    rw [wtab_cpassC]
    exact h.tabIn Pc hPc hin
  · intro Pc hPc c hc
    rw [wtab_cpassC]
    exact h.tabOut Pc hPc c hc

/-! ## The strong step -/

section Step
variable (W : WPar) (D : Diag L) (c : PP.StepCfg) {Zs : GState L} {F : PP.Reg}
  {bs : List (PP.Iv × PP.Iv × PP.Iv)} {Z V : Finset (Fin L)}

/-- **The rotation of a new cell in zone form**: supported on the cell plus the outside of the value
box; on the cell itself when the cell lies in the zone after the step. -/
theorem T_zone (hz : QUSv.ZInv Z Zs.st) (hVZ : V ⊆ Z) (gs : QUSv.GuardSepZ W.P Zs bs V)
    (hcell : ∀ τ : TIx L bs, (sPart L (cc (commitBs c F bs))).cell
      (sCell (cc (commitBs c F bs)) bs τ) = clip L (I1VCompose.tS τ))
    (c' : Fin (sPart L (cc (commitBs c F bs))).n) :
    Loc ((sPart L (cc (commitBs c F bs))).cell c' ∪ Vᶜ)
        ((stepData W.P D Zs (cc (commitBs c F bs)) bs).T c' : Op L) ∧
      ((sPart L (cc (commitBs c F bs))).cell c' ⊆ QUSv.zoneStep V bs →
        Loc ((sPart L (cc (commitBs c F bs))).cell c')
          ((stepData W.P D Zs (cc (commitBs c F bs)) bs).T c' : Op L)) := by
  rw [I1VFrame.T_eq]
  split_ifs with hex
  · have hc' : sCell (cc (commitBs c F bs)) bs (Classical.choose hex) = c' :=
      Classical.choose_spec hex
    have hm : bs.get (Classical.choose hex).1 ∈ bs := List.get_mem _ _
    have hBS : clip L (tB (Classical.choose hex)) ⊆ clip L (I1VCompose.tS (Classical.choose hex)) :=
      clip_mono (gs.BS _ hm)
    have hce : (sPart L (cc (commitBs c F bs))).cell c' =
        clip L (I1VCompose.tS (Classical.choose hex)) :=
      (congrArg (sPart L (cc (commitBs c F bs))).cell hc').symm.trans (hcell _)
    rw [hce]
    refine ⟨?_, fun hsub => ?_⟩
    · have hi := QUSv.asg_items W.P Zs hz hVZ (gs.out _ hm (Classical.choose hex).2)
        (Or.inr subset_union_right)
      exact I1VFrame.sRot_supp W.P D Zs (hBS.trans subset_union_left)
        (QUSv.birthOp_suppG W.P Zs hi.1 hi.2)
    · have hV : clip L (I1VCompose.tS (Classical.choose hex)) ⊆ V :=
        hsub.trans (QUSv.zoneStep_sub V bs)
      have hi := QUSv.asg_items W.P Zs hz hVZ (gs.asg _ hm (Classical.choose hex).2 hV)
        (Or.inl hV)
      exact I1VFrame.sRot_supp W.P D Zs hBS (QUSv.birthOp_suppG W.P Zs hi.1 hi.2)
  · rw [OneMemClass.coe_one]
    exact ⟨loc_one _, fun _ => loc_one _⟩

/-- **The strong step keeps the support-level frame clauses**, at the zone after the step. -/
theorem frs_step (hz : QUSv.ZInv Z Zs.st) (hVZ : V ⊆ Z) (gs : QUSv.GuardSepZ W.P Zs bs V)
    (hcell : ∀ τ : TIx L bs, (sPart L (cc (commitBs c F bs))).cell
      (sCell (cc (commitBs c F bs)) bs τ) = clip L (I1VCompose.tS τ))
    (hR : ClockH F bs)
    (hco : ∀ c0, ∃ c', Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c')
    (hgc : ∀ Pc ∈ (cc (commitBs c F bs)).cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (sPart L (cc (commitBs c F bs))).cell c')
    (hk3 : ∀ Pc ∈ (cc (commitBs c F bs)).cores, Pc.iv.Sub Pc.guard)
    (h : FrS Z Zs.st F) :
    FrS (QUSv.zoneStep V bs) (gS W D c Zs F bs).out.st (cc (commitBs c F bs)) := by
  have hZ' : QUSv.zoneStep V bs ⊆ Z := (QUSv.zoneStep_sub V bs).trans hVZ
  have hcZ : Zᶜ ⊆ (QUSv.zoneStep V bs)ᶜ := Finset.compl_subset_compl.2 hZ'
  have hcV : Vᶜ ⊆ (QUSv.zoneStep V bs)ᶜ := Finset.compl_subset_compl.2 (QUSv.zoneStep_sub V bs)
  have hz' : QUSv.ZInv (QUSv.zoneStep V bs) (gS W D c Zs F bs).out.st :=
    QUSv.zinv_step_box W.P D Zs (cc (commitBs c F bs)) bs hz hVZ gs hcell
  -- two new cells sharing a site are equal
  have hcu : ∀ {c₁ c₂ : Fin (sPart L (cc (commitBs c F bs))).n} {y : Fin L},
      y ∈ (sPart L (cc (commitBs c F bs))).cell c₁ → y ∈ (sPart L (cc (commitBs c F bs))).cell c₂ →
      c₁ = c₂ := by
    intro c₁ c₂ y h1 h2
    rw [← (sPart L (cc (commitBs c F bs))).cellOf_eq h1, ← (sPart L (cc (commitBs c F bs))).cellOf_eq h2]
  -- the old cell of a surviving core lies in every new cell that contains its guard
  have hold : ∀ Pc ∈ regIn (L := L) F, ∃ c₀, clip L Pc.guard ⊆ Zs.st.part.cell c₀ ∧
      ∀ c', clip L Pc.guard ⊆ (sPart L (cc (commitBs c F bs))).cell c' →
        Zs.st.part.cell c₀ ⊆ (sPart L (cc (commitBs c F bs))).cell c' := by
    intro Pc hPc
    obtain ⟨hPcF, hne⟩ := I1TCover.mem_regIn.1 hPc
    obtain ⟨c₀, hc₀⟩ := h.gcell Pc hPcF hne
    refine ⟨c₀, hc₀, fun c' hc' => ?_⟩
    obtain ⟨c'', hc''⟩ := hco c₀
    obtain ⟨y, hy⟩ := hne
    have hyg : y ∈ clip L Pc.guard := clip_mono (h.k3 Pc hPcF) hy
    rw [hcu (hc' hyg) (hc'' (hc₀ hyg))]
    exact hc''
  refine ⟨?_, I1WHerm.herm_out _ h.herm, ?_, ?_, hgc, hk3⟩
  · -- zone (F-a)
    intro c'
    have hT := T_zone W D c hz hVZ gs hcell c'
    have hOld : Loc ((sPart L (cc (commitBs c F bs))).cell c' ∪ (QUSv.zoneStep V bs)ᶜ)
          ((stepData W.P D Zs (cc (commitBs c F bs)) bs).oldGates c' : Op L) ∧
        ((sPart L (cc (commitBs c F bs))).cell c' ⊆ QUSv.zoneStep V bs →
          Loc ((sPart L (cc (commitBs c F bs))).cell c')
            ((stepData W.P D Zs (cc (commitBs c F bs)) bs).oldGates c' : Op L)) := by
      unfold StrongData.oldGates
      refine ⟨PX.list_prod_supported _ fun U hU => ?_, fun hsub =>
        PX.list_prod_supported _ fun U hU => ?_⟩
      · obtain ⟨c0, hc1, rfl⟩ := List.mem_map.1 hU
        have hcc' : Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c' :=
          of_decide_eq_true (List.mem_filter.1 hc1).2
        exact Loc.mono (h.fa c0).1 (Finset.union_subset_union hcc' hcZ)
      · obtain ⟨c0, hc1, rfl⟩ := List.mem_map.1 hU
        have hcc' : Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c' :=
          of_decide_eq_true (List.mem_filter.1 hc1).2
        exact Loc.mono ((h.fa c0).2 ((hcc'.trans hsub).trans hZ')) hcc'
    show Loc _ (((stepData W.P D Zs (cc (commitBs c F bs)) bs).T c' : Op L) *
        ((stepData W.P D Zs (cc (commitBs c F bs)) bs).oldGates c' : Op L)) ∧
      (_ → Loc _ (((stepData W.P D Zs (cc (commitBs c F bs)) bs).T c' : Op L) *
        ((stepData W.P D Zs (cc (commitBs c F bs)) bs).oldGates c' : Op L)))
    exact ⟨(Loc.mono hT.1 (Finset.union_subset_union subset_rfl hcV)).mul hOld.1,
      fun hsub => (hT.2 hsub).mul (hOld.2 hsub)⟩
  · -- tables of the cores inside the zone
    intro Pc hPc hin
    obtain ⟨c', hKc', hc'Z⟩ := hin
    rcases regIn_after hR hPc with ⟨hPc', hk⟩ | ⟨τ, rfl⟩
    · rw [wtab_keep D hR hPc' hk]
      obtain ⟨hPcF, hne⟩ := I1TCover.mem_regIn.1 hPc'
      obtain ⟨c₀, hc₀, -⟩ := hold Pc hPc'
      obtain ⟨c'', hc''⟩ := hco c₀
      obtain ⟨y, hy⟩ := hne
      have hyg : y ∈ clip L Pc.guard := clip_mono (h.k3 Pc hPcF) hy
      have e : c' = c'' := hcu (hKc' hy) (hc'' (hc₀ hyg))
      refine h.tabIn Pc hPc' ⟨c₀, (clip_mono (h.k3 Pc hPcF)).trans hc₀, ?_⟩
      exact (hc''.trans (e ▸ hc'Z)).trans hZ'
    · show Loc (clip L (I1VCompose.tS τ)) (wtab _ (clip L (tB τ)))
      rw [wtab_new D hR τ]
      obtain ⟨y, hy⟩ := τ.2
      have hyS : y ∈ (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) := by
        rw [hcell τ]
        exact clip_mono (hR.BS _ (List.get_mem _ _)) hy
      have e : c' = sCell (cc (commitBs c F bs)) bs τ := hcu (hKc' hy) hyS
      have hin' : (sPart L (cc (commitBs c F bs))).phys {sCell (cc (commitBs c F bs)) bs τ} ⊆
          QUSv.zoneStep V bs := by
        rw [Partition.phys_singleton, ← e]
        exact hc'Z
      have this : MFI.SupportedOn
          ((sPart L (cc (commitBs c F bs))).phys {sCell (cc (commitBs c F bs)) bs τ})
          ((gS W D c Zs F bs).Ftab τ) := hz'.atomIn (Sum.inr τ) hin'
      rw [Partition.phys_singleton, hcell τ] at this
      exact this
  · -- every table acts on the cell of its guard plus the outside of the zone
    intro Pc hPc c' hc'
    rcases regIn_after hR hPc with ⟨hPc', hk⟩ | ⟨τ, rfl⟩
    · rw [wtab_keep D hR hPc' hk]
      obtain ⟨c₀, hc₀, hsub⟩ := hold Pc hPc'
      exact Loc.mono (h.tabOut Pc hPc' c₀ hc₀) (Finset.union_subset_union (hsub c' hc') hcZ)
    · show Loc ((sPart L (cc (commitBs c F bs))).cell c' ∪ (QUSv.zoneStep V bs)ᶜ)
        (wtab _ (clip L (tB τ)))
      rw [wtab_new D hR τ]
      have hc'S : clip L (I1VCompose.tS τ) ⊆ (sPart L (cc (commitBs c F bs))).cell c' := hc'
      have this : MFI.SupportedOn
          ((sPart L (cc (commitBs c F bs))).phys {sCell (cc (commitBs c F bs)) bs τ} ∪
            (QUSv.zoneStep V bs)ᶜ)
          ((gS W D c Zs F bs).Ftab τ) := hz'.atom (Sum.inr τ)
      rw [Partition.phys_singleton, hcell τ] at this
      exact Loc.mono this (Finset.union_subset_union hc'S subset_rfl)

end Step

end QUZf
