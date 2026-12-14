import imbrie.QUZsStep
import imbrie.I1FTens
import imbrie.I1H5Core
import imbrie.I1OpStep
import imbrie.I1TCover
import imbrie.I1WRun
import imbrie.QUGCfStep
import imbrie.QUO2aRun
import imbrie.QRS5Zinv

/-! # QRS5SStep · the zone bundle `ZC` through a PROVIDER step (the six `S.*_step` lemmas ported)

Round of 2026-12-09, item S5S, prefix `QRS5S`. Log: `imbrie/QR_S5S_log.md`.

`QUZ.zc_step` carries `ZC V` through the strong step of the RULE `D` (rotations `sRot`). A provider step
(`QUO2aRun.stepDataT` with the rotations `rot`, tables `T A T*`, i.e. table mode `false`) differs only in
the rotations. The six clauses read the rotation of a birth as follows:

* `fa`: an in-zone birth's rotation acts on its cell, an out-of-zone one off the new zone. This is
  `RotSupp` (`QRS5.gateDichT`), nothing more.
* `dg`, `tab`, `gap`, `fr`: only the IN-ZONE births' rotations, through `F_τ = T_B K_B T_B^*` (diagonal
  by `D.spec`, local, the gap read off the gate, `FacOK`). If those rotations ARE the rule's `sRot` at the
  provider's own state, the proofs go through verbatim.
* `j5`: `T` commutes with every unassigned bare atom; the original used that every rotation is
  controlled on its `B` (`controlled_commute_diag`). Here: `rot` is controlled on `B` at every birth.

`RotIn` collects the three hypotheses (`supp`, `own`, `ctl`). Headline: **`zc_stepT`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QRS5S

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1FTens I1TCover I1H5Core I1WRun I1OpStep QUZ
open QUO2aRun QUGCfStep

variable {L : ℕ}

/-- **What a provider step needs of its rotations** (state `Zs` after the pass, births `bs`, zone `V`):
QUGCf's supports `RotSupp` at `V`; at every birth whose guard lies in `V`, the rotation is the rule's
`sRot` at `Zs`; every rotation is controlled on its `B`. -/
structure RotIn (P : PX.Params) (D : Diag L) (Zs : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (V : Finset (Fin L)) (rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ) : Prop where
  supp : RotSupp rot bs V
  own : ∀ τ : TIx L bs, clip L (I1VCompose.tS τ) ⊆ V → rot (bs.get τ.1) = sRot P D Zs (tC τ) (tB τ)
  ctl : ∀ τ : TIx L bs, ∃ U : BHFibers.Outside (clip L (tB τ)) →
      unitaryGroup (BHFibers.Inside (clip L (tB τ))) ℂ,
    rot (bs.get τ.1) = BHFibers.controlled (clip L (tB τ)) U

section Births
variable (P : PX.Params) (D : Diag L) (Zs : GState L) (R' : PP.Reg)
  (bs : List (PP.Iv × PP.Iv × PP.Iv)) (rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ)

theorem T_eqP (c' : Fin (sPart L R').n) :
    (QRS5.gR P Zs R' bs rot).T c' =
      if h : ∃ τ : TIx L bs, sCell R' bs τ = c' then rot (bs.get (Classical.choose h).1) else 1 := rfl

/-- The rotation of the cell of a birth is that birth's rotation. -/
theorem T_cellP {V : Finset (Fin L)} (gs : QUSv.GuardSepZ P Zs bs V)
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (τ : TIx L bs) : (QRS5.gR P Zs R' bs rot).T (sCell R' bs τ) = rot (bs.get τ.1) := by
  rw [T_eqP]
  split_ifs with hex
  · rw [S.cell_inj P Zs R' bs gs hcell (Classical.choose_spec hex)]
  · exact absurd ⟨τ, rfl⟩ hex

/-- **`F_τ = T_B K_B T_B^*` at an in-zone birth of a provider step** (`S.ftab_eq_in` with the gate
dichotomy from `RotSupp`). -/
theorem ftab_eq_inP {V : Finset (Fin L)} (h : QUSv.ZInv V Zs.st) (gs : QUSv.GuardSepZ P Zs bs V)
    (hcell : ∀ τ : TIx L bs, (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    (hr : RotIn P D Zs bs V rot) (τ : TIx L bs) (hV : clip L (I1VCompose.tS τ) ⊆ V) :
    (QRS5.gR P Zs R' bs rot).Ftab τ =
      (sRot P D Zs (tC τ) (tB τ)).val * birthOp P Zs (tC τ) (tB τ) *
        star (sRot P D Zs (tC τ) (tB τ)).val := by
  have hK : (QRS5.gR P Zs R' bs rot).Atab τ = birthOp P Zs (tC τ) (tB τ) :=
    S.atab_eq_in P D Zs R' bs gs τ hV
  have hcS := hcell τ
  have hB := S.birthOp_in P Zs bs h gs τ hV
  have hX : MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) ((QRS5.gR P Zs R' bs rot).Atab τ) := by
    rw [hK, hcS]
    exact hB
  have hTc : (QRS5.gR P Zs R' bs rot).T (sCell R' bs τ) = sRot P D Zs (tC τ) (tB τ) := by
    rw [T_cellP P Zs R' bs rot gs hcell, hr.own τ hV]
  have hU : MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ))
      ((QRS5.gR P Zs R' bs rot).T (sCell R' bs τ)).val := by
    rw [hTc, hcS]
    exact S.sRot_in P D Zs bs h gs τ hV
  have hG := QRS5.gateDichT P Zs R' bs rot hr.supp gs.sep hcell
  have hZ' : (sPart L R').cell (sCell R' bs τ) ⊆ QUSv.zoneStep V bs := by
    rw [hcS]
    exact QUSv.guard_sub_zoneStep gs.sep τ hV
  have key := S.conj_gates_one ((sPart L R').cell (sCell R' bs τ)) ((sPart L R').cell_nonempty _)
    ((QRS5.gR P Zs R' bs rot).T (sCell R' bs τ)) ((QRS5.gR P Zs R' bs rot).Atab τ) hX hU
    ((sPart L R').parts (QRS5.gR P Zs R' bs rot).T) (Partition.parts_pairwise _ _) (by
      intro x hx
      obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
      by_cases hc : c' = sCell R' bs τ
      · subst hc
        exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨(sPart L R').cell_disjoint hc, ?_⟩
        rcases hG c' with ⟨hT, -⟩ | hT
        · exact ⟨_, hT, (sPart L R').cell_disjoint hc⟩
        · exact ⟨_, hT, Finset.disjoint_left.2 fun y hy hy' => (Finset.mem_compl.1 hy) (hZ' hy')⟩)
  have e1 : (QRS5.gR P Zs R' bs rot).Ftab τ =
      (BHComponents.gates ((sPart L R').parts (QRS5.gR P Zs R' bs rot).T) : Op L) *
        (QRS5.gR P Zs R' bs rot).Atab τ *
        star (BHComponents.gates ((sPart L R').parts (QRS5.gR P Zs R' bs rot).T) : Op L) := rfl
  rw [e1, key, ite_eq_left ⟨_, List.mem_ofFn.2 ⟨sCell R' bs τ, rfl⟩, rfl⟩, hTc, hK]

/-- (S4) from controlled rotations: `T` commutes with a diagonal operator supported off every `B`. -/
theorem commute_TallP (hctl : ∀ τ : TIx L bs, ∃ U : BHFibers.Outside (clip L (tB τ)) →
      unitaryGroup (BHFibers.Inside (clip L (tB τ))) ℂ,
      rot (bs.get τ.1) = BHFibers.controlled (clip L (tB τ)) U)
    {d : Op L} (hd : d.IsDiag) {X : Finset (Fin L)} (hX : MFI.SupportedOn X d)
    (hdis : ∀ τ : TIx L bs, Disjoint X (clip L (tB τ))) :
    Commute ((QRS5.gR P Zs R' bs rot).Tall : Op L) d := by
  unfold StrongData.Tall BHComponents.gates
  rw [I1VFrame.coe_list_prod]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
  obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hy
  show Commute ((QRS5.gR P Zs R' bs rot).T c' : Op L) d
  rw [T_eqP P Zs R' bs rot c']
  split_ifs with hex
  · obtain ⟨U, hU⟩ := hctl (Classical.choose hex)
    rw [hU]
    exact controlled_commute_diag (hdis _) _ d hd hX
  · exact Commute.one_left _

end Births

/-! ## The working tables of the provider output -/

section Tables
variable (W : WPar) {c : PP.StepCfg} {Z : GState L} {F : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
  (rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ)

/-- The provider datum of a step. -/
abbrev gP (c : PP.StepCfg) (Z : GState L) (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    PW.GData Z :=
  QRS5.gR W.P Z (cc (commitBs c F bs)) bs rot

theorem asgA_none_iffP (j : Z.st.aIdx) :
    (gP W rot c Z F bs).asgA j = none ↔ ∀ τ : TIx L bs, ¬ AsgAtom Z (tB τ) j := by
  show (if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then some (Classical.choose h) else none) = none ↔ _
  by_cases h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff, not_forall, not_not]
  · simp only [h, ↓reduceDIte, true_iff]
    exact fun τ hτ => h ⟨τ, hτ⟩

theorem tab_newP (hH : I1TStep.ClockH F bs) (τ : TIx L bs)
    (x : (gP W rot c Z F bs).out.st.aIdx)
    (hx : I1TCover.IsTabOf (gP W rot c Z F bs).out.st x (clip L (tB τ))) : x = .inr τ := by
  rcases x with ⟨j, h⟩ | τ'
  · exfalso
    obtain ⟨ρ, hρ⟩ := hx
    have hK : (Z.st.atom j).kind = .table (clip L (tB τ)) ρ := hρ
    exact (asgA_none_iffP W rot j).mp h τ ((I1TStep.asgAtom_table hK).mpr (by
      rw [Finset.inter_self]; exact τ.2))
  · obtain ⟨ρ, hρ⟩ := hx
    have hK : AtomKind.table (clip L (tB τ')) ((gP W rot c Z F bs).rho τ') =
        AtomKind.table (clip L (tB τ)) ρ := hρ
    rw [I1TStep.tB_eq_of_clip hH (AtomKind.table.inj hK).1]

theorem wtab_keepP (hR : I1TStep.ClockH F bs) {Pc : PP.Core} (hPc : Pc ∈ regIn (L := L) F)
    (hk : ∀ τ : TIx L bs, Disjoint (clip L Pc.guard) (clip L (tB τ))) :
    PX.DT.wtab (gP W rot c Z F bs).out.st (clip L Pc.iv) = PX.DT.wtab Z.st (clip L Pc.iv) := by
  obtain ⟨hPcF, hne⟩ := mem_regIn.mp hPc
  have hKB : ∀ τ : TIx L bs, Disjoint (clip L Pc.iv) (clip L (tB τ)) := fun τ =>
    Finset.disjoint_of_subset_left (clip_mono (hR.K3 Pc hPcF)) (hk τ)
  have hun : ∀ j, I1TCover.IsTabOf Z.st j (clip L Pc.iv) → (gP W rot c Z F bs).asgA j = none := by
    rintro j ⟨ρ, hρ⟩
    rw [asgA_none_iffP]
    intro τ ha
    rw [I1TStep.asgAtom_table hρ] at ha
    obtain ⟨i, hi⟩ := ha
    rw [Finset.mem_inter] at hi
    exact Finset.disjoint_left.mp (hKB τ) hi.1 hi.2
  unfold PX.DT.wtab
  symm
  refine Finset.sum_bij (fun j hj => (Sum.inl ⟨j, hun j (Finset.mem_filter.mp hj).2⟩ :
      (gP W rot c Z F bs).out.st.aIdx)) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ h
    have := Sum.inl.inj h
    exact congrArg Subtype.val this
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    rcases x with ⟨j, h⟩ | τ
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩
    · exfalso
      obtain ⟨ρ, hρ⟩ := hx'
      have hK : AtomKind.table (clip L (tB τ)) ((gP W rot c Z F bs).rho τ) =
          AtomKind.table (clip L Pc.iv) ρ := hρ
      have e := (AtomKind.table.inj hK).1
      obtain ⟨i, hi⟩ := hne
      exact Finset.disjoint_left.mp (hKB τ) hi (e ▸ hi)
  · intro j _
    rfl

theorem wtab_newP (hR : I1TStep.ClockH F bs) (τ : TIx L bs) :
    PX.DT.wtab (gP W rot c Z F bs).out.st (clip L (tB τ)) = (gP W rot c Z F bs).Ftab τ := by
  unfold PX.DT.wtab
  exact (Finset.sum_eq_single_of_mem (Sum.inr τ : (gP W rot c Z F bs).out.st.aIdx)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, rfl⟩⟩)
    (fun x hx hne => absurd (tab_newP W rot hR τ x (Finset.mem_filter.mp hx).2) hne)).trans rfl

end Tables

/-! ## The six frame clauses through a provider step -/

section Main
variable (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (c : PP.StepCfg) {V : Finset (Fin L)}
  {Zs : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
  (rot : (PP.Iv × PP.Iv × PP.Iv) → unitaryGroup (Config L) ℂ)

theorem fa_stepP (h : ZC V ⟨Zs, F, gt⟩) (hs : StepZ W.P c V Zs F bs) (hr : RotIn W.P D Zs bs V rot) :
    FAZ (QUSv.zoneStep V bs) (gP W rot c Zs F bs).out.st := by
  have hZV := QUSv.zoneStep_sub V bs
  have hG := QRS5.gateDichT W.P Zs (cc (commitBs c F bs)) bs rot hr.supp hs.gs.sep hs.cellS
  intro (c' : Fin (sPart L (cc (commitBs c F bs))).n)
  show SuppZ _ _ ((((gP W rot c Zs F bs).T c' : unitaryGroup (Config L) ℂ) :
    Op L) * (((gP W rot c Zs F bs).oldGates c' : unitaryGroup (Config L) ℂ) : Op L))
  have hO : ∀ c0 ∈ (List.finRange Zs.st.part.n).filter
      (fun c0 => decide (Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c')),
      Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c' :=
    fun c0 h0 => of_decide_eq_true (List.mem_filter.1 h0).2
  refine ⟨IntervalAverage.SupportedOn.mul' ?_ ?_, fun hc => IntervalAverage.SupportedOn.mul' ?_ ?_⟩
  · rcases hG c' with ⟨hT, -⟩ | hT
    · exact hT.mono subset_union_left
    · exact hT.mono subset_union_right
  · unfold StrongData.oldGates
    apply PX.list_prod_supported
    intro U hU
    obtain ⟨c0, hc1, rfl⟩ := List.mem_map.1 hU
    exact ((h.fa c0).1).mono
      (Finset.union_subset_union (hO c0 hc1) (Finset.compl_subset_compl.2 hZV))
  · rw [T_eqP]
    split_ifs with hex
    · have hc' : sCell (cc (commitBs c F bs)) bs (Classical.choose hex) = c' :=
        Classical.choose_spec hex
      have hV := S.guard_in_of_cell W c hs (Classical.choose hex) rfl (by rw [hc']; exact hc)
      have e := hs.cellS (Classical.choose hex)
      rw [hc'] at e
      show MFI.SupportedOn ((sPart L (cc (commitBs c F bs))).cell c') _
      rw [e]
      exact hr.supp.near _ (List.get_mem _ _) (Classical.choose hex).2 hV
    · exact IntervalAverage.supportedOn_one _
  · unfold StrongData.oldGates
    apply PX.list_prod_supported
    intro U hU
    obtain ⟨c0, hc1, rfl⟩ := List.mem_map.1 hU
    exact ((h.fa c0).2 ((hO c0 hc1).trans (hc.trans hZV))).mono (hO c0 hc1)

theorem dg_stepP (h : ZC V ⟨Zs, F, gt⟩) (hs : StepZ W.P c V Zs F bs) (hr : RotIn W.P D Zs bs V rot) :
    DiagZ (QUSv.zoneStep V bs) (gP W rot c Zs F bs).out.st := by
  have hZV := QUSv.zoneStep_sub V bs
  rintro (j | τ) hj
  · have hsub := Zs.st.part.phys_subset_rebook (sPart L (cc (commitBs c F bs))) (Zs.st.atom j.1).book
    exact h.dg j.1 ((hsub.trans hj).trans hZV)
  · have hj' : (sPart L (cc (commitBs c F bs))).phys {sCell (cc (commitBs c F bs)) bs τ} ⊆
        QUSv.zoneStep V bs := hj
    rw [Partition.phys_singleton] at hj'
    have hV := S.guard_in_of_cell W c hs τ rfl hj'
    show ((gP W rot c Zs F bs).Ftab τ).IsDiag
    rw [ftab_eq_inP W.P D Zs _ bs rot h.s hs.gs hs.cellS hr τ hV]
    exact controlled_diag D (clip L (tB τ)) _ (I1VFrame.birthOp_herm W.P Zs hs.herm _ _)
      (S.flips_in W.P Zs bs h.s h.dg hs.gs τ hV (hs.g4 τ hV))

theorem bare_commP (hs : StepZ W.P c V Zs F bs) (hr : RotIn W.P D Zs bs V rot)
    (j : {j // (gP W rot c Zs F bs).asgA j = none})
    (src : Fin L ⊕ Fin (L + 1)) (hk : (Zs.st.atom j.1).kind = .bare src) :
    Commute (Zs.st.atom j.1).op ((gP W rot c Zs F bs).Tall : Op L) := by
  obtain ⟨hd, hsupp, hbk⟩ := hs.bare j.1 src hk
  have hna : ∀ τ : TIx L bs, ¬ AsgAtom Zs (tB τ) j.1 := (asgA_none_iffP W rot j.1).mp j.2
  have hnt : ¬ (Zs.st.atom j.1).IsTable := by
    rintro ⟨K, ρ, hK⟩
    rw [hk] at hK
    cases hK
  have hdis : ∀ τ : TIx L bs, Disjoint (PX.bareSites src) (clip L (tB τ)) := fun τ =>
    Finset.disjoint_of_subset_left hbk
      (I1UBirth.disjoint_phys fun hc => hna τ ((I1UBirth.asgAtom_iff hnt).2 hc))
  exact (commute_TallP W.P Zs _ bs rot hr.ctl hd hsupp hdis).symm

theorem j5_stepP (h : ZC V ⟨Zs, F, gt⟩) (hs : StepZ W.P c V Zs F bs) (hr : RotIn W.P D Zs bs V rot) :
    J5Z (QUSv.zoneStep V bs) (gP W rot c Zs F bs).out.st := by
  have hZV := QUSv.zoneStep_sub V bs
  have hsub : ∀ K : Finset (Fin Zs.st.part.n),
      Zs.st.part.phys K ⊆ (sPart L (cc (commitBs c F bs))).phys
        (Zs.st.part.rebook (sPart L (cc (commitBs c F bs))) K) :=
    fun K => Zs.st.part.phys_subset_rebook _ K
  refine ⟨?_, ?_⟩
  · rintro (j | τ) src i hk hin hout
    · rcases i with i | q
      · exact I1MStep.commute_conj _ (bare_commP W D c rot hs hr j src hk)
          (h.j5.ord j.1 src i hk ((hsub _).trans (hin.trans hZV)) fun hs' => hout (hs'.trans (hsub _)))
      · exact I1MStep.commute_conj _ (bare_commP W D c rot hs hr j src hk)
          (h.j5.pend j.1 src q.1 hk ((hsub _).trans (hin.trans hZV))
            fun hs' => hout (hs'.trans (hsub _)))
    · change AtomKind.table _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | τ) src q hk hin hout
    · exact I1MStep.commute_conj _ (bare_commP W D c rot hs hr j src hk)
        (h.j5.pend j.1 src q.1 hk ((hsub _).trans (hin.trans hZV)) fun hs' => hout (hs'.trans (hsub _)))
    · change AtomKind.table _ _ = AtomKind.bare src at hk
      cases hk

theorem tab_stepP (h : ZC V ⟨Zs, F, gt⟩) (hs : StepZ W.P c V Zs F bs) (hr : RotIn W.P D Zs bs V rot) :
    TabLocZ (QUSv.zoneStep V bs) (gP W rot c Zs F bs).out.st (cc (commitBs c F bs)) := by
  have hZV := QUSv.zoneStep_sub V bs
  intro Pc hPc hg
  rcases PX.DT.regIn_after hs.clock hPc with ⟨hPc', hk⟩ | ⟨τ, rfl⟩
  · rw [wtab_keepP W rot hs.clock hPc' hk]
    exact h.tab Pc hPc' (hg.trans hZV)
  · have hV : clip L (I1VCompose.tS τ) ⊆ V := hg.trans hZV
    show Loc (clip L (I1VCompose.tS τ)) (PX.DT.wtab (gP W rot c Zs F bs).out.st (clip L (tB τ)))
    rw [wtab_newP W rot hs.clock τ, ftab_eq_inP W.P D Zs _ bs rot h.s hs.gs hs.cellS hr τ hV]
    have hB := S.birthOp_in W.P Zs bs h.s hs.gs τ hV
    have hU := S.sRot_in W.P D Zs bs h.s hs.gs τ hV
    exact IntervalAverage.SupportedOn.mul' (IntervalAverage.SupportedOn.mul' hU hB)
      (IntervalAverage.SupportedOn.star' hU)

theorem gap_stepP (par : I1FRun.Params) (hϑ : par.ϑ = W.ϑ) (h : ZC V ⟨Zs, F, gt⟩)
    (hs : StepZ W.P c V Zs F bs) (hr : RotIn W.P D Zs bs V rot) :
    GapZ (QUSv.zoneStep V bs) (gP W rot c Zs F bs).out.st (cc (commitBs c F bs))
      (setGates W ω o Zs gt bs) := by
  have hZV := QUSv.zoneStep_sub V bs
  intro Pc hPc hg
  rcases PX.DT.regIn_after hs.clock hPc with ⟨hPc', hk⟩ | ⟨τ, rfl⟩
  · have hsurv := (I1TStep.keep_iff hs.clock hPc').mp hk
    have hgt : setGates W ω o Zs gt bs Pc.iv = gt Pc.iv := by
      refine I1TStepAux.setGates_apply W ω o Zs bs gt Pc.iv fun q hq e => hsurv q hq ?_
      rw [e]
      exact ⟨le_rfl, le_rfl⟩
    rw [hgt, wtab_keepP W rot hs.clock hPc' hk]
    exact h.gap Pc hPc' (hg.trans hZV)
  · have hV : clip L (I1VCompose.tS τ) ⊆ V := hg.trans hZV
    have hgt : setGates W ω o Zs gt bs (bs.get τ.1).2.1 =
        birthGate W ω o Zs (bs.get τ.1) :=
      I1TStepAux.setGates_at W ω o Zs bs gt _ (List.get_mem _ _) (I1TStep.B_unique hs.clock τ)
    show (setGates W ω o Zs gt bs (bs.get τ.1).2.1).1 ≠ 0 →
      (setGates W ω o Zs gt bs (bs.get τ.1).2.1).2 ≠ 0 ∧
      ∀ z z' : Config L, (∀ i, i ∉ clip L (tB τ) → z i = z' i) → z ≠ z' →
        |(setGates W ω o Zs gt bs (bs.get τ.1).2.1).2| <
          |(PX.DT.wtab (gP W rot c Zs F bs).out.st (clip L (tB τ)) z z).re -
            (PX.DT.wtab (gP W rot c Zs F bs).out.st (clip L (tB τ)) z' z').re|
    rw [hgt, wtab_newP W rot hs.clock τ, ftab_eq_inP W.P D Zs _ bs rot h.s hs.gs hs.cellS hr τ hV]
    intro hχ
    have hA := S.birthOp_in W.P Zs bs h.s hs.gs τ hV
    have hχ' : par.ϑ (gSum (birthOp W.P Zs (tC τ) (tB τ)) (clip L (tB τ))
        (clip L (I1VCompose.tS τ)) (gB W ω o L Zs.st.k (I1VCompose.tS τ))) ≠ 0 := by
      rw [hϑ]
      exact hχ
    exact PX.DT.gap_of_gate par D τ.2 hA (S.flips_in W.P Zs bs h.s h.dg hs.gs τ hV (hs.g4 τ hV)) hχ'

theorem fr_stepP (h : ZC V ⟨Zs, F, gt⟩) (hs : StepZ W.P c V Zs F bs) (hr : RotIn W.P D Zs bs V rot) :
    FrameZ (QUSv.zoneStep V bs) (gP W rot c Zs F bs).out.st (cc (commitBs c F bs)) := by
  have hZV := QUSv.zoneStep_sub V bs
  intro (c' : Fin (sPart L (cc (commitBs c F bs))).n) hc'
  have hc'' : (sPart L (cc (commitBs c F bs))).cell c' ⊆ QUSv.zoneStep V bs := hc'
  have hO : ∀ c0 ∈ (List.finRange Zs.st.part.n).filter
      (fun c0 => decide (Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c')),
      Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c' :=
    fun c0 h0 => of_decide_eq_true (List.mem_filter.1 h0).2
  obtain ⟨lo, hlo, hok, hin⟩ := S.cellFrame_concat Zs.st F
    ((List.finRange Zs.st.part.n).filter
      (fun c0 => decide (Zs.st.part.cell c0 ⊆ (sPart L (cc (commitBs c F bs))).cell c')))
    ((List.nodup_finRange _).filter _)
    (fun c0 h0 => h.fr c0 ((hO c0 h0).trans (hc''.trans hZV)))
  have hnew : ∃ nl : List (Fac L),
      ((gP W rot c Zs F bs).T c' : Op L) = (nl.map Fac.U).prod ∧
      (∀ f ∈ nl, FacOK f ∧ ∃ q ∈ bs, f.B = q.2.1 ∧ f.S = q.2.2) ∧
      nl.Pairwise (fun f g => Disjoint (clip L f.S) (clip L g.S)) ∧
      ∀ f ∈ nl, clip L f.S ⊆ (sPart L (cc (commitBs c F bs))).cell c' := by
    rw [T_eqP]
    split_ifs with hex
    · have hc1 : sCell (cc (commitBs c F bs)) bs (Classical.choose hex) = c' :=
        Classical.choose_spec hex
      have hV := S.guard_in_of_cell W c hs (Classical.choose hex) rfl (by rw [hc1]; exact hc'')
      rw [hr.own _ hV]
      refine ⟨[⟨(sRot W.P D Zs (tC (Classical.choose hex)) (tB (Classical.choose hex)) : Op L),
        tB (Classical.choose hex), I1VCompose.tS (Classical.choose hex)⟩], by simp, ?_,
        List.pairwise_singleton _ _, ?_⟩
      · intro f hf
        rw [List.mem_singleton] at hf
        subst hf
        refine ⟨⟨I1VCompose.isU_coe _, S.sRot_in W.P D Zs bs h.s hs.gs _ hV, ?_,
          (Classical.choose hex).2, hs.clock.BS _ (List.get_mem _ _)⟩,
          bs.get (Classical.choose hex).1, List.get_mem _ _, rfl, rfl⟩
        intro i hi
        unfold sRot
        exact controlled_commute_diag (S := {i})
          (Finset.disjoint_singleton_left.2 (Finset.mem_sdiff.1 hi).2) _ _ (I1VFrame.Zs_isDiag i)
          (I1FTens.loc_Zs i)
      · intro f hf
        rw [List.mem_singleton] at hf
        subst hf
        have e := hs.cellS (Classical.choose hex)
        rw [hc1] at e
        rw [e]
    · exact ⟨[], by simp, by simp, List.Pairwise.nil, by simp⟩
  obtain ⟨nl, hnl, hn, hnd, hnc⟩ := hnew
  have hL := listOK_step c F bs hs.clock.gsub hs.clock.K3 (I1H5Frame.apart_pairwise hs.clock)
    hs.clock.BS hok nl hn hnd
  refine ⟨nl ++ lo, ?_, hL, fun f hf => ?_⟩
  · show ((gP W rot c Zs F bs).T c' : Op L) * ((gP W rot c Zs F bs).oldGates c' : Op L) = _
    rw [hnl, List.map_append, List.prod_append]
    congr 1
  · rcases List.mem_append.1 hf with hf | hf
    · exact hnc f hf
    · obtain ⟨c0, h0, hf'⟩ := hin f hf
      exact hf'.trans (hO c0 h0)

/-- **The zone bundle through a provider step** (`QUZ.zc_step` for the rotations `rot`, tables `T A T*`):
from `ZC V` of the state after the pass, the step hypotheses `StepZ` at `V` (they do not read the
rotations) and `RotIn` (supports at `V`, the rule's rotation at the in-zone births, controlled rotations),
the provider output carries `ZC (zoneStep V bs)`. -/
theorem zc_stepT (par : I1FRun.Params) (hϑ : par.ϑ = W.ϑ) (h : ZC V ⟨Zs, F, gt⟩)
    (hs : StepZ W.P c V Zs F bs) (hr : RotIn W.P D Zs bs V rot) :
    ZC (QUSv.zoneStep V bs)
      ⟨outR (gP W rot c Zs F bs) (fun _ => false), cc (commitBs c F bs),
        setGates W ω o Zs gt bs⟩ := by
  have hz := QRS5.zinv_stepT W.P Zs (cc (commitBs c F bs)) bs D h.s subset_rfl hs.gs hs.cellS rot hr.supp
    (fun _ => false)
  rw [outR_false] at hz ⊢
  exact ⟨hz, fa_stepP W D c rot h hs hr, dg_stepP W D c rot h hs hr, j5_stepP W D c rot h hs hr,
    tab_stepP W D c rot h hs hr, gap_stepP W D ω o c rot par hϑ h hs hr, fr_stepP W D c rot h hs hr⟩

end Main

end QRS5S
