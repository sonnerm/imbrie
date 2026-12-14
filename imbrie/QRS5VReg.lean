import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRS5PRow
import imbrie.QRS5VStmt
import imbrie.QUGCbStmt
import imbrie.QUGCeRun
import imbrie.QUGSepWit
import imbrie.QUO2aRun
import imbrie.QUO2bHerm
import imbrie.QUZiRun
import imbrie.QUZjForm

/-! # QRS5VReg · W1: `reg` of any provider with controlled rotations (tables mode `false`)

Round of 2026-12-09, item S5V (W1). Work order `imbrie/QRS5V_workorder.md`; log `imbrie/QR_S5V_log.md`.
New file. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS

namespace QRS5V

open I1OpStep I1OpRun QUO2aRun QPRun QPT1Def QPT1Price QPRLT1
open QUGCbStmt QUGCeRun

variable {L : ℕ}

theorem FBf_opStepT (P : PX.Params) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (m : Fin bs.length → Bool)
    (hctl : ∀ i : Fin bs.length, ∃ U : BHFibers.Outside (clip L (bs.get i).2.1) →
      unitaryGroup (BHFibers.Inside (clip L (bs.get i).2.1)) ℂ,
      t i = BHFibers.controlled (clip L (bs.get i).2.1) U)
    (hZ : I1VFrame.FBf Z.st F) :
    I1VFrame.FBf (QUO2aRun.opStepT P c Z F bs t m).1.st (cc (commitBs c F bs)) := by
  intro c' i hi
  have hcov := I1VFrame.cores_commitBs_cover c bs F
  have hold : ∀ Pc ∈ F.cores, i ∉ clip L Pc.iv := by
    intro Pc hPc hiP
    obtain ⟨Pc', h', hsub⟩ := hcov.1 Pc hPc
    exact hi Pc' h' (clip_mono hsub hiP)
  have hnew : ∀ q ∈ bs, i ∉ clip L q.2.1 := by
    intro q hq hiq
    obtain ⟨Pc', h', hsub⟩ := hcov.2 q hq
    exact hi Pc' h' (clip_mono hsub hiq)
  show Commute (((stepDataT P Z (cc (commitBs c F bs)) bs t).T c' : Op L) *
      ((stepDataT P Z (cc (commitBs c F bs)) bs t).oldGates c' : Op L)) (I1FTens.Zs i)
  refine Commute.mul_left ?_ ?_
  · dsimp only [stepDataT, stepStrongT]
    split_ifs with hex
    · obtain ⟨U, hU⟩ := hctl (Classical.choose hex).1
      rw [hU]
      refine controlled_commute_diag (S := {i}) ?_ _ _ (I1VFrame.Zs_isDiag i) (I1FTens.loc_Zs i)
      rw [Finset.disjoint_singleton_left]
      exact hnew _ (List.get_mem _ _)
    · exact Commute.one_left _
  · unfold StrongData.oldGates
    rw [I1VFrame.coe_list_prod]
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c0, -, rfl⟩ := List.mem_map.1 hu
    exact hZ c0 i hold

/-- `QUGSep.tabBook_step` for a step with arbitrary rotations (the tables are written by the run, mode
`false`; kinds, bookings and the partition do not see the rotations). -/
theorem tabBook_stepT (P : PX.Params) (Z : GState L) (F : PP.Reg) (c : PP.StepCfg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (hR : I1TStep.ClockH F bs)
    (hd' : (commitBs c F bs).cells.Pairwise (fun c c' => ¬ c.Meets c')) (h : QUGSep.TabBook Z.st F) :
    QUGSep.TabBook (outR (stepDataT P Z (cc (commitBs c F bs)) bs t) (fun _ => false)).st
      (cc (commitBs c F bs)) := by
  rintro (j | τ) K ρ hk
  · obtain ⟨d, hd, hK, hb⟩ := h j.1 K ρ hk
    obtain ⟨d', hd'm, hsub⟩ := I1TAdm.commitBs_cells_sub c bs F d hd
    refine ⟨d', hd'm, hK.trans (clip_mono hsub), ?_⟩
    intro y hy
    rw [Partition.mem_phys] at hy
    have hy' := (Finset.mem_filter.1 hy).2
    obtain ⟨z, hz⟩ := hy'
    rw [Finset.mem_inter] at hz
    have hzd : z ∈ clip L d' := clip_mono hsub (hb hz.2)
    have e1 := partOf_stored L (commitBs c F bs).cells hd' d' hd'm z hzd
    have e2 : (sPart L (cc (commitBs c F bs))).cellOf z =
        (sPart L (cc (commitBs c F bs))).cellOf y :=
      (sPart L (cc (commitBs c F bs))).cellOf_eq hz.1
    have hy2 := (sPart L (cc (commitBs c F bs))).mem_cellOf y
    change y ∈ (partOf L (commitBs c F bs).cells).cell ((partOf L (commitBs c F bs).cells).cellOf y)
      at hy2
    change (partOf L (commitBs c F bs).cells).cellOf z = (partOf L (commitBs c F bs).cells).cellOf y
      at e2
    rw [← e2, e1] at hy2
    exact hy2
  · change AtomKind.table (clip L (tB τ)) _ = AtomKind.table K ρ at hk
    injection hk with h1 h2
    subst h1
    refine ⟨I1VCompose.tS τ, I1TAdm.guard_mem_commitBs c bs F (I1TAdm.guards_notSub hR) _
      (List.get_mem _ _), clip_mono (hR.BS _ (List.get_mem _ _)), ?_⟩
    change (sPart L (cc (commitBs c F bs))).phys {sCell (cc (commitBs c F bs)) bs τ} ⊆ _
    rw [Partition.phys_singleton, I1TAdm.cellS_of hR hd' τ]


section Prov
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **W1. `RegF` along the run of ANY provider with controlled rotations** (tables mode `false`). -/
theorem regF_prov {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) {y : coords e → ℝ} (RR : QRS5P.RowReg F par' γ L e r y)
    (R : Prov L)
    (hctl : ∀ k (c : PP.Iv × PP.Iv × PP.Iv) (Z : GState L),
      ∃ U : BHFibers.Outside (clip L c.2.1) → unitaryGroup (BHFibers.Inside (clip L c.2.1)) ℂ,
        R k c Z = BHFibers.controlled (clip L c.2.1) U) :
    ∀ k < jOf F.par e, QUZ.RegF (runR F par' γ L e r R (fun _ _ => false) y k) := by
  have hJ : jOf F.par e = j := QUSur.jOf_wit hL hW
  have hM := QRS5P.provMR RR R (fun _ _ => false)
  have hF : ∀ k ≤ jOf F.par e, (runR F par' γ L e r R (fun _ _ => false) y k).F =
      I1Geom.fReg F.par (decH r.1) k := fun k hk => (hM k hk).F
  have h0 : PX.GF.StartS (startL F par' γ L e r y) :=
    QUSup.startS_fstartY_any _ (F.n γ) (maskL e r) (ofBox e y) 0 L (F.plus L)
  have hfb0 : I1VFrame.FBf (startL F par' γ L e r y).st (cc I1Geom.reg0) := by
    intro c i _
    show Commute (((1 : unitaryGroup (Config L) ℂ)) : Op L) (I1FTens.Zs i)
    rw [OneMemClass.coe_one]
    exact Commute.one_left _
  have hord : ∀ k ≤ jOf F.par e,
      I1VFrame.FBf (runR F par' γ L e r R (fun _ _ => false) y k).Y.st
        (runR F par' γ L e r R (fun _ _ => false) y k).F ∧
      PX.DT.RegOrd (runR F par' γ L e r R (fun _ _ => false) y k).F ∧
      QUGSep.TabBook (runR F par' γ L e r R (fun _ _ => false) y k).Y.st
        (runR F par' γ L e r R (fun _ _ => false) y k).F ∧
      I1TAdm.StoredOK (runR F par' γ L e r R (fun _ _ => false) y k).Y.st
        (runR F par' γ L e r R (fun _ _ => false) y k).F := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hfb0, ?_, fun j K ρ hk => absurd ⟨K, ρ, hk⟩ (h0.notab j), fun d hd => ?_⟩
      · show PX.DT.RegOrd (cc I1Geom.reg0)
        unfold PX.DT.RegOrd
        have : (cc I1Geom.reg0).cores = [] := rfl
        rw [this]
        exact List.Pairwise.nil
      · have hd' : d ∈ (cc I1Geom.reg0).cells := hd
        have : (cc I1Geom.reg0).cells = [] := rfl
        rw [this] at hd'
        exact absurd hd' List.not_mem_nil
    | succ k ih =>
      intro hk
      obtain ⟨hf, ho, htb, -⟩ := ih (by omega)
      have hCk : I1TStep.ClockH (runR F par' γ L e r R (fun _ _ => false) y k).F
          (birthsAt (decH r.1) k) := by
        rw [hF k (by omega)]
        exact RR.hck k (by omega)
      have hcl : (runR F par' γ L e r R (fun _ _ => false) y (k + 1)).F.cells.Pairwise
          (fun c c' => ¬ c.Meets c') := by
        rw [hF (k + 1) hk]
        exact RR.hfd _ hk
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact FBf_opStepT (WT F par' γ (ofBox e y)).P _ _ _ _ _ (fun _ => false)
          (fun i => hctl k _ _) hf
      · exact PX.DT.regOrd_commitBs hCk ho
      · exact tabBook_stepT (WT F par' γ (ofBox e y)).P _ _ _ _ _ hCk hcl
          (QUGSep.tabBook_wPassC_of _ htb)
      · exact (I1TAdm.partOK_partOf (L := L) _ hcl).2
  intro k hk
  obtain ⟨hf, ho, htb, hst⟩ := hord k hk.le
  have hFk := hF k hk.le
  have hck := RR.hck k hk
  refine ⟨(QUO2b.hermSt_wRunR h0.herm k).1, hf, ?_, ho, ?_, ?_, htb, hst⟩
  · rw [hFk]; exact hck.regDisj
  · intro Pc hPc hne
    have hpart : (runR F par' γ L e r R (fun _ _ => false) y k).Y.st.part =
        (runLD F par' γ L e r (F.D L) y k).Y.st.part := by
      have := part_runR_point (F := F) (par' := par') (γ := γ) (e := e) r R (ownAt F γ L e y)
        (fun _ _ => false) (fun _ _ => false) y y k
      rw [this, runR_own]
      rfl
    have hFl : (runR F par' γ L e r R (fun _ _ => false) y k).F =
        (runLD F par' γ L e r (F.D L) y k).F := by
      rw [hFk, QUGCdPair.runLD_F]
      rfl
    rw [hFl] at hPc
    rw [hpart]
    exact QUGCdReg2.gcell_runLD hW (F.D L) y (t := k) (by omega) Pc hPc hne
  · rw [hFk]; exact hck.K3

/-- The run's own provider is controlled on every `B`. -/
theorem ownAt_ctl (x : coords e → ℝ) (k : ℕ) (c : PP.Iv × PP.Iv × PP.Iv) (Z : GState L) :
    ∃ U : BHFibers.Outside (clip L c.2.1) → unitaryGroup (BHFibers.Inside (clip L c.2.1)) ℂ,
      ownAt F γ L e x k c Z = BHFibers.controlled (clip L c.2.1) U :=
  ⟨_, rfl⟩

theorem regF_own {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) {y : coords e → ℝ} (RR : QRS5P.RowReg F par' γ L e r y) :
    ∀ k < jOf F.par e, QUZ.RegF (runR F par' γ L e r (ownAt F γ L e y) (fun _ _ => false) y k) :=
  regF_prov hL hW RR _ (ownAt_ctl y)

theorem regF_ringFrz {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) {y : coords e → ℝ} (RR : QRS5P.RowReg F par' γ L e r y)
    (T : Bix → Prop) (x : coords e → ℝ) :
    ∀ k < jOf F.par e, QUZ.RegF (runR F par' γ L e r
      (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y) (fun _ _ => false) y k) := by
  refine regF_prov hL hW RR _ fun k c Z => ?_
  unfold QPD8b.ringFrz mixProv frzProv framesR framesW
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **W1 in the frozen `RegProvStmt` form.** -/
theorem regProv_stmt {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (L : ℕ) (e : CD.Key) :
    RegProvStmt F par' γ L e := by
  intro n r hne y hy R hR k hk
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hne
  exact regF_prov hL hW (QRS5P.rowReg hL hne hy) R hR k hk

end Prov

end QRS5V
