import imbrie.GFSP2Split
import imbrie.GFSP2Pass
import imbrie.GFOp
import imbrie.FCCover
import imbrie.I1OpStep
import imbrie.I1OpRun

/-!
# GFSP2Run · the support invariant along `wRunC` (GF SP2; the statements of `GFSP2Defs` with the
definitions unfolded, to avoid an import cycle)

`RunSC j` has exactly the fields of `GFSP2Defs.RunS j`; `diagC j` is `GFSP2Defs.SplitDiagC j`; the
start is `GFSP2Defs.StartS` field by field.

Per clock `j` (route of `GF_SP2_log.md` §4):

* (G1) at clock `j` (`gcell_wRunC`): `I1TAdm.gcell_of` with `StoredOK` (empty register at clock `0`; the
  partition of the stored cells after a step), `I1Geom.guard_in_cell` and (K3) of `ClockH`;
* the pass (`pass_wRunC`): `PrimOK` for `compPrimT` (`primOK_TC`, needing `diagC j`), then
  `sinv_cpassC`, `herm_cpassC`, `x2_cpassC`, `FA_cpassC`, `FC.tabCoh_cpassC`;
* `SuppC` at clock `j` (`suppC_of`): `I1MPass.suppA_of`, (X2), `I1MPass.suppP_of`;
* the step (`runSC_succ`): `OpH` at `j` (`GFOp.opH_wRunC`), `birthLoc_of`, `birthSep_of` ((F-c) after
  the pass is `SInv.diag`), then `I1MStep.sinv_step`, `x2_opStep`, `I1VFrame.FA_opStep`,
  `I1WHerm.herm_out`, `I1TStep.tabCoh_opStep`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF.SP2

open ImbrieModel PX.PW PX.RS I1OpStep I1OpRun PX.FC

variable {L : ℕ}

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- The fields of `GFSP2Defs.RunS`. -/
structure RunSC (j : ℕ) : Prop where
  s : I1MPass.SInv (wRunC par W D ω o Y0 F0 H j).Y.st
  x2 : I1MStep.X2 (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  FA : I1VFrame.FA (wRunC par W D ω o Y0 F0 H j).Y.st
  herm : I1WHerm.HermSt (wRunC par W D ω o Y0 F0 H j).Y.st
  tab : I1TCover.TabCoh (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F

/-- `GFSP2Defs.SplitDiagC`. -/
def diagC (j : ℕ) : Prop :=
  ∀ i, (I1WTRun.splitT par (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
    (wRunC par W D ω o Y0 F0 H j).gt ((wRunC par W D ω o Y0 F0 H j).Y.st.ord.entry i).op).IsDiag

/-- The support facts of the state after the pass of clock `j`. -/
structure PassSC (j : ℕ) : Prop where
  s : I1MPass.SInv (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st
  x2 : I1MStep.X2 (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st (wRunC par W D ω o Y0 F0 H j).F
  FA : I1VFrame.FA (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st
  herm : I1WHerm.HermSt (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st
  tab : I1TCover.TabCoh (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st (wRunC par W D ω o Y0 F0 H j).F

variable {par W D ω o Y0 F0 H}

/-- The cells of the register after the commits of clock `j` are disjoint. -/
theorem cells_succ (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0) (j : ℕ) :
    (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (wRunC par W D ω o Y0 F0 H j).F
      (birthsAt H j)).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
  have e : (wRunC par W D ω o Y0 F0 H (j + 1)).F.cells =
      (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (wRunC par W D ω o Y0 F0 H j).F
        (birthsAt H j)).cells := rfl
  rw [← e, (kF_wRunC (par := par) (W := W) (D := D) (ω := ω) (o := o) hs.k hs.reg hH.1 (j + 1)).2]
  exact (I1Geom.fwf hH (j + 1)).cells_disjoint

/-- `ClockH` at clock `j`. -/
theorem clockH_wRunC (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0) (j : ℕ) :
    I1TStep.ClockH (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j) := by
  rw [(kF_wRunC (par := par) (W := W) (D := D) (ω := ω) (o := o) hs.k hs.reg hH.1 j).2]
  exact I1TAdm.clockH_of_adm hH j

/-- The partition of clock `j` against the stored cells of its register. -/
theorem storedOK_wRunC (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0) :
    ∀ j, I1TAdm.StoredOK (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  | 0 => by
    intro d hd
    have e : (wRunC par W D ω o Y0 F0 H 0).F = cc F0 := rfl
    rw [e, hs.reg] at hd
    exact absurd hd (by simp [I1Geom.reg0])
  | j + 1 =>
    (I1TAdm.partOK_partOf (L := L) (cc (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
      (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j))) (cells_succ hH hs j)).2

/-- **(G1) at clock `j`**: every guard of a core meeting `Λ` lies in one cell. -/
theorem gcell_wRunC (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0) (j : ℕ) :
    ∀ Pc ∈ (wRunC par W D ω o Y0 F0 H j).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c, clip L Pc.guard ⊆ (wRunC par W D ω o Y0 F0 H j).Y.st.part.cell c := by
  refine I1TAdm.gcell_of (storedOK_wRunC hH hs j) ?_ (clockH_wRunC hH hs j).K3
  rw [(kF_wRunC (par := par) (W := W) (D := D) (ω := ω) (o := o) hs.k hs.reg hH.1 j).2]
  exact I1Geom.guard_in_cell hH j

/-- **The pass of clock `j`** keeps the support facts. -/
theorem pass_wRunC (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0) {j : ℕ}
    (hR : RunSC par W D ω o Y0 F0 H j) (hD : diagC par W D ω o Y0 F0 H j) :
    PassSC par W D ω o Y0 F0 H j := by
  set x := wRunC par W D ω o Y0 F0 H j
  have hπ := primOK_TC par W.P x.gt hR.s.passSupp hR.FA hR.herm hR.x2 (gcell_wRunC hH hs j)
    (clockH_wRunC hH hs j).K3 hD
  exact ⟨sinv_cpassC W.P x.Y _ _ hπ hR.s, x2_cpassC W.P x.Y _ _ _ hR.x2, FA_cpassC W.P x.Y _ _ hR.FA,
    herm_cpassC W.P x.Y _ _ hR.herm (fun i => splitT_herm_ord par x.gt hR.herm i),
    tabCoh_cpassC W.P _ _ hR.tab⟩

/-- **`SuppC` from the support facts after the pass.** -/
theorem suppC_of {j : ℕ} (h : PassSC par W D ω o Y0 F0 H j) :
    SuppC (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F :=
  ⟨I1MPass.suppA_of h.s, fun k K ρ hk Pc hPc hcl => h.x2 k K ρ hk Pc hPc hcl, I1MPass.suppP_of h.s⟩

/-- **The step of clock `j`.** -/
theorem runSC_succ (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) {j : ℕ} (hR : RunSC par W D ω o Y0 F0 H j)
    (hD : diagC par W D ω o Y0 F0 H j) : RunSC par W D ω o Y0 F0 H (j + 1) := by
  have hH := (adm_of_admC hA).1
  have hZ := pass_wRunC hH hs hR hD
  have hO := opH_wRunC hA hS hP hs j (suppC_of hZ)
  have hM := runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs j
  set x := wRunC par W D ω o Y0 F0 H j with hx
  have hC : I1TStep.ClockH x.F (birthsAt H j) := clockH_wRunC hH hs j
  have hd' := cells_succ (par := par) (D := D) (ω := ω) (o := o) hH hs j
  have hcell := I1TAdm.cellS_of (L := L) (c := cfg W.par x.Y.st.k) hC hd'
  have hloc := I1TAdmOp.birthLoc_of hC hZ.tab hO hcell
  have hsep := I1TAdmOp.birthSep_of hC hZ.tab hO (fun k => hZ.s.diag k) hcell
  have hPO : I1TAdm.PartOK (wPassC par W x).st x.F := fun c => by
    rcases hb : x.Y.st.isPart c with _ | _
    · obtain ⟨i, hi, -⟩ := hM.pcoh.free c hb
      exact Or.inr ⟨i, hi⟩
    · obtain ⟨d, hd, he⟩ := hM.pcoh.stored c hb
      exact Or.inl ⟨d, hd, he⟩
  have hco := I1TAdm.coarsen_of (Z := wPassC par W x) (c := cfg W.par x.Y.st.k)
    (bs := birthsAt H j) hPO hd'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact I1MStep.sinv_step W.P D (wPassC par W x) _ (birthsAt H j) hZ.s hZ.herm hloc hsep hco
  · exact I1MStep.x2_opStep W.P D _ _ _ _ hZ.x2 hZ.tab hC hloc hsep hcell
  · exact I1VFrame.FA_opStep W.P D (wPassC par W x) (birthsAt H j) _ _ hZ.FA hloc
  · exact I1WHerm.herm_out _ hZ.herm
  · exact I1TStep.tabCoh_opStep D hZ.tab hC

/-- **The support invariant at the start.** -/
theorem runSC_zero (hs : StartM W.P Y0 F0) (h0s : I1MPass.SInv Y0.st) (h0A : I1VFrame.FA Y0.st)
    (h0H : I1WHerm.HermSt Y0.st) (h0t : ∀ j, ¬ (Y0.st.atom j).IsTable) :
    RunSC par W D ω o Y0 F0 H 0 := by
  have hc : (wRunC par W D ω o Y0 F0 H 0).F.cores = [] := by
    show (cc F0).cores = []
    rw [hs.reg]
    rfl
  refine ⟨h0s, fun j K ρ hk => absurd ⟨K, ρ, hk⟩ (h0t j), h0A, h0H, ⟨?_, ?_, ?_⟩⟩
  · intro j K ρ hk
    exact absurd ⟨K, ρ, hk⟩ (h0t j)
  · intro Pc hPc
    rw [hc] at hPc
    exact absurd hPc List.not_mem_nil
  · intro j _ K hj
    obtain ⟨ρ, hρ⟩ := hj
    exact absurd ⟨K, ρ, hρ⟩ (h0t j)

/-- **The support invariant up to a horizon.** -/
theorem runSC_upto (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) (h0s : I1MPass.SInv Y0.st) (h0A : I1VFrame.FA Y0.st)
    (h0H : I1WHerm.HermSt Y0.st) (h0t : ∀ j, ¬ (Y0.st.atom j).IsTable) (N : ℕ)
    (hD : ∀ j < N, diagC par W D ω o Y0 F0 H j) :
    ∀ j ≤ N, RunSC par W D ω o Y0 F0 H j := by
  intro j
  induction j with
  | zero => exact fun _ => runSC_zero hs h0s h0A h0H h0t
  | succ j ih =>
    intro hj
    exact runSC_succ hA hS hP hs (ih (by omega)) (hD j (by omega))

/-- **`SuppC` up to a horizon.** -/
theorem suppC_upto (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) (h0s : I1MPass.SInv Y0.st) (h0A : I1VFrame.FA Y0.st)
    (h0H : I1WHerm.HermSt Y0.st) (h0t : ∀ j, ¬ (Y0.st.atom j).IsTable) (N : ℕ)
    (hD : ∀ j ≤ N, diagC par W D ω o Y0 F0 H j) :
    ∀ j ≤ N, SuppC (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F := by
  intro j hj
  have hR := runSC_upto hA hS hP hs h0s h0A h0H h0t N (fun i hi => hD i hi.le) j hj
  exact suppC_of (pass_wRunC (adm_of_admC hA).1 hs hR (hD j hj))

end Run

end PX.GF.SP2
