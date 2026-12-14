import imbrie.GFStep
import imbrie.GFPass

/-!
# GFRun · the roster invariant along the completed run `wRunC` at an admissible history (GF round)

Design: `GF_design.md` §3.4. Work order: `GF_workorder.md` items R1, R2.

`RunM j`: at clock `j` of `wRunC` the PX clock is `j + 1`, the formal register is `I1Geom.fReg`, the
partition is coherent with it (`RS.PCoh`), and the roster invariant holds before and after the
completed pass. Carried from the metadata start `StartM` under `I1Geom.Adm` alone (no value, no gate,
no split, no `DiagT`): the pass by `GFPass.roster_wPassC`, the step by `GFStep.roster_opStep` with the
coarsening (`I1TAdm.coarsen_of`), the new cells (`I1TAdm.cellS_of`) and `C ⊆ B ⊆ S` from `Adm`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open ImbrieModel PX.PW PX.RS PX.FC

variable {L : ℕ}

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The metadata invariant of clock `j` of `wRunC`.** -/
structure RunM (j : ℕ) : Prop where
  k : (wRunC par W D ω o Y0 F0 H j).Y.st.k = j + 1
  F : (wRunC par W D ω o Y0 F0 H j).F = I1Geom.fReg W.par H j
  pcoh : PCoh (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  roster : Roster W.P (wRunC par W D ω o Y0 F0 H j).Y
  rosterZ : Roster W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))

variable {par W D ω o Y0 F0 H}

/-- **R1. The PX clock and the formal register of `wRunC`** (as `I1UBirth.wRun_F`; the register
evolves by the commits alone). -/
theorem kF_wRunC (hk : Y0.st.k = 1) (hF : I1OpStep.cc F0 = I1Geom.reg0)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (j : ℕ) :
    (wRunC par W D ω o Y0 F0 H j).Y.st.k = j + 1 ∧
      (wRunC par W D ω o Y0 F0 H j).F = I1Geom.fReg W.par H j := by
  have hclk : ∀ j, (wRunC par W D ω o Y0 F0 H j).Y.st.k = Y0.st.k + j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      show (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.k + 1 = Y0.st.k + (j + 1)
      rw [show (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.k =
        (wRunC par W D ω o Y0 F0 H j).Y.st.k from rfl, ih]
      omega
  refine ⟨by rw [hclk, hk]; omega, ?_⟩
  induction j with
  | zero =>
    show I1OpStep.cc F0 = (H.filter (fun β => decide (β.k < 0))).foldl (I1Geom.commitRec W.par) I1Geom.reg0
    have e : H.filter (fun β => decide (β.k < 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro β _
      simp
    simp only [hF, e, List.foldl_nil]
  | succ j ih =>
    show I1OpStep.cc (I1OpStep.commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
      (wRunC par W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j)) = I1Geom.fReg W.par H (j + 1)
    have hc : cfg W.par (1 + j) = W.par.cfg j :=
      (congrArg (cfg W.par) (Nat.add_comm 1 j)).trans (cfg_succ W.par j)
    rw [hclk, hk, ih, hc, I1OpRun.commitBs_birthsAt]
    have hf : I1Geom.fReg W.par H (j + 1) = (H.filter (fun β => decide (β.k = j))).foldl
        (I1Geom.commitRec W.par) (I1Geom.fReg W.par H j) := by
      unfold I1Geom.fReg
      rw [I1OpRun.filter_lt_succ hs j, List.foldl_append]
    rw [hf]
    apply I1OpStep.cc_of
    · exact I1Hist.fReg_waiting' W.par _ _ (I1Hist.fReg_waiting W.par H j)
    · exact I1Hist.fold_origins W.par _ _ (I1Hist.fReg_origins W.par H j)

/-- **R2. The metadata invariant at every clock of `wRunC`**, from the metadata start under
`I1Geom.Adm`. -/
theorem runM_wRunC (hP : W.P.Valid) (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0) :
    ∀ j, RunM par W D ω o Y0 F0 H j := by
  have hkF := fun j => kF_wRunC (par := par) (W := W) (D := D) (ω := ω) (o := o) hs.k hs.reg hH.1 j
  intro j
  induction j with
  | zero =>
    have hR0 : Roster W.P (wRunC par W D ω o Y0 F0 H 0).Y :=
      ⟨hs.roster.st, ⟨hs.roster.p2.ival, hs.roster.p2.sub, hs.roster.p2.anchor⟩,
        ⟨hs.roster.p3.npos, hs.roster.p3.grade, hs.roster.p3.reach⟩⟩
    exact ⟨(hkF 0).1, (hkF 0).2, hs.pcoh, hR0, roster_wPassC par W _ hP hR0⟩
  | succ j ih =>
    set x := wRunC par W D ω o Y0 F0 H j with hx
    have hd' : (I1OpStep.commitBs (cfg W.par x.Y.st.k) x.F (I1OpRun.birthsAt H j)).cells.Pairwise
        (fun c c' => ¬ c.Meets c') := by
      have e : (wRunC par W D ω o Y0 F0 H (j + 1)).F.cells =
          (I1OpStep.commitBs (cfg W.par x.Y.st.k) x.F (I1OpRun.birthsAt H j)).cells := rfl
      rw [← e, (hkF (j + 1)).2]
      exact (I1Geom.fwf hH (j + 1)).cells_disjoint
    have hC : I1TStep.ClockH x.F (I1OpRun.birthsAt H j) := by
      rw [ih.F]; exact I1TAdm.clockH_of_adm hH j
    have hPO : I1TAdm.PartOK (wPassC par W x).st x.F := fun c => by
      rcases hb : x.Y.st.isPart c with _ | _
      · obtain ⟨i, hi, -⟩ := ih.pcoh.free c hb
        exact Or.inr ⟨i, hi⟩
      · obtain ⟨d, hd, he⟩ := ih.pcoh.stored c hb
        exact Or.inl ⟨d, hd, he⟩
    have hco := I1TAdm.coarsen_of (Z := wPassC par W x) (c := cfg W.par x.Y.st.k)
      (bs := I1OpRun.birthsAt H j) hPO hd'
    have hcell := I1TAdm.cellS_of (L := L) (c := cfg W.par x.Y.st.k) hC hd'
    have hCS : ∀ τ : I1OpStep.TIx L (I1OpRun.birthsAt H j), clip L (I1OpStep.tC τ) ⊆ clip L (I1VCompose.tS τ) := by
      intro τ
      obtain ⟨β, hβ, -, he⟩ := rec_of_tix (H := H) τ
      have h1 := (hH.2.2 β hβ).CB
      have h2 := (hH.2.2 β hβ).BS
      show clip L ((I1OpRun.birthsAt H j).get τ.1).1 ⊆ clip L ((I1OpRun.birthsAt H j).get τ.1).2.2
      rw [he]
      exact clip_mono (PP.A2.sub_trans h1 h2)
    have hR1 := roster_opStep W.P hP D (cfg W.par x.Y.st.k) (wPassC par W x) x.F (I1OpRun.birthsAt H j)
      ih.rosterZ hco hcell hCS
    have hpc := pcoh_opStep W.P D (cfg W.par x.Y.st.k) (wPassC par W x) x.F (I1OpRun.birthsAt H j) hd'
    exact ⟨(hkF (j + 1)).1, (hkF (j + 1)).2, hpc, hR1, roster_wPassC par W _ hP hR1⟩

end Run

end PX.GF
