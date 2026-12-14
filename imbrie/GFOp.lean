import imbrie.GFRun
import imbrie.I1TAdmOp

/-!
# GFOp · (G4), finiteness, (P2), (A2) and (A0) at every clock of `wRunC` (GF round)

Design: `GF_design.md` §§2, 3.5. Work order: `GF_workorder.md` item G1.

At an admissible history (`AdmC`: upstream's `FH.Adm` with the run's own guard and the mask oracle)
from a metadata start (`StartM`), at every clock `j` of `wRunC`, on the state `Z_j` after the completed
pass:

* **(G4)** `g4_wRunC` (item G1): the base of an assigned pending record lies in `B`. Only `I1Geom.Adm`
  (its (A1) collar), the schedule link `Sched` and the roster invariant are used: (P2), (P3) bound the
  extent within `s (p − n_o) < 3 a_{k+1} ≤ ⌈K_0 a_k⌉` cells of `Σ(I_o) ⊆ πC`, and `B` contains the full
  preimage of the quotient collar of `C` (as `RP.rpst_asgPend_base` on the rule's run).
* **finiteness** `pendFin_wRunC` (proved): an assigned pending record has grade `< b_k`; per-grade
  finiteness of the roster.
* **(P2)** `orig_wRunC` (proved): origins are nonempty.
* **(A2)** `GFDefs.a2_of_admC` (proved); **(A0)** `GFDefs.CB_of_admC` (proved).
* **`opH_wRunC`** (proved from the above): T5's `OpH` at clock `j`, the three support clauses
  (`SuppC`, values) being the only further hypothesis.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open ImbrieModel PX.PW PX.RS PX.FC

variable {L : ℕ}

section Op
variable {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- (A1) read on a formal register: the quantum interval of an admissible record contains the full
preimage of the quotient collar of its waiting interval (as `PP.A2b.cand_contains`). -/
theorem collar_sub_B {par : PP.RegParams} {H : I1Hist.Hist} (hH : I1Geom.Adm par H)
    {β : PX.FH.BirthRec} (hβ : β ∈ H) :
    (PP.preimage (I1Geom.fReg par H β.k).cells β.C (par.cfg β.k).collar).Sub β.B := by
  have hW := I1Geom.fwf hH β.k
  set R := I1Geom.fReg par H β.k
  have hcore : ∀ P ∈ R.cores, R.NoCut P.iv := fun P hP => PP.A2_core_noCut par R hW.k1 P hP
  have hs := PP.A2.closureLoop_spec (par.cfg β.k) R
    (PP.sortIvs ((R.waiting.filter (fun w => decide (w.iv ≠ β.C))).map PP.Wait.iv))
    (PP.preimage R.cells β.C (par.cfg β.k).collar) hcore R.cores.length
    (PP.preimage R.cells β.C (par.cfg β.k).collar) none none (by simp) (by simp)
  have hu := PP.unionOfCells_preimage R.cells hW.cells_disjoint β.C (par.cfg β.k).collar
  have hB0 : R.NoCut (PP.preimage R.cells β.C (par.cfg β.k).collar) :=
    PP.A2.A2_unionOfCells_noCut' R hW.k2 _ hu.1
  have h := (hH.2.2 β hβ).clos
  unfold PP.Reg.cand at h
  dsimp only at h
  exact (hs.2 β.B h hB0).1

/-- The paper's (G4) step at one record: a pending base whose extent beyond `I_o` has fewer than `d`
cells lies in any `B` containing the `d`-collar preimage of a `C ⊇ I_o` (`RS.rsG_left`, `rsG_right`). -/
theorem g4_of {P : Params} {Z : GState L} {F : PP.Reg} (hPC : PCoh Z.st F)
    (hd : F.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hR : Roster P Z) (C B : PP.Iv) (d : ℕ)
    (hcol : (PP.preimage F.cells C d).Sub B) (q : Z.st.pend.idx) (hIC : (Z.ori q).I ⊆ clip L C)
    (hcnt : ((Z.st.pend.entry q).base \ Z.st.part.meeting (Z.ori q).I).card < d) :
    Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L B := by
  have hBk : PV.IsIval (Z.st.pend.entry q).base := (hR.st.pendBk q).2
  obtain ⟨y0, hy0⟩ := (hR.p2.ival q).2
  have hsubI := hR.p2.sub q
  intro y hy
  rw [mem_clip]
  by_contra hyB
  have hyP : ¬ ((PP.preimage F.cells C d).lo ≤ (y.val : ℤ) ∧
      (y.val : ℤ) ≤ (PP.preimage F.cells C d).hi) :=
    fun h => hyB ⟨hcol.1.trans h.1, h.2.trans hcol.2⟩
  rcases not_and_or.1 hyP with h1 | h1
  · have := rsG_left hPC hd _ hBk _ C hsubI hIC y0 hy0 d y hy (not_le.1 h1)
    omega
  · have := rsG_right hPC hd _ hBk _ C hsubI hIC y0 hy0 d y hy (not_le.1 h1)
    omega

/-- **G1. (G4) at every clock of `wRunC`.** -/
theorem g4_wRunC (hS : Sched W.P W.par) (hP : W.P.Valid) (hH : I1Geom.Adm W.par H)
    (hs : StartM W.P Y0 F0) (j : ℕ) :
    ∀ (τ : I1OpStep.TIx L (I1OpRun.birthsAt H j)) (q : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.idx),
      AsgPend W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (I1OpStep.tC τ) q →
        (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.phys
            ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).base ⊆ clip L (I1OpStep.tB τ) := by
  intro τ q hq
  have hM := runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs j
  obtain ⟨β, hβ, hk, he⟩ := rec_of_tix (H := H) τ
  have hC : I1OpStep.tC τ = β.C := by
    show ((I1OpRun.birthsAt H j).get τ.1).1 = β.C
    rw [he]
  have hB : I1OpStep.tB τ = β.B := by
    show ((I1OpRun.birthsAt H j).get τ.1).2.1 = β.B
    rw [he]
  rw [hC] at hq
  rw [hB]
  have hd : (wRunC par W D ω o Y0 F0 H j).F.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [hM.F]; exact (I1Geom.fwf hH j).cells_disjoint
  have hcol := collar_sub_B hH hβ
  rw [hk, ← hM.F] at hcol
  obtain ⟨hgr, -, hIC⟩ := hq
  have hPC : PCoh (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st (wRunC par W D ω o Y0 F0 H j).F :=
    ⟨hM.pcoh.stored, hM.pcoh.free⟩
  refine g4_of hPC hd hM.rosterZ β.C β.B _ hcol q hIC ?_
  have hreach := hM.rosterZ.p3.reach q
  have hs3 : W.P.s = 3 := hS.s
  have hZk : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.k = j + 1 := hM.k
  have hb : W.P.b (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.k = W.par.a (j + 2) := by
    rw [hZk]; exact hS.a (j + 2)
  rw [hb] at hgr
  rw [hs3] at hreach
  have hcol3 : 3 * W.par.a (j + 2) ≤ (W.par.cfg j).collar := by
    show 3 * W.par.a (j + 2) ≤ ⌈W.par.K0 * (W.par.a (j + 1) : ℝ)⌉₊
    have hK0 := W.par.K0_ge
    have hr := W.par.hi_ratio (j + 1)
    have ha : (0 : ℝ) ≤ W.par.a (j + 1) := Nat.cast_nonneg _
    have hsc : ((PP.sCells : ℕ) : ℝ) = 3 := by norm_num [PP.sCells]
    rw [hsc] at hK0
    have h1 : ((3 * W.par.a (j + 2) : ℕ) : ℝ) ≤ W.par.K0 * (W.par.a (j + 1) : ℝ) := by
      push_cast
      have h2 := mul_le_mul_of_nonneg_right hK0 ha
      linarith
    exact_mod_cast h1.trans (Nat.le_ceil _)
  omega

/-- **Finitely many nonzero assigned pending records** at every clock of `wRunC`. -/
theorem pendFin_wRunC (hP : W.P.Valid) (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0) (j : ℕ) :
    ∀ τ : I1OpStep.TIx L (I1OpRun.birthsAt H j),
      {q | AsgPend W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (I1OpStep.tC τ) q ∧
        ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).op ≠ 0}.Finite := by
  intro τ
  have hGF := (runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs j).rosterZ.st.pendGF
  set Z := wPassC par W (wRunC par W D ω o Y0 F0 H j)
  have hfin : {q | (Z.st.pend.entry q).grade < W.P.b Z.st.k}.Finite := by
    have e : {q | (Z.st.pend.entry q).grade < W.P.b Z.st.k} =
        ⋃ p ∈ Finset.range (W.P.b Z.st.k), {q | (Z.st.pend.entry q).grade = p} := by
      ext q
      simp
    rw [e]
    exact Set.Finite.biUnion (Finset.finite_toSet _) fun p _ => hGF p
  exact hfin.subset fun q hq => hq.1.1

/-- **(P2): nonempty origins** at every clock of `wRunC`. -/
theorem orig_wRunC (hP : W.P.Valid) (hH : I1Geom.Adm W.par H) (hs : StartM W.P Y0 F0) (j : ℕ) :
    ∀ q, ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).ori q).I.Nonempty := fun q =>
  ((runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs j).rosterZ.p2.ival q).2

/-- **T5's `OpH` at every clock of `wRunC`** at an admissible history from a metadata start, given
the support clauses at that clock. -/
theorem opH_wRunC (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) (j : ℕ)
    (hsupp : SuppC (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F) :
    I1TAdmOp.OpH W (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F
      (I1OpRun.birthsAt H j) := by
  have hH := (adm_of_admC hA).1
  exact ⟨CB_of_admC hA j, hsupp.suppA, hsupp.suppT, hsupp.suppP, orig_wRunC hP hH hs j,
    a2_of_admC hA j, g4_wRunC hS hP hH hs j, pendFin_wRunC hP hH hs j⟩

end Op

end PX.GF
