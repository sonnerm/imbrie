import imbrie.QULeInter
import imbrie.QPRun
import imbrie.I1RLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.LR3aAux
import imbrie.LR3bAux
import imbrie.LR3cAux
import imbrie.LR3dAux

/-! # QULhMeta · the metadata of the LOCAL run of a Type I row (worker QULh; log `QU_LH_log.md`)

Round of 2026-12-07 20:00, item 3, row `QULh`.

The local run of a row witness (sample `QPLR.wL e ω`, mask `maskL e r`, history `decH r.1`) is not a run
of the kind upstream's invariants are proved for: `decH r.1` is not `AdmC` for it (F0, `QULa`: at a collar
birth the local guard reaches `lo e − 1`), and `maskL e r` is not the local sample's own mask (it is hard at
the collar site `lo e`). What the local history DOES have, from the witness's admissibility (QUGSep):
clock order (`decH_sorted`), no repetition, `C ⊆ B ⊆ S`, guards of one clock disjoint (`QUGSep.sep_loc`),
and pairwise disjoint stored cells of its register at every clock `t ≤ j + 1`
(`QUGSep.cells_pairwise_restrict`). That is exactly what LR's metadata invariant needs:

* `refines_of_cells`: the partition of the register at `t + 1` coarsens the one at `t` for ANY clock-sorted
  history whose registers at `t`, `t + 1` have pairwise disjoint cells (LR's `oPart_refines` asks
  `FH.Adm` only to get these two facts);
* `minv_run_of`: LR's `MInv` along the canonical formal run at ANY mask and ANY sample, from the start's
  `MInv`, `P.Valid` and those register facts (LR's `minv_run_core` without `FH.Adm`);
* `minv_start`: the start's `MInv` at any mask, for the parameters `F.Pr γ ω'` of any sample
  (`LR.minv_fstartY_aux` with the window `rq` of `ω'`; `hypY_withRq'`);
* at a row witness: `refines_loc`, **`minv_runL`** (every clock `≤ j + 1`), **`interF_loc`** (`InterOK`
  after the pass, every clock `≤ j`: the field `interF` of `QULb.CClockGR` on the local run);
* **`sameRoster_loc`** (QULe's run-level roster identity on the local run: start at PX clock `1`, sorted
  history, `P` valid, per-grade finiteness of the start, no admissibility), **`interC_loc`** (the field
  `interC`, through `QULeInter.interOK_rIso`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULh

open MBL ImbrieModel PX PX.FH PX.RP QPRun I1RLRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. The parameters at another sample's window -/

/-- `HypY` does not read the window `rq`, whatever sample the window is taken at. -/
theorem hypY_withRq' (bp : BoxPar) {P : Params} {par : PP.RegParams} {n : Birth.Stage.Numerics} {C : ℝ}
    {ω' : Disorder} (ω : Disorder) (o : ℤ) (h : FC.HypY P par n C ω') : FC.HypY (RT.withRq bp P ω o) par n C ω' :=
  ⟨SJ.withRq_hyp bp P ω o h.hyp, h.cpre, h.cres⟩

/-- **The start's `MInv` at any mask**, for the parameters of any sample (LR3b, `LR.minv_fstartY_aux`,
with the window of `ω'`). -/
theorem minv_start {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (ω' : Disorder) (μ : ℤ → Bool) (ω : Disorder)
    (o : ℤ) (plus : Config L) :
    LR.MInv (F.Pr γ ω') ((F.Pr γ ω').a 1) (FC.fstartY (F.Pr γ ω') (F.n γ) μ ω o L plus) := by
  set ω₀ := LR.omegaOfMask μ with hω₀
  have hm : SB.mask (F.n γ) ω₀ = μ := LR.mask_omegaOfMask (F.n γ) hL.tau_pos hL.tau_le μ
  have hY0 : FC.HypY (F.Pr γ ω') F.par (F.n γ) C ω₀ :=
    hypY_withRq' F.bp ω' 0 (hL.hypY (LR.omegaOfMask_unit μ))
  have hY := FC.startY_inv_of hY0 o L plus
  have hs : FC.fstartY (F.Pr γ ω') (F.n γ) μ ω₀ o L plus =
      I1OpStep.strip (I1YDefs.startY (F.Pr γ ω') (F.n γ) ω₀ o L F.par plus) := by
    rw [FC.strip_startY, hm]
  have minv_strip : ∀ {Y : PX.PW.GState L}, LR.MInv (F.Pr γ ω') ((F.Pr γ ω').a 1) Y →
      LR.MInv (F.Pr γ ω') ((F.Pr γ ω').a 1) (I1OpStep.strip Y) := fun h =>
    { gf := h.gf
      book := ⟨h.book.ord, h.book.anchor, h.book.pos⟩
      bb := h.bb
      p2 := ⟨h.p2.ival, h.p2.sub, h.p2.anchor⟩
      posCell := h.posCell
      posIv := h.posIv
      posLen := h.posLen
      posGrade := h.posGrade
      pendBk := h.pendBk
      pendGF := h.pendGF }
  have hM : LR.MInv (F.Pr γ ω') ((F.Pr γ ω').a 1) (FC.fstartY (F.Pr γ ω') (F.n γ) μ ω₀ o L plus) := by
    rw [hs]
    exact minv_strip (LR.minv_of_ginv hY.inv hY.clock)
  exact LR.minv_omega_irrel hM

/-! ## 2. The register of a sorted history with disjoint cells -/

/-- **The partition of the register at `t + 1` coarsens the one at `t`** for every clock-sorted history
whose registers at `t` and `t + 1` have pairwise disjoint stored cells (no admissibility: stored cells only
grow under commits, `LR.cells_sub_applyRecs`). -/
theorem refines_of_cells (a : ℕ → ℕ) {H : FH.Hist} (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (t : ℕ)
    (hd : (fRegFrom a CC.empty H t).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hd' : (fRegFrom a CC.empty H (t + 1)).cells.Pairwise (fun c c' => ¬ c.Meets c')) :
    (oPart (L := L) (fRegFrom a CC.empty H t)).Refines (oPart (L := L) (fRegFrom a CC.empty H (t + 1))) := by
  have hsplit : fRegFrom a CC.empty H (t + 1) =
      applyRecs a (fRegFrom a CC.empty H t) (H.filter fun β => decide (β.k = t)) := by
    unfold fRegFrom Hist.before
    rw [I1OpRun.filter_lt_succ hs t, applyRecs_append]
  refine RS.partOf_refines L (fRegFrom a CC.empty H t).cells (fRegFrom a CC.empty H (t + 1)).cells
    hd' ?_ _ ?_
  · intro d hd0
    rw [hsplit]
    exact LR.cells_sub_applyRecs a _ _ d hd0
  · intro c
    rcases RS.partOf_cases L (fRegFrom a CC.empty H t).cells hd c with
      ⟨-, d, hd0, he⟩ | ⟨-, i, hi, -⟩
    · exact Or.inl ⟨d, hd0, he⟩
    · exact Or.inr ⟨i, hi⟩

/-! ## 3. `MInv` along the canonical formal run without admissibility -/

section Run
variable {P : Params} (D : RS.Diag L) (par : PP.RegParams) (n : Birth.Stage.Numerics) (μ : ℤ → Bool)
  (ω : Disorder) (o : ℤ) (plus : Config L) (H : FH.Hist)

/-- **LR's metadata invariant along the canonical formal run, from the register facts only**: the start's
`MInv`, `P` valid, and, up to the horizon `T`, the partition of the register at `t + 1` coarsening the one
at `t` (`refines_of_cells`). Clocks `k ≤ T`. -/
theorem minv_run_of (hP : P.Valid) (h0 : LR.MInv P (P.a 1) (FC.fstartY P n μ ω o L plus)) {T : ℕ}
    (href : ∀ t < T, (oPart (L := L) (fRegFrom (FPar.ofReg par).a CC.empty H t)).Refines
      (oPart (L := L) (fRegFrom (FPar.ofReg par).a CC.empty H (t + 1)))) :
    ∀ k ≤ T, LR.MInv P (P.a (1 + k)) (LR.fRun P D par n μ ω o plus H k) ∧
      (LR.fRun P D par n μ ω o plus H k).st.part =
        oPart (L := L) (fRegFrom (FPar.ofReg par).a CC.empty H k) ∧
      (LR.fRun P D par n μ ω o plus H k).st.k = 1 + k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_, LR.part_fstartY_aux P n μ ω o plus _ H, rfl⟩
    show LR.MInv P (P.a (1 + 0)) (FC.fstartY P n μ ω o L plus)
    exact h0
  | succ k ih =>
    intro hk
    obtain ⟨hM, hpart, hkk⟩ := ih (by omega)
    set Y := LR.fRun P D par n μ ω o plus H k with hY
    have hM' : LR.MInv P (P.a Y.st.k) Y := by rw [hkk]; exact hM
    have hG := LR.minv_gpassF' hP hM'
    have hkG : (I1JPass.gpassF P Y).st.k = 1 + k := hkk
    have hco : (I1JPass.gpassF P Y).st.part.Refines
        (oPart (L := L) (fRegFrom (FPar.ofReg par).a CC.empty H (k + 1))) := by
      show Y.st.part.Refines _
      rw [hpart]
      exact href k (by omega)
    have hS := LR.minv_opData P D (I1JPass.gpassF P Y) (H.trips k)
      (fRegFrom (FPar.ofReg par).a CC.empty H (k + 1))
      (fRegFrom (FPar.ofReg par).a CC.empty H (k + 1)).toReg hco hG.1 hG.1.pendBk hG.1.pendGF
    refine ⟨?_, rfl, ?_⟩
    · have he : P.a (1 + (k + 1)) = P.a ((I1JPass.gpassF P Y).st.k + 1) := by rw [hkG]; ring_nf
      rw [he]
      exact hS.1
    · show (I1JPass.gpassF P Y).st.k + 1 = 1 + (k + 1)
      omega

/-- **`InterOK` after the pass** at every clock `k ≤ T` (LR3c). -/
theorem interOK_run_of (hP : P.Valid) (h0 : LR.MInv P (P.a 1) (FC.fstartY P n μ ω o L plus)) {T : ℕ}
    (href : ∀ t < T, (oPart (L := L) (fRegFrom (FPar.ofReg par).a CC.empty H t)).Refines
      (oPart (L := L) (fRegFrom (FPar.ofReg par).a CC.empty H (t + 1)))) (k : ℕ) (hk : k ≤ T) :
    InterOK (I1JPass.gpassF P (LR.fRun P D par n μ ω o plus H k)) := by
  obtain ⟨hM, -, hkk⟩ := minv_run_of D par n μ ω o plus H hP h0 href k hk
  have hM' : LR.MInv P (P.a (LR.fRun P D par n μ ω o plus H k).st.k) (LR.fRun P D par n μ ω o plus H k) := by
    rw [hkk]; exact hM
  exact (LR.minv_gpassF' hP hM').2

end Run

/-! ## 4. The local run of a row witness -/

section Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The stored cells of the local register are pairwise disjoint** at every clock `t ≤ j + 1`
(`QUGSep.cells_pairwise_restrict`, from the witness's admissibility). -/
theorem cells_loc (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ} (ht : t ≤ j + 1) :
    (fRegFrom (FPar.ofReg F.par).a CC.empty (decH r.1) t).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
  have hA := QUGSep.admG_wit hW
  exact QUGSep.cells_pairwise_restrict (Q := Qiv e) (T := j + 1) ht hA (QUGSep.sepList_of_adm hA)
    (decH_sorted r.1) (QUGSep.sep_loc hW) (fun β => QUGSep.mem_loc hW)

/-- **The local register's partitions coarsen clock by clock** up to the horizon (what replaces `FH.Adm`
of the local history in LR's invariant). -/
theorem refines_loc (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ} (ht : t < j + 1) :
    (oPart (L := L) (fRegFrom (FPar.ofReg F.par).a CC.empty (decH r.1) t)).Refines
      (oPart (L := L) (fRegFrom (FPar.ofReg F.par).a CC.empty (decH r.1) (t + 1))) :=
  refines_of_cells _ (decH_sorted r.1) t (cells_loc hW (by omega)) (cells_loc hW (by omega))

/-- **LR's metadata invariant along the local formal run**, every clock `k ≤ j + 1`. -/
theorem minv_runL {C θ0 β' : ℝ} {K : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) :
    ∀ k ≤ j + 1, LR.MInv (F.Pr γ (QPLR.wL e ω)) ((F.Pr γ (QPLR.wL e ω)).a (1 + k))
        (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
          (decH r.1) k) ∧
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
          (decH r.1) k).st.part =
        oPart (L := L) (fRegFrom (FPar.ofReg F.par).a CC.empty (decH r.1) k) ∧
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
          (decH r.1) k).st.k = 1 + k :=
  minv_run_of (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1)
    (PX.SJ.withRq_valid F.bp (F.P γ) (QPLR.wL e ω) 0 hL.valid)
    (minv_start hL (QPLR.wL e ω) (maskL e r) (QPLR.wL e ω) 0 (F.plus L))
    (fun _ ht => refines_loc hW ht)

/-- **The field `interF` of `QULb.CClockGR` on the local run**, every clock `k ≤ j`. -/
theorem interF_loc {C θ0 β' : ℝ} {K : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) {k : ℕ} (hk : k < j + 1) :
    InterOK (I1JPass.gpassF (WT F par' γ (QPLR.wL e ω)).P
      (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)) :=
  interOK_run_of (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1)
    (PX.SJ.withRq_valid F.bp (F.P γ) (QPLR.wL e ω) 0 hL.valid)
    (minv_start hL (QPLR.wL e ω) (maskL e r) (QPLR.wL e ω) 0 (F.plus L))
    (fun _ ht => refines_loc hW ht) k (by omega)

/-- **The run-level roster identity on the local run** (QULe's `sameRoster_run`: start at PX clock `1`,
sorted history, `P` valid, per-grade finiteness of the start; no admissibility), before and after the
pass, every clock. -/
theorem sameRoster_loc {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (k : ℕ) :
    I1QRel.SameRoster (runT F par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) k).Y
        (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1) k) ∧
      I1QRel.SameRoster
        (FC.wPassC par' (WT F par' γ (QPLR.wL e ω)) (runT F par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) k))
        (I1JPass.gpassF (WT F par' γ (QPLR.wL e ω)).P (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1) k)) :=
  QULe.sameRoster_run rfl (decH_sorted r.1)
    (PX.SJ.withRq_valid F.bp (F.P γ) (QPLR.wL e ω) 0 hL.valid)
    (minv_start hL (QPLR.wL e ω) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)).pendGF k

/-- **The field `interC` of `QULb.CClockGR` on the local run**, every clock `k ≤ j`. -/
theorem interC_loc {C θ0 β' : ℝ} {K : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) {k : ℕ} (hk : k < j + 1) :
    InterOK (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)) := by
  obtain ⟨e'⟩ := (sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).2
  exact QULe.interOK_rIso e'.symm (interF_loc hL hW hk)

end Loc

end QULh
