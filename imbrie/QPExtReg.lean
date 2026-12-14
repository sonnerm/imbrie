import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QCReg
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QUGCeJ4
import imbrie.QULhMeta
import imbrie.QUSurMeta

/-! # QPExtReg · `RegBound` along every completed run with per-clock register facts (D5, D8)

Log: `QP_EXT_log.md`.

`QCHull.hull_pend` bounds the extent of a pending record by a union of stored cells of length
`≤ (4/3)(10 s p + G a_{k+1}/q₋)` from `WFReg`, `PCoh`, bookings, (P3) and `RegBound`. Dan's `QCReg` proves
`RegBound` along `FC.wRunC` at an `I1Geom.Adm` history (`QCReg.runB_wRunC`) from the rule's own start mask.
The LOCAL run of a row (history restricted to a box, start at the free mask `maskL e r`) is neither. Here,
reusing `QCReg.base_card_r` (selected bases) and `QCReg.regBound_stepData` (the step):

* **`regBound_of_reg`**: `RegBound` at every clock `≤ N` of `FC.wRunC`, for ANY rule, sample, start and
  history, under the hypotheses of `QUGCeRoster.runM_of_reg` (sorted (A0) history, disjoint stored cells,
  `ClockH` per clock), plus `RegBound` and (J4) of the start;
* **`regBound_fstartY`**, `posLt_fstartY`: the two start clauses at the canonical start at ANY mask `μ` and
  any samples (`QCReg.start_fstartY` has the rule's own mask `SB.mask n ω` only);
* **`regBound_loc`**: the local run of a row witness, every clock `t ≤ j + 1`, every sample and rule. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS QPRun

namespace QPExt

open I1OpStep I1OpRun I1WRun PX.FC PX.GF

variable {L : ℕ}

/-! ## 1. The start at any mask -/

section Start
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **`RegBound` at the canonical start** `FC.fstartY`, any mask `μ`, any samples (`GInv` of
`I1YDefs.startY` at the unit sample `LR.omegaOfMask μ`, through `FC.strip_startY`; the bound reads only
the partition and `(I_o, n_o)`, not the sample). -/
theorem regBound_fstartY (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (ω' : Disorder)
    (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L) :
    RegBound (F.Pr γ ω') (FC.fstartY (F.Pr γ ω') (F.n γ) μ ω o L plus) := by
  let ω₀ := LR.omegaOfMask μ
  have hm : SB.mask (F.n γ) ω₀ = μ := LR.mask_omegaOfMask (F.n γ) hL.tau_pos hL.tau_le μ
  have hY0 : FC.HypY (F.Pr γ ω') F.par (F.n γ) C ω₀ :=
    QULh.hypY_withRq' F.bp ω' 0 (hL.hypY (LR.omegaOfMask_unit μ))
  have h0 := (QCReg.start_fstartY hY0 o L plus).2
  rw [hm] at h0
  refine fun (r : I1YDefs.OrigIdxY (FC.sOrigsYm (F.Pr γ ω') μ o L)) => ?_
  let seed := ((FC.sOrigsYm (F.Pr γ ω') μ o L).get r.1).seed
  show ((Partition.single L).meeting (SB.buf seed.visit)).card ≤ 10 * (F.Pr γ ω').s * seed.deg
  exact h0 r

/-- **(J4) for the positive atoms of the canonical start**, any mask (`QULh.minv_start`). -/
theorem posLt_fstartY (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (ω' : Disorder)
    (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L) :
    QUGCeJ4.PosLt (FC.fstartY (F.Pr γ ω') (F.n γ) μ ω o L plus)
      ((F.Pr γ ω').a (FC.fstartY (F.Pr γ ω') (F.n γ) μ ω o L plus).st.k) :=
  (QULh.minv_start hL ω' μ ω o plus).posGrade

end Start

/-! ## 2. The run, from per-clock register facts -/

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **`RegBound` at every clock `≤ N` of a completed run** (any rule, sample, start, history), before and
after the pass, under the hypotheses of `QUGCeRoster.runM_of_reg`, and `RegBound` and (J4) of the start.
Pass: `QCReg.base_card_r` + `QCHull.regBound_cpassC`; step: `QCReg.regBound_stepData` with the coarsening
`I1TAdm.coarsen_of` (from `PCoh` and disjoint cells after the commits). -/
theorem regBound_of_reg (hP : W.P.Valid) (hs : StartM W.P Y0 F0)
    (hsort : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hA0 : ∀ β ∈ H, β.C.Sub β.B ∧ β.B.Sub β.S)
    (N : ℕ) (hfd : ∀ j ≤ N, (I1Geom.fReg W.par H j).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hck : ∀ j < N, I1TStep.ClockH (I1Geom.fReg W.par H j) (birthsAt H j))
    (h40 : QUGCeJ4.PosLt Y0 (W.P.a Y0.st.k)) (hr0 : RegBound W.P Y0) :
    ∀ j ≤ N, RegBound W.P (wRunC par W D ω o Y0 F0 H j).Y ∧
      RegBound W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) := by
  have hM := QUGCeRoster.runM_of_reg (par := par) (D := D) (ω := ω) (o := o) hP hs hsort hA0 N hfd hck
  have hkF := fun j => kF_wRunC (par := par) (W := W) (D := D) (ω := ω) (o := o) hs.k hs.reg hsort j
  have h4 := QUGCeJ4.posJ4_wRunC par W D ω o Y0 F0 H
    (fun k => (hP.a_mono (Nat.lt_succ_self k)).le) h40
  have hpass : ∀ j ≤ N, RegBound W.P (wRunC par W D ω o Y0 F0 H j).Y →
      RegBound W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) := fun j hj hr =>
    QCHull.regBound_cpassC W.P _ _ _ hr fun i hi =>
      QCReg.base_card_r hP (hM j hj).roster.st (h4 j) i hi
  intro j
  induction j with
  | zero =>
    intro h0
    exact ⟨hr0, hpass 0 h0 hr0⟩
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    have hMj := hM j (by omega)
    set x := wRunC par W D ω o Y0 F0 H j with hx
    have hd' : (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)).cells.Pairwise
        (fun c c' => ¬ c.Meets c') := by
      have e : (wRunC par W D ω o Y0 F0 H (j + 1)).F.cells =
          (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)).cells := rfl
      rw [← e, (hkF (j + 1)).2]
      exact hfd (j + 1) hj
    have hPO : I1TAdm.PartOK (wPassC par W x).st x.F := fun c => by
      rcases hb : x.Y.st.isPart c with _ | _
      · obtain ⟨i, hi, -⟩ := hMj.pcoh.free c hb
        exact Or.inr ⟨i, hi⟩
      · obtain ⟨d, hd, he⟩ := hMj.pcoh.stored c hb
        exact Or.inl ⟨d, hd, he⟩
    have hco := I1TAdm.coarsen_of (Z := wPassC par W x) (c := cfg W.par x.Y.st.k)
      (bs := birthsAt H j) hPO hd'
    have h1 : RegBound W.P (wRunC par W D ω o Y0 F0 H (j + 1)).Y :=
      QCReg.regBound_stepData W.P D (wPassC par W x) (cc (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)))
        (birthsAt H j) ihj.2 hco
    exact ⟨h1, hpass (j + 1) hj h1⟩

end Run

/-! ## 3. The local run of a row witness -/

section Loc
open QPT1Def QPT1Price QPRLT1
variable {F : RuleFam} {par' : I1FRun.Params} {γ C θ0 β' : ℝ} {K : Count.Consts}
  {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`RegBound` along the local run of a row witness** (restricted history `decH r.1`, start at the free
mask `maskL e r`), every clock `t ≤ j + 1`, every sample `x` and rule `D`, before and after the pass. The
register facts are those of `QUSur.runM_loc` (`QUGCdReg.cells_decH`, `QUGCdReg.clockH_decH`). -/
theorem regBound_loc (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) :
    ∀ t ≤ j + 1,
      RegBound (F.Pr γ (ofBox e x)) (wRunC par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) t).Y ∧
      RegBound (F.Pr γ (ofBox e x)) (wPassC par' (WT F par' γ (ofBox e x))
        (wRunC par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
        (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) t)) :=
  regBound_of_reg (PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x) 0 hL.valid)
    (QUSur.startM_free hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L)) (decH_sorted r.1)
    (QUGSep.hAL_wit hW) (j + 1) (fun t ht => QUGCdReg.cells_decH hW ht)
    (fun t ht => QUGCdReg.clockH_decH hW (by omega))
    (posLt_fstartY hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L))
    (regBound_fstartY hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L))

end Loc

end QPExt
