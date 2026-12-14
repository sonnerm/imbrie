import imbrie.QUSwLen
import imbrie.GFRun
import imbrie.I1HistLoc
import imbrie.I1UBirth
import imbrie.QUSurMeta
import imbrie.QUGCdReg
import imbrie.QUDRFin
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3

/-! # QUSwWit · no refusal on the witness's run nor on the local run: S1 of `QU_SUP_log.md` is excluded

Round of 2026-12-07 21:00 (UPDATE 22:25), worker `QUSw`. Log: `imbrie/QU_SW_log.md`.

S1 (`QU_SUP_log.md` §1) is a mechanism for the failure of the operator clause `QUSur.OpInLoc` at a ring
birth: a selected record `I` would be ADMITTED by the local completed pass and REFUSED by the witness's
completed pass (`I1JPass.IsLongF`), because a witness cell `c'` absent from the local partition makes its
physical booking longer in the witness; refused, it would stay a pending record outside the witness's
guard `S_τ` while the local run makes it an atom assigned to `τ`.

The refusal it needs never happens. The witness's run (an admissible history `H`, `I1Geom.Adm`, from
`AdmC`) has the formal register `I1Geom.fReg F.par H t` (`GF.RunM.F`), a WELL-FORMED register
(`I1Geom.wfReg`), with the partition coherent with it (`GF.RunM.pcoh`); `QUSwLen.not_isLongF` (upstream's
Lemma N) then says that no selected record is refused. The local run's register is the witness's
restricted to `Q` (`QUGCdReg.fReg_decH`, `I1HistLoc.fReg_restrict_eq`), again well formed
(`wfReg_restrict`, below), so the local pass refuses nothing either. Proved here:

* **`noRefusal_wRunC`**: along `FC.wRunC` at an `I1Geom.Adm` history from a metadata start, every selected
  record of every clock is not refused (`¬ IsLongF`), and the pass promotes every selected record
  (`shortC_eq_sel`);
* **`noRefusal_rowWit`** (`_F3`): the same for the witness's run of a row witness;
* **`wfReg_restrict`**: the formal register of the restriction of an admissible history to any box is a
  well-formed register;
* **`noRefusal_local`** (`_F3`): no selected record of the LOCAL completed run (any input, any rule,
  every clock `t ≤ j + 1`) is refused;
* **`sel_in_guard`**: at an `AdmC` history, the physical booking of every selected record of clock `t`
  whose booking meets `B_τ` (a birth of clock `t`) lies in `clip S_τ`;
* **`s1_excluded`** (`_F3`): at a row witness, every selected record of the witness's state of clock `t`
  whose booking meets `B_τ` is promoted AND has its physical booking inside `clip S_τ`. S1's two steps
  ("refused by the witness", "stays outside `S_τ`") are false.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QUSw

open MBL ImbrieModel PX PX.PW PX.RS PX.FC I1OpStep I1OpRun I1WRun
open QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## The completed run at an admissible history -/

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **No selected record is refused along `FC.wRunC` at an admissible history** (metadata start,
`I1Geom.Adm`, the length conditions `cph`, `beta` of `FC.LegalRunHyp`). -/
theorem noRefusal_wRunC (hP : W.P.Valid) (hS : Sched W.P W.par) (hH : I1Geom.Adm W.par H)
    (hs : GF.StartM W.P Y0 F0) (β' : ℝ) (hβ0 : 0 < β') (hβ1 : β' ≤ 1)
    (hCph : 4 / 3 * ((PP.sCells : ℝ) + W.par.G / (W.par.qm * β')) ≤ W.P.Cph)
    (hβa : ∀ j, β' * W.par.a (j + 1) ≤ (W.P.ashell (j + 1) : ℝ)) (j : ℕ)
    {i : (wRunC par W D ω o Y0 F0 H j).Y.st.ord.idx}
    (hi : i ∈ Weak.sel W.P (wRunC par W D ω o Y0 F0 H j).Y.st) :
    ¬ I1JPass.IsLongF W.P (wRunC par W D ω o Y0 F0 H j).Y.st i := by
  have hM := GF.runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs j
  have hWF : PP.WFReg W.par j (wRunC par W D ω o Y0 F0 H j).F := by
    rw [hM.F]; exact I1Geom.wfReg hH j
  refine not_isLongF hP hWF hM.pcoh hM.roster.st ?_ hS.s β' hβ0 hβ1 hCph ?_ (grade_of_sel hi)
  · rw [hM.k, hS.a]
  · rw [hM.k]; exact hβa j

/-- **The completed pass promotes every selected record** along `FC.wRunC` at an admissible history. -/
theorem shortC_eq_sel (hP : W.P.Valid) (hS : Sched W.P W.par) (hH : I1Geom.Adm W.par H)
    (hs : GF.StartM W.P Y0 F0) (β' : ℝ) (hβ0 : 0 < β') (hβ1 : β' ≤ 1)
    (hCph : 4 / 3 * ((PP.sCells : ℝ) + W.par.G / (W.par.qm * β')) ≤ W.P.Cph)
    (hβa : ∀ j, β' * W.par.a (j + 1) ≤ (W.P.ashell (j + 1) : ℝ)) (j : ℕ) :
    FC.short W.P (wRunC par W D ω o Y0 F0 H j).Y.st
        (I1WTRun.compPrimT par W.P (wRunC par W D ω o Y0 F0 H j).F (wRunC par W D ω o Y0 F0 H j).gt
          (wRunC par W D ω o Y0 F0 H j).Y.st)
        (I1JPass.IsLongF W.P (wRunC par W D ω o Y0 F0 H j).Y.st) =
      Weak.sel W.P (wRunC par W D ω o Y0 F0 H j).Y.st := by
  unfold FC.short
  exact Finset.filter_true_of_mem fun i hi =>
    noRefusal_wRunC hP hS hH hs β' hβ0 hβ1 hCph hβa j hi

/-- **The witness's guard contains every promoted selected record whose booking meets `B`**: at an
`AdmC` history, for a birth `τ` of clock `t` and a selected record of the state of clock `t` that the
completed pass does not refuse, if a cell of its booking meets `B_τ` then its physical booking lies in
`clip S_τ` (the promoted atom is assigned to `B_τ` and G5's guard contains its booking). -/
theorem sel_in_guard (hA : GF.AdmC par W D ω o Y0 F0 H) (t : ℕ) (τ : TIx L (birthsAt H t))
    {i : (wRunC par W D ω o Y0 F0 H t).Y.st.ord.idx}
    (hsh : i ∈ FC.short W.P (wRunC par W D ω o Y0 F0 H t).Y.st
        (I1WTRun.compPrimT par W.P (wRunC par W D ω o Y0 F0 H t).F (wRunC par W D ω o Y0 F0 H t).gt
          (wRunC par W D ω o Y0 F0 H t).Y.st)
        (I1JPass.IsLongF W.P (wRunC par W D ω o Y0 F0 H t).Y.st))
    (hm : ∃ c ∈ ((wRunC par W D ω o Y0 F0 H t).Y.st.ord.entry i).book,
      ((wRunC par W D ω o Y0 F0 H t).Y.st.part.cell c ∩ clip L (tB τ)).Nonempty) :
    (wRunC par W D ω o Y0 F0 H t).Y.st.part.phys
        ((wRunC par W D ω o Y0 F0 H t).Y.st.ord.entry i).book ⊆ clip L (I1VCompose.tS τ) := by
  rw [GF.guard_of_admC hA t τ]
  refine Finset.Subset.trans ?_ (I1UBirth.asgSites_sub_guard _ _ _)
  intro z hz
  unfold asgSites
  rw [Finset.mem_biUnion]
  refine ⟨Sum.inr ⟨i, hsh⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, hz⟩
  · exact hm
  · rintro ⟨K, ρ, hK⟩
    change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hK
    cases hK

end Run

/-! ## The restriction of an admissible history has a well-formed register -/

/-- **The formal register of the restriction to a box is well formed** (`PP.WFReg`): its cores and
cells are the current cores whose guard meets the box and the stored cells meeting it
(`I1HistLoc.fReg_restrict_eq`); (K1), (K3), (K5), the tag schedule and disjointness pass to sublists;
(K2): a current core lies in the stored cell containing its guard (`I1Geom.guard_in_cell`), which meets
the box when the guard does, and every stored cell meeting the box is the guard of a current core whose
guard is that cell. -/
theorem wfReg_restrict {par : PP.RegParams} {H : I1Hist.Hist} (hH : I1Geom.Adm par H) (Q : PP.Iv)
    (k : ℕ) : PP.WFReg par k (I1Geom.fReg par (H.restrict Q) k) := by
  have hR := I1Geom.wfReg hH k
  rw [I1HistLoc.fReg_restrict_eq hH Q k]
  refine ⟨hR.k1.filter _, ⟨fun P hP => ?_, fun c hc => ?_⟩, fun P hP => hR.k3 P (List.mem_filter.1 hP).1,
    fun w hw => absurd hw List.not_mem_nil, fun P hP => hR.k5 P (List.mem_filter.1 hP).1,
    fun P hP => hR.tag_sched P (List.mem_filter.1 hP).1, fun w hw => absurd hw List.not_mem_nil,
    List.Pairwise.nil, hR.cells_disjoint.filter _, fun o ho => absurd ho List.not_mem_nil⟩
  · obtain ⟨hPm, hPQ⟩ := List.mem_filter.1 hP
    rw [decide_eq_true_iff] at hPQ
    obtain ⟨c, hc, hsub⟩ := I1Geom.guard_in_cell hH k P hPm
    refine ⟨c, List.mem_filter.2 ⟨hc, ?_⟩, PP.A2.sub_trans (hR.k3 P hPm).1 hsub⟩
    rw [decide_eq_true_iff]
    exact I1Geom.meets_of_sub_of_meets hsub hPQ
  · obtain ⟨hcm, hcQ⟩ := List.mem_filter.1 hc
    rw [decide_eq_true_iff] at hcQ
    obtain ⟨P, hP, hPg, hmax, huniq⟩ := hR.k2.2 c hcm
    refine ⟨P, List.mem_filter.2 ⟨hP, by rw [decide_eq_true_iff, hPg]; exact hcQ⟩, hPg,
      fun Q' hQ' hQs => hmax Q' (List.mem_filter.1 hQ').1 hQs,
      fun Q' hQ' hQg => huniq Q' (List.mem_filter.1 hQ').1 hQg⟩

/-! ## The witness's run and the local run of a row -/

section Row
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}
  {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The witness's completed run refuses no selected record**, at every clock (row witness,
`FC.LegalRunHyp`). -/
theorem noRefusal_rowWit (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) (t : ℕ)
    {i : (runT F par' γ L ω μ H t).Y.st.ord.idx}
    (hi : i ∈ Weak.sel (F.Pr γ ω) (runT F par' γ L ω μ H t).Y.st) :
    ¬ I1JPass.IsLongF (F.Pr γ ω) (runT F par' γ L ω μ H t).Y.st i :=
  noRefusal_wRunC (W := WT F par' γ ω) (PX.SJ.withRq_valid F.bp (F.P γ) ω 0 hL.valid)
    ⟨hL.sched.s, hL.sched.a⟩ (GF.adm_of_admC hW.2.1).1 (QUSur.startM_free hL ω μ ω 0 (F.plus L))
    β' hL.β'_pos hL.β'_le hL.cph hL.beta t hi

/-- **Every selected record of the witness's state of clock `t` is promoted** by the completed pass (it
lies in the pass's short set). -/
theorem mem_short_rowWit (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) (t : ℕ)
    {i : (runT F par' γ L ω μ H t).Y.st.ord.idx}
    (hi : i ∈ Weak.sel (F.Pr γ ω) (runT F par' γ L ω μ H t).Y.st) :
    i ∈ FC.short (F.Pr γ ω) (runT F par' γ L ω μ H t).Y.st
      (I1WTRun.compPrimT par' (F.Pr γ ω) (runT F par' γ L ω μ H t).F (runT F par' γ L ω μ H t).gt
        (runT F par' γ L ω μ H t).Y.st)
      (I1JPass.IsLongF (F.Pr γ ω) (runT F par' γ L ω μ H t).Y.st) := by
  unfold FC.short
  exact Finset.mem_filter.2 ⟨hi, noRefusal_rowWit hL hW t hi⟩

/-- **The local completed run refuses no selected record**, at every input `x`, every rule `D`, every
clock `t ≤ j + 1` of a row witness: its register is the witness's restricted to `Q`
(`QUGCdReg.fReg_decH`), well formed by `wfReg_restrict`; GF's metadata invariant along the local run is
`QUSur.runM_loc`. -/
theorem noRefusal_local (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1)
    {i : (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.ord.idx}
    (hi : i ∈ Weak.sel (F.Pr γ (ofBox e x)) (QUGCbStmt.runLD F par' γ L e r D x t).Y.st) :
    ¬ I1JPass.IsLongF (F.Pr γ (ofBox e x)) (QUGCbStmt.runLD F par' γ L e r D x t).Y.st i := by
  have hM := QUSur.runM_loc hL hW D x t ht
  have hWF : PP.WFReg F.par t (QUGCbStmt.runLD F par' γ L e r D x t).F := by
    have hF : (QUGCbStmt.runLD F par' γ L e r D x t).F = I1Geom.fReg F.par (decH r.1) t := hM.F
    rw [hF, QUGCdReg.fReg_decH hW ht]
    exact wfReg_restrict (QUGSep.admG_wit hW) (Qiv e) t
  refine not_isLongF (PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x) 0 hL.valid) hWF hM.pcoh
    hM.roster.st ?_ hL.sched.s β' hL.β'_pos hL.β'_le hL.cph ?_ (grade_of_sel hi)
  · rw [hM.k]; exact hL.sched.a (t + 1)
  · rw [hM.k]; exact hL.beta t

/-- **S1 is excluded** (row witness): at every clock `t`, for every birth `τ` of clock `t` of the
witness's history and every selected record of the witness's state of clock `t` (before the pass)
having a booking cell that meets `B_τ`: the completed pass does NOT refuse it, and its physical booking
lies in `clip S_τ`. -/
theorem s1_excluded (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) (t : ℕ) (τ : TIx L (birthsAt H t))
    {i : (runT F par' γ L ω μ H t).Y.st.ord.idx}
    (hi : i ∈ Weak.sel (F.Pr γ ω) (runT F par' γ L ω μ H t).Y.st)
    (hm : ∃ c ∈ ((runT F par' γ L ω μ H t).Y.st.ord.entry i).book,
      ((runT F par' γ L ω μ H t).Y.st.part.cell c ∩ clip L (tB τ)).Nonempty) :
    ¬ I1JPass.IsLongF (F.Pr γ ω) (runT F par' γ L ω μ H t).Y.st i ∧
      (runT F par' γ L ω μ H t).Y.st.part.phys ((runT F par' γ L ω μ H t).Y.st.ord.entry i).book ⊆
        clip L (I1VCompose.tS τ) := by
  exact ⟨noRefusal_rowWit hL hW t hi, sel_in_guard hW.2.1 t τ (mem_short_rowWit hL hW t hi) hm⟩

end Row

/-! ## At `F3` -/

section F3
open QXFinal3

/-- **The witness's completed run refuses no selected record at `F3`** (every `q`, `γ` in range). -/
theorem noRefusal_rowWit_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (t : ℕ)
    {i : (runT (F3 P q) par' γ L ω μ H t).Y.st.ord.idx}
    (hi : i ∈ Weak.sel ((F3 P q).Pr γ ω) (runT (F3 P q) par' γ L ω μ H t).Y.st) :
    ¬ I1JPass.IsLongF ((F3 P q).Pr γ ω) (runT (F3 P q) par' γ L ω μ H t).Y.st i :=
  noRefusal_rowWit (QUDRFin.legal_F3 P q hγ) hW t hi

/-- **The local completed run refuses no selected record at `F3`** (every input, rule, clock `≤ j + 1`). -/
theorem noRefusal_local_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (D : Diag L)
    (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j + 1)
    {i : (QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st.ord.idx}
    (hi : i ∈ Weak.sel ((F3 P q).Pr γ (ofBox e x)) (QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st) :
    ¬ I1JPass.IsLongF ((F3 P q).Pr γ (ofBox e x)) (QUGCbStmt.runLD (F3 P q) par' γ L e r D x t).Y.st i :=
  noRefusal_local (QUDRFin.legal_F3 P q hγ) hW D x ht hi

/-- **S1 is excluded at `F3`** (`s1_excluded` with `QUDRFin.legal_F3`). -/
theorem s1_excluded_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (t : ℕ)
    (τ : TIx L (birthsAt H t)) {i : (runT (F3 P q) par' γ L ω μ H t).Y.st.ord.idx}
    (hi : i ∈ Weak.sel ((F3 P q).Pr γ ω) (runT (F3 P q) par' γ L ω μ H t).Y.st)
    (hm : ∃ c ∈ ((runT (F3 P q) par' γ L ω μ H t).Y.st.ord.entry i).book,
      ((runT (F3 P q) par' γ L ω μ H t).Y.st.part.cell c ∩ clip L (tB τ)).Nonempty) :
    ¬ I1JPass.IsLongF ((F3 P q).Pr γ ω) (runT (F3 P q) par' γ L ω μ H t).Y.st i ∧
      (runT (F3 P q) par' γ L ω μ H t).Y.st.part.phys
          ((runT (F3 P q) par' γ L ω μ H t).Y.st.ord.entry i).book ⊆ clip L (I1VCompose.tS τ) :=
  s1_excluded (QUDRFin.legal_F3 P q hγ) hW t τ hi hm

end F3

end QUSw
