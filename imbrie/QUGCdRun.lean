import imbrie.QUGCdStmt
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1TCover
import imbrie.I1TStep
import imbrie.I1TAdmOp
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUGCdRun · (H1) along a completed run, hence along the local run, from named run-level clauses

Round of 2026-12-07 20:00, row `QUGCd`. Log: `imbrie/QU_GCD_log.md` §2.

Upstream's support induction (`GF.SP2.runSC_succ`, `QUDRSupp.tabSupp_succ`) derives T3's (BL), (BS) at
each clock from T5's `I1TAdmOp.OpH`, and `OpH` from `GF.AdmC`. On the local run `OpH` is false at the
collar (`QUGCdCollar.not_opH_local`): its clause `A2` asks the BOOKINGS of the assigned atoms inside the
declared guard. (BL), (BS) read only two consequences of `A2`: every assigned bare or positive atom ACTS
inside the guard (`opIn`), and an atom is assigned to at most one birth of the clock (`one`). This file
re-proves the step and the run with those two clauses in place of `A2`:

* `OpHo` (= `OpH` with `A2` replaced by `opIn`, `one`; no clause on the supports of the atoms of the
  state), `opHo_of_opH` (so `OpHo` is weaker than `OpH`, which holds along every `AdmC` run:
  not vacuous), `supp_birthOp_o`, **`birthLoc_of_o`**, **`birthSep_of_o`**;
* `ClockLoc` (the clauses of one clock of any completed run, named after what they say: the register
  clauses `ClockH`, disjoint cells after the commits, `PCoh`, the guards of the current cores in single
  cells, the completed split diagonal `diagC`, and the assignment clauses of `OpHo`), **`h1_succ`**,
  **`h1_wRunC`**: T7's `SInv` (with (X2), (F-a), W12, `TabCoh`) and `TabSupp` at every clock `≤ N`, and
  (BL), (BS) at every clock `< N`, from the support start `GF.StartS` and `ClockLoc` at the clocks `< N`;
* **`h1_of_locRun`**: `QUGCdStmt.H1Stmt` from `LocRunHyp` (the support start of the local start at the
  free mask `maskL e r`, and `ClockLoc` of the local run at every clock before the row's), at every
  point of `Dr''` and every rule.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGCdRun

open ImbrieModel PX PX.PW PX.RS PX.FC PX.GF
open I1OpStep I1OpRun I1TCover I1TStep I1TAdmOp QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. `OpH` with (A2) in operator form -/

/-- **The operator-side clauses of a clock, with (A2) in operator form.** As T5's `OpH`, with its
clause `A2` (the guard contains the bookings of the assigned atoms) and `suppA` replaced by:
`opIn` — every bare or positive atom assigned to a birth acts inside the clip of the birth's guard;
`one` — a bare or positive atom is assigned to at most one birth of the clock. -/
structure OpHo (W : I1WRun.WPar) (Z : GState L) (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) : Prop where
  /-- (A0) `C ⊆ B` -/
  CB : ∀ q ∈ bs, q.1.Sub q.2.1
  /-- (X2): a table acts on the clip of its frozen guard -/
  suppT : ∀ j K ρ, (Z.st.atom j).kind = .table K ρ → ∀ Pc ∈ F.cores, clip L Pc.iv = K →
    MFI.SupportedOn (clip L Pc.guard) (Z.st.atom j).op
  /-- (J2): a pending record acts on the cells of its base -/
  suppP : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op
  /-- (P2): the origin of a pending record is nonempty -/
  orig : ∀ q, (Z.ori q).I.Nonempty
  /-- (A2), operator form: an assigned bare or positive atom acts inside the guard -/
  opIn : ∀ (τ : TIx L bs) (j : Z.st.aIdx), AsgAtom Z (tB τ) j → ¬ (Z.st.atom j).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) (Z.st.atom j).op
  /-- (A2), assignment part: a bare or positive atom is assigned to at most one birth -/
  one : ∀ (τ τ' : TIx L bs) (j : Z.st.aIdx), AsgAtom Z (tB τ) j → AsgAtom Z (tB τ') j →
    ¬ (Z.st.atom j).IsTable → τ = τ'
  /-- (G4): the base of an assigned pending record lies in `B` -/
  G4 : ∀ (τ : TIx L bs) (q : Z.st.pend.idx), AsgPend W.P Z (tC τ) q →
    Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L (tB τ)
  /-- finitely many nonzero assigned pending records -/
  pendFin : ∀ τ : TIx L bs, {q | AsgPend W.P Z (tC τ) q ∧ (Z.st.pend.entry q).op ≠ 0}.Finite

section Clock
variable {W : I1WRun.WPar} {Z : GState L} {F : PP.Reg} {c : PP.StepCfg} {bs : List (PP.Iv × PP.Iv × PP.Iv)}

/-- **`OpH` gives `OpHo`** (with the register clauses): `OpHo` is weaker than T5's `OpH`, which holds at
every clock of every `AdmC` run (`GF.opH_wRunC`). -/
theorem opHo_of_opH (hR : ClockH F bs) (hO : OpH W Z F bs) : OpHo W Z F bs where
  CB := hO.CB
  suppT := hO.suppT
  suppP := hO.suppP
  orig := hO.orig
  opIn τ j ha ht := (hO.suppA j ht).mono fun i hi => hO.A2 τ (by
    unfold asgSites
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ht⟩, hi⟩)
  one τ τ' j ha ha' ht := by
    obtain ⟨c0, hc0, x, hx⟩ := (I1UBirth.asgAtom_iff ht).mp ha
    have hxb : x ∈ Z.st.part.phys (Z.st.atom j).book :=
      Finset.mem_biUnion.mpr ⟨c0, hc0, (Finset.mem_inter.mp hx).1⟩
    have hA : ∀ τ'' : TIx L bs, AsgAtom Z (tB τ'') j → x ∈ clip L (I1VCompose.tS τ'') := by
      intro τ'' ha''
      refine hO.A2 τ'' ?_
      unfold asgSites
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'', ht⟩, hxb⟩
    by_contra hne
    exact Finset.disjoint_left.mp (disj_S hR hne) (hA τ ha) (hA τ' ha')
  G4 := hO.G4
  pendFin := hO.pendFin

/-- **The birth matrix acts on the guard** (from `opIn`, (X2), (G4)). -/
theorem supp_birthOp_o (hR : ClockH F bs) (hT : TabCoh Z.st F) (hO : OpHo W Z F bs)
    (τ : TIx L bs) : I1FTens.Loc (clip L (I1VCompose.tS τ)) (birthOp W.P Z (tC τ) (tB τ)) := by
  have hq : bs.get τ.1 ∈ bs := List.get_mem _ _
  unfold birthOp
  rw [tsum_asg τ (hO.pendFin τ)]
  refine (I1FTens.loc_sum _ _ fun j hj => ?_).add (I1FTens.loc_sum _ _ fun q hq' => ?_)
  · have ha : AsgAtom Z (tB τ) j := (Finset.mem_filter.mp hj).2
    by_cases ht : (Z.st.atom j).IsTable
    · obtain ⟨K, ρ, hK⟩ := ht
      obtain ⟨-, Pc, hPc, hcl⟩ := hT.reg j K ρ hK
      exact (hO.suppT j K ρ hK Pc hPc hcl).mono (guard_sub_S hR τ hK ha hPc hcl)
    · exact hO.opIn τ j ha ht
  · rw [Set.Finite.mem_toFinset] at hq'
    exact (hO.suppP q).mono ((hO.G4 τ q hq'.1).trans (clip_mono (hR.BS _ hq)))

/-- **(BL) from `OpHo`** (T3's `BirthLoc`). -/
theorem birthLoc_of_o (hR : ClockH F bs) (hT : TabCoh Z.st F) (hO : OpHo W Z F bs)
    (hcell : ∀ τ : TIx L bs, (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ)) :
    I1VFrame.BirthLoc W.P Z (cc (commitBs c F bs)) bs := by
  intro τ
  rw [hcell τ]
  exact ⟨clip_mono (hR.BS _ (List.get_mem _ _)), supp_birthOp_o hR hT hO τ⟩

/-- **(BS) from `OpHo`, (X2) and (F-c)** (T3's `BirthSep`). -/
theorem birthSep_of_o (hR : ClockH F bs) (hT : TabCoh Z.st F) (hO : OpHo W Z F bs)
    (hFC : I1VFrame.FC Z.st)
    (hcell : ∀ τ : TIx L bs, (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ)) :
    I1VFrame.BirthSep W.P Z (cc (commitBs c F bs)) bs := by
  have hsame : ∀ τ τ' : TIx L bs, ∀ x, x ∈ clip L (I1VCompose.tS τ) →
      x ∈ clip L (I1VCompose.tS τ') → τ = τ' := by
    intro τ τ' x hx hx'
    by_contra hne
    exact Finset.disjoint_left.mp (disj_S hR hne) hx hx'
  refine ⟨fun τ τ' he => ?_, fun τ τ' j ha ha' => ?_, fun τ τ' q ha ha' => ?_, fun τ => ?_⟩
  · obtain ⟨x, hx⟩ := τ.2
    have h1 := hcell τ
    have h2 := hcell τ'
    rw [he] at h1
    have hxS : x ∈ clip L (I1VCompose.tS τ) := clip_mono (hR.BS _ (List.get_mem _ _)) hx
    rw [← h1, h2] at hxS
    exact hsame τ τ' x (clip_mono (hR.BS _ (List.get_mem _ _)) hx) hxS
  · by_cases ht : (Z.st.atom j).IsTable
    · obtain ⟨K, ρ, hK⟩ := ht
      obtain ⟨hne, Pc, hPc, hcl⟩ := hT.reg j K ρ hK
      obtain ⟨x, hx⟩ := hne
      have hxg : x ∈ clip L Pc.guard := clip_mono (hR.K3 Pc hPc) (hcl ▸ hx)
      exact hsame τ τ' x (guard_sub_S hR τ hK ha hPc hcl hxg)
        (guard_sub_S hR τ' hK ha' hPc hcl hxg)
    · exact hO.one τ τ' j ha ha' ht
  · obtain ⟨x, hx⟩ := hO.orig q
    have hC : ∀ τ'' : TIx L bs, AsgPend W.P Z (tC τ'') q → x ∈ clip L (I1VCompose.tS τ'') := by
      intro τ'' ha''
      have hq := List.get_mem bs τ''.1
      exact clip_mono (I1VFrame.iv_sub_trans (hO.CB _ hq) (hR.BS _ hq)) (ha''.2.2 hx)
    exact hsame τ τ' x (hC τ ha) (hC τ' ha')
  · unfold birthOp
    rw [tsum_asg τ (hO.pendFin τ)]
    refine (flips_add _ _).trans (Finset.union_subset ?_ ?_)
    · refine flips_sum _ _ fun j _ => ?_
      rw [flips_diag (hFC j)]
      exact Finset.empty_subset _
    · refine flips_sum _ _ fun q hq => ?_
      rw [Set.Finite.mem_toFinset] at hq
      exact flips_loc ((hO.suppP q).mono (hO.G4 τ q hq.1))

end Clock

/-! ## 2. Along a completed run -/

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The run-level clauses of clock `j`** of a completed run, named after what they say:
`reg` the register clauses of the step (`ClockH`: `B ⊆ S`, guards of the clock disjoint, cores
absorbed or apart, (K3), disjoint cores); `cells` the stored cells after the commits are disjoint;
`pcoh` the partition of the state is the one of its register; `gcell` the guard of every current core
lies in one cell; `diag` the completed split of every ordinary record is diagonal; and the assignment
clauses of `OpHo` at the state after the pass (`CB`, `orig`, `opIn`, `one`, `G4`, `pendFin`). -/
structure ClockLoc (j : ℕ) : Prop where
  reg : ClockH (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j)
  cells : (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (wRunC par W D ω o Y0 F0 H j).F
    (birthsAt H j)).cells.Pairwise (fun c c' => ¬ c.Meets c')
  pcoh : PCoh (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  gcell : ∀ Pc ∈ (wRunC par W D ω o Y0 F0 H j).F.cores, (clip L Pc.iv).Nonempty →
    ∃ c, clip L Pc.guard ⊆ (wRunC par W D ω o Y0 F0 H j).Y.st.part.cell c
  diag : SP2.diagC par W D ω o Y0 F0 H j
  CB : ∀ q ∈ birthsAt H j, q.1.Sub q.2.1
  orig : ∀ q, ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).ori q).I.Nonempty
  opIn : ∀ (τ : TIx L (birthsAt H j)) (i : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.aIdx),
    AsgAtom (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (tB τ) i →
    ¬ ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.atom i).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ))
      ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.atom i).op
  one : ∀ (τ τ' : TIx L (birthsAt H j)) (i : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.aIdx),
    AsgAtom (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (tB τ) i →
    AsgAtom (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (tB τ') i →
    ¬ ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.atom i).IsTable → τ = τ'
  G4 : ∀ (τ : TIx L (birthsAt H j)) (q : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.idx),
    AsgPend W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (tC τ) q →
    (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.phys
      ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).base ⊆ clip L (tB τ)
  pendFin : ∀ τ : TIx L (birthsAt H j),
    {q | AsgPend W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (tC τ) q ∧
      ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).op ≠ 0}.Finite

variable {par W D ω o Y0 F0 H}

/-- **One clock**: from the support invariant and `TabSupp` at clock `j` and the clauses of clock `j`,
(BL) and (BS) of the step of clock `j`, and the support invariant and `TabSupp` at clock `j + 1`. -/
theorem h1_succ {j : ℕ} (hR : SP2.RunSC par W D ω o Y0 F0 H j)
    (hT : QUDRSupp.TabSupp (wRunC par W D ω o Y0 F0 H j).Y.st) (hc : ClockLoc par W D ω o Y0 F0 H j) :
    I1VFrame.BirthLoc W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))
        (cc (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (wRunC par W D ω o Y0 F0 H j).F
          (birthsAt H j))) (birthsAt H j) ∧
      I1VFrame.BirthSep W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))
        (cc (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (wRunC par W D ω o Y0 F0 H j).F
          (birthsAt H j))) (birthsAt H j) ∧
      SP2.RunSC par W D ω o Y0 F0 H (j + 1) ∧
      QUDRSupp.TabSupp (wRunC par W D ω o Y0 F0 H (j + 1)).Y.st := by
  set x := wRunC par W D ω o Y0 F0 H j with hx
  have hπ := SP2.primOK_TC par W.P x.gt hR.s.passSupp hR.FA hR.herm hR.x2 hc.gcell hc.reg.K3 hc.diag
  have hZs : I1MPass.SInv (wPassC par W x).st := SP2.sinv_cpassC W.P x.Y _ _ hπ hR.s
  have hZx2 : I1MStep.X2 (wPassC par W x).st x.F := SP2.x2_cpassC W.P x.Y _ _ _ hR.x2
  have hZFA : I1VFrame.FA (wPassC par W x).st := SP2.FA_cpassC W.P x.Y _ _ hR.FA
  have hZherm : I1WHerm.HermSt (wPassC par W x).st :=
    SP2.herm_cpassC W.P x.Y _ _ hR.herm (fun i => SP2.splitT_herm_ord par x.gt hR.herm i)
  have hZtab : TabCoh (wPassC par W x).st x.F := tabCoh_cpassC W.P _ _ hR.tab
  have hZts : QUDRSupp.TabSupp (wPassC par W x).st := QUDRSupp.tabSupp_cpassC _ _ _ _ hT
  have hO : OpHo W (wPassC par W x) x.F (birthsAt H j) :=
    ⟨hc.CB, fun k K ρ hk Pc hPc hcl => hZx2 k K ρ hk Pc hPc hcl, I1MPass.suppP_of hZs, hc.orig,
      hc.opIn, hc.one, hc.G4, hc.pendFin⟩
  have hcell := I1TAdm.cellS_of (L := L) (c := cfg W.par x.Y.st.k) hc.reg hc.cells
  have hloc := birthLoc_of_o hc.reg hZtab hO hcell
  have hsep := birthSep_of_o hc.reg hZtab hO (fun k => hZs.diag k) hcell
  have hPO : I1TAdm.PartOK (wPassC par W x).st x.F := fun c => by
    rcases hb : x.Y.st.isPart c with _ | _
    · obtain ⟨i, hi, -⟩ := hc.pcoh.free c hb
      exact Or.inr ⟨i, hi⟩
    · obtain ⟨d, hd, he⟩ := hc.pcoh.stored c hb
      exact Or.inl ⟨d, hd, he⟩
  have hco := I1TAdm.coarsen_of (Z := wPassC par W x) (c := cfg W.par x.Y.st.k)
    (bs := birthsAt H j) hPO hc.cells
  refine ⟨hloc, hsep, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact I1MStep.sinv_step W.P D (wPassC par W x) _ (birthsAt H j) hZs hZherm hloc hsep hco
  · exact I1MStep.x2_opStep W.P D _ _ _ _ hZx2 hZtab hc.reg hloc hsep hcell
  · exact I1VFrame.FA_opStep W.P D (wPassC par W x) (birthsAt H j) _ _ hZFA hloc
  · exact I1WHerm.herm_out _ hZherm
  · exact I1TStep.tabCoh_opStep D hZtab hc.reg
  · exact QUDRSupp.tabSupp_step W.P D (wPassC par W x) _ (birthsAt H j) hZts hloc hsep

/-- The support invariant and `TabSupp` at the start (no table, no core). -/
theorem h1_zero (h0 : StartS Y0) (hc0 : (cc F0).cores = []) :
    SP2.RunSC par W D ω o Y0 F0 H 0 ∧ QUDRSupp.TabSupp (wRunC par W D ω o Y0 F0 H 0).Y.st := by
  have hc : (wRunC par W D ω o Y0 F0 H 0).F.cores = [] := hc0
  refine ⟨⟨h0.s, fun j K ρ hk => absurd ⟨K, ρ, hk⟩ (h0.notab j), h0.FA, h0.herm, ⟨?_, ?_, ?_⟩⟩,
    fun k hk => absurd hk (h0.notab k)⟩
  · intro j K ρ hk
    exact absurd ⟨K, ρ, hk⟩ (h0.notab j)
  · intro Pc hPc
    rw [hc] at hPc
    exact absurd hPc List.not_mem_nil
  · intro j _ K hj
    obtain ⟨ρ, hρ⟩ := hj
    exact absurd ⟨K, ρ, hρ⟩ (h0.notab j)

/-- **(H1) along a completed run up to a horizon `N`**: from the support start and the clauses of every
clock `< N`, T7's support invariant (`RunSC`: `SInv`, (X2), (F-a), W12, `TabCoh`) and `TabSupp` at every
clock `≤ N`, and (BL), (BS) at every clock `< N`. -/
theorem h1_wRunC (h0 : StartS Y0) (hc0 : (cc F0).cores = []) (N : ℕ)
    (hc : ∀ j < N, ClockLoc par W D ω o Y0 F0 H j) :
    ∀ j ≤ N, (SP2.RunSC par W D ω o Y0 F0 H j ∧
        QUDRSupp.TabSupp (wRunC par W D ω o Y0 F0 H j).Y.st) ∧
      (j < N → I1VFrame.BirthLoc W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))
          (cc (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
            (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j))) (birthsAt H j) ∧
        I1VFrame.BirthSep W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))
          (cc (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
            (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j))) (birthsAt H j)) := by
  have hst : ∀ j ≤ N, SP2.RunSC par W D ω o Y0 F0 H j ∧
      QUDRSupp.TabSupp (wRunC par W D ω o Y0 F0 H j).Y.st := by
    intro j
    induction j with
    | zero => exact fun _ => h1_zero h0 hc0
    | succ j ih =>
      intro hj
      obtain ⟨hR, hT⟩ := ih (by omega)
      obtain ⟨-, -, h1, h2⟩ := h1_succ hR hT (hc j (by omega))
      exact ⟨h1, h2⟩
  intro j hj
  refine ⟨hst j hj, fun hjN => ?_⟩
  obtain ⟨hR, hT⟩ := hst j hj
  obtain ⟨h1, h2, -, -⟩ := h1_succ hR hT (hc j hjN)
  exact ⟨h1, h2⟩

end Run

/-! ## 3. The local run of a row -/

section Local
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The named run-level hypotheses of the local run** of the row key `r` at the input `x` with the rule
`D`: the support start of the local start (the canonical start at the free mask `maskL e r`, at the
local sample: `GF.StartS`) and the clauses `ClockLoc` of every clock before the row's. -/
structure LocRunHyp (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (D : Diag L) (x : coords e → ℝ) : Prop where
  start : StartS (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
  clock : ∀ j < jOf F.par e, ClockLoc par' (QPT1Def.WT F par' γ (ofBox e x)) D (ofBox e x) 0
    (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
    (decH r.1) j

/-- **(H1) on the local run from its named run-level hypotheses**, at one input and one rule. -/
theorem h1_local {L : ℕ} {e : CD.Key} {r : RowKey} {D : Diag L} {x : coords e → ℝ}
    (h : LocRunHyp F par' γ L e r D x) :
    (∀ j ≤ jOf F.par e, QUGCdStmt.H1State F par' γ L e r D x j) ∧
      (∀ j < jOf F.par e, QUGCdStmt.H1Step F par' γ L e r D x j) := by
  have hrun := h1_wRunC (par := par') (W := QPT1Def.WT F par' γ (ofBox e x)) (D := D) (ω := ofBox e x) (o := 0)
    (F0 := I1Geom.reg0) (H := decH r.1) h.start rfl (jOf F.par e) h.clock
  refine ⟨fun j hj => ⟨(hrun j hj).1.1.s, (hrun j hj).1.2⟩, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := (hrun j hj.le).2 hj
  exact ⟨h1, h2⟩

/-- **`QUGCdStmt.H1Stmt` from the named hypotheses of the local runs**: if at every point of `Dr''` of
every witnessed row and for every rule the local run satisfies `LocRunHyp`, then (H1) holds. -/
theorem h1_of_locRun
    (h : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : QPRLK.RowKey''), (QPRLK.rowBase'' F par' γ L e n r).Nonempty →
      ∀ x ∈ QPRLK.Dr'' F par' γ L e n r, ∀ D : Diag L, LocRunHyp F par' γ L e r.1 D x) :
    QUGCdStmt.H1Stmt F par' γ :=
  fun L e n r hne x hx D => h1_local (h L e n r hne x hx D)

end Local

end QUGCdRun
