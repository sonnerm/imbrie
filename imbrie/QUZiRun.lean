import imbrie.QUZp2Pass
import imbrie.QUZfStart
import imbrie.I1WRun
import imbrie.I1OpStep
import imbrie.I1OpRun

/-! # QUZiRun · E1: the zone bundle `ZC` along a completed run (block `QUZi` of D2)

Plan `imbrie/QU_PLAN_COLLAR.md` §4 E1; log `imbrie/QU_ZI_log.md`.

Generic in the history `H`, the start `Y0` (sample, mask), the register `F0`, the rule `D` and the zone
families `K` (before each pass), `Km` (after it). Model: `QUSv.zinv_run_box`. The one-clock theorem is
QUZp2's `QUZ.zc_clock`; the pass is taken at the cellular interior `cellInt (K k)` (QUZp1, F5 repair).

* `ClockZ`: the hypotheses of one clock (`PassMeta`, the pass zone, `GateOne`, `StepZ`, the next zone);
  **`zc_run`**: `ZC (K k)` at every clock `≤ N` and `ZC (Km k)` after every pass `< N`;
* `regF_run`: QUZf's register facts `RegF` along the run, from the start and per-clock register facts
  (`ClockH`, disjoint stored cells after the commits, guards in cells); `passMeta_of`, `stepZ_of`: the two
  structured per-clock hypotheses from their sources;
* `ClockR` (per-clock inputs that are NOT derived here: register facts, roster bookings, (G4),
  `GuardSepZ`, `GateOne`, diameters and margins) and **`zc_run_reg`**: E1 with `PassMeta`, `RegF`, `StepZ`,
  `BareF`, the pass zone and the next zone discharged. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1WRun I1OpStep I1OpRun QUZ

variable {L : ℕ}

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The hypotheses of one clock `k` of the zone run** (state `x = wRunC … k`): QUZp1's metadata at the
cellular interior of `K k`, the target zone `Km k` inside the zone after the pass, gate one at the records
booked in `Km k` (C6), QUZs's step hypotheses at `Km k`, and the next zone inside the zone after the step. -/
structure ClockZ (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pm : PassMeta (cellInt (K k) (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st) (PX.FC.wRunC par W D ω o Y0 F0 H k)
  pass : Km k ⊆ zonePassR W.P (cellInt (K k) (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st)
    (PX.FC.wRunC par W D ω o Y0 F0 H k).Y
  gate : GateOne (Km k) (PX.FC.wRunC par W D ω o Y0 F0 H k)
  step : StepZ W.P (cfg W.par (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.k) (Km k)
    (PX.FC.wPassC par W (PX.FC.wRunC par W D ω o Y0 F0 H k)) (PX.FC.wRunC par W D ω o Y0 F0 H k).F
    (birthsAt H k)
  next : K (k + 1) ⊆ QUSv.zoneStep (Km k) (birthsAt H k)

/-- **E1, `QUZi.zc_run`: the zone bundle along a completed run.** From `ZC (K 0)` at the start, `BareF` of
the start and the clock hypotheses `ClockZ` below `N`: `ZC (K k)` before the pass of every clock `k ≤ N`
and `ZC (Km k)` after the pass of every clock `k < N`. -/
theorem zc_run (hϑ : par.ϑ = W.ϑ) (K Km : ℕ → Finset (Fin L)) (N : ℕ)
    (h0 : ZC (K 0) (PX.FC.wRunC par W D ω o Y0 F0 H 0)) (hb : BareF Y0.st)
    (hc : ∀ k < N, ClockZ par W D ω o Y0 F0 H K Km k) :
    (∀ k ≤ N, ZC (K k) (PX.FC.wRunC par W D ω o Y0 F0 H k)) ∧
      (∀ k < N, ZC (Km k) ⟨PX.FC.wPassC par W (PX.FC.wRunC par W D ω o Y0 F0 H k),
        (PX.FC.wRunC par W D ω o Y0 F0 H k).F, (PX.FC.wRunC par W D ω o Y0 F0 H k).gt⟩) := by
  have hpass : ∀ k < N, ZC (K k) (PX.FC.wRunC par W D ω o Y0 F0 H k) →
      ZC (Km k) ⟨PX.FC.wPassC par W (PX.FC.wRunC par W D ω o Y0 F0 H k),
        (PX.FC.wRunC par W D ω o Y0 F0 H k).F, (PX.FC.wRunC par W D ω o Y0 F0 H k).gt⟩ :=
    fun k hk h => zc_pass par W h.cellInt (hc k hk).pm (bareF_wRunC par W D ω o Y0 F0 H hb k).1
      (hc k hk).pass (hc k hk).gate
  have hrun : ∀ k ≤ N, ZC (K k) (PX.FC.wRunC par W D ω o Y0 F0 H k) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hck := hc k (by omega)
      have h := zc_wRunC_succ par W hϑ D ω o Y0 F0 H k (ih (by omega)).cellInt hck.pm
        (bareF_wRunC par W D ω o Y0 F0 H hb k).1 hck.pass hck.gate hck.step
      exact h.anti hck.next
  exact ⟨hrun, fun k hk => hpass k hk (hrun k hk.le)⟩

/-! ## Sources of the structured per-clock hypotheses -/

/-- The register after the clock is the commit of the register before it. -/
theorem F_succ (k : ℕ) : (PX.FC.wRunC par W D ω o Y0 F0 H (k + 1)).F =
    cc (commitBs (cfg W.par (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.k) (PX.FC.wRunC par W D ω o Y0 F0 H k).F
      (birthsAt H k)) := rfl

/-- **Register facts along the run** (QUZf's `RegF` at every clock `k ≤ N`): from a Hermitian start with
(F-b), an empty start register, no table at the start, and per clock `k < N` T5's `ClockH`, disjoint stored
cells after the commits, and per clock `k ≤ N` guards inside cells. -/
theorem regF_run (N : ℕ) (hH0 : I1WHerm.HermSt Y0.st) (hfb : I1VFrame.FBf Y0.st (cc F0))
    (hc0 : (cc F0).cores = []) (hd0 : (cc F0).cells = []) (ht0 : ∀ j, ¬ (Y0.st.atom j).IsTable)
    (hC : ∀ k < N, I1TStep.ClockH (PX.FC.wRunC par W D ω o Y0 F0 H k).F (birthsAt H k))
    (hcells : ∀ k < N, (PX.FC.wRunC par W D ω o Y0 F0 H (k + 1)).F.cells.Pairwise
      (fun c c' => ¬ c.Meets c'))
    (hgc : ∀ k < N, ∀ Pc ∈ (PX.FC.wRunC par W D ω o Y0 F0 H k).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c, clip L Pc.guard ⊆ (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.part.cell c) :
    ∀ k < N, RegF (PX.FC.wRunC par W D ω o Y0 F0 H k) := by
  -- the order of the register and the table bookkeeping, by induction
  have hord : ∀ k ≤ N, PX.DT.RegOrd (PX.FC.wRunC par W D ω o Y0 F0 H k).F ∧
      QUGSep.TabBook (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st (PX.FC.wRunC par W D ω o Y0 F0 H k).F ∧
      I1TAdm.StoredOK (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st (PX.FC.wRunC par W D ω o Y0 F0 H k).F := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, fun j K ρ hk => absurd ⟨K, ρ, hk⟩ (ht0 j), fun d hd => ?_⟩
      · show PX.DT.RegOrd (cc F0)
        unfold PX.DT.RegOrd
        rw [hc0]
        exact List.Pairwise.nil
      · have hd' : d ∈ (cc F0).cells := hd
        rw [hd0] at hd'
        exact absurd hd' List.not_mem_nil
    | succ k ih =>
      intro hk
      obtain ⟨ho, htb, -⟩ := ih (by omega)
      have hCk := hC k (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [F_succ]
        exact PX.DT.regOrd_commitBs hCk ho
      · exact QUGSep.tabBook_step W.P D _ _ _ (birthsAt H k) hCk (hcells k (by omega))
          (QUGSep.tabBook_wPassC_of _ htb)
      · exact (I1TAdm.partOK_partOf (L := L) _ (hcells k (by omega))).2
  intro k hk
  obtain ⟨ho, htb, hst⟩ := hord k hk.le
  exact ⟨(QUDRBirth.hermSt_wRunC hH0 k).1, PX.DT.wRunC_FBf par W D ω o Y0 F0 H hfb k, (hC k hk).regDisj,
    ho, hgc k hk, (hC k hk).K3, htb, hst⟩

end Run

/-! ## `PassMeta`, `StepZ` from their sources -/

/-- **`PassMeta` at the cellular interior of any zone** from `RegF`, GF's roster bookings (`RosterSt`),
`BareF` and `0 < L` (tables lie in one cell: `TabBook` and `StoredOK`). -/
theorem passMeta_of {P : Params} {x : WSt L} (hr : RegF x) (hrs : PX.GF.RosterSt P x.Y.st)
    (hb : BareF x.Y.st) (hL : 0 < L) (Z : Finset (Fin L)) : PassMeta (cellInt Z x.Y.st) x where
  reg := hr
  union := cellInt_idem Z x.Y.st
  bk := hrs.ordBk
  pos := fun j ⟨p, y, α, I0, hk⟩ => (hrs.posBk j p y α I0 hk).2
  bare := fun j src hk => ⟨(hb j src hk).2.1, (hb j src hk).2.2⟩
  table := by
    rintro j ⟨K, ρ, hk⟩
    obtain ⟨d, hd, -, hbk⟩ := hr.tabBook j K ρ hk
    by_cases hne : (x.Y.st.part.phys (x.Y.st.atom j).book).Nonempty
    · obtain ⟨y, hy⟩ := hne
      refine ⟨x.Y.st.part.cellOf y, ?_⟩
      rw [hr.stored d hd y (hbk hy)]
      exact hbk
    · refine ⟨x.Y.st.part.cellOf ⟨0, hL⟩, ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Finset.empty_subset _

/-- **`StepZ` from its sources**: `ClockH`, disjoint stored cells after the commits (the new cell of a
birth is its guard, `I1TAdm.cellS_of`), Hermiticity and `BareF` of the state after the pass, `GuardSepZ`
and (G4). -/
theorem stepZ_of {P : Params} {c : PP.StepCfg} {V : Finset (Fin L)} {Zs : GState L} {F : PP.Reg}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} (hC : I1TStep.ClockH F bs)
    (hcells : (commitBs c F bs).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (gs : QUSv.GuardSepZ P Zs bs V) (hH : I1WHerm.HermSt Zs.st) (hb : BareF Zs.st)
    (hg4 : ∀ τ : TIx L bs, clip L (I1VCompose.tS τ) ⊆ V → ∀ q, AsgPend P Zs (tC τ) q →
      Zs.st.part.phys (Zs.st.pend.entry q).base ⊆ clip L (tB τ)) :
    StepZ P c V Zs F bs :=
  ⟨hC, gs, I1TAdm.cellS_of hC hcells, hH, hb, hg4⟩

/-! ## E1 with the derived per-clock hypotheses discharged -/

section RunR
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The per-clock inputs of E1 that are not derived here** (clock `k`, state `x = wRunC … k`): T5's
register clauses `ClockH`, disjoint stored cells after the commits, guards inside cells, GF's roster
bookings, (G4) at the births whose guard lies in `Km k`, the booking clauses `GuardSepZ` at `Km k` (D4),
gate one at `Km k` (C6), the diameters of the pass budget (atoms `≤ Dk`, cells `≤ C`, selected records
`≤ Dr`) and the guard bound `g`. -/
structure ClockR (K Km : ℕ → Finset (Fin L)) (Dk C Dr g : ℕ → ℕ) (k : ℕ) : Prop where
  clock : I1TStep.ClockH (PX.FC.wRunC par W D ω o Y0 F0 H k).F (birthsAt H k)
  cells : (PX.FC.wRunC par W D ω o Y0 F0 H (k + 1)).F.cells.Pairwise (fun c c' => ¬ c.Meets c')
  gcell : ∀ Pc ∈ (PX.FC.wRunC par W D ω o Y0 F0 H k).F.cores, (clip L Pc.iv).Nonempty →
    ∃ c, clip L Pc.guard ⊆ (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.part.cell c
  roster : PX.GF.RosterSt W.P (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st
  g4 : ∀ τ : TIx L (birthsAt H k), clip L (I1VCompose.tS τ) ⊆ Km k →
    ∀ q, AsgPend W.P (PX.FC.wPassC par W (PX.FC.wRunC par W D ω o Y0 F0 H k)) (tC τ) q →
      (PX.FC.wPassC par W (PX.FC.wRunC par W D ω o Y0 F0 H k)).st.part.phys
        ((PX.FC.wPassC par W (PX.FC.wRunC par W D ω o Y0 F0 H k)).st.pend.entry q).base ⊆ clip L (tB τ)
  gs : QUSv.GuardSepZ W.P (PX.FC.wPassC par W (PX.FC.wRunC par W D ω o Y0 F0 H k)) (birthsAt H k) (Km k)
  gate : GateOne (Km k) (PX.FC.wRunC par W D ω o Y0 F0 H k)
  diam : QLPass.AllDiam (Dk k) (PX.FC.wRunC par W D ω o Y0 F0 H k).Y
  cellD : ∀ c, ∀ a ∈ (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.part.cell c,
    ∀ b ∈ (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.part.cell c, b.val ≤ a.val + C k
  recD : ∀ i ∈ Weak.sel W.P (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st,
    ∀ a ∈ (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.part.phys
      ((PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.ord.entry i).book,
    ∀ b ∈ (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.part.phys
      ((PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.ord.entry i).book, b.val ≤ a.val + Dr k
  glen : ∀ τ : TIx L (birthsAt H k), (I1VCompose.tS τ).len ≤ g k

/-- **The families' clauses used by E1** (all clocks): the pass overhang `R k` covers one atom plus one
cell and one selected record plus one site plus one cell; the `R k`-neighbourhood of `Km k` lies in
`K k`; `K (k+1) ⊆ Km k` with the guard margin `2 g k`. -/
structure FamZ (K Km : ℕ → Finset (Fin L)) (Dk C Dr g R : ℕ → ℕ) : Prop where
  hR1 : ∀ k, Dk k + C k ≤ R k
  hR2 : ∀ k, Dr k + 1 + C k ≤ R k
  reach : ∀ k, ∀ y ∈ Km k, ∀ z : Fin L, z.val ≤ y.val + R k → y.val ≤ z.val + R k → z ∈ K k
  sub : ∀ k, K (k + 1) ⊆ Km k
  margin : ∀ k, QUGSep.Margin (K (k + 1)) (Km k) (g k)

/-- **The clock hypotheses `ClockZ` from `ClockR`, `RegF` and the families.** -/
theorem clockZ_of {K Km : ℕ → Finset (Fin L)} {Dk C Dr g R : ℕ → ℕ} (hL : 0 < L)
    (hf : FamZ K Km Dk C Dr g R) {k : ℕ} (hr : RegF (PX.FC.wRunC par W D ω o Y0 F0 H k))
    (hb : BareF Y0.st) (hH0 : I1WHerm.HermSt Y0.st) (hc : ClockR par W D ω o Y0 F0 H K Km Dk C Dr g k) :
    ClockZ par W D ω o Y0 F0 H K Km k where
  pm := passMeta_of hr hc.roster (bareF_wRunC par W D ω o Y0 F0 H hb k).1 hL (K k)
  pass := box_sub_zonePassR W.P hc.diam hc.cellD hc.recD (hf.hR1 k) (hf.hR2 k) (hf.reach k)
  gate := hc.gate
  step := stepZ_of hc.clock hc.cells hc.gs (QUDRBirth.hermSt_wRunC hH0 k).2
    (bareF_wRunC par W D ω o Y0 F0 H hb k).2 hc.g4
  next := QUSv.box_sub_zoneStep (hf.sub k) (hf.margin k) hc.glen

/-- **E1 with every derived hypothesis discharged** (`QUZi.zc_run_reg`): a support start (`GF.StartS`,
single-site cells, empty register, (F-b)), `0 < L`, the families' clauses `FamZ`, and the per-clock inputs
`ClockR` below `N` give `ZC (K k)` at every clock `k ≤ N` and `ZC (Km k)` after every pass `k < N`. -/
theorem zc_run_reg (hϑ : par.ϑ = W.ϑ) (hL : 0 < L) (K Km : ℕ → Finset (Fin L)) (Dk C Dr g R : ℕ → ℕ)
    (N : ℕ) (h0 : PX.GF.StartS Y0) (hs : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hd0 : (cc F0).cells = []) (hfb : I1VFrame.FBf Y0.st (cc F0)) (hf : FamZ K Km Dk C Dr g R)
    (hc : ∀ k < N, ClockR par W D ω o Y0 F0 H K Km Dk C Dr g k) :
    (∀ k ≤ N, ZC (K k) (PX.FC.wRunC par W D ω o Y0 F0 H k)) ∧
      (∀ k < N, ZC (Km k) ⟨PX.FC.wPassC par W (PX.FC.wRunC par W D ω o Y0 F0 H k),
        (PX.FC.wRunC par W D ω o Y0 F0 H k).F, (PX.FC.wRunC par W D ω o Y0 F0 H k).gt⟩) := by
  have hb : BareF Y0.st := fun j src hk => ⟨h0.s.diag j, h0.s.bare j src hk⟩
  have hreg := regF_run par W D ω o Y0 F0 H N h0.herm hfb hc0 hd0 h0.notab (fun k hk => (hc k hk).clock)
    (fun k hk => (hc k hk).cells) (fun k hk => (hc k hk).gcell)
  exact zc_run par W D ω o Y0 F0 H hϑ K Km N (F.zc_wRunC_zero par W D ω o Y0 F0 H h0 hs hc0 (K 0)) hb
    (fun k hk => clockZ_of par W D ω o Y0 F0 H hL hf (hreg k hk) hb h0.herm (hc k hk))

end RunR

end QUZi
