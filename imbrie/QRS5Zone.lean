import imbrie.QRS5Run
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QUGCfStep
import imbrie.QUGCfRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUGCbStmt
import imbrie.QUGCeRun
import imbrie.QUGCeZone
import imbrie.I1RLRun

/-! # QRS5Zone · `ZoneInTR`: QUGCf's zone hypotheses with zone-relative supports; `locEq_zone` re-proved

Round of 2026-12-09, item S5/S7, prefix `QRS5`. Log: `imbrie/QR_S5_log.md`.

At a row, a point `y` and two providers, with QUGCe's zone boxes `Kz j` (sites more than `rho j` cells of
the final partition from every ring cell):

* `ClockATR` (QUGCf's `ClockAT` with `osup`, `asup`, `asup'`, `sosup`, `spsup` replaced by the zone
  invariants `ZInv (Km j)` of the two run states and of the two intermediate states, and `GuardSepR` by
  the booking-only `GuardSepZ` plus the register fact `inj`); `ClockATR.toTZ`;
* **`ZoneInTR`** (`ZoneInT` with `asupF`, `asupF'` replaced by `ZInv (Kz jOf)` of the two final states);
* **`locEq_zoneR`**: QUGCf's `locEq_zone` from `ZoneInTR` (frozen equal tested providers);
* **`locEq_zoneR_loc`**: the same when the tested births of both runs are given by ONE provider `R0` that
  reads the state only through the birth matrix (in-run tested rotations at `y`, e.g. the own provider
  `ownAt y`): D8's `RingInertHP` and QUGCf's question (a);
* `chg_sub_Kz`, `winClos_clos`: the window lies in the final zone box and every atom meeting it too;
* **`feR_eq_zoneR`**, **`feR_eq_zoneR_loc`** (row values), **`hp_eq_zoneR_loc`** (the high positive read);
* **`zoneInTR_of_zoneInT`**: `ZoneInT` plus exact supports of the provider states gives `ZoneInTR`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRS5

open I1RLDefs QLRun PX.FC I1OpRun I1WRun QUO2aRun QUGCfStep QUGCfRun

variable {L : ℕ}

section Zone
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeRun QUGCeZone

open I1RLRun in
/-- **The analytic clock facts of two provider runs at clock `j`, zone form.** QUGCf's `ClockAT` with the
global supports replaced by zone invariants at the value box `Km j` (both run states, both intermediate
states) and `GuardSepR` by QUSv's booking-only `GuardSepZ` (plus the register fact `inj`: the new cells of
the clock are injective, `QUZ.C.cellInj_of_hist`). -/
structure ClockATR (par : I1FRun.Params) (W : WPar) (R1 R2 : Prov L) (cn : TabMode) (ω : Disorder)
    (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (K Km : ℕ → Finset (Fin L)) (j : ℕ) :
    Prop where
  lg : LocEq (Km j) (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunR par W R1 cn ω o Y0 F0 H j).Y)
  lg' : LocEq (Km j) (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunR par W R2 cn ω o Y0 F0 H j).Y)
  selFin : I1RPAcc.SelFin W.P (wRunR par W R1 cn ω o Y0 F0 H j).Y
  selFin' : I1RPAcc.SelFin W.P (wRunR par W R2 cn ω o Y0 F0 H j).Y
  book : I1RPShell.Book (wRunR par W R1 cn ω o Y0 F0 H j).Y
  book' : I1RPShell.Book (wRunR par W R2 cn ω o Y0 F0 H j).Y
  bb : ∀ q, ((wRunR par W R1 cn ω o Y0 F0 H j).Y.st.pend.entry q).book ⊆
    ((wRunR par W R1 cn ω o Y0 F0 H j).Y.st.pend.entry q).base
  bb' : ∀ q, ((wRunR par W R2 cn ω o Y0 F0 H j).Y.st.pend.entry q).book ⊆
    ((wRunR par W R2 cn ω o Y0 F0 H j).Y.st.pend.entry q).base
  z : QUSv.ZInv (Km j) (wRunR par W R1 cn ω o Y0 F0 H j).Y.st
  z' : QUSv.ZInv (Km j) (wRunR par W R2 cn ω o Y0 F0 H j).Y.st
  inter : InterOK (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
  inter' : InterOK (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))
  zq : QUSv.ZInv (Km j) (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)).st
  zq' : QUSv.ZInv (Km j) (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j)).st
  gs : QUSv.GuardSepZ W.P (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)) (H.trips j) (Km j)
  gs' : QUSv.GuardSepZ W.P (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j)) (H.trips j) (Km j)
  inj : Function.Injective
    (PX.FH.oCell (L := L) (H.trips j) (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)))
  rot : RotSupp (fun c => R1 j c (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))) (H.trips j) (Km j)
  rot' : RotSupp (fun c => R2 j c (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))) (H.trips j) (Km j)

open I1RLRun in
/-- **`ClockTZ` from the zone-form analytic facts, the geometric clauses and the near agreement** (all
four zones equal to the value box `Km`). -/
theorem ClockATR.toTZ {par : I1FRun.Params} {W : WPar} {R1 R2 : Prov L} {cn : TabMode} {ω : Disorder}
    {o : ℤ} {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} {K Km : ℕ → Finset (Fin L)} {j : ℕ}
    (D : Diag L) (h : ClockATR par W R1 R2 cn ω o Y0 F0 H K Km j)
    (pc : I1RPShell.PosClos (Km j) (K j) (wRunR par W R1 cn ω o Y0 F0 H j).Y)
    (pc' : I1RPShell.PosClos (Km j) (K j) (wRunR par W R2 cn ω o Y0 F0 H j).Y)
    (ac : QLShell.AllClos (Km j) (K j) (wRunR par W R1 cn ω o Y0 F0 H j).Y)
    (ac' : QLShell.AllClos (Km j) (K j) (wRunR par W R2 cn ω o Y0 F0 H j).Y)
    (hbox : ∃ W', QPRLV2.BoxOK (H.trips j) (K (j + 1)) W' (Km j))
    (horc : LocEq (Km j) (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
        (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j)) →
      ∀ c ∈ H.trips j, (clip L c.2.1).Nonempty → I1RLStepAux.NearK (Km j) c → clip L c.2.2 ⊆ Km j →
        R1 j c (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)) =
          R2 j c (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))) :
    ClockTZ par W R1 R2 cn ω o Y0 F0 H K Km Km Km Km Km j where
  pass :=
    { lg := h.lg
      nearC := ⟨h.selFin, h.book, pc, h.bb⟩
      nearF := ⟨h.selFin', h.book', pc', h.bb'⟩
      val := ⟨QLShell.SameVal.refl W.P, h.z, h.z', subset_rfl, subset_rfl, ac, ac',
        QULfVal.rq_of_part W.P ((wRunR_part par W ω o Y0 F0 H R1 cn D j).trans
          (wRunR_part par W ω o Y0 F0 H R2 cn D j).symm)⟩ }
  lg' := h.lg'
  inter := h.inter
  inter' := h.inter'
  step := ⟨h.zq, h.zq', subset_rfl, subset_rfl, h.gs, h.gs', h.inj, h.inj, hbox⟩
  rot := h.rot
  rot' := h.rot'
  orc := horc

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **QUGCf's `ZoneInT` with zone-relative supports (S7).** At a row, a point `y`, two providers and
table modes `cn`, with QUGCe's zone boxes at `y`: `ClockATR` at every clock before the row's; the spans of
the atoms of both provider runs; every guard of the local history inside one cell of the final
partition; `PCoh`, disjoint stored cells and bookings of the local run's final state; the zone invariant
`ZInv (Kz jOf)` of both final provider states; (A0). Differences with `ZoneInT`: no support clause asks
anything of an item outside the zone it is read in. -/
structure ZoneInTR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R1 R2 : Prov L) (cn : TabMode) : Prop where
  clock : ∀ j < jOf F.par e, ClockATR par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y)
    (fun j => Kz F par' γ L e r y (j + 1)) j
  span : ∀ j ≤ jOf F.par e,
    AtomSpan (partF F par' γ L e r y) (runR F par' γ L e r R1 cn y j).Y (3 * aR F γ e y (j + 1)) ∧
    AtomSpan (partF F par' γ L e r y) (runR F par' γ L e r R2 cn y j).Y (3 * aR F γ e y (j + 1))
  guards : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1).trips j,
    ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r y).cell f
  pcoh : PCoh (runL F par' γ L e r y (jOf F.par e)).Y.st (runL F par' γ L e r y (jOf F.par e)).F
  disj : (runL F par' γ L e r y (jOf F.par e)).F.cells.Pairwise (fun c c' => ¬ c.Meets c')
  bookF : ∀ i, (runL F par' γ L e r y (jOf F.par e)).Y.st.part.IsBooking
    ((runL F par' γ L e r y (jOf F.par e)).Y.st.ord.entry i).book
  zF : QUSv.ZInv (Kz F par' γ L e r y (jOf F.par e)) (runR F par' γ L e r R1 cn y (jOf F.par e)).Y.st
  zF' : QUSv.ZInv (Kz F par' γ L e r y (jOf F.par e)) (runR F par' γ L e r R2 cn y (jOf F.par e)).Y.st
  hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S

/-- **The run hypothesis from `ZoneInTR`**, given the agreement of the two providers at the births that
are tested and whose guard lies in `Km j`, possibly using the agreement of the intermediate states. -/
theorem runTZ_of_zone {r : RowKey} {y : coords e → ℝ} {R1 R2 : Prov L} {cn : TabMode}
    (Z : ZoneInTR F par' γ L e r y R1 R2 cn)
    (hT : ∀ j < jOf F.par e,
      LocEq (Kz F par' γ L e r y (j + 1))
          (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R1 cn y j))
          (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R2 cn y j)) →
        ∀ c, Tested F γ L e r y j c → (clip L c.2.1).Nonempty →
          clip L c.2.2 ⊆ Kz F par' γ L e r y (j + 1) →
          R1 j c (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R1 cn y j)) =
            R2 j c (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R2 cn y j))) :
    RunTZ par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0 (startL F par' γ L e r y)
      I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y) (fun j => Kz F par' γ L e r y (j + 1))
      (fun j => Kz F par' γ L e r y (j + 1)) (fun j => Kz F par' γ L e r y (j + 1))
      (fun j => Kz F par' γ L e r y (j + 1)) (fun j => Kz F par' γ L e r y (j + 1)) (jOf F.par e) :=
  { hk := rfl
    hs := decH_sorted r.1
    hA := Z.hA
    mK := fun j => Kz_succ_sub j
    Km1 := fun j => subset_rfl
    clock := fun j hj => by
      have hsp := Z.span j hj.le
      have e1 := rho_succ F γ e y j
      have hd := span_le_dec F γ e y j
      have pc : I1RPShell.PosClos (Kz F par' γ L e r y (j + 1)) (Kz F par' γ L e r y j)
          (runR F par' γ L e r R1 cn y j).Y := by
        unfold Kz; rw [e1]; exact posClos_zone (atomSpan_mono hsp.1 hd)
      have pc' : I1RPShell.PosClos (Kz F par' γ L e r y (j + 1)) (Kz F par' γ L e r y j)
          (runR F par' γ L e r R2 cn y j).Y := by
        unfold Kz; rw [e1]; exact posClos_zone (atomSpan_mono hsp.2 hd)
      have ac : QLShell.AllClos (Kz F par' γ L e r y (j + 1)) (Kz F par' γ L e r y j)
          (runR F par' γ L e r R1 cn y j).Y := by
        unfold Kz; rw [e1]; exact allClos_zone (atomSpan_mono hsp.1 hd)
      have ac' : QLShell.AllClos (Kz F par' γ L e r y (j + 1)) (Kz F par' γ L e r y j)
          (runR F par' γ L e r R2 cn y j).Y := by
        unfold Kz; rw [e1]; exact allClos_zone (atomSpan_mono hsp.2 hd)
      refine (Z.clock j hj).toTZ (F.D L) pc pc' ac ac'
        ⟨Kz F par' γ L e r y (j + 1), boxOK_zone (Z.guards j hj)⟩ ?_
      intro hloc c hc' hB hn hS
      have hcb : c ∈ I1OpRun.birthsAt (decH r.1) j := hc'
      rcases tested_or_ring F γ L e r y hcb hj with ht | hr
      · exact hT j hj hloc c ht hB hS
      · exact absurd (ringFar_zone (F := F) (par' := par') r y j c hr)
          (Finset.not_disjoint_iff_nonempty_inter.2 hn) }

/-- **`locEq_zone` from `ZoneInTR`** (frozen equal tested providers, QUGCf's `hT`): at every clock
`j ≤ jOf` the two provider runs agree on the items lying in `Kz j` (names and operators). -/
theorem locEq_zoneR {r : RowKey} {y : coords e → ℝ} {R1 R2 : Prov L} {cn : TabMode}
    (hT : ∀ j q, Tested F γ L e r y j q → ∀ Z Z' : GState L, R1 j q Z = R2 j q Z')
    (Z : ZoneInTR F par' γ L e r y R1 R2 cn) :
    ∀ j ≤ jOf F.par e, LocEq (Kz F par' γ L e r y j) (runR F par' γ L e r R1 cn y j).Y
      (runR F par' γ L e r R2 cn y j).Y :=
  locRTZ par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0 (startL F par' γ L e r y)
    I1Geom.reg0 (decH r.1) (F.D L) (runTZ_of_zone Z fun j _ _ c ht _ _ => hT j c ht _ _)

/-- **`locEq_zone` from `ZoneInTR`, in-run tested providers.** At the tested births both providers are
ONE provider `R0` that reads the state only through the birth matrix (`LocalProv`): e.g. both the run's
own rotation at `y` (`ownAt y`, `ownProv_local`). The two runs' intermediate states differ, yet the
agreement holds at every tested birth whose guard lies in the box: the birth matrices agree there. -/
theorem locEq_zoneR_loc {r : RowKey} {y : coords e → ℝ} {R1 R2 R0 : Prov L} {cn : TabMode}
    (hR0 : LocalProv (WT F par' γ (ofBox e y)).P R0)
    (hT : ∀ j q, Tested F γ L e r y j q → ∀ Z : GState L, R1 j q Z = R0 j q Z ∧ R2 j q Z = R0 j q Z)
    (Z : ZoneInTR F par' γ L e r y R1 R2 cn) :
    ∀ j ≤ jOf F.par e, LocEq (Kz F par' γ L e r y j) (runR F par' γ L e r R1 cn y j).Y
      (runR F par' γ L e r R2 cn y j).Y :=
  locRTZ par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0 (startL F par' γ L e r y)
    I1Geom.reg0 (decH r.1) (F.D L) (runTZ_of_zone Z fun j hj hloc c ht hB hS => by
      rw [(hT j c ht _).1, (hT j c ht _).2]
      exact agree_of_local hloc (Z.clock j hj).gs (Z.clock j hj).gs' hR0 j ht.1 hB hS)

/-! ## The final read -/

/-- **Every atom meeting the window lies in the final zone box**, from the spans and the count (the
clause `clos` of QUGCe's `winClos_provider`, without the global supports). -/
theorem winClos_clos (hc : QPDRO1.ClockStmt F γ) {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' F par' γ L e n r) (hcount : CountOK F γ e y)
    (hP : PCoh (runL F par' γ L e r.1 y (jOf F.par e)).Y.st (runL F par' γ L e r.1 y (jOf F.par e)).F)
    (hd : (runL F par' γ L e r.1 y (jOf F.par e)).F.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hB : ∀ i, (runL F par' γ L e r.1 y (jOf F.par e)).Y.st.part.IsBooking
      ((runL F par' γ L e r.1 y (jOf F.par e)).Y.st.ord.entry i).book)
    (hg : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1.1).trips j,
      ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r.1 y).cell f)
    {Y : GState L} (hsp : AtomSpan (partF F par' γ L e r.1 y) Y (3 * aR F γ e y (jOf F.par e + 1))) :
    ∀ j, ¬ Disjoint (aSupp Y j) (chg r.1) → aSupp Y j ⊆ Kz F par' γ L e r.1 y (jOf F.par e) := by
  intro j hj
  obtain ⟨z, hz1, hz⟩ := Finset.not_disjoint_iff.1 hj
  refine sub_boxZ_of_span (hsp j) hz1 fun c hcR => ?_
  have hfar := ringCell_far hc hne hy hP hd hB (fun j q hR => hg j hR.2.1 q hR.1) z hz c hcR
  have hk : (runL F par' γ L e r.1 y (jOf F.par e)).Y.st.k = jOf F.par e + 1 :=
    QPRLBox.clock_runT F par' γ L (ofBox e y) (maskL e r.1) (decH r.1.1) (jOf F.par e)
  rw [hk] at hfar
  have hC := hcount
  unfold CountOK at hC
  unfold aR at hC ⊢
  omega

/-- **The window lies in the final zone box** when `a_{jOf+1} ≥ 1` (the count then leaves a strict
margin). -/
theorem chg_sub_Kz (hc : QPDRO1.ClockStmt F γ) {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' F par' γ L e n r) (hcount : CountOK F γ e y)
    (hpos : 0 < aR F γ e y (jOf F.par e + 1))
    (hP : PCoh (runL F par' γ L e r.1 y (jOf F.par e)).Y.st (runL F par' γ L e r.1 y (jOf F.par e)).F)
    (hd : (runL F par' γ L e r.1 y (jOf F.par e)).F.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hB : ∀ i, (runL F par' γ L e r.1 y (jOf F.par e)).Y.st.part.IsBooking
      ((runL F par' γ L e r.1 y (jOf F.par e)).Y.st.ord.entry i).book)
    (hg : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1.1).trips j,
      ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r.1 y).cell f) :
    chg (L := L) r.1 ⊆ Kz F par' γ L e r.1 y (jOf F.par e) := by
  intro z hz
  rw [Kz, mem_boxZ]
  intro c hcR
  have hfar := ringCell_far hc hne hy hP hd hB (fun j q hR => hg j hR.2.1 q hR.1) z hz c hcR
  have hk : (runL F par' γ L e r.1 y (jOf F.par e)).Y.st.k = jOf F.par e + 1 :=
    QPRLBox.clock_runT F par' γ L (ofBox e y) (maskL e r.1) (decH r.1.1) (jOf F.par e)
  rw [hk] at hfar
  have hC := hcount
  unfold CountOK at hC
  unfold aR at hC hpos
  omega

/-- The labels of a row agree off the changed sites. -/
theorem lab_off_chg (r : RowKey) (i : Fin L) (hi : i ∉ chg (L := L) r) :
    (labL r.2.2.1 : Config L) i = labL r.2.2.2 i := by
  by_contra hne
  exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)

/-- **The row value from the item-level agreement, zone form.** -/
theorem feR_eq_of_locEqZ (hc : QPDRO1.ClockStmt F γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ} (hy : y ∈ Dr'' F par' γ L e n r)
    (hcount : CountOK F γ e y) (hpos : 0 < aR F γ e y (jOf F.par e + 1)) {R1 R2 : Prov L}
    {cn : TabMode} (Z : ZoneInTR F par' γ L e r.1 y R1 R2 cn)
    (h : LocEq (Kz F par' γ L e r.1 y (jOf F.par e)) (runR F par' γ L e r.1 R1 cn y (jOf F.par e)).Y
      (runR F par' γ L e r.1 R2 cn y (jOf F.par e)).Y) :
    FeR F par' γ L e r.1 R1 cn y = FeR F par' γ L e r.1 R2 cn y := by
  unfold FeR
  exact (eref_diffZ h Z.zF Z.zF' subset_rfl subset_rfl
    (chg_sub_Kz hc hne hy hcount hpos Z.pcoh Z.disj Z.bookF Z.guards)
    (winClos_clos hc hne hy hcount Z.pcoh Z.disj Z.bookF Z.guards (Z.span _ le_rfl).1)
    (winClos_clos hc hne hy hcount Z.pcoh Z.disj Z.bookF Z.guards (Z.span _ le_rfl).2)
    (lab_off_chg r.1) (lab_off_chg r.1) (fun _ _ => rfl) (fun _ _ => rfl)).symm

/-- **Ring-birth inertness in provider form, zone-relative supports** (QUGCf's `feR_eq_zone` from
`ZoneInTR`): frozen equal tested providers give the same row value. -/
theorem feR_eq_zoneR (hc : QPDRO1.ClockStmt F γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ} (hy : y ∈ Dr'' F par' γ L e n r)
    (hcount : CountOK F γ e y) (hpos : 0 < aR F γ e y (jOf F.par e + 1)) {R1 R2 : Prov L}
    {cn : TabMode}
    (hT : ∀ j q, Tested F γ L e r.1 y j q → ∀ Z Z' : GState L, R1 j q Z = R2 j q Z')
    (Z : ZoneInTR F par' γ L e r.1 y R1 R2 cn) :
    FeR F par' γ L e r.1 R1 cn y = FeR F par' γ L e r.1 R2 cn y :=
  feR_eq_of_locEqZ hc hne hy hcount hpos Z (locEq_zoneR hT Z _ le_rfl)

/-- **The same with in-run tested providers** (one local provider `R0` at the tested births). -/
theorem feR_eq_zoneR_loc (hc : QPDRO1.ClockStmt F γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ} (hy : y ∈ Dr'' F par' γ L e n r)
    (hcount : CountOK F γ e y) (hpos : 0 < aR F γ e y (jOf F.par e + 1)) {R1 R2 R0 : Prov L}
    {cn : TabMode} (hR0 : LocalProv (WT F par' γ (ofBox e y)).P R0)
    (hT : ∀ j q, Tested F γ L e r.1 y j q → ∀ Z : GState L, R1 j q Z = R0 j q Z ∧ R2 j q Z = R0 j q Z)
    (Z : ZoneInTR F par' γ L e r.1 y R1 R2 cn) :
    FeR F par' γ L e r.1 R1 cn y = FeR F par' γ L e r.1 R2 cn y :=
  feR_eq_of_locEqZ hc hne hy hcount hpos Z (locEq_zoneR_loc hR0 hT Z _ le_rfl)

/-- **The high positive read of two provider runs agrees, in-run tested providers** (the read of D8's
`RingInertHP`, at any grade floor `m`). -/
theorem hp_eq_zoneR_loc (hc : QPDRO1.ClockStmt F γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ} (hy : y ∈ Dr'' F par' γ L e n r)
    (hcount : CountOK F γ e y) (hpos : 0 < aR F γ e y (jOf F.par e + 1)) {R1 R2 R0 : Prov L}
    {cn : TabMode} (hR0 : LocalProv (WT F par' γ (ofBox e y)).P R0)
    (hT : ∀ j q, Tested F γ L e r.1 y j q → ∀ Z : GState L, R1 j q Z = R0 j q Z ∧ R2 j q Z = R0 j q Z)
    (Z : ZoneInTR F par' γ L e r.1 y R1 R2 cn) (m : ℕ) :
    QUCore.highPos (runR F par' γ L e r.1 R1 cn y (jOf F.par e)).Y.st m (labL r.1.2.2.1)
        (labL r.1.2.2.2) =
      QUCore.highPos (runR F par' γ L e r.1 R2 cn y (jOf F.par e)).Y.st m (labL r.1.2.2.1)
        (labL r.1.2.2.2) :=
  (highPos_eqZ (locEq_zoneR_loc hR0 hT Z _ le_rfl) Z.zF Z.zF' subset_rfl subset_rfl
    (chg_sub_Kz hc hne hy hcount hpos Z.pcoh Z.disj Z.bookF Z.guards)
    (winClos_clos hc hne hy hcount Z.pcoh Z.disj Z.bookF Z.guards (Z.span _ le_rfl).1)
    (winClos_clos hc hne hy hcount Z.pcoh Z.disj Z.bookF Z.guards (Z.span _ le_rfl).2) m
    (lab_off_chg r.1)).symm

/-! ## `ZoneInTR` is weaker than `ZoneInT` -/

/-- **`ZoneInT` plus exact supports of the provider states gives `ZoneInTR`.** Exact supports (`SInv`,
`TabSupp`) give the zone invariant at every zone (`QUSv.ZInv.of_exact`); the booking clauses of
`GuardSepR` are `GuardSepZ`'s (with T5's `ClockH`); its `cellInj` is `inj`. So `ZoneInTR` holds wherever
`ZoneInT` and the exact supports do, and asks nothing outside the zones. -/
theorem zoneInTR_of_zoneInT {r : RowKey} {y : coords e → ℝ} {R1 R2 : Prov L} {cn : TabMode}
    (Z : ZoneInT F par' γ L e r y R1 R2 cn)
    (hx : ∀ j ≤ jOf F.par e,
      I1MPass.SInv (runR F par' γ L e r R1 cn y j).Y.st ∧
        QUDRSupp.TabSupp (runR F par' γ L e r R1 cn y j).Y.st ∧
        I1MPass.SInv (runR F par' γ L e r R2 cn y j).Y.st ∧
        QUDRSupp.TabSupp (runR F par' γ L e r R2 cn y j).Y.st)
    (hq : ∀ j < jOf F.par e,
      I1MPass.SInv (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R1 cn y j)).st ∧
        QUDRSupp.TabSupp (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R1 cn y j)).st ∧
        I1MPass.SInv (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R2 cn y j)).st ∧
        QUDRSupp.TabSupp (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R2 cn y j)).st)
    (hR : ∀ j < jOf F.par e, I1TStep.ClockH
      (FH.fRegFrom (FH.FPar.ofReg (WT F par' γ (ofBox e y)).par).a (FH.Reg.cc I1Geom.reg0) (decH r.1)
        (j + 1)).toReg ((decH r.1).trips j)) :
    ZoneInTR F par' γ L e r y R1 R2 cn where
  clock := fun j hj =>
    { lg := (Z.clock j hj).lg
      lg' := (Z.clock j hj).lg'
      selFin := (Z.clock j hj).selFin
      selFin' := (Z.clock j hj).selFin'
      book := (Z.clock j hj).book
      book' := (Z.clock j hj).book'
      bb := (Z.clock j hj).bb
      bb' := (Z.clock j hj).bb'
      z := QUSv.ZInv.of_exact (hx j hj.le).1 (hx j hj.le).2.1 _
      z' := QUSv.ZInv.of_exact (hx j hj.le).2.2.1 (hx j hj.le).2.2.2 _
      inter := (Z.clock j hj).inter
      inter' := (Z.clock j hj).inter'
      zq := QUSv.ZInv.of_exact (hq j hj).1 (hq j hj).2.1 _
      zq' := QUSv.ZInv.of_exact (hq j hj).2.2.1 (hq j hj).2.2.2 _
      gs := QUSv.GuardSepZ.of_R (Z.clock j hj).gs (hR j hj)
      gs' := QUSv.GuardSepZ.of_R (Z.clock j hj).gs' (hR j hj)
      inj := (Z.clock j hj).gs.cellInj
      rot := (Z.clock j hj).rot
      rot' := (Z.clock j hj).rot' }
  span := Z.span
  guards := Z.guards
  pcoh := Z.pcoh
  disj := Z.disj
  bookF := Z.bookF
  zF := QUSv.ZInv.of_exact (hx _ le_rfl).1 (hx _ le_rfl).2.1 _
  zF' := QUSv.ZInv.of_exact (hx _ le_rfl).2.2.1 (hx _ le_rfl).2.2.2 _
  hA := Z.hA

end Zone

end QRS5
