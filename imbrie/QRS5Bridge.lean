import imbrie.QRS5Zinv
import imbrie.QRS5Zone
import imbrie.QUSupStart
import imbrie.QUSvRun
import imbrie.QLRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QUGCfStep
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGCeRun
import imbrie.QUGCeZone
import imbrie.I1RLRun

/-! # QRS5Bridge · the zone clauses of `ZoneInTR` from the zone run of each provider (S7 → S5)

Round of 2026-12-09, item S5/S7, prefix `QRS5`. Log: `imbrie/QR_S5_log.md`.

`ZoneInTR` has six zone clauses (`z`, `z'`, `zq`, `zq'` per clock, `zF`, `zF'`). Here they are DERIVED from
`QRS5.zinv_runR` (the zone invariant along any provider run) at QUGCe's zone boxes `Kz k` (before the pass)
and `Kz (k+1)` (after it), for each of the two providers separately:

* `kz_sub_zoneStep`: a zone box is a union of whole cells of the final partition, so a guard inside one
  cell never leaves it partially: `Kz (k+1) ⊆ zoneStep (Kz (k+1)) bs` (the step costs no zone);
* `ClockAR`, `ZoneRestR` (`ClockATR`, `ZoneInTR` without the zone clauses);
* `ZPassR` (the pass hypothesis of one provider run at the zone boxes: QUSv's `ZPassC` shape, read at
  `Kz k → Kz (k+1)`), `CellsR` (the new cells are the guards);
* **`zoneInTR_of_run`**: `ZoneRestR` + `ZPassR` and `CellsR` of both runs ⟹ `ZoneInTR`. The start is
  exact (`QUSup.startS_fstartY_any`), so nothing is assumed at clock 0. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRS5

open QLRun PX.FC I1OpStep I1OpRun I1WRun QUO2aRun QUGCfStep

variable {L : ℕ}

section Bridge
open QPRun QPT1Def QPT1Price QPRLT1 QUGCeRun QUGCeZone

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **A zone box is closed under the guards that lie in one cell of the final partition**: the step does
not shrink it. -/
theorem kz_sub_zoneStep {r : RowKey} {y : coords e → ℝ} {bs : List (PP.Iv × PP.Iv × PP.Iv)} (ρ : ℕ)
    (hg : ∀ c ∈ bs, ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r y).cell f) :
    boxZ (partF F par' γ L e r y) (ringCells F par' γ L e r y) ρ ⊆
      QUSv.zoneStep (boxZ (partF F par' γ L e r y) (ringCells F par' γ L e r y) ρ) bs := by
  intro z hz
  refine QUSv.mem_zoneStep.2 ⟨hz, fun τ hzτ w hw => ?_⟩
  obtain ⟨f, hf⟩ := hg _ (List.get_mem bs τ.1)
  have h1 := (partF F par' γ L e r y).cellOf_eq (hf hzτ)
  have h2 := (partF F par' γ L e r y).cellOf_eq (hf hw)
  rw [mem_boxZ] at hz ⊢
  rw [h2]
  rw [h1] at hz
  exact hz

open I1RLRun in
/-- `ClockATR` without its zone clauses. -/
structure ClockAR (par : I1FRun.Params) (W : WPar) (R1 R2 : Prov L) (cn : TabMode) (ω : Disorder)
    (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (Km : ℕ → Finset (Fin L)) (j : ℕ) :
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
  inter : InterOK (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
  inter' : InterOK (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))
  gs : QUSv.GuardSepZ W.P (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)) (H.trips j) (Km j)
  gs' : QUSv.GuardSepZ W.P (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j)) (H.trips j) (Km j)
  inj : Function.Injective
    (PX.FH.oCell (L := L) (H.trips j) (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)))
  rot : RotSupp (fun c => R1 j c (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))) (H.trips j) (Km j)
  rot' : RotSupp (fun c => R2 j c (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))) (H.trips j) (Km j)

/-- `ZoneInTR` without its zone clauses. -/
structure ZoneRestR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R1 R2 : Prov L) (cn : TabMode) : Prop where
  clock : ∀ j < jOf F.par e, ClockAR par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (fun j => Kz F par' γ L e r y (j + 1)) j
  span : ∀ j ≤ jOf F.par e,
    AtomSpan (partF F par' γ L e r y) (runR F par' γ L e r R1 cn y j).Y (3 * aR F γ e y (j + 1)) ∧
    AtomSpan (partF F par' γ L e r y) (runR F par' γ L e r R2 cn y j).Y (3 * aR F γ e y (j + 1))
  guards : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1).trips j,
    ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r y).cell f
  pcoh : PCoh (runL F par' γ L e r y (jOf F.par e)).Y.st (runL F par' γ L e r y (jOf F.par e)).F
  disj : (runL F par' γ L e r y (jOf F.par e)).F.cells.Pairwise (fun c c' => ¬ c.Meets c')
  bookF : ∀ i, (runL F par' γ L e r y (jOf F.par e)).Y.st.part.IsBooking
    ((runL F par' γ L e r y (jOf F.par e)).Y.st.ord.entry i).book
  hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S

/-- **The pass hypothesis of one provider run at the zone boxes** (QUSv's `ZPassC` read at `Kz k →
Kz (k+1)`): the completed pass maps the zone invariant at `Kz k` to the one at `Kz (k+1)`. -/
def ZPassR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R : Prov L) (cn : TabMode) : Prop :=
  ∀ k < jOf F.par e, QUSv.ZInv (Kz F par' γ L e r y k) (runR F par' γ L e r R cn y k).Y.st →
    QUSv.ZInv (Kz F par' γ L e r y (k + 1))
      (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k)).st

/-- **The new cells of a provider run are the guards** (a register fact; the register of a provider run is
the completed run's, `QUGCfRun.wRunR_FK`). -/
def CellsR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R : Prov L) (cn : TabMode) : Prop :=
  ∀ k < jOf F.par e, ∀ τ : TIx L (birthsAt (decH r.1) k),
    (sPart L (runR F par' γ L e r R cn y (k + 1)).F).cell
      (sCell (runR F par' γ L e r R cn y (k + 1)).F (birthsAt (decH r.1) k) τ) =
        clip L (I1VCompose.tS τ)

/-- **`CellsR` from the register facts** of the run (T5's `ClockH` of the births and disjoint cells after
the commits, `I1TAdm.cellS_of`); these read only the register, which is the completed run's
(`QUGCfRun.wRunR_FK`). -/
theorem cellsR_of {r : RowKey} {y : coords e → ℝ} {R : Prov L} {cn : TabMode}
    (hR : ∀ k < jOf F.par e, I1TStep.ClockH (runR F par' γ L e r R cn y k).F (birthsAt (decH r.1) k))
    (hd : ∀ k < jOf F.par e, (I1OpStep.commitBs (cfg (WT F par' γ (ofBox e y)).par
      (runR F par' γ L e r R cn y k).Y.st.k) (runR F par' γ L e r R cn y k).F
        (birthsAt (decH r.1) k)).cells.Pairwise (fun c c' => ¬ c.Meets c')) :
    CellsR F par' γ L e r y R cn :=
  fun k hk τ => I1TAdm.cellS_of (hR k hk) (hd k hk) τ

/-- The zone clauses of one provider run, from the zone run. -/
theorem zone_of_run {r : RowKey} {y : coords e → ℝ} {R : Prov L} {cn : TabMode}
    (gsR : ∀ k < jOf F.par e, QUSv.GuardSepZ (WT F par' γ (ofBox e y)).P
      (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k)) ((decH r.1).trips k)
      (Kz F par' γ L e r y (k + 1)))
    (rotR : ∀ k < jOf F.par e, RotSupp
      (fun c => R k c (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k)))
      ((decH r.1).trips k) (Kz F par' γ L e r y (k + 1)))
    (hg : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1).trips j, ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r y).cell f)
    (hp : ZPassR F par' γ L e r y R cn) (hc : CellsR F par' γ L e r y R cn) :
    (∀ k ≤ jOf F.par e, QUSv.ZInv (Kz F par' γ L e r y k) (runR F par' γ L e r R cn y k).Y.st) ∧
      (∀ k < jOf F.par e, QUSv.ZInv (Kz F par' γ L e r y (k + 1))
        (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k)).st) := by
  have h0s := QUSup.startS_fstartY_any (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r) (ofBox e y) 0 L
    (F.plus L)
  have hex := QUSv.exact_start (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1) h0s
  exact zinv_runR par' (WT F par' γ (ofBox e y)) R cn (ofBox e y) 0 (startL F par' γ L e r y)
    I1Geom.reg0 (decH r.1) (F.D L) (Kz F par' γ L e r y) (fun k => Kz F par' γ L e r y (k + 1))
    (jOf F.par e) (QUSv.ZInv.of_exact hex.1 hex.2 _) hp gsR rotR hc
    (fun k hk => kz_sub_zoneStep _ (hg k hk))

/-- **`ZoneInTR` from the rest and the zone run of each provider.** The six zone clauses are derived
(`zinv_runR` at the boxes `Kz`, exact start, `kz_sub_zoneStep`); what remains of S7 is the pass hypothesis
`ZPassR` and the register fact `CellsR` of each run. -/
theorem zoneInTR_of_run {r : RowKey} {y : coords e → ℝ} {R1 R2 : Prov L} {cn : TabMode}
    (Zr : ZoneRestR F par' γ L e r y R1 R2 cn)
    (hp1 : ZPassR F par' γ L e r y R1 cn) (hp2 : ZPassR F par' γ L e r y R2 cn)
    (hc1 : CellsR F par' γ L e r y R1 cn) (hc2 : CellsR F par' γ L e r y R2 cn) :
    ZoneInTR F par' γ L e r y R1 R2 cn := by
  obtain ⟨z1, q1⟩ := zone_of_run (fun k hk => (Zr.clock k hk).gs) (fun k hk => (Zr.clock k hk).rot)
    Zr.guards hp1 hc1
  obtain ⟨z2, q2⟩ := zone_of_run (fun k hk => (Zr.clock k hk).gs') (fun k hk => (Zr.clock k hk).rot')
    Zr.guards hp2 hc2
  exact
    { clock := fun j hj =>
        { lg := (Zr.clock j hj).lg
          lg' := (Zr.clock j hj).lg'
          selFin := (Zr.clock j hj).selFin
          selFin' := (Zr.clock j hj).selFin'
          book := (Zr.clock j hj).book
          book' := (Zr.clock j hj).book'
          bb := (Zr.clock j hj).bb
          bb' := (Zr.clock j hj).bb'
          z := (z1 j hj.le).anti (Kz_succ_sub j)
          z' := (z2 j hj.le).anti (Kz_succ_sub j)
          inter := (Zr.clock j hj).inter
          inter' := (Zr.clock j hj).inter'
          zq := q1 j hj
          zq' := q2 j hj
          gs := (Zr.clock j hj).gs
          gs' := (Zr.clock j hj).gs'
          inj := (Zr.clock j hj).inj
          rot := (Zr.clock j hj).rot
          rot' := (Zr.clock j hj).rot' }
      span := Zr.span
      guards := Zr.guards
      pcoh := Zr.pcoh
      disj := Zr.disj
      bookF := Zr.bookF
      zF := z1 _ le_rfl
      zF' := z2 _ le_rfl
      hA := Zr.hA }

end Bridge

/-- **The run's own rotations satisfy `RotSupp` under the zone invariant** (zone form of QUGCf's
`rotSupp_own`: no global supports): from `ZInv Zn` of the intermediate state with `V ⊆ Zn` and the
booking clauses `GuardSepZ` at `V`. Supplies the `rot` clause of `ClockAR` for the own provider. -/
theorem rotSupp_own_zone (P : PX.Params) (D : Diag L) {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {Zn V : Finset (Fin L)} (h : QUSv.ZInv Zn Z.st) (hV : V ⊆ Zn) (gs : QUSv.GuardSepZ P Z bs V)
    (j : ℕ) : RotSupp (fun c => ownProv P D j c Z) bs V :=
  ⟨fun c hc hB => QUSv.rotZ_supp_outZ P D Z h hV (gs.BS c hc) (gs.out c hc hB),
    fun c hc hB hS => QUSv.rotZ_supp_nearZ P D Z h hV (gs.BS c hc) hS (gs.asg c hc hB hS)⟩

end QRS5
