import imbrie.QRS5PRow
import imbrie.QRS5Cons
import imbrie.QLRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QUGCfStep
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUGCbStmt
import imbrie.QUGCeZone
import imbrie.QUO2aStmt

/-! # QRS5PAsm · `ZoneInTR` at F3 on provider runs, from the residual per-provider facts

Round of 2026-12-09, item S5P, prefix `QRS5P`. Log: `imbrie/QR_S5P_log.md`.

`ProvResid` is the list of facts about ONE provider run that are NOT derived here (each is a named
Prop with the reason in the log): local Lemma G (`lg`), the booking clauses `GuardSepZ` (`gs`), the
supports `RotSupp` of the provider (`rot`), the atom spans (`span`), and the pass hypothesis `ZPassR`.
Everything else of `ZoneInTR` is proved at F3 from a witnessed row and `γ` in range:
register data (`rowReg`), the local-run clauses, `selFin`, `book`, `bb`, `inter`, `inj`, `CellsR`, and
the six zone clauses (`QRS5.zoneInTR_of_run`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRS5P

open QLRun PX.FC I1WRun QUO2aRun QUGCfStep QRS5

variable {L : ℕ}

section Asm
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeZone

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **The residual facts of one provider run `R` (table modes `cn`) at a row `r` and a point `y`.**
* `lg`: local Lemma G of the provider's own run at `Kz (j+1)`: the completed pass of its state agrees
  locally with the formal pass (`QUGCfRun.ClockAT.lg`). Its only Lean route (`QULfLG.lg_dt`) does not
  transfer to provider runs (`QUGCfDT.not_frameRes_of_offDiag`); the zone form of QUZi (`passZ_loc`)
  needs the zone bundle `QUZ.ZC` (`FAZ`, `DiagZ`, `J5Z`, `TabLocZ`, `GapZ`, `FrameZ`) of the provider state.
* `gs`: `QUSv.GuardSepZ` at `Kz (j+1)` of the intermediate state (separation of the guards,
  assignment of the atoms booked in a guard inside it): for `wRunC` it is `QUZi.gs_loc`, from the
  agreement with the formal run after the pass (item 5) and `QULh.Reach`.
* `rot`: `RotSupp` of the provider at `Kz (j+1)` (for `ownProv`-type providers `rotSupp_own_zone`,
  from `ZInv` of the intermediate state and `gs`; for a frozen provider the support of the frozen frame).
* `span`: the atoms of the run have nominal support in `3 a_{j+1}` windows of cells of the final
  partition (QUGCe's `H2Rest4`/`H2Rest` for `wRunC`; a hypothesis there as well).
* `zpass`: the completed pass maps `ZInv (Kz k)` to `ZInv (Kz (k+1))` (QUSv's `ZPassC` shape; `QUZ.zc_pass`
  needs `ZC`). -/
structure ProvResid (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R : Prov L) (cn : TabMode) : Prop where
  lg : ∀ j < jOf F.par e, LocEq (Kz F par' γ L e r y (j + 1))
    (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y j))
    (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (runR F par' γ L e r R cn y j).Y)
  gs : ∀ j < jOf F.par e, QUSv.GuardSepZ (WT F par' γ (ofBox e y)).P
    (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y j)) ((decH r.1).trips j)
    (Kz F par' γ L e r y (j + 1))
  rot : ∀ j < jOf F.par e, RotSupp
    (fun c => R j c (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y j)))
    ((decH r.1).trips j) (Kz F par' γ L e r y (j + 1))
  span : ∀ j ≤ jOf F.par e,
    AtomSpan (partF F par' γ L e r y) (runR F par' γ L e r R cn y j).Y (3 * aR F γ e y (j + 1))
  zpass : ZPassR F par' γ L e r y R cn

/-- **`ZoneRestR` from the register data and the residual facts of the two providers.** -/
theorem zoneRestR_of {r : RowKey} {y : coords e → ℝ} {R1 R2 : Prov L} {cn : TabMode}
    (RR : RowReg F par' γ L e r y) (P1 : ProvResid F par' γ L e r y R1 cn)
    (P2 : ProvResid F par' γ L e r y R2 cn) : ZoneRestR F par' γ L e r y R1 R2 cn :=
  { clock := fun j hj =>
      { lg := P1.lg j hj
        lg' := P2.lg j hj
        selFin := prov_selFin RR R1 cn j hj.le
        selFin' := prov_selFin RR R2 cn j hj.le
        book := prov_book RR R1 cn j hj.le
        book' := prov_book RR R2 cn j hj.le
        bb := prov_bb R1 cn j
        bb' := prov_bb R2 cn j
        inter := prov_inter RR R1 cn j hj.le
        inter' := prov_inter RR R2 cn j hj.le
        gs := P1.gs j hj
        gs' := P2.gs j hj
        inj := RR.inj j hj
        rot := P1.rot j hj
        rot' := P2.rot j hj }
    span := fun j hj => ⟨P1.span j hj, P2.span j hj⟩
    guards := (local_clauses RR).1
    pcoh := (local_clauses RR).2.1
    disj := (local_clauses RR).2.2.1
    bookF := (local_clauses RR).2.2.2
    hA := RR.hA }

/-- **`ZoneInTR` from the register data and the residual facts of the two providers.** -/
theorem zoneInTR_of_resid {r : RowKey} {y : coords e → ℝ} {R1 R2 : Prov L} {cn : TabMode}
    (RR : RowReg F par' γ L e r y) (P1 : ProvResid F par' γ L e r y R1 cn)
    (P2 : ProvResid F par' γ L e r y R2 cn) : ZoneInTR F par' γ L e r y R1 R2 cn :=
  zoneInTR_of_run (zoneRestR_of RR P1 P2) P1.zpass P2.zpass (prov_cells RR R1 cn) (prov_cells RR R2 cn)

/-- **`ZoneInTR` at F3** at a point of a witnessed row, `γ` in the coupling range, from the residual
facts of the two providers. -/
theorem zoneInTR_F3 (P : DisorderLaw) (q : QXFinal3.Par) {par'' : I1FRun.Params} {γ' : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ') {L' : ℕ} {e' : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3 P q) par'' γ' L' e' n r).Nonempty) {y : coords e' → ℝ}
    (hy : y ∈ Dr'' (QXFinal3.F3 P q) par'' γ' L' e' n r) {R1 R2 : Prov L'} {cn : TabMode}
    (P1 : ProvResid (QXFinal3.F3 P q) par'' γ' L' e' r.1 y R1 cn)
    (P2 : ProvResid (QXFinal3.F3 P q) par'' γ' L' e' r.1 y R2 cn) :
    ZoneInTR (QXFinal3.F3 P q) par'' γ' L' e' r.1 y R1 R2 cn :=
  zoneInTR_of_resid (rowReg (QUDRFin.legal_F3 P q hγ) hne hy) P1 P2

end Asm

/-! ## The consumers, with `ZoneInTR` replaced by the residual per-provider facts -/

section Cons
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeZone QUO2a
open ImbrieModel.SLPolar

/-- **`QUP4.RingInertEndStmt` at `F3 P qStar`** (the `hi` of `QUP4.frozenFree_F3`) from the residual facts
of QUP4's pair of providers (route B's run of base `x` at `y`, the all-frozen run at `y`), `γ` in the
coupling range. -/
theorem ringInertEnd_qStarR' {P : DisorderLaw} {γ : ℝ}
    (hγ : (QXFinal3.F3 P QUConst.qStar).InRange γ)
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
    (hres : ∀ L e n (r : RowKey''),
      (rowBase'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P QUConst.qStar).par e ≠ 0 →
      ∀ x ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ y ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
        ProvResid (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 y
          (QUP4.provB (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv L e n r x y)
          (modeOf (Tst (QXFinal3.F3 P QUConst.qStar) γ L e r.1)) ∧
        ProvResid (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 y
          (frzProv (QUP4.endFr (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv L e n r x))
          (modeOf (Tst (QXFinal3.F3 P QUConst.qStar) γ L e r.1))) :
    QUP4.RingInertEndStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv :=
  ringInertEnd_qStarR pv fun L e n r hne h0 x hx y hy =>
    zoneInTR_F3 P QUConst.qStar hγ hne hy (hres L e n r hne h0 x hx y hy).1 (hres L e n r hne h0 x hx y hy).2

/-- **`QPD8b.RingInertHP` at `F3`** from the residual facts of the pair of providers (own run at `y`,
`QPD8b.ringFrz … x y`) at the points of `D`, `γ` in the coupling range. -/
theorem ringInertHP_F3' (P : DisorderLaw) (q : QXFinal3.Par) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
    {e : CD.Key} (hγ : (QXFinal3.F3 P q).InRange γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (hD : D ⊆ Dr'' (QXFinal3.F3 P q) par' γ L e n r) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3 P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hres : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ProvResid (QXFinal3.F3 P q) par' γ L e r.1 (dil S u x) (Rx (dil S u x)) cn ∧
      ProvResid (QXFinal3.F3 P q) par' γ L e r.1 (dil S u x)
        (QPD8b.ringFrz (QXFinal3.F3 P q) par' γ L e r.1 T Rx cn x (dil S u x)) cn) :
    QPD8b.RingInertHP (QXFinal3.F3 P q) par' γ L e r.1 T D S Rx cn m₁ :=
  ringInertHP_F3 P q hne T D hD S Rx cn m₁ hTT hloc fun x hx u hu hux =>
    zoneInTR_F3 P q hγ hne (hD hux) (hres x hx u hu hux).1 (hres x hx u hu hux).2

end Cons

end QRS5P
