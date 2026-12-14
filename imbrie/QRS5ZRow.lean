import imbrie.QRS5ZRos
import imbrie.I1RLDefs
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QRS5PRow
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGCbStmt
import imbrie.QUGCeRun
import imbrie.QUGCeZone

/-! # QRS5ZRow · the provider-run fields at a witnessed row: `span`, `gs`, and `zpass`, `lg` from `ZC`

Round of 2026-12-09, item S5Z, prefix `QRS5Z`. Log: `imbrie/QR_S5Z_log.md`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRS5Z

open I1RLDefs PX.FC I1OpRun I1WRun QUO2aRun QRS5P

variable {L : ℕ}

section Row
open QPRun QPT1Def QPT1Price QPRLT1 QUGCbStmt QUGCeRun QUGCeZone

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **`AtomSpan` is carried by a renaming of rosters** (the nominal support of an atom is a roster datum,
`I1RLDefs.rASupp`). -/
theorem atomSpan_rIso {PF : Partition L} {Y Y' : GState L} (e : I1QRel.RIso Y Y') {w : ℕ}
    (h : QUGCeZone.AtomSpan PF Y w) : QUGCeZone.AtomSpan PF Y' w := fun j => by
  have := rASupp e (e.ea.symm j)
  rw [Equiv.apply_symm_apply] at this
  rw [this]
  exact h _

/-- **The provider run and the run of the rule have the same roster, at every clock `≤ jOf`.** -/
theorem sameRoster_prov_own {r : RowKey} {y : coords e → ℝ} (RR : RowReg F par' γ L e r y)
    (R : Prov L) (cn : TabMode) (j : ℕ) :
    I1QRel.SameRoster (runR F par' γ L e r R cn y j).Y (runLD F par' γ L e r (F.D L) y j).Y := by
  have h1 := (sameRoster_runR (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) (R := R) (cn := cn) (F0 := I1Geom.reg0) RR.start.k (decH_sorted r.1)
    RR.valid RR.start.roster.st.pendGF j).1
  have h2 := (QULe.sameRoster_run (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) (F0 := I1Geom.reg0) RR.start.k (decH_sorted r.1)
    RR.valid RR.start.roster.st.pendGF j).1
  exact I1QRel.sameRoster_equivalence.trans h1 (I1QRel.sameRoster_equivalence.symm h2)

/-- **`span` of `ProvResid`, from the run of the rule**: the atoms of ANY provider run have the nominal
supports of the atoms of the rule's run (a roster datum), so `AtomSpan` of the own local run
(`H2Rest4`, a hypothesis even there) gives it for every provider. -/
theorem span_prov {r : RowKey} {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (R : Prov L)
    (cn : TabMode) {w : ℕ} {j : ℕ}
    (h : AtomSpan (partF F par' γ L e r y) (runLD F par' γ L e r (F.D L) y j).Y w) :
    AtomSpan (partF F par' γ L e r y) (runR F par' γ L e r R cn y j).Y w := by
  obtain ⟨e'⟩ := sameRoster_prov_own RR R cn j
  exact atomSpan_rIso e'.symm h

/-- **`gs` of `ProvResid`, from the formal pass state**: `GuardSepZ` of the completed pass of ANY
provider run at clock `k < jOf` is the metadata assignment `QULh.AsgMR` of the FORMAL pass state at the
zone (provider independent: the same input as for `wRunC`, `QUZi.gs_loc`) and the register's `ClockH`. -/
theorem gs_prov {r : RowKey} {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (R : Prov L)
    (cn : TabMode) {k : ℕ} (hk : k < jOf F.par e)
    (hA : QULh.AsgMR (WT F par' γ (ofBox e y)).P
      (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
        (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k)) (birthsAt (decH r.1) k)
      (Kz F par' γ L e r y (k + 1))) :
    QUSv.GuardSepZ (WT F par' γ (ofBox e y)).P
      (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R cn y k)) ((decH r.1).trips k)
      (Kz F par' γ L e r y (k + 1)) := by
  have hF : (runR F par' γ L e r R cn y k).F = I1Geom.fReg F.par (decH r.1) k :=
    (provMR RR R cn k hk.le).F
  have hC : I1TStep.ClockH (runR F par' γ L e r R cn y k).F (birthsAt (decH r.1) k) := by
    rw [hF]; exact RR.hck k hk
  exact gs_provR (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L) (ω := ofBox e y) (o := 0)
    (R := R) (cn := cn) (F0 := I1Geom.reg0) RR.start.k (decH_sorted r.1) RR.valid
    RR.start.roster.st.pendGF k hA hC

end Row

end QRS5Z
