import imbrie.QUZcStep
import imbrie.QUZcVal
import imbrie.QUZcWords
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QPRLV2
import imbrie.QULbSep
import imbrie.I1RLStep
import imbrie.I1RLStepIso
import imbrie.I1RLReg
import imbrie.I1RLRun
import imbrie.I1RPPass
import imbrie.I1JPass
import imbrie.I1QNat
import imbrie.QPLRRun

/-! # QUZcRun · `StepSt2Z`, RLV's run and the pass hypothesis `PassCZ` in zone form (consumers (a), (b))

Block `QUZc`, round D2. Log: `imbrie/QU_ZC_log.md`.

* `StepSt2Z`: `QULb.StepSt2R` with `GuardSepR` replaced by `QUSv.GuardSepZ` and the record supports
  `osup`, `psup` replaced by `QUSv.ZInv` of the first state; `cellInj` kept as the separate fields
  `inj`, `inj'` (it is a statement about the register, not about supports); `StepSt2Z.of_R`.
* `stepLocZ` (copy of `QULb.stepLocR`), `runVal2Z`, `midVal2Z`, `formal_of_rlvZ` (copies of
  `QULb.runVal2R`, `midVal2R`, `formal_of_rlvR`), `birthLoc_ofZ`.
* `PassCZ` (copy of `QPLR.PassC` with `val : ValStZ`), `passLocZ` (copy of `QPLR.passLoc`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUZ.C

open MBL ImbrieModel PX PX.PW PX.RS PX.FH I1RLDefs QLRun QPRLV2 QULb I1RLStep I1RLStepIso I1RLReg

variable {L : ℕ}

/-! ## 1. `StepSt2Z` -/

/-- **`QULb.StepSt2R` in zone form** (`Zn`, `Zn'` the zones of the two intermediate states, both holding
the value box `Kv`). `inj`, `inj'` are `GuardSepR.cellInj` (register facts, proved from the history by
`QUGSep.cellInj_of`). -/
structure StepSt2Z (P P' : Params) (Z Z' : GState L) (bs bs' : List (PP.Iv × PP.Iv × PP.Iv)) (x x' : CC)
    (K Kv Zn Zn' : Finset (Fin L)) : Prop where
  z : QUSv.ZInv Zn Z.st
  z' : QUSv.ZInv Zn' Z'.st
  hV : Kv ⊆ Zn
  hV' : Kv ⊆ Zn'
  gs : QUSv.GuardSepZ P Z bs Kv
  gs' : QUSv.GuardSepZ P' Z' bs' Kv
  inj : Function.Injective (oCell (L := L) bs x)
  inj' : Function.Injective (oCell (L := L) bs' x')
  box : ∃ W, BoxOK bs K W Kv

/-- **`StepSt2R` gives `StepSt2Z`** at any zones carrying the zone invariant: the booking clauses, the
register facts and the box are the same fields (`GuardSepZ.of_R` needs the register clause `ClockH`
of the births, `hR`, `hR'`). Witness that `StepSt2Z` is met wherever `StepSt2R` is and the zone
invariants hold (e.g. at exact states by `QUSv.ZInv.of_exact`, any zones). -/
theorem StepSt2Z.of_R {P P' : Params} {Z Z' : GState L} {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)}
    {x x' : CC} {K Kv Zn Zn' : Finset (Fin L)} (h : StepSt2R P P' Z Z' bs bs' x x' K Kv)
    {F F' : PP.Reg} (hR : I1TStep.ClockH F bs) (hR' : I1TStep.ClockH F' bs')
    (z : QUSv.ZInv Zn Z.st) (z' : QUSv.ZInv Zn' Z'.st) (hV : Kv ⊆ Zn) (hV' : Kv ⊆ Zn') :
    StepSt2Z P P' Z Z' bs bs' x x' K Kv Zn Zn' :=
  ⟨z, z', hV, hV', QUSv.GuardSepZ.of_R h.gs hR, QUSv.GuardSepZ.of_R h.gs' hR', h.gs.cellInj,
    h.gs'.cellInj, h.box⟩

/-! ## 2. One strong step, one oracle -/

open I1RLStep I1RLStepIso I1RLRun in
/-- **`QULb.stepLocR`** in zone form: one strong step, same births, same cells, one oracle. -/
theorem stepLocZ {P : Params} {D : RS.Diag L} {Z Z' : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {x : FH.CC} (R R' : PP.Reg) {K Kv Zn Zn' : Finset (Fin L)} (hK : K ⊆ Kv) (h : LocEq Kv Z Z')
    (i1 : InterOK Z) (i2 : InterOK Z') (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (hst : StepSt2Z P P Z Z' bs bs x x K Kv Zn Zn') :
    LocEq K (Out P D Z bs x R) (Out P D Z' bs x R') := by
  obtain ⟨e, hv⟩ := h
  have hy : Hyp P P Z Z' bs bs x x K :=
    { ha := rfl, p2 := i1.1, p2' := i2.1, bb := i1.2, bb' := i2.2, near := rfl, a0 := ha0,
      a0' := ha0, cells := fun _ _ _ => Iff.rfl }
  obtain ⟨W, hW⟩ := hst.box
  have hc := stepConj_ofZ (D := D) R R' hy rfl e hv hst.z hst.z' hst.hV hst.hV' hst.gs hst.gs'
    hst.inj hst.inj' hW
  exact ⟨stepIso (D := D) (D' := D) R R' hy (e.mono hK),
    QUSv.stepVal_of_zinv R R' hy _ (QPRLV2.valAgree_mono hv hK) hst.z (hK.trans hst.hV) hc⟩

/-! ## 3. RLV's run -/

section Run
variable {P P' : Params} {D : RS.Diag L} {a : ℕ → ℕ} {Z0 Z0' : GState L} {x0 : CC} {H H' : Hist}
  {Q : PP.Iv}

open I1RLRun I1RPPass I1JPass I1QNat QLRun in
/-- **`QULb.runVal2R`** in zone form: Lemma RL (iv) along `opRunF`. `Zv j`, `Zv' j` are the zones of the
two run states `opRunF j` (hypothesis `ValStZ`); `Zq j`, `Zq' j` those of the intermediate states
`gpassF (opRunF j)` (hypothesis `StepSt2Z`). -/
theorem runVal2Z (K Km Zv Zv' Zq Zq' : ℕ → Finset (Fin L)) (hKQ : ∀ j, Km j ⊆ clip L Q)
    (hmK : ∀ j, Km j ⊆ K j)
    (hKm : ∀ j, K (j + 1) ⊆ Km j) (hH : H.restrict Q = H'.restrict Q)
    (hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S) (hA' : ∀ r ∈ H', r.C.Sub r.B ∧ r.B.Sub r.S)
    (hm : SameMeta P P')
    (hinv : ∀ j, InterOK (gpassF P (opRunF P D a Z0 x0 H j)) ∧
      InterOK (gpassF P' (opRunF P' D a Z0' x0 H' j)))
    (hnear : ∀ j, NearOK P (Km j) (K j) (opRunF P D a Z0 x0 H j) ∧
      NearOK P' (Km j) (K j) (opRunF P' D a Z0' x0 H' j))
    (hval : ∀ j, ValStZ P P' (Km j) (K j) (Zv j) (Zv' j) (opRunF P D a Z0 x0 H j)
      (opRunF P' D a Z0' x0 H' j))
    (hst : ∀ j, StepSt2Z P P' (gpassF P (opRunF P D a Z0 x0 H j)) (gpassF P' (opRunF P' D a Z0' x0 H' j))
      (H.trips j) (H'.trips j) (fRegFrom a x0 H (j + 1)) (fRegFrom a x0 H' (j + 1)) (K (j + 1)) (Km j)
      (Zq j) (Zq' j))
    (h0 : LocEq (K 0) Z0 Z0') (j : ℕ) :
    LocEq (K j) (opRunF P D a Z0 x0 H j) (opRunF P' D a Z0' x0 H' j) := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    obtain ⟨e, hv⟩ := ih
    have hvp := passVal_nearZ hm (hmK j) (hnear j).1 (hnear j).2 e ((hval j).valIn e hv)
    have hKQ1 : K (j + 1) ⊆ clip L Q := (hKm j).trans (hKQ j)
    have hy : Hyp P P' (gpassF P (opRunF P D a Z0 x0 H j)) (gpassF P' (opRunF P' D a Z0' x0 H' j))
        (H.trips j) (H'.trips j) (fRegFrom a x0 H (j + 1)) (fRegFrom a x0 H' (j + 1)) (K (j + 1)) :=
      { ha := hm.a
        p2 := (hinv j).1.1
        p2' := (hinv j).2.1
        bb := (hinv j).1.2
        bb' := (hinv j).2.2
        near := trips_near hH hKQ1 j
        a0 := trips_a0 hA j
        a0' := trips_a0 hA' j
        cells := cellsAgree_mono (partOf_cellsAgree (cells_of_restrict_eq hH a x0 (j + 1))) hKQ1 }
    obtain ⟨W, hW⟩ := (hst j).box
    have hc := stepConj_ofZ (D := D) (fRegFrom a x0 H (j + 1)).toReg (fRegFrom a x0 H' (j + 1)).toReg hy
      (trips_near hH (hKQ j) j) _ hvp (hst j).z (hst j).z' (hst j).hV (hst j).hV' (hst j).gs (hst j).gs'
      (hst j).inj (hst j).inj' hW
    exact ⟨stepIso (fRegFrom a x0 H (j + 1)).toReg (fRegFrom a x0 H' (j + 1)).toReg hy
        ((passIso_near hm (hmK j) (hnear j).1 (hnear j).2 e).mono (hKm j)),
      QUSv.stepVal_of_zinv _ _ hy _ (valAgree_mono hvp (hKm j)) (hst j).z
        ((hKm j).trans (hst j).hV) hc⟩

open I1RLRun I1RPPass I1JPass I1QNat QLRun in
/-- **`QULb.midVal2R`** in zone form: values-locality on the value box after every pass. -/
theorem midVal2Z (K Km Zv Zv' Zq Zq' : ℕ → Finset (Fin L)) (hKQ : ∀ j, Km j ⊆ clip L Q)
    (hmK : ∀ j, Km j ⊆ K j)
    (hKm : ∀ j, K (j + 1) ⊆ Km j) (hH : H.restrict Q = H'.restrict Q)
    (hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S) (hA' : ∀ r ∈ H', r.C.Sub r.B ∧ r.B.Sub r.S)
    (hm : SameMeta P P')
    (hinv : ∀ j, InterOK (gpassF P (opRunF P D a Z0 x0 H j)) ∧
      InterOK (gpassF P' (opRunF P' D a Z0' x0 H' j)))
    (hnear : ∀ j, NearOK P (Km j) (K j) (opRunF P D a Z0 x0 H j) ∧
      NearOK P' (Km j) (K j) (opRunF P' D a Z0' x0 H' j))
    (hval : ∀ j, ValStZ P P' (Km j) (K j) (Zv j) (Zv' j) (opRunF P D a Z0 x0 H j)
      (opRunF P' D a Z0' x0 H' j))
    (hst : ∀ j, StepSt2Z P P' (gpassF P (opRunF P D a Z0 x0 H j)) (gpassF P' (opRunF P' D a Z0' x0 H' j))
      (H.trips j) (H'.trips j) (fRegFrom a x0 H (j + 1)) (fRegFrom a x0 H' (j + 1)) (K (j + 1)) (Km j)
      (Zq j) (Zq' j))
    (h0 : LocEq (K 0) Z0 Z0') (j : ℕ) :
    LocEq (Km j) (gpassF P (opRunF P D a Z0 x0 H j)) (gpassF P' (opRunF P' D a Z0' x0 H' j)) := by
  obtain ⟨e, hv⟩ := runVal2Z K Km Zv Zv' Zq Zq' hKQ hmK hKm hH hA hA' hm hinv hnear hval hst h0 j
  exact ⟨_, passVal_nearZ hm (hmK j) (hnear j).1 (hnear j).2 e ((hval j).valIn e hv)⟩

end Run

open I1RLRun I1RPPass I1JPass I1QNat in
/-- **`QULb.formal_of_rlvR`** in zone form: RLV's two conclusions on the formal runs. -/
theorem formal_of_rlvZ {P P' : Params} {D : RS.Diag L} {a : ℕ → ℕ} {Z0 Z0' : GState L} {x0 : FH.CC}
    {H H' : FH.Hist} {Q : PP.Iv} (K Km Zv Zv' Zq Zq' : ℕ → Finset (Fin L))
    (hKQ : ∀ j, Km j ⊆ clip L Q)
    (hmK : ∀ j, Km j ⊆ K j) (hKm : ∀ j, K (j + 1) ⊆ Km j) (hH : H.restrict Q = H'.restrict Q)
    (hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S) (hA' : ∀ r ∈ H', r.C.Sub r.B ∧ r.B.Sub r.S)
    (hm : SameMeta P P')
    (hinv : ∀ j, InterOK (gpassF P (opRunF P D a Z0 x0 H j)) ∧
      InterOK (gpassF P' (opRunF P' D a Z0' x0 H' j)))
    (hnear : ∀ j, NearOK P (Km j) (K j) (opRunF P D a Z0 x0 H j) ∧
      NearOK P' (Km j) (K j) (opRunF P' D a Z0' x0 H' j))
    (hval : ∀ j, ValStZ P P' (Km j) (K j) (Zv j) (Zv' j) (opRunF P D a Z0 x0 H j)
      (opRunF P' D a Z0' x0 H' j))
    (hst : ∀ j, StepSt2Z P P' (gpassF P (opRunF P D a Z0 x0 H j))
      (gpassF P' (opRunF P' D a Z0' x0 H' j)) (H.trips j) (H'.trips j) (FH.fRegFrom a x0 H (j + 1))
      (FH.fRegFrom a x0 H' (j + 1)) (K (j + 1)) (Km j) (Zq j) (Zq' j))
    (h0 : LocEq (K 0) Z0 Z0') :
    (∀ j, LocEq (K j) (opRunF P D a Z0 x0 H j) (opRunF P' D a Z0' x0 H' j)) ∧
      ∀ j, LocEq (Km j) (gpassF P (opRunF P D a Z0 x0 H j)) (gpassF P' (opRunF P' D a Z0' x0 H' j)) :=
  ⟨runVal2Z K Km Zv Zv' Zq Zq' hKQ hmK hKm hH hA hA' hm hinv hnear hval hst h0,
    midVal2Z K Km Zv Zv' Zq Zq' hKQ hmK hKm hH hA hA' hm hinv hnear hval hst h0⟩

/-- **`QULb.birthLoc_ofR`** from the booking clauses `GuardSepZ` (reads `asg` only). -/
theorem birthLoc_ofZ {P P' : Params} {Z Z' : GState L} {V : Finset (Fin L)}
    (h : QLRun.LocEq V Z Z') {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)}
    (gs : QUSv.GuardSepZ P Z bs V) (gs' : QUSv.GuardSepZ P' Z' bs' V) {c : PP.Iv × PP.Iv × PP.Iv}
    (hc : c ∈ bs) (hc' : c ∈ bs') (hB : (clip L c.2.1).Nonempty) (hS : clip L c.2.2 ⊆ V) :
    QPGLoc.BirthLoc P P' Z Z' c.1 c.2.1 := by
  obtain ⟨e, hv⟩ := h
  exact ⟨V, e, hv, QPRLV2.AsgIn.mono (gs.asg c hc hB hS) hS, QPRLV2.AsgIn.mono (gs'.asg c hc' hB hS) hS⟩

/-! ## 4. The pass -/

open QPLR in
/-- **`QPLR.PassC` with `val : ValStZ`** (`QU_PLAN_COLLAR.md` §5 (a)). `Zn` is the zone of the completed
state `x.Y`, `Zn'` that of the formal state `Z`; `lg`, `nearC`, `nearF` are as upstream. -/
structure PassCZ (par : I1FRun.Params) (W : I1WRun.WPar) (K Km Zn Zn' : Finset (Fin L)) (x : I1WRun.WSt L)
    (Z : GState L) : Prop where
  lg : LocEq Km (FC.wPassC par W x) (I1JPass.gpassF W.P x.Y)
  nearC : I1RPPass.NearOK W.P Km K x.Y
  nearF : I1RPPass.NearOK W.P Km K Z
  val : ValStZ W.P W.P Km K Zn Zn' x.Y Z

/-- **`PassC` gives `PassCZ`** at exact states (zone `univ`, `ValStZ.of_valSt`): non-vacuity of `PassCZ`. -/
theorem PassCZ.of_passC {par : I1FRun.Params} {W : I1WRun.WPar} {K Km : Finset (Fin L)}
    {x : I1WRun.WSt L} {Z : GState L} (h : QPLR.PassC par W K Km x Z)
    (hs : QUSv.ZInv Finset.univ x.Y.st) (hs' : QUSv.ZInv Finset.univ Z.st) :
    PassCZ par W K Km Finset.univ Finset.univ x Z :=
  ⟨h.lg, h.nearC, h.nearF, ValStZ.of_valSt_univ h.val hs hs'⟩

open I1RPPass in
/-- **`QPLR.passLoc`** with `PassCZ`: the pass carries the clock's relation to the intermediate states. -/
theorem passLocZ {par : I1FRun.Params} {W : I1WRun.WPar} {K Km Zn Zn' : Finset (Fin L)}
    {x : I1WRun.WSt L} {Z : GState L} (hKm : Km ⊆ K) (hp : PassCZ par W K Km Zn Zn' x Z)
    (h : LocEq K x.Y Z) :
    LocEq Km (FC.wPassC par W x) (I1JPass.gpassF W.P Z) := by
  obtain ⟨e, hv⟩ := h
  exact QPLR.locEq_trans hp.lg ⟨_, passVal_nearZ (I1QNat.SameMeta.refl W.P) hKm hp.nearC hp.nearF e
    (hp.val.valIn e hv)⟩

end QUZ.C
