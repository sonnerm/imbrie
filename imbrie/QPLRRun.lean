import imbrie.QURLTrans
import imbrie.QPRLV2
import imbrie.QLRun
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.FCRule
import imbrie.QLWords
import imbrie.I1RLRun

/-! # QPLRRun · Lemma RL (iv) between the completed run and the formal run of ONE side (package LOCRUN)

Log: `QP_LOCRUN_log.md` §1.

The consumers compare two completed runs (`wRunC`): the witness's and the local one (Type I), or
`fullRun` and `frun` at `ext Q ω` (Type II). RLV (`QPRLV2.rl_values2`, `midVal2`) proves clause (iv)
between the two **formal** runs `opRunF`. What is missing is the comparison, on one side, of the
completed run with its own formal run. Here it is done by one clock induction:

* the register of `wRunC` **is** the register of the `gpassF` formal run at every clock, whatever the
  pass (`wRunC_F`): the register update reads only the clock and the births. So `wRunC` and `opRunF`
  differ only by the pass, and the strong step is the same `opData` on both sides with the same
  births and the same cells;
* the start: `wRunC 0 = strip Y0`, `opRunF 0 = Y0`; they agree everywhere (`locEq_strip`), so **no
  `h0` enters on this side** (QL's `h0` is only needed between the two formal runs, inside RLV);
* pass (`PassC`): the completed pass and `gpassF` of the same state agree inside `Km` (the conclusion
  of the local Lemma G, `QURLHyp.LocalG`, at that state), and QL's `passVal_near` carries the
  clock's `LocEq K` to `gpassF` on both sides;
* step (`StepSt2` of RLV on the pair `(wPassC x, gpassF Z)` with the same births and register, plus
  `InterOK` on both): RLCOV/RLV's `stepConj_of` (one oracle) and QL's `stepVal_of`.

Headlines: `locC` (`LocEq (K j) (wRunC j).Y (opRunF j)`), `midC` (`LocEq (Km j)` after the pass, the
input of GLOC's `BirthLoc`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.FC

namespace QPLR

open QLRun I1OpRun I1WRun

variable {L : ℕ}

/-! ## `LocEq` facts -/

/-- The identity relation between `Y` and `FH.stripW Y` (same `st`, origins, liveness). -/
def isoStripW (K : Finset (Fin L)) (Y : GState L) : I1RLDefs.LocIso K Y (FH.stripW Y) where
  k_eq := rfl
  cells := fun _ _ _ => Iff.rfl
  plus := fun _ _ => rfl
  ea := Equiv.refl _
  ea_kind := fun _ => rfl
  ea_book := fun _ => rfl
  eo := Equiv.refl _
  eo_grade := fun _ => rfl
  eo_anchor := fun _ => rfl
  eo_weight := fun _ => rfl
  eo_book := fun _ => rfl
  ep := Equiv.refl _
  ep_grade := fun _ => rfl
  ep_anchor := fun _ => rfl
  ep_weight := fun _ => rfl
  ep_book := fun _ => rfl
  ep_base := fun _ => rfl
  eg := Equiv.refl _
  eg_I := fun _ => rfl
  eg_n := fun _ => rfl
  eg_live := fun _ => rfl
  ep_orig := fun _ => rfl

/-- The identity relation between `Y` and `I1OpStep.strip Y` (same `st`, origins, liveness). -/
def isoStrip (K : Finset (Fin L)) (Y : GState L) : I1RLDefs.LocIso K Y (I1OpStep.strip Y) where
  k_eq := rfl
  cells := fun _ _ _ => Iff.rfl
  plus := fun _ _ => rfl
  ea := Equiv.refl _
  ea_kind := fun _ => rfl
  ea_book := fun _ => rfl
  eo := Equiv.refl _
  eo_grade := fun _ => rfl
  eo_anchor := fun _ => rfl
  eo_weight := fun _ => rfl
  eo_book := fun _ => rfl
  ep := Equiv.refl _
  ep_grade := fun _ => rfl
  ep_anchor := fun _ => rfl
  ep_weight := fun _ => rfl
  ep_book := fun _ => rfl
  ep_base := fun _ => rfl
  eg := Equiv.refl _
  eg_I := fun _ => rfl
  eg_n := fun _ => rfl
  eg_live := fun _ => rfl
  ep_orig := fun _ => rfl

theorem locEq_stripW (K : Finset (Fin L)) (Y : GState L) : LocEq K Y (FH.stripW Y) :=
  ⟨isoStripW K Y, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

theorem locEq_strip (K : Finset (Fin L)) (Y : GState L) : LocEq K Y (I1OpStep.strip Y) :=
  ⟨isoStrip K Y, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

theorem locEq_mono {K K' : Finset (Fin L)} {Y Y' : GState L} (h : LocEq K Y Y') (hK : K' ⊆ K) :
    LocEq K' Y Y' := by
  obtain ⟨e, hv⟩ := h
  exact ⟨e.mono hK, QPRLV2.valAgree_mono hv hK⟩

theorem locEq_trans {K : Finset (Fin L)} {Y Y' Y'' : GState L} (h : LocEq K Y Y')
    (h' : LocEq K Y' Y'') : LocEq K Y Y'' := QURLTrans.locEq_trans h h'

/-! ## One strong step with the same births and register on both sides -/

/-- **One strong step, same births, same cells, one oracle**: `LocEq Kv` before the step gives
`LocEq K` after it, from RLV's `StepSt2` (record supports, `GuardSep` on both sides, a filter box)
and `InterOK` on both intermediate states. The registers `R`, `R'` stored in `geo'` may differ (they
are stripped). -/
theorem stepLoc {P : Params} {D : RS.Diag L} {Z Z' : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {x : FH.CC} (R R' : PP.Reg) {K Kv : Finset (Fin L)} (hK : K ⊆ Kv) (h : LocEq Kv Z Z')
    (i1 : I1RLRun.InterOK Z) (i2 : I1RLRun.InterOK Z')
    (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (hst : QPRLV2.StepSt2 P P Z Z' bs bs x x K Kv) :
    LocEq K (I1RLStepIso.Out P D Z bs x R) (I1RLStepIso.Out P D Z' bs x R') := by
  obtain ⟨e, hv⟩ := h
  have hy : I1RLStep.Hyp P P Z Z' bs bs x x K :=
    { ha := rfl, p2 := i1.1, p2' := i2.1, bb := i1.2, bb' := i2.2, near := rfl, a0 := ha0,
      a0' := ha0, cells := fun _ _ _ => Iff.rfl }
  obtain ⟨W, hW⟩ := hst.box
  have hc := QPRLV2.stepConj_of (D := D) R R' hy rfl e hv hst.gs hst.gs' hW
  exact ⟨I1RLStepIso.stepIso (D := D) (D' := D) R R' hy (e.mono hK),
    QLStep.stepVal_of _ _ hy _ (QPRLV2.valAgree_mono hv hK) hst.osup hst.psup hc⟩

/-! ## The register of the completed run -/

section Reg
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

theorem wRunC_clock (j : ℕ) : (wRunC par W D ω o Y0 F0 H j).Y.st.k = Y0.st.k + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show (wRunC par W D ω o Y0 F0 H j).Y.st.k + 1 = Y0.st.k + (j + 1)
    rw [ih]
    omega

/-- **The register of `wRunC` is the register of the `gpassF` formal run**, whatever the pass. -/
theorem wRunC_F (j : ℕ) : (wRunC par W D ω o Y0 F0 H j).F =
    (formalRun W.P W.par D (I1JPass.gpassF W.P) Y0 F0 H j).2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show I1OpStep.cc (I1OpStep.commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
        (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j)) =
      I1OpStep.cc (I1OpStep.commitBs
        (cfg W.par (formalRun W.P W.par D (I1JPass.gpassF W.P) Y0 F0 H j).1.st.k)
        (formalRun W.P W.par D (I1JPass.gpassF W.P) Y0 F0 H j).2 (birthsAt H j))
    rw [ih, wRunC_clock, formalRun_clock W.P W.par D (I1JPass.gpassF W.P) (fun _ => rfl)]

/-- The register of `wRunC` in `FH`'s form, from a start at PX clock `1` along a sorted history. -/
theorem wRunC_cc (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (j : ℕ) :
    FH.Reg.cc (wRunC par W D ω o Y0 F0 H j).F =
      FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H j := by
  rw [wRunC_F]
  exact (formalRun_F W.P W.par D Y0 F0 hk hs j).2

end Reg

/-! ## The clock induction -/

/-- **The pass of one clock** (completed run state `x`, formal run state `Z`, boxes `K ⊇ Km`):
* `lg`: the completed pass and `gpassF` of the same state agree inside `Km` (the conclusion of the
  local Lemma G at `x`);
* `nearC`, `nearF`, `val`: QL's one-pass hypotheses (`passVal_near`) on `x.Y` and `Z` (on the formal
  side `nearF` follows from `LR.minv_run`/`posDiam_run`).
Not trivially true: `lg` fails when a core of gate `< 1` changes a principal's primitives inside `Km`;
`val.rq` reads the refusal window at both states. Not the conclusion: nothing about the step. -/
structure PassC (par : I1FRun.Params) (W : WPar) (K Km : Finset (Fin L)) (x : WSt L) (Z : GState L) :
    Prop where
  lg : LocEq Km (wPassC par W x) (I1JPass.gpassF W.P x.Y)
  nearC : I1RPPass.NearOK W.P Km K x.Y
  nearF : I1RPPass.NearOK W.P Km K Z
  val : ValSt W.P W.P Km K x.Y Z

/-- **The pass carries the clock's relation to the intermediate states.** -/
theorem passLoc {par : I1FRun.Params} {W : WPar} {K Km : Finset (Fin L)} {x : WSt L}
    {Z : GState L} (hKm : Km ⊆ K) (hp : PassC par W K Km x Z) (h : LocEq K x.Y Z) :
    LocEq Km (wPassC par W x) (I1JPass.gpassF W.P Z) := by
  obtain ⟨e, hv⟩ := h
  exact locEq_trans hp.lg ⟨_, QLWords.passVal_near (I1QNat.SameMeta.refl W.P) hKm hp.nearC hp.nearF e
    (hp.val.valIn e hv)⟩

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- The formal run of the completed run `wRunC … Y0 F0 H`: `opRunF` from the same start. -/
abbrev fZ (j : ℕ) : GState L :=
  I1JPass.opRunF W.P D (FH.FPar.ofReg W.par).a Y0 (FH.Reg.cc F0) H j

/-- **The hypotheses of one clock of the induction** (`j < N`): the pass (`PassC`), `InterOK` on both
intermediate states, RLV's `StepSt2` on them with the same births and register. -/
structure CClock (K Km : ℕ → Finset (Fin L)) (j : ℕ) : Prop where
  pass : PassC par W (K j) (Km j) (wRunC par W D ω o Y0 F0 H j) (fZ W D Y0 F0 H j)
  interC : I1RLRun.InterOK (wPassC par W (wRunC par W D ω o Y0 F0 H j))
  interF : I1RLRun.InterOK (I1JPass.gpassF W.P (fZ W D Y0 F0 H j))
  step : QPRLV2.StepSt2 W.P W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (fZ W D Y0 F0 H j)) (H.trips j) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (K (j + 1)) (Km j)

/-- **The completed run against its formal run, up to clock `N`** (residual hypotheses of the
induction). Boxes `K j ⊇ Km j ⊇ K (j+1)`; start at PX clock `1`; sorted, (A0)-admissible history.
Non-vacuity: at `N = 0` only `hk`, `hs`, `hA` are asked, and they hold for the canonical start along
any admissible history (`GF.adm_of_admC`); `CClock` is per clock and its fields can fail. -/
structure CRun (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  hk : Y0.st.k = 1
  hs : H.Pairwise (fun β β' => β.k ≤ β'.k)
  hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S
  mK : ∀ j, Km j ⊆ K j
  Km1 : ∀ j, K (j + 1) ⊆ Km j
  clock : ∀ j < N, CClock par W D ω o Y0 F0 H K Km j

/-- The clock part of `CRun` (boxes and `CClock`), without the history facts. -/
structure CRunC (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  mK : ∀ j, Km j ⊆ K j
  Km1 : ∀ j, K (j + 1) ⊆ Km j
  clock : ∀ j < N, CClock par W D ω o Y0 F0 H K Km j

theorem CRun.of {K Km : ℕ → Finset (Fin L)} {N : ℕ} (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S)
    (h : CRunC par W D ω o Y0 F0 H K Km N) : CRun par W D ω o Y0 F0 H K Km N :=
  ⟨hk, hs, hA, h.mK, h.Km1, h.clock⟩

/-- **Lemma RL (iv), completed run vs its formal run** (one side): for `j ≤ N`,
`LocEq (K j) (wRunC j).Y (opRunF j)`. -/
theorem locC {K Km : ℕ → Finset (Fin L)} {N : ℕ} (h : CRun par W D ω o Y0 F0 H K Km N) :
    ∀ j ≤ N, LocEq (K j) (wRunC par W D ω o Y0 F0 H j).Y (fZ W D Y0 F0 H j) := by
  intro j
  induction j with
  | zero => intro _; exact (locEq_strip (K 0) Y0).symm
  | succ j ih =>
    intro hj
    have hc := h.clock j (by omega)
    have hpass := passLoc (h.mK j) hc.pass (ih (by omega))
    have hR := wRunC_cc par W D ω o Y0 F0 H h.hk h.hs (j + 1)
    set x := FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1) with hx
    have hst := stepLoc (D := D) (wRunC par W D ω o Y0 F0 H (j + 1)).F x.toReg (h.Km1 j)
      hpass hc.interC hc.interF (I1RLRun.trips_a0 h.hA j) hc.step
    -- left: the completed state is its stripped `Out`; right: `opRunF (j+1)` is an `Out`
    have eL : I1RLStepIso.Out W.P D (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (H.trips j) x
        (wRunC par W D ω o Y0 F0 H (j + 1)).F =
        FH.stripW (wRunC par W D ω o Y0 F0 H (j + 1)).Y := by
      show FH.stripW (FH.opData W.P D _ (H.trips j) x _).out =
        FH.stripW (FH.opData W.P D _ (birthsAt H j)
          (FH.Reg.cc (wRunC par W D ω o Y0 F0 H (j + 1)).F)
          (wRunC par W D ω o Y0 F0 H (j + 1)).F).out
      rw [hR]
      rfl
    rw [eL] at hst
    exact locEq_trans (locEq_stripW _ _) hst

/-- **After the pass of clock `j < N`**: `LocEq (Km j) (wPassC (wRunC j)) (gpassF (opRunF j))` (the
input of GLOC's `BirthLoc` on this side). -/
theorem midC {K Km : ℕ → Finset (Fin L)} {N : ℕ} (h : CRun par W D ω o Y0 F0 H K Km N) (j : ℕ)
    (hj : j < N) :
    LocEq (Km j) (wPassC par W (wRunC par W D ω o Y0 F0 H j))
      (I1JPass.gpassF W.P (fZ W D Y0 F0 H j)) :=
  passLoc (h.mK j) (h.clock j hj).pass (locC par W D ω o Y0 F0 H h j hj.le)

end Run

end QPLR
