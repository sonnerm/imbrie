import imbrie.QFEtAuditR4
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUO2aRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUCoreRow
import imbrie.QPD8bRad
import imbrie.QRD8Route
import imbrie.QUGCbStmt

/-! # QFEtR5Frz · round five, Type I end of the two-sample engine (Opus lead): decisions D-ET1, D-ET2

QA workflow, lead `engtyi` (Opus), round five. Plan memo: `imbrie/QF_ET_plan_r5.md`. New file; nothing existing
is edited. Every `…Stmt` below is a `Prop`-valued DEFINITION (a statement handed to a worker, type-checked here,
NOT proved here). Proved here: `runTC_off`, `collarClosed_of_free`, `lamD_hom_of_hlam`, `floor_ge_box`,
`modeOf_core`.

**D-ET1 (taken): the core rows are re-issued at the table mode `QUO2aRun.modeOf T`** (canonical exactly at the
births of `T`), where `T` contains every tested birth (as before, `hTT`) AND the core's birth `(k, q₀)`.
Reasons:
1. At a mode that writes the core's birth canonically the core defect is `0` (`QFEtCore.coreDefCanon` [Lean]):
   the leaves `QFEtOff.OffAt` (its `FrmLoc` part) and `QFEtOff.BirthScaleDefect` (no producer) disappear.
2. The template of the core rows' S2 input `ItemInvHP` (`QFGeoS2TRun.itemInv_step_of_primT`) asks
   `TabIsCanon` at BOTH copies at every birth written in run mode. The two copies of `ItemInvHP` are the frames
   `π x y` and `π x x` at `y`: they differ exactly at the births of `T`, and the copy `π x x` at `y` is not
   canonical there in general (`QFEtOff.frozen_two_ne`, matrix level). At `modeOf T` that clause is vacuous at
   the births of `T`.
3. The price is the transfer of the three inputs that were proved or reduced at tables off (`hF`, `hlam`,
   `hres`). At the own provider the transfer is free on `Dr''` from the strip (`QRRA.tabCanon_of_locRun`: (TC) at
   every birth of the local run, every table mode): `OwnModeF3gStmt`. At the ring-frozen provider of `hres` it
   costs one new leaf, `RingTC` ((TC) at the births of `T` of the ring-frozen run at `y`).

**D-ET2 (taken): columns at the collar.** The columns `M.S` of a core row are COLLAR-CLOSED (`CollarClosed`): if
`M.S` contains a coordinate of the collar site `lo e`, it contains all of them. Reason: the collar leaf's stage-1
generator is homogeneous of degree `0` in the collar block (`QFEtStartCollar.invert_leaf_block_dil`), so a
dilation of the whole block does not move it, while a dilation of part of it moves it by `~ 1/radius`
(`QFEtStartCollar.no_twoPoint_gen`, the round-four obstruction). `QFEtStart.CollarFree` (no collar coordinate) is
NOT taken: a core whose birth box starts at `lo e + 1` reads the bond `(lo e, 2)`, and then the exact homogeneity
that `hlam` forces (`lamD_hom_of_hlam`) needs that bond in `M.S`.

**Contents.** §1 (TC) of a row copy (`RunTC`) and the mode statements `ModeEqStmt`, `OwnModeStmt`,
`OwnModeF3gStmt`, `ProvInModeStmt`; §2 the new leaves `RingTC`, `CoreSepSupp`, `CollarClosed`; §3 what `hlam`
forces (`lamD_hom_of_hlam`); §4 the re-issued row statement `CoreDisjunctR5Stmt` (consumer of record of the core
rows after D-ET1).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.RS QPRun QPT1Def

namespace QFEtR5Frz
open QPT1Price QPRLT1 QPRLK ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QUCore QPD8b QRD8

/-! ## 1. (TC) of a row copy and the mode statements -/

section Mode
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **(TC) of the row copy at tables off** with provider `R` at the sample `y`, clock `j`, at the births that
`cn` writes canonically: the run-mode table is the canonical table of its assigned sum. This is, verbatim, the
clause `hc` of `QRRA.wRunR_mode_congr` (with `cn2 := fun _ _ => false`). -/
def RunTC (R : Prov L) (cn : TabMode) (y : coords e → ℝ) (j : ℕ) : Prop :=
  ∀ τ : TIx L (birthsAt (decH r.1) j), cn j ((birthsAt (decH r.1) j).get τ.1) = true →
    (stepDataT (WT F par' γ (ofBox e y)).P
        (FC.wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R (fun _ _ => false) y j))
        (QUP3.regAt (WT F par' γ (ofBox e y)) (birthsAt (decH r.1) j)
          (runR F par' γ L e r R (fun _ _ => false) y j))
        (birthsAt (decH r.1) j)
        (fun i => R j ((birthsAt (decH r.1) j).get i)
          (FC.wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R (fun _ _ => false) y j)))).Ftab τ =
      canonTab (clip L (tB τ))
        ((stepDataT (WT F par' γ (ofBox e y)).P
          (FC.wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R (fun _ _ => false) y j))
          (QUP3.regAt (WT F par' γ (ofBox e y)) (birthsAt (decH r.1) j)
            (runR F par' γ L e r R (fun _ _ => false) y j))
          (birthsAt (decH r.1) j)
          (fun i => R j ((birthsAt (decH r.1) j).get i)
            (FC.wPassC par' (WT F par' γ (ofBox e y))
              (runR F par' γ L e r R (fun _ _ => false) y j)))).Atab τ)

/-- (TC) at tables off is empty. -/
theorem runTC_off (R : Prov L) (y : coords e → ℝ) (j : ℕ) :
    RunTC F par' γ L e r R (fun _ _ => false) y j := by
  intro τ h
  exact absurd h Bool.false_ne_true

end Mode

/-- **STATEMENT (mode congruence of a row copy; worker `QFEtMode`).** If (TC) holds at every clock `< N` at the
births that `cn` writes canonically, the copy at the modes `cn` is the copy at tables off up to clock `N`.
(Expected proof: `QRRA.wRunR_mode_congr` with `R1 = R2 = R`, `cn2 = fun _ _ => false`.) -/
def ModeEqStmt : Prop :=
  ∀ (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (R : Prov L)
    (cn : TabMode) (y : coords e → ℝ) (N : ℕ),
    (∀ j < N, RunTC F par' γ L e r R cn y j) →
    runR F par' γ L e r R cn y N = runR F par' γ L e r R (fun _ _ => false) y N

/-- **STATEMENT (the own copy does not depend on the table modes where the local run is local; worker
`QFEtMode`).** Rule `D_full`, a Hermitian local start, (H1)'s run-level hypotheses `LocRunHyp` at `y`: at every
table mode the own copy is the copy at tables off at every clock `≤ jOf`. (Expected proof: `ModeEqStmt`'s proof
and `QRRA.tabCanon_of_locRun`, whose conclusion `QUP3.TabCanon` is `RunTC` at the own provider.) -/
def OwnModeStmt : Prop :=
  ∀ (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey'') (y : coords e → ℝ)
    (cn : TabMode), F.D L = QPDFull.Dfull L →
    I1WHerm.HermSt (QUP3.Y0y F par' γ L e r y).st →
    QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) y →
    ∀ N, N ≤ jOf F.par e →
      runR F par' γ L e r.1 (ownAt F γ L e y) cn y N =
        runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y N

section F3gMode
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **STATEMENT (the same on `Dr''` of every canonical row of `F3g`, from Type I's strip need; worker
`QFEtMode`).** (Expected proof: `OwnModeStmt` with `LocRunHyp` from `QFTyIDr.locRunOfOp P (QFTyIDr.opOnDr P hs)`.) -/
def OwnModeF3gStmt (P : DisorderLaw) : Prop :=
  QFTyIR3.StripNeedC Crec P →
  ∀ γ, (QXFinal3.F3g Crec P QUConst.qStar).InRange γ → ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey''),
    (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    ∀ y ∈ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ (cn : TabMode),
    ∀ N, N ≤ jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
      runR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e y) cn y N =
        runR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e y) (fun _ _ => false) y N

end F3gMode

/-- **STATEMENT (`ProvIn` reads the provider and the modes only through the copy; worker `QFEtProvM`).** Two
providers that agree at every clock `< jOf` and whose copies agree at every clock `≤ jOf` have the same
`QRS5Z.ProvIn`. -/
def ProvInModeStmt : Prop :=
  ∀ (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (y : coords e → ℝ)
    (R1 R2 : Prov L) (cn1 cn2 : TabMode),
    (∀ k, k < jOf F.par e → ∀ q Z, R1 k q Z = R2 k q Z) →
    (∀ N, N ≤ jOf F.par e → runR F par' γ L e r R1 cn1 y N = runR F par' γ L e r R2 cn2 y N) →
    QRS5Z.ProvIn F par' γ L e r y R2 cn2 → QRS5Z.ProvIn F par' γ L e r y R1 cn1

section HresMode
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **STATEMENT (`hres` of the core rows at `modeOf T`; worker `QFEtProvM`).** At an `F3g` canonical row, on
`D ⊆ Dr''`, for `T` containing the tested births: given Type I's strip need and the new leaf `RingTC`, both
providers of `hres` (the own provider at `y`, the ring-frozen provider at the modes `modeOf T`) satisfy
`QRS5Z.ProvIn` at the modes `modeOf T`. (Expected proof: `QFTyIAudit1S5.hres_D8_F3g_closed` at tables off, then
`ProvInModeStmt` with the run equalities of `OwnModeF3gStmt` (own provider) and of `ModeEqStmt` + `RingTC`
(ring-frozen provider; the two ring-frozen providers agree before `jOf` because the own runs at `x` do).) -/
def HresModeStmt (P : DisorderLaw) : Prop :=
  QFTyIR3.StripNeedC Crec P →
  ∀ {γ : ℝ}, (QXFinal3.F3g Crec P QUConst.qStar).InRange γ → ∀ {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''},
    (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    ∀ {D : Set (coords e → ℝ)}, D ⊆ Dr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
    ∀ (S : Finset (coords e)) (T : Bix → Prop),
    (∀ y ∈ D, ∀ j q', QUGCbStmt.Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q')) →
    (∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ j, j < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
      RunTC (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ringFrz (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) x (dil S u x))
        (QUO2aRun.modeOf T) (dil S u x) j) →
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 (dil S u x)
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e (dil S u x)) (QUO2aRun.modeOf T) ∧
        QRS5Z.ProvIn (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 (dil S u x)
          (ringFrz (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
            (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) x (dil S u x))
          (QUO2aRun.modeOf T)

end HresMode

/-! ## 2. The new leaves -/

section Leaves
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **LEAF (D-ET1, new): (TC) of the ring-frozen copy at `y`** at the births that `cn` writes canonically, at
every clock `< jOf`, for every radial pair of `D`. The ring-frozen provider is the one of `hres` at tables off
(`ringFrz T (ownAt) (fun _ _ => false) x y`: the births of `T` take the own provider at `y`, the others the frames
of the own run at `x`). At a birth of `T` the rotation is the rule's own rotation of the ring copy's state, so
this is `QFEtOff.tabIsCanon_Dfull` (or `QRRA.ftab_canon`) at that state: (BS), (BL), the support of the birth
matrix, Hermiticity there. -/
def RingTC (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e)) (cn : TabMode) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ j, j < jOf F.par e →
    RunTC F par' γ L e r (ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x (dil S u x)) cn
      (dil S u x) j

/-- **LEAF (the hypotheses of `QFEtCore.coreDefCanon`)**: at both samples of every radial pair, in the
all-frozen copy at the frames `π x x` (modes `cn`), separation of the births of the core's clock and the support
of the core's birth matrix in `S'`. At `z = x` this is a statement about the own run (frozen at its own frames). -/
def CoreSepSupp (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (S' : Finset (Fin L)) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ z : coords e → ℝ, (z = x ∨ z = dil S u x) →
    I1VFrame.BirthSep (F.Pr γ (ofBox e z))
        (QCRem.zR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z k)
        (regC F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z k)
        (birthsAt (decH r.1) k) ∧
      MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e z))
        (QCRem.zR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z k) (tC τ₀) (tB τ₀))

end Leaves

/-- **D-ET2 (taken): collar-closed columns.** If `S` contains a coordinate of the collar site `lo e`, it
contains every coordinate of that site (field, transverse field, bond to the right; the bond to the left of
`lo e` is `0` at every `ofBox e x`, `QRColEdge.ofBox_bond_left`). -/
def CollarClosed (e : CD.Key) (S : Finset (coords e)) : Prop :=
  (∃ c ∈ S, c.1.1 = CD.lo e) → ∀ c : coords e, c.1.1 = CD.lo e → c ∈ S

section Collar
open ImbrieModel.Prefix
open Birth.Stage (Numerics Cutoff)

/-- **STATEMENT (D-ET2, the generator side; for a later worker).** For collar-closed columns the stage-1
generator of the collar leaf does not move along the dilation: its rows at `ofBox e (dil S u x)` and at
`ofBox e x` agree. (Expected proof: `QFEtStartCollar.invert_leaf_block_dil` at `t = u` if `S` meets the collar,
at `t = 1` if not; the bond `lo e − 1` of `ofBox` is `0`, `QRColEdge.ofBox_bond_left`.) -/
def CollarGenStmt : Prop :=
  ∀ (χ : Cutoff) (n : Numerics) (γ : ℝ) (e : CD.Key) {L : ℕ} (S : Finset (coords e)),
    CollarClosed e S → ∀ (x : coords e → ℝ) (u : ℝ), 0 < u → ∀ (i : Fin L), (i.val : ℤ) = CD.lo e →
    ∀ s : Config L,
      (invert χ n (ofBox e (dil S u x)) 0 (leaf γ (ofBox e (dil S u x)) 0 i)).row s =
        (invert χ n (ofBox e x) 0 (leaf γ (ofBox e x) 0 i)).row s

end Collar

/-- `CollarFree` (round four's alternative) is a special case. -/
theorem collarClosed_of_free {e : CD.Key} {S : Finset (coords e)} (h : QFEtStart.CollarFree e S) :
    CollarClosed e S := by
  rintro ⟨c, hc, hlo⟩
  exact absurd hlo (h c hc)

/-! ## 3. What `hlam` forces -/

/-- **`hlam` forces exact homogeneity of the core's eigenvalue difference along the rays of `D`** [Lean]: if
`eigΛ M.K = lam` on `D`, then `lam (dil M.S u x) = u · lam x` whenever `x` and `dil M.S u x` lie in `D`. (At a
two-level core `[[a + u h, t], [t, b]]` with a coupling `t ≠ 0` read outside `M.S`, the eigenvalue difference is
`√((a − b + u h)² + 4 t²)`, which is not linear in `u` on any interval [paper]: such a core cannot satisfy
`hlam`. So `M.S` must contain every coordinate the core's eigenvalue difference depends on.) -/
theorem lamD_hom_of_hlam {F : RuleFam} {γ : ℝ} {e : CD.Key} {n : ℕ} {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 F γ e n D) (lam : (coords e → ℝ) → ℝ)
    (hlam : ∀ x ∈ D, QPDR.eigΛ M.K M.ia M.ib x = lam x) {x : coords e → ℝ} (hx : x ∈ D) {u : ℝ}
    (hu : 0 < u) (hux : dil M.S u x ∈ D) : lam (dil M.S u x) = u * lam x := by
  rw [← hlam _ hux, ← hlam _ hx]
  exact QPDR.hom_eig M.S M.K M.K_herm M.K_hom M.ia M.ib x u hu

/-- **The high positive floor dominates the budget exponent in the box case** [Lean]: at `F3g` the two grade
schedules coincide (`rfl`, as in `QUFinPKB`), and the schedule is monotone (`QFEtAuditR4.mono_F3g`); so if the
core row's exponent is the box value `M.m = par.a (k + 1)` (`QRS4CRate.rate_F3g_box`), the floor `a_{k+2}` of the
high positive sector is `≥ M.m`. Then `harHP` costs `(C ε^{ue})^{a_{k+2}} ≤ (C ε^{ue})^{M.m}` (for `C ε^{ue} ≤ 1`),
which fits `ε^{κ_B M.m}` with `ue = κ_B + O(1)` at small `ε` [paper]. -/
theorem floor_ge_box {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ) {k m : ℕ}
    (hm : m = (QXFinal3.F3g Crec P QUConst.qStar).par.a (k + 1)) :
    m ≤ ((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2) := by
  subst hm
  have hsch : ∀ j, ((QXFinal3.F3g Crec P QUConst.qStar).P γ).a j =
      (QXFinal3.F3g Crec P QUConst.qStar).par.a j := fun _ => rfl
  rw [← hsch]
  exact QFEtAuditR4.mono_F3g hγ (Nat.le_succ _)

/-- The core's birth is written canonically at `modeOf T` when it is in `T`. -/
theorem modeOf_core {T : Bix → Prop} {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv} (h : T (k, q)) :
    QUO2aRun.modeOf T k q = true := by
  unfold QUO2aRun.modeOf
  exact decide_eq_true h

/-! ## 4. The re-issued row statement (consumer of record of the core rows after D-ET1) -/

section Consumer
open QUGCbStmt
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **STATEMENT (the core-row disjunct of `QFTyITop.RadDLeaf` at the table mode `modeOf T`; worker `QFEtCons`
proves it from `ModeEqStmt`, `OwnModeF3gStmt`, `ProvInModeStmt`).** Compared with
`QFEtAuditR4.coreDisjunct_R4` (tables off):
* the modes are `QUO2aRun.modeOf T` everywhere (engine, `HPInv`, `ItemInvHP`, `LamSensHP`, `AtomSupp`,
  `ReaderLedg`, `CoreSepSupp`), and `T` contains the core's birth (`hT0`);
* `hlam` is the tables-off input of round three, unchanged;
* `OffAt` (both samples), `BirthScaleDefect` and the defect rate `b` are GONE (the core defect is `0`,
  `QFEtCore.coreDefCanon`); in their place `CoreSepSupp` (the hypotheses of `coreDefCanon`);
* `RingTC` is new (the ring half of `hres` at `modeOf T`);
* the closure is `βT ≤ βFT`.
Every other input is `coreDisjunct_R4`'s, verbatim. -/
def CoreDisjunctR5Stmt (P : DisorderLaw) : Prop :=
  ∀ {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''},
    (QXFinal3.F3g Crec P QUConst.qStar).InRange γ →
    (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    QFTyIR3.StripNeedC Crec P →
    ∀ (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P QUConst.qStar) γ e n
        (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))
      (T : Bix → Prop) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (βF β₁ βT βFT β₂ : coords e → ℝ)
      {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
      {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
      {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} {We εe ue A C : ℝ} {φe : coords e → Fin L → ℝ}
      {S' : Finset (Fin L)},
    0 ≤ W → 0 ≤ ε →
    k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
    (∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i) →
    clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2 →
    (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2 →
    (∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q')) →
    -- (D-ET1) the core's birth is written canonically
    T (k, (birthsAt (decH r.1.1) k).get τ₀.1) →
    -- `hlam` at tables off (unchanged)
    (∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k τ₀) →
    -- the frozen engine at `modeOf T`
    0 ≤ We → 0 ≤ εe → εe ≤ 1 → 0 ≤ ue →
    QFEtEng.EngTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) We εe ue φe →
    -- the high positive half
    0 ≤ A → 0 ≤ C → C * εe ^ ue < 1 →
    QFEtStmt.HPInv (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T)
      (((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2)) A C →
    (∀ c ∈ M.S, 2 * We * A * (C * εe ^ ue) ^ (((QXFinal3.F3g Crec P QUConst.qStar).P γ).a (k + 2)) /
      (1 - C * εe ^ ue) ≤ βF c) →
    QRD8.ItemInvHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) W ε us Pf φ I d →
    (∀ x y, ∀ b ∈ I, 0 ≤ d x y b) →
    QRD8.EndHP (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S I d Me →
    (∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c) →
    (∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c) →
    -- the table half
    (∀ k', k < k' → k' < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e →
      ∀ b' ∈ birthsAt (decH r.1.1) k', Disjoint (clip L (tB τ₀)) (clip L b'.2.1)) →
    clip L (tB τ₀) ⊆ S' → S' ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2 →
    CoreSepSupp (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀ S' →
    (∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ,
      0 < u → dil M.S u x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      ∀ z : coords e → ℝ, (z = x ∨ z = dil M.S u x) →
      QUT1Ref.AtomSupp (QCRem.zR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (frzProv (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
          (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) x x))
        (QUO2aRun.modeOf T) z k).st) →
    QFEtEng.ReaderLedg (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀ We εe ue φe βT →
    (∀ c ∈ M.S, βT c ≤ βFT c) →
    -- (D-ET1) the ring half of `hres` at `modeOf T`
    RingTC (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (QUO2aRun.modeOf T) →
    -- the core's eigenvalue difference between the two frame tuples (S2), the products, the closure
    QRRR.LamSensHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (QUO2aRun.modeOf T) τ₀ I d wL →
    (∀ b ∈ I, 0 ≤ wL b) →
    (∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c) →
    (∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c) →
    (∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c) →
    ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^
        ((QXFinal3.F3g Crec P QUConst.qStar).bp.κB * M.m) →
    Nonempty (QCPair.CoreRowRad (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))

end Consumer

end QFEtR5Frz
