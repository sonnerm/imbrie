import imbrie.QPGhERun
import imbrie.QUZcRun
import imbrie.QUGCfStep
import imbrie.QRM11L
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.I1RLDefs
import imbrie.I1RPVal
import imbrie.QLRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QPFRowRing
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode

/-! # QRLE · the locality engine: one Φ-generic two-run invariant `LocInv`, its per-operation statements, the assembly

Log: `imbrie/QR_LE_log.md` §2. New file; no existing file edited. Advisor answers 8, 10, 11 (D-H3).

**The two runs.** A `Side` is the data of one copy of the filtered provider run `QPFRowRing.wRunF`: run parameters
`W`, rotation provider `R`, table modes `cn`, sample `ω`, filter `fl`, start `Y0`. Both runs share the split
parameters `par`, the offset `o`, the history `H` and the start register `reg0`. The unfiltered class run is
`fl = id`, `R = ownProv`, `cn = false` (`runD`/`zD` of M11L, `run_mSide`); the class run of option (e) is
`fl = Φ L e c x` (`QPGhE.frunF`, `run_cSide`). So the engine is Φ-generic: the filter is a field of the side, and
the only thing asked of a pair of filters is `FltLoc` (box-local filters).

**The difference sources** (what may differ between the two runs, and where the engine asks them to agree):
* the sample: `SampAgree (K 0)` at the start; the radii `rad ω (boxS …)` of the births whose block meets the next
  box (their `g_B`); the window factors `rq` of the principals booked in the pass box (inside `QUZ.C.ValStZ`);
* the providers: equal rotations at the births whose guard meets AND lies in the step's value box (`orc`, which may
  read the agreement of the two intermediate states, so in-run providers are admitted);
* the table modes: equal at those births, or, where they differ, the run-mode table is canonical (`ModeOK`).
For `BirthLocOwnR`/`BirthLocHomR` only the sample differs (outside the box); for (a) of `HomOwnStmt` the sample is
the same and the providers/modes differ at tested births.

**The invariant** (`LocInv K x x'`, two states of the completed run): the same names and values inside `K`
(`QLRun.LocEq`), equal cell gates `S_c` on the cells inside `K` (`CellGt`; the completed split `splitT` conjugates
by `S = ∏ S_c`, so it reads them, unlike the rule's split), equal registers, and equal gates `(χ_B, g_B)` on every
quantum interval meeting `K` (`GtEq`).

**Per-operation statements (FROZEN, not proved here)**, each for ARBITRARY related states (no reachability):
`LocStartStmt`, `LocPrimStmt`, `LocPassStmt`, `LocStepStmt`, `LocGateStmt`, `LocZeroStmt` (the filter of option (e)
is box-local), bundled in `LocOps`. The single-state facts each operation reads are hypotheses (zone-form supports
`QUSv.ZInv`, `NearOK`, `AllClos`, `GuardSepZ`, `BoxOK`, `PrimSide`), collected per clock in `LocClk` together with
the difference-source agreements; they are the consumers' remaining (geometric) obligations.

**Proved here.** `locInv_refl`, `fltLoc_id`, the monotonicity lemmas, `locInv_succ` (one clock),
**`locInv_of_ops`** (the invariant at every clock `≤ N`), **`locZ_of_ops`** (the intermediate states), and
**`birthLoc_of_ops`** (`QPGLoc.BirthLoc` at the births of the clock), `run_mSide`/`zst_mSide` (the M11L run),
`run_cSide`/`zst_cSide` (the filtered class run).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QRLE
open I1RLDefs I1RPVal QLRun I1WRun QUO2aRun QPFRowRing I1OpStep I1OpRun

variable {L : ℕ}

/-! ## 1. The two sides -/

/-- Two run parameters that differ at most in the window factor `rq` (as `WT F par γ ω` at two samples). -/
structure WRel (W W' : WPar) : Prop where
  P : { W'.P with rq := W.P.rq } = W.P
  par : W'.par = W.par
  bp : W'.bp = W.bp
  ϑ : W'.ϑ = W.ϑ

theorem WRel.refl (W : WPar) : WRel W W := ⟨rfl, rfl, rfl, rfl⟩

/-- **One side of the engine**: the data of one copy of the filtered provider run. -/
structure Side (L : ℕ) where
  W : WPar
  R : Prov L
  cn : TabMode
  ω : Disorder
  fl : ℕ → GState L → GState L
  Y0 : GState L

section Run
variable (par : I1FRun.Params) (o : ℤ) (H : I1Hist.Hist)

/-- The run of a side (`QPFRowRing.wRunF` from `wStart Y0 reg0` along `H`). -/
def run (s : Side L) : ℕ → WSt L := wRunF par s.W s.R s.cn s.ω o s.fl s.Y0 I1Geom.reg0 H

/-- The state after the completed pass of clock `k`. -/
def mid (s : Side L) (k : ℕ) : GState L := FC.wPassC par s.W (run par o H s k)

/-- The filtered state the births of clock `k` act on. -/
def zst (s : Side L) (k : ℕ) : GState L := s.fl k (mid par o H s k)

/-- The register the step of clock `k` commits (the same on both sides when the registers agree). -/
def regN (s : Side L) (k : ℕ) : PP.Reg :=
  cc (commitBs (cfg s.W.par (run par o H s k).Y.st.k) (run par o H s k).F (birthsAt H k))

/-- The step datum of clock `k` (rotations from the provider, at the filtered state). -/
def gStep (s : Side L) (k : ℕ) : GData (zst par o H s k) :=
  stepDataT s.W.P (zst par o H s k) (regN par o H s k) (birthsAt H k)
    (fun i => s.R k ((birthsAt H k).get i) (zst par o H s k))

theorem run_succ (s : Side L) (k : ℕ) :
    run par o H s (k + 1) =
      ⟨(opStepT s.W.P (cfg s.W.par (run par o H s k).Y.st.k) (zst par o H s k) (run par o H s k).F
          (birthsAt H k) (fun i => s.R k ((birthsAt H k).get i) (zst par o H s k))
          (fun i => s.cn k ((birthsAt H k).get i))).1,
        (opStepT s.W.P (cfg s.W.par (run par o H s k).Y.st.k) (zst par o H s k) (run par o H s k).F
          (birthsAt H k) (fun i => s.R k ((birthsAt H k).get i) (zst par o H s k))
          (fun i => s.cn k ((birthsAt H k).get i))).2,
        setGates s.W s.ω o (zst par o H s k) (run par o H s k).gt (birthsAt H k)⟩ := rfl

end Run

/-! ## 2. The invariant -/

section Inv

/-- **Equal cell gates on the cells inside `K`.** -/
def CellGt (K : Finset (Fin L)) (Y Y' : GState L) : Prop :=
  ∀ c c', Y.st.part.cell c ⊆ K → Y'.st.part.cell c' = Y.st.part.cell c → Y'.st.gate c' = Y.st.gate c

/-- **Equal gates `(χ_B, g_B)` on every quantum interval meeting `K`.** -/
def GtEq (K : Finset (Fin L)) (g g' : PP.Iv → ℝ × ℝ) : Prop :=
  ∀ B : PP.Iv, (clip L B ∩ K).Nonempty → g' B = g B

/-- **Two operator states agree inside `K`**: names and values (`LocEq`) and cell gates. -/
def LocY (K : Finset (Fin L)) (Y Y' : GState L) : Prop := LocEq K Y Y' ∧ CellGt K Y Y'

/-- **The invariant of the engine** on two states of the completed run. -/
structure LocInv (K : Finset (Fin L)) (x x' : WSt L) : Prop where
  y : LocY K x.Y x'.Y
  reg : x'.F = x.F
  gt : GtEq K x.gt x'.gt

theorem cellGt_refl (K : Finset (Fin L)) (Y : GState L) : CellGt K Y Y := by
  intro c c' _ hc
  by_cases h : c' = c
  · rw [h]
  · exfalso
    obtain ⟨z, hz⟩ := Y.st.part.cell_nonempty c
    have hd := Y.st.part.cell_disjoint h
    rw [hc] at hd
    exact Finset.disjoint_left.1 hd hz hz

theorem gtEq_refl (K : Finset (Fin L)) (g : PP.Iv → ℝ × ℝ) : GtEq K g g := fun _ _ => rfl

/-- **The trivial instance**: a state is related to itself at every box. -/
theorem locInv_refl (K : Finset (Fin L)) (x : WSt L) : LocInv K x x :=
  ⟨⟨LocEq.refl K x.Y, cellGt_refl K x.Y⟩, rfl, gtEq_refl K x.gt⟩

theorem cellGt_mono {K K' : Finset (Fin L)} {Y Y' : GState L} (h : CellGt K Y Y') (hK : K' ⊆ K) :
    CellGt K' Y Y' := fun c c' hc hc' => h c c' (hc.trans hK) hc'

theorem gtEq_mono {K K' : Finset (Fin L)} {g g' : PP.Iv → ℝ × ℝ} (h : GtEq K g g') (hK : K' ⊆ K) :
    GtEq K' g g' := fun B ⟨z, hz⟩ => h B ⟨z, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hz).1,
      hK (Finset.mem_inter.1 hz).2⟩⟩

theorem locY_mono {K K' : Finset (Fin L)} {Y Y' : GState L} (h : LocY K Y Y') (hK : K' ⊆ K) :
    LocY K' Y Y' := ⟨QPLR.locEq_mono h.1 hK, cellGt_mono h.2 hK⟩

/-- **Box-local filters**: the filters of the two sides carry `LocY` at every clock and box. -/
def FltLoc (fl fl' : ℕ → GState L → GState L) : Prop :=
  ∀ (j : ℕ) (K : Finset (Fin L)) (Z Z' : GState L), LocY K Z Z' → LocY K (fl j Z) (fl' j Z')

/-- The identity filter (route C, `Φ = id`) is box-local. -/
theorem fltLoc_id : FltLoc (L := L) (fun _ => id) (fun _ => id) := fun _ _ _ _ h => h

end Inv

/-! ## 3. Read sets of the completed primitives -/

section Rd

/-- `U` together with every cell meeting it. -/
def cellHull (X : State L) (U : Finset (Fin L)) : Finset (Fin L) :=
  U ∪ (Finset.univ.filter fun c => (X.part.cell c ∩ U).Nonempty).biUnion X.part.cell

/-- **What one core's factor `T_B` of the split reads and writes**: its block and the cell hull of the bookings
(with kinds) of its tables. -/
def coreRd (Y : GState L) (c : I1FRun.Core L) : Finset (Fin L) :=
  c.B ∪ cellHull Y.st ((Finset.univ.filter fun j => I1TCover.IsTabOf Y.st j c.B).biUnion (aSupp Y))

/-- **The support growth of the split along the core list** (cores in order of birth, the first applied first): a
core whose read set meets the current support adds it. Chain-aware: a core reached through an earlier core counts. -/
def chainS (Y : GState L) : List (I1FRun.Core L) → Finset (Fin L) → Finset (Fin L)
  | [], U => U
  | c :: cs, U => chainS Y cs (if (coreRd Y c ∩ U).Nonempty then U ∪ coreRd Y c else U)

/-- **The read set of the completed split `splitT` of an operator supported on `U`**: conjugation by the cell gates
of the cells meeting `U`, the chain of the cores, conjugation back. -/
def splitRd (x : WSt L) (U : Finset (Fin L)) : Finset (Fin L) :=
  cellHull x.Y.st (chainS x.Y (I1TCover.coreList x.Y.st x.F x.gt) (cellHull x.Y.st U))

/-- **The single-state facts the completed primitives read** at a pass box `Km` inside `K`, zone `Zn`: every cell
gate lives on its cell plus the outside of the zone, exactly on its cell inside the zone ((J1) in zone form, as
`QUSv.ZInv`), the cells meeting `K` lie in the zone, tables are Hermitian (so a far core's factor is the identity),
the split read set of every principal booked in `Km` lies in `K`, and the register's cores are pairwise disjoint
(`I1TCover.RegDisj`, so the plus-label weights of `shellS` factor over cores; on admissible runs
`I1Geom.cores_disjoint`; added 2026-12-10 before any proof, log §7). -/
structure PrimSide (Km K Zn : Finset (Fin L)) (x : WSt L) : Prop where
  gsup : ∀ c, MFI.SupportedOn (x.Y.st.part.cell c ∪ Znᶜ) (x.Y.st.gate c : Op L)
  gsupIn : ∀ c, x.Y.st.part.cell c ⊆ Zn → MFI.SupportedOn (x.Y.st.part.cell c) (x.Y.st.gate c : Op L)
  cellIn : ∀ c, (x.Y.st.part.cell c ∩ K).Nonempty → x.Y.st.part.cell c ⊆ Zn
  herm : ∀ j, (x.Y.st.atom j).IsTable → (x.Y.st.atom j).op.IsHermitian
  disj : I1TCover.RegDisj x.F
  split : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
    splitRd x (x.Y.st.part.phys (x.Y.st.ord.entry i).book) ⊆ K

/-- **Primitive agreement across a correspondence** at the principals booked in `Km`: equal split values, equal
shells at every admissible shell index over atoms inside `K` (the form of `QLShell.A_eq`), and (on the first side)
every shell supported on the layer of the principal's booking (the pass reads `[Âĝ, D]`, and `D` differs off `K`; as
`QUZ.C.Aghat_suppZ` for the rule; added 2026-12-10 before any proof, log §7). -/
def PrimAgree {K : Finset (Fin L)} {Y Y' : GState L} (e : LocIso K Y Y') (Km : Finset (Fin L))
    (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st) : Prop :=
  ∀ g : OSub K Y, Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ Km →
    π'.gd (e.eo g).1 = π.gd g.1 ∧
    (∀ u : ShellIx (ASub K Y), I1RPShell.AdmQ Y.st g.1 (I1QNat.smap Subtype.val u) →
      π'.A (e.eo g).1 (I1QNat.smap Subtype.val (I1QNat.smapEquiv e.ea u)) = π.A g.1 (I1QNat.smap Subtype.val u)) ∧
    ∀ t ∈ Weak.shells Y.st g.1,
      MFI.SupportedOn (Y.st.part.phys (Weak.layer Y.st (Y.st.ord.entry g.1).book)) (π.A g.1 t)

/-- **The run-mode table of a step datum is canonical** at the table `τ`. -/
def RunCanon {Z : GState L} (g : GData Z) (τ : g.tIdx) : Prop :=
  (g.toStrongData.out.atom (.inr τ)).op = canonTab (g.tCore τ) (g.Atab τ)

end Rd

/-! ## 4. The per-operation statements (FROZEN) -/

section Stmts

/-- **START (FROZEN).** The canonical starts at two samples agreeing on the blocks of `K` (and `J_{o−1}` when the
first site is in `K`: `QULcIso.SampAgree`), at parameters differing at most in `rq`, one mask: `LocInv K`.
(`QULcH0.h0_sample` is the `LocEq` half; the cell gates of the start and the start gates `(1, 0)` remain.) -/
def LocStartStmt : Prop :=
  ∀ (L : ℕ) (P P' : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω ω' : Disorder) (o : ℤ) (plus : Config L)
    (K : Finset (Fin L)), { P' with rq := P.rq } = P → QULcIso.SampAgree K o ω ω' →
      LocInv K (wStart (FC.fstartY P n μ ω o L plus) I1Geom.reg0)
        (wStart (FC.fstartY P' n μ ω' o L plus) I1Geom.reg0)

/-- **PRIM (FROZEN).** The completed primitives (`compPrimT`: split `splitT`, Definition-S shells `shellS`) of two
states related inside `K` (names, values, cell gates, registers, gates of the cores meeting `K`), with the pass
facts of both (`ValStZ`, `NearOK`) and the read-set facts `PrimSide`, agree at every principal booked in `Km`.
(Split: far cores act as the identity, `ψ 0 = 1` and Hermitian tables; near ones read the gates and the tables
inside `K`, the cell gates inside `K`. Shells: `shellS` averages `Weak.A` over plus labels with weights that
factor over the cores; the marginal on the read set of `QLShell.A_eq` reads the gates of the cores meeting it.) -/
def LocPrimStmt (par : I1FRun.Params) : Prop :=
  ∀ (L : ℕ) (P P' : PX.Params) (Km K Zn Zn' : Finset (Fin L)) (x x' : WSt L), Km ⊆ K →
    { P' with rq := P.rq } = P → QUZ.C.ValStZ P P' Km K Zn Zn' x.Y x'.Y →
    I1RPPass.NearOK P Km K x.Y → I1RPPass.NearOK P' Km K x'.Y →
    PrimSide Km K Zn x → PrimSide Km K Zn' x' → x'.F = x.F → GtEq K x.gt x'.gt →
    ∀ e : LocIso K x.Y x'.Y, ValAgree e → CellGt K x.Y x'.Y →
      PrimAgree e Km (I1WTRun.compPrimT par P x.F x.gt x.Y.st) (I1WTRun.compPrimT par P' x'.F x'.gt x'.Y.st)

/-- **PASS (FROZEN).** The completed pass with (f3) refusal (`cpassC … IsLongF`) of two states related inside `K`
(`LocIso`, `ValAgree`), with the pass facts of both and ANY primitives agreeing at the principals booked in `Km`:
`LocEq Km` after the pass. (QL's `passVal_near`, zone form `QUZ.C`, with the rule's primitives replaced by
primitives agreeing in the sense of `PrimAgree`; the refusal `IsLongF` reads metadata only.) -/
def LocPassStmt : Prop :=
  ∀ (L : ℕ) (P P' : PX.Params) (Km K Zn Zn' : Finset (Fin L)) (Y Y' : GState L), Km ⊆ K →
    { P' with rq := P.rq } = P → QUZ.C.ValStZ P P' Km K Zn Zn' Y Y' →
    I1RPPass.NearOK P Km K Y → I1RPPass.NearOK P' Km K Y' →
    ∀ e : LocIso K Y Y', ValAgree e → ∀ (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st), PrimAgree e Km π π' →
      LocEq Km (FC.cpassC P Y π (I1JPass.IsLongF P Y.st)) (FC.cpassC P' Y' π' (I1JPass.IsLongF P' Y'.st))

/-- **FILTER (FROZEN).** The filter of option (e), `zeroBad` (`QPFRowPend.Bad`: low, extent meeting a tested guard,
origin not live-inside its waiting interval), at parameters differing at most in `rq`, is box-local: `Bad` of a
record reads only its own metadata (grade, base, origin interval, liveness) and the clock, all carried by `LocIso`
inside `K`; `setPend` keeps the partition and the cell gates. -/
def LocZeroStmt : Prop :=
  ∀ (L : ℕ) (P P' : PX.Params) (bs : ℕ → List Trip), { P' with rq := P.rq } = P →
    FltLoc (L := L) (fun k => zeroBad P (bs k)) (fun k => zeroBad P' (bs k))

/-- **STEP (FROZEN).** One strong step of two provider runs (`opStepT`, same births, same register, same step
configuration): from `LocY Kv` of the two intermediate states, `InterOK` of both, (A0), QUZc's `StepSt2Z` (zone
supports, `GuardSepZ` at `Kv`, injective new cells, a filter box), the supports `RotSupp` of both rotation
families, equal rotations at the births whose guard meets and lies in `Kv`, and at those births equal table modes
or a canonical run-mode table on the side(s) writing run mode: `LocY K` after the step. (`QRS5.stepLocTZ` is the
`LocEq` half at equal modes; the cell gates of the new cells are the rotations of the near births, the others are
carried.) -/
def LocStepStmt : Prop :=
  ∀ (L : ℕ) (P P' : PX.Params) (c : PP.StepCfg) (Z Z' : GState L) (F : PP.Reg) (bs : List Trip)
    (rot rot' : Trip → unitaryGroup (Config L) ℂ) (cm cm' : Trip → Bool) (K Kv Zn Zn' : Finset (Fin L)),
    { P' with rq := P.rq } = P → K ⊆ Kv → LocY Kv Z Z' →
    I1RLRun.InterOK Z → I1RLRun.InterOK Z' → (∀ q ∈ bs, q.1.Sub q.2.1 ∧ q.2.1.Sub q.2.2) →
    QUZ.C.StepSt2Z P P' Z Z' bs bs (FH.Reg.cc (cc (commitBs c F bs))) (FH.Reg.cc (cc (commitBs c F bs)))
      K Kv Zn Zn' →
    QUGCfStep.RotSupp rot bs Kv → QUGCfStep.RotSupp rot' bs Kv →
    (∀ q ∈ bs, (clip L q.2.1).Nonempty → I1RLStepAux.NearK Kv q → clip L q.2.2 ⊆ Kv → rot q = rot' q) →
    (∀ τ : TIx L bs, I1RLStepAux.NearK Kv (bs.get τ.1) → clip L (bs.get τ.1).2.2 ⊆ Kv →
      cm (bs.get τ.1) = cm' (bs.get τ.1) ∨
        ((cm (bs.get τ.1) = false →
            RunCanon (stepDataT P Z (cc (commitBs c F bs)) bs (fun i => rot (bs.get i))) τ) ∧
          (cm' (bs.get τ.1) = false →
            RunCanon (stepDataT P' Z' (cc (commitBs c F bs)) bs (fun i => rot' (bs.get i))) τ))) →
    LocY K (opStepT P c Z F bs (fun i => rot (bs.get i)) (fun i => cm (bs.get i))).1
      (opStepT P' c Z' F bs (fun i => rot' (bs.get i)) (fun i => cm' (bs.get i))).1

/-- **GATE (FROZEN).** The gates after the births of a clock (`setGates`): at the births whose block meets `K1`,
with their assigned items inside the guard on both sides (inside `Kv`) and equal box radii, the new gates agree on
`K1`; elsewhere on `K1` the old gates agree (`K1 ⊆ K`). (`χ_B = ϑ(𝖲_B)` reads `K_B`, equal by
`QPGLoc.birthOp_eq`; `g_B` reads the radius, `ε`, `κ_B`, `a_k`.) -/
def LocGateStmt : Prop :=
  ∀ (L : ℕ) (W W' : WPar) (ω ω' : Disorder) (o : ℤ) (Z Z' : GState L) (g g' : PP.Iv → ℝ × ℝ)
    (bs : List Trip) (K K1 Kv : Finset (Fin L)),
    WRel W W' → K1 ⊆ K → LocEq Kv Z Z' → GtEq K g g' →
    (∀ q ∈ bs, (clip L q.2.1 ∩ K1).Nonempty →
      QPGLoc.AsgIn W.P (clip L q.2.2) Z q.1 q.2.1 ∧ QPGLoc.AsgIn W'.P (clip L q.2.2) Z' q.1 q.2.1 ∧
        clip L q.2.2 ⊆ Kv ∧ rad ω (boxS W.bp W.P o L Z.st.k q.2.2) = rad ω' (boxS W'.bp W'.P o L Z'.st.k q.2.2)) →
      GtEq K1 (setGates W ω o Z g bs) (setGates W' ω' o Z' g' bs)

/-- **The six per-operation statements of the engine.** -/
structure LocOps (par : I1FRun.Params) : Prop where
  start : LocStartStmt
  prim : LocPrimStmt par
  pass : LocPassStmt
  step : LocStepStmt
  gate : LocGateStmt
  zero : LocZeroStmt

end Stmts

/-! ## 5. The clock facts and the assembly (proved) -/

section Asm
variable (par : I1FRun.Params) (o : ℤ) (H : I1Hist.Hist)

/-- **The facts of one clock `j`** of two sides at the boxes `K ⊇ Km ⊇ K1` (`K1` the next clock's box), zones `Zr`,
`Zr'` of the two run states and `Zq`, `Zq'` of the two filtered intermediate states: the single-state facts each
operation reads, and the difference-source agreements (`rq` inside `vz`, `orc`, `mode`, `radius`). -/
structure LocClk (s s' : Side L) (K Km K1 Zr Zr' Zq Zq' : Finset (Fin L)) (j : ℕ) : Prop where
  vz : QUZ.C.ValStZ s.W.P s'.W.P Km K Zr Zr' (run par o H s j).Y (run par o H s' j).Y
  near : I1RPPass.NearOK s.W.P Km K (run par o H s j).Y
  near' : I1RPPass.NearOK s'.W.P Km K (run par o H s' j).Y
  prim : PrimSide Km K Zr (run par o H s j)
  prim' : PrimSide Km K Zr' (run par o H s' j)
  inter : I1RLRun.InterOK (zst par o H s j)
  inter' : I1RLRun.InterOK (zst par o H s' j)
  step : QUZ.C.StepSt2Z s.W.P s'.W.P (zst par o H s j) (zst par o H s' j) (birthsAt H j) (birthsAt H j)
    (FH.Reg.cc (regN par o H s j)) (FH.Reg.cc (regN par o H s j)) K1 Km Zq Zq'
  rot : QUGCfStep.RotSupp (fun q => s.R j q (zst par o H s j)) (birthsAt H j) Km
  rot' : QUGCfStep.RotSupp (fun q => s'.R j q (zst par o H s' j)) (birthsAt H j) Km
  orc : LocEq Km (zst par o H s j) (zst par o H s' j) →
    ∀ q ∈ birthsAt H j, (clip L q.2.1).Nonempty → I1RLStepAux.NearK Km q → clip L q.2.2 ⊆ Km →
      s.R j q (zst par o H s j) = s'.R j q (zst par o H s' j)
  mode : ∀ τ : TIx L (birthsAt H j), I1RLStepAux.NearK Km ((birthsAt H j).get τ.1) →
    clip L ((birthsAt H j).get τ.1).2.2 ⊆ Km →
      s.cn j ((birthsAt H j).get τ.1) = s'.cn j ((birthsAt H j).get τ.1) ∨
        ((s.cn j ((birthsAt H j).get τ.1) = false → RunCanon (gStep par o H s j) τ) ∧
          (s'.cn j ((birthsAt H j).get τ.1) = false →
            RunCanon (stepDataT s'.W.P (zst par o H s' j) (regN par o H s j) (birthsAt H j)
              (fun i => s'.R j ((birthsAt H j).get i) (zst par o H s' j))) τ))
  radius : ∀ q ∈ birthsAt H j, (clip L q.2.1 ∩ K1).Nonempty →
    rad s.ω (boxS s.W.bp s.W.P o L (zst par o H s j).st.k q.2.2) =
      rad s'.ω (boxS s'.W.bp s'.W.P o L (zst par o H s' j).st.k q.2.2)

/-- **Two sides up to clock `N`**: parameters related, filters box-local, (A0) history, boxes
`K j ⊇ Km j ⊇ K (j + 1)`, the invariant at the start, `LocClk` at every clock `< N`. -/
structure LocRun (s s' : Side L) (K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  wrel : WRel s.W s'.W
  flt : FltLoc s.fl s'.fl
  a0 : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S
  mK : ∀ j, Km j ⊆ K j
  Km1 : ∀ j, K (j + 1) ⊆ Km j
  start : LocInv (K 0) (run par o H s 0) (run par o H s' 0)
  clock : ∀ j < N, LocClk par o H s s' (K j) (Km j) (K (j + 1)) (Zr j) (Zr' j) (Zq j) (Zq' j) j

variable {par o H}

/-- The births of a clock satisfy (A0). -/
theorem a0_birthsAt {s s' : Side L} {K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ}
    (h : LocRun par o H s s' K Km Zr Zr' Zq Zq' N) (j : ℕ) :
    ∀ q ∈ birthsAt H j, q.1.Sub q.2.1 ∧ q.2.1.Sub q.2.2 := by
  intro q hq
  unfold birthsAt at hq
  obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hq
  exact h.a0 β (List.mem_filter.1 hβ).1

/-- **The pass and the filter of one clock**: the invariant before the pass gives `LocY Km` of the two filtered
intermediate states (PRIM, PASS, the filters). -/
theorem locZ_of_inv (hO : LocOps par) {s s' : Side L} {K Km K1 Zr Zr' Zq Zq' : Finset (Fin L)} {j : ℕ}
    (hw : WRel s.W s'.W) (hf : FltLoc s.fl s'.fl) (hKm : Km ⊆ K)
    (hc : LocClk par o H s s' K Km K1 Zr Zr' Zq Zq' j) (hI : LocInv K (run par o H s j) (run par o H s' j)) :
    LocY Km (zst par o H s j) (zst par o H s' j) := by
  obtain ⟨⟨⟨e, hv⟩, hcg⟩, hreg, hgt⟩ := hI
  have hpa := hO.prim _ s.W.P s'.W.P Km K Zr Zr' _ _ hKm hw.P hc.vz hc.near hc.near' hc.prim hc.prim' hreg hgt e
    hv hcg
  have hpass := hO.pass _ s.W.P s'.W.P Km K Zr Zr' _ _ hKm hw.P hc.vz hc.near hc.near' e hv _ _ hpa
  refine hf j Km _ _ ⟨?_, ?_⟩
  · exact hpass
  · exact cellGt_mono hcg hKm

/-- **One clock of the engine** (PRIM, PASS, the filters, STEP, GATE). -/
theorem locInv_succ (hO : LocOps par) {s s' : Side L} {K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ}
    (h : LocRun par o H s s' K Km Zr Zr' Zq Zq' N) {j : ℕ} (hj : j < N)
    (hI : LocInv (K j) (run par o H s j) (run par o H s' j)) :
    LocInv (K (j + 1)) (run par o H s (j + 1)) (run par o H s' (j + 1)) := by
  have hc := h.clock j hj
  have hZ := locZ_of_inv hO h.wrel h.flt (h.mK j) hc hI
  have hk : (run par o H s' j).Y.st.k = (run par o H s j).Y.st.k := hI.y.1.elim fun e _ => e.k_eq
  have hreg := hI.reg
  have hcfg : cfg s'.W.par (run par o H s' j).Y.st.k = cfg s.W.par (run par o H s j).Y.st.k := by
    rw [h.wrel.par, hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [run_succ, run_succ]
    show LocY (K (j + 1))
      (opStepT s.W.P (cfg s.W.par (run par o H s j).Y.st.k) (zst par o H s j) (run par o H s j).F
          (birthsAt H j) (fun i => s.R j ((birthsAt H j).get i) (zst par o H s j))
          (fun i => s.cn j ((birthsAt H j).get i))).1
      (opStepT s'.W.P (cfg s'.W.par (run par o H s' j).Y.st.k) (zst par o H s' j) (run par o H s' j).F
          (birthsAt H j) (fun i => s'.R j ((birthsAt H j).get i) (zst par o H s' j))
          (fun i => s'.cn j ((birthsAt H j).get i))).1
    rw [hcfg, hreg]
    exact hO.step _ s.W.P s'.W.P _ _ _ _ (birthsAt H j) (fun q => s.R j q (zst par o H s j))
      (fun q => s'.R j q (zst par o H s' j)) (s.cn j) (s'.cn j) (K (j + 1)) (Km j) (Zq j) (Zq' j) h.wrel.P
      (h.Km1 j) hZ hc.inter hc.inter' (a0_birthsAt h j) hc.step hc.rot hc.rot' (hc.orc hZ.1) hc.mode
  · rw [run_succ, run_succ]
    show cc (commitBs (cfg s'.W.par (run par o H s' j).Y.st.k) (run par o H s' j).F (birthsAt H j)) =
      cc (commitBs (cfg s.W.par (run par o H s j).Y.st.k) (run par o H s j).F (birthsAt H j))
    rw [hcfg, hreg]
  · rw [run_succ, run_succ]
    refine hO.gate _ s.W s'.W s.ω s'.ω o _ _ _ _ (birthsAt H j) (K j) (K (j + 1)) (Km j) h.wrel
      ((h.Km1 j).trans (h.mK j)) hZ.1 hI.gt fun q hq hB => ?_
    obtain ⟨W0, hW0⟩ := hc.step.box
    have hBS : clip L q.2.1 ⊆ clip L q.2.2 := QUP4.clip_mono (a0_birthsAt h j q hq).2
    have hnear : I1RLStepAux.NearK (K (j + 1)) q := by
      obtain ⟨z, hz⟩ := hB
      exact ⟨z, Finset.mem_inter.2 ⟨hBS (Finset.mem_inter.1 hz).1, (Finset.mem_inter.1 hz).2⟩⟩
    have hSv : clip L q.2.2 ⊆ Km j := (hW0.inW q hq hnear).trans hW0.wv
    have hBn : (clip L q.2.1).Nonempty := by
      obtain ⟨z, hz⟩ := hB
      exact ⟨z, (Finset.mem_inter.1 hz).1⟩
    exact ⟨hc.step.gs.asg q hq hBn hSv, hc.step.gs'.asg q hq hBn hSv, hSv, hc.radius q hq hB⟩

/-- **The invariant along the two runs** (`j ≤ N`). -/
theorem locInv_of_ops (hO : LocOps par) {s s' : Side L} {K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ}
    (h : LocRun par o H s s' K Km Zr Zr' Zq Zq' N) :
    ∀ j ≤ N, LocInv (K j) (run par o H s j) (run par o H s' j) := by
  intro j
  induction j with
  | zero => intro _; exact h.start
  | succ j ih => intro hj; exact locInv_succ hO h (by omega) (ih (by omega))

/-- **The filtered intermediate states** of every clock `j < N` agree on `Km j`. -/
theorem locZ_of_ops (hO : LocOps par) {s s' : Side L} {K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ}
    (h : LocRun par o H s s' K Km Zr Zr' Zq Zq' N) {j : ℕ} (hj : j < N) :
    LocY (Km j) (zst par o H s j) (zst par o H s' j) :=
  locZ_of_inv hO h.wrel h.flt (h.mK j) (h.clock j hj) (locInv_of_ops hO h j hj.le)

/-- **Values-locality at a birth of clock `j < N`** whose guard lies in `Km j` (with nonempty block):
`QPGLoc.BirthLoc` of the two filtered intermediate states (the form `BirthLocOwnR`/`BirthLocHomR` conclude). -/
theorem birthLoc_of_ops (hO : LocOps par) {s s' : Side L} {K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ}
    (h : LocRun par o H s s' K Km Zr Zr' Zq Zq' N) {j : ℕ} (hj : j < N) {q : Trip} (hq : q ∈ birthsAt H j)
    (hB : (clip L q.2.1).Nonempty) (hS : clip L q.2.2 ⊆ Km j) :
    QPGLoc.BirthLoc s.W.P s'.W.P (zst par o H s j) (zst par o H s' j) q.1 q.2.1 := by
  obtain ⟨e, hv⟩ := (locZ_of_ops hO h hj).1
  have hc := h.clock j hj
  exact ⟨Km j, e, hv, QPRLV2.AsgIn.mono (hc.step.gs.asg q hq hB hS) hS,
    QPRLV2.AsgIn.mono (hc.step.gs'.asg q hq hB hS) hS⟩

end Asm

/-! ## 6. The sides of the consumers -/

section Sides
open QRM11L QPT2Cat

/-- **The M11L side** (the unfiltered class run at a disorder: own provider, run tables, identity filter). -/
def mSide (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) : Side L :=
  ⟨WT F T.fp γ ω, ownProv (WT F T.fp γ ω).P (F.D L), fun _ _ => false, ω, fun _ => id, startD T F γ L e c ω⟩

theorem run_mSide (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) (k : ℕ) :
    run T.fp 0 c.hist (mSide T F γ L e c ω) k = runD T F γ L e c ω k := by
  unfold run mSide runD
  rw [wRunF_id, wRunR_own]

theorem zst_mSide (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) (k : ℕ) :
    zst T.fp 0 c.hist (mSide T F γ L e c ω) k = zD T F γ L e c ω k := by
  show FC.wPassC T.fp (WT F T.fp γ ω) (run T.fp 0 c.hist (mSide T F γ L e c ω) k) = _
  rw [run_mSide]
  rfl

/-- **The class side of option (e)** at a filter family `Φ` and a local input `x` (`QPGhE.frunF`). -/
def cSide (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (Φ : QPGhE.ClsFl)
    (x : crd (QuC e) → ℝ) : Side L :=
  ⟨QPGhE.Wc T F γ e x, ownProv (QPGhE.Wc T F γ e x).P (F.D L), fun _ _ => false, ofSample (QuC e) x,
    Φ L e c x, FC.fstartY (QPGhE.Wc T F γ e x).P (F.n γ) (maskFn (Qu e) c) (ofSample (QuC e) x) 0 L (F.plus L)⟩

theorem run_cSide (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (Φ : QPGhE.ClsFl)
    (x : crd (QuC e) → ℝ) (k : ℕ) :
    run T.fp 0 c.hist (cSide T F γ L e c Φ x) k = QPGhE.frunF T F γ L e c Φ x k := rfl

theorem zst_cSide (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (Φ : QPGhE.ClsFl)
    (x : crd (QuC e) → ℝ) (k : ℕ) :
    zst T.fp 0 c.hist (cSide T F γ L e c Φ x) k = QPGhE.zF T F γ L e c Φ x k := rfl

/-- The M11L sides of two disorders have related parameters. -/
theorem wRel_mSide (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (ω ω' : Disorder) :
    WRel (mSide T F γ L e c ω).W (mSide T F γ L e c ω').W := ⟨rfl, rfl, rfl, rfl⟩

/-- **The filter of option (e) is box-local** at two inputs (from FILTER). -/
theorem fltLoc_zeroCls (hZ : LocZeroStmt) (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class)
    (x x' : crd (QuC e) → ℝ) :
    FltLoc (QPGhE.zeroClsF T F γ L e c x) (QPGhE.zeroClsF T F γ L e c x') :=
  hZ L (QPGhE.Wc T F γ e x).P (QPGhE.Wc T F γ e x').P (QPGhE.tstCls c) rfl

end Sides

end QRLE
