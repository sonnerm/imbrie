import imbrie.QRM11L
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode

/-! # QRGLScl · M11 G1 `RunScl`: the invariant `SclInv`, the per-operation statements, the assembly

Log: `imbrie/QR_GLHS_log.md` §1. New file; no existing file edited.

**The invariant (`SclInv t x x'`) on two states of the completed run, at `ω` and at `smulD t ω`.** The
framework is MEASRUN's (`QPMR.Pres`): the index types of a state of the run depend on the sample only through
the tests `R_i ≠ 0` of the pass, so the two states are compared along a renaming of rosters
(`I1QRel.RIso`: atoms, ordinary and pending records, origins, with ALL their metadata, clock, cells, flags,
`plus`, `N⁺`, `N^R`), not by equality. Through the renaming:
* every operator (atoms, ordinary, pending) is multiplied by `t` (`SclVals`);
* the cell gates and the frame `U` are equal;
* the formal register is equal, and the gates `(χ_B, g_B)` go to `(χ_B, t g_B)` (`GtScl`).
Table budgets `ρ` are not tracked: no operation of the run reads them (`QR_GLHS_log.md` §1.2).

**Per-operation statements (FROZEN, not proved here).**
* `SclStartStmt` (the canonical start `fstartY` at `ω` and at `t ω`, any mask);
* `SclPrimStmt` (the completed primitives `compPrimT`: split values `gd` scale by `t`, shells `A` equal);
* `SclPassStmt` (the completed pass `cpassC` with (f3) refusal, primitives related as `SclPrimStmt` says);
* `SclStepStmt` (the strong step `opStep` at a scale-invariant rule `D`);
* `SclGateStmt` (the gates after the births: `χ` equal, `g` scaled);
* `SclGOfRelStmt` (the relation gives M11L's `SclG`, given nonempty origins at nonzero pending records);
* `PendOriStmt` (the side condition of `SclG` along the class's run: nonzero pending records have nonempty
  origin intervals; any mask and any history).

**Proved here.** `sclRel_strip`, `sclInv_runD` (the invariant at every clock of `runD`), `sclRel_zD` (after
the pass), **`runScl_of_ops`** (`QRM11L.RunScl` at every `L e c` from the seven statements and a
scale-invariant rule), `runScl_F3g` (at `T3g`/`F3g`, the rule hypothesis discharged by `QRM11L.dScale_FX`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QPT2Cat

namespace QRGLScl

/-! ## 1. The invariant -/

section Inv
variable {L : ℕ}

/-- **Values scaled by `t` through a renaming**; cell gates and the frame `U` equal. -/
structure SclVals {Y Y' : GState L} (t : ℝ) (e : I1QRel.RIso Y Y') : Prop where
  atom : ∀ j, (Y'.st.atom (e.ea j)).op = (t : ℂ) • (Y.st.atom j).op
  ord : ∀ i, (Y'.st.ord.entry (e.eo i)).op = (t : ℂ) • (Y.st.ord.entry i).op
  pend : ∀ q, (Y'.st.pend.entry (e.ep q)).op = (t : ℂ) • (Y.st.pend.entry q).op
  gate : ∀ c, Y'.st.gate (QPMR.cellE e c) = Y.st.gate c
  U : Y'.st.U = Y.st.U

/-- **The scale relation of two states**: a renaming of rosters with values scaled by `t`. -/
def SclRel (t : ℝ) (Y Y' : GState L) : Prop := ∃ e : I1QRel.RIso Y Y', SclVals t e

/-- The gates: `χ` equal, `g` scaled. -/
def GtScl (t : ℝ) (g g' : PP.Iv → ℝ × ℝ) : Prop := ∀ C, g' C = ((g C).1, t * (g C).2)

/-- **The invariant of the completed run**: states related, registers equal, gates scaled. -/
def SclInv (t : ℝ) (x x' : I1WRun.WSt L) : Prop := SclRel t x.Y x'.Y ∧ x'.F = x.F ∧ GtScl t x.gt x'.gt

/-- Non-vacuity: a state is `SclRel 1`-related to itself. -/
theorem sclRel_refl (Y : GState L) : SclRel 1 Y Y :=
  ⟨I1QRel.RIso.refl Y, ⟨fun _ => by simp [I1QRel.RIso.refl], fun _ => by simp [I1QRel.RIso.refl],
    fun _ => by simp [I1QRel.RIso.refl], fun _ => rfl, rfl⟩⟩

/-- `strip` keeps the relation (it keeps the operator state and the roster). -/
theorem sclRel_strip {t : ℝ} {Y Y' : GState L} (h : SclRel t Y Y') :
    SclRel t (I1OpStep.strip Y) (I1OpStep.strip Y') := by
  obtain ⟨e, hv⟩ := h
  exact ⟨⟨e.ea, e.eo, e.ep, e.eg, e.view⟩, ⟨hv.atom, hv.ord, hv.pend, hv.gate, hv.U⟩⟩

end Inv

/-! ## 2. The per-operation statements (FROZEN) -/

section Stmts
open QRM11L

/-- **START (FROZEN).** The canonical start at `ω` and at `t ω` (`t > 0`) are related, at every mask. The
index types of the start do not read the sample (`sOutYm`, `sOrigsYm`); the operators are bare terms (degree
1), prefix records (degree 1: `invert` has degree 0 by `fδ (uδ) (ux) = u⁻¹ fδ δ x`, the cutoff is a radius
times `ε^{κ_pre}`), the frame `U` is `exp` of degree-0 generators. -/
def SclStartStmt (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (μ : ℤ → Bool) (ω : Disorder) (t : ℝ), 0 < t →
    SclRel t (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      (FC.fstartY (F.Pr γ (smulD t ω)) (F.n γ) μ (smulD t ω) 0 L (F.plus L))

/-- **PRIM (FROZEN).** The completed primitives of two related states of the run (registers equal, gates
scaled), at `ω` and at `t ω`: the split values scale by `t`, the (capped-before) shells are equal, along the
renaming. (`splitT`: `Tcore_scale`-type degree 0 in `(K, g)`; `shellS`: PV shells of `fd` at the window
`rq · δ_p`, `rq` a radius, degree 0; weights from gates, degree 0.) -/
def SclPrimStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (t : ℝ), 0 < t → ∀ (x x' : I1WRun.WSt L) (e : I1QRel.RIso x.Y x'.Y),
    SclVals t e → x'.F = x.F → GtScl t x.gt x'.gt → ∀ i,
      (I1WTRun.compPrimT par' (F.Pr γ (smulD t ω)) x'.F x'.gt x'.Y.st).gd (e.eo i) =
          (t : ℂ) • (I1WTRun.compPrimT par' (F.Pr γ ω) x.F x.gt x.Y.st).gd i ∧
        ∀ s, (I1WTRun.compPrimT par' (F.Pr γ (smulD t ω)) x'.F x'.gt x'.Y.st).A (e.eo i)
            (I1QNat.smap e.ea s) = (I1WTRun.compPrimT par' (F.Pr γ ω) x.F x.gt x.Y.st).A i s

/-- **PASS (FROZEN).** The completed pass with the (f3) refusal (`IsLongF`, metadata only), at parameters
differing at most in the window factor `rq`, on two related states with primitives related as in
`SclPrimStmt`: the states after the pass are related. (Caps `min 1 (α Γ^p/‖A‖)` of degree-0 shells; seeds
`R_i ≠ 0` with `R` of degree 1, so the seed pattern is the same: `QPMRCPassIso.passRIso` gives the renaming
and the raw formulas; `newU = exp(gen) U` with `gen` of degree 0.) -/
def SclPassStmt : Prop :=
  ∀ (L : ℕ) (P P' : PX.Params) (t : ℝ), 0 < t → { P' with rq := P.rq } = P →
    ∀ (Y Y' : GState L) (e : I1QRel.RIso Y Y'), SclVals t e →
    ∀ (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st),
      (∀ i, π'.gd (e.eo i) = (t : ℂ) • π.gd i) →
      (∀ i s, π'.A (e.eo i) (I1QNat.smap e.ea s) = π.A i s) →
      SclRel t (FC.cpassC P Y π (I1JPass.IsLongF P Y.st)) (FC.cpassC P' Y' π' (I1JPass.IsLongF P' Y'.st))

/-- **STEP (FROZEN).** The strong step (`opStep`: assignment by metadata, rotations `D.U` of slices of the
birth matrix, tables, carries, release) at a scale-invariant rule keeps the relation. -/
def SclStepStmt : Prop :=
  ∀ (L : ℕ) (P P' : PX.Params) (D : Diag L) (t : ℝ), 0 < t → { P' with rq := P.rq } = P → DScale D →
    ∀ (Z Z' : GState L), SclRel t Z Z' →
    ∀ (c : PP.StepCfg) (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv)),
      SclRel t (I1OpStep.opStep P D c Z F bs).1 (I1OpStep.opStep P' D c Z' F bs).1

/-- **GATE (FROZEN).** The gates after the births of a clock: `χ_B = ϑ(𝖲_B)` of degree 0 (`QRM11W.lam_smul`),
`g_B` a radius times `ε^{κ_B a_k}/2`, degree 1. -/
def SclGateStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (t : ℝ), 0 < t → ∀ (Z Z' : GState L), SclRel t Z Z' →
    ∀ (g g' : PP.Iv → ℝ × ℝ), GtScl t g g' → ∀ bs : List (PP.Iv × PP.Iv × PP.Iv),
      GtScl t (I1WRun.setGates (WT F par' γ ω) ω 0 Z g bs)
        (I1WRun.setGates (WT F par' γ (smulD t ω)) (smulD t ω) 0 Z' g' bs)

/-- **G-OF-REL (FROZEN).** The relation gives M11L's `SclG` (a `LocIso univ` with scaled values, and
nonempty origins at nonzero pending records on both sides), given the side condition on the first state. -/
def SclGOfRelStmt : Prop :=
  ∀ (L : ℕ) (t : ℝ), 0 < t → ∀ (Y Y' : GState L), SclRel t Y Y' →
    (∀ q, (Y.st.pend.entry q).op ≠ 0 → (Y.ori q).I.Nonempty) → SclG t Y Y'

/-- **PEND-ORI (FROZEN).** Along the class's run (any mask, any history), after every completed pass, every
pending record with a nonzero operator has a nonempty origin interval. (Origins are created only at the start,
`I_o = buf visit ∋` the record's anchor, and by the pass, `I_o = phys (B_g)` of a selected record; the
expected invariant: every record's anchor lies in the sites of its booking, the anchor of every pending
record in `I_o`.) -/
def PendOriStmt (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) (k : ℕ) (q),
    ((zD T F γ L e c ω k).st.pend.entry q).op ≠ 0 → ((zD T F γ L e c ω k).ori q).I.Nonempty

/-- The seven statements of G1 at `(T, F, γ)`. -/
structure SclOps (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop where
  start : SclStartStmt F γ
  prim : SclPrimStmt F T.fp γ
  pass : SclPassStmt
  step : SclStepStmt
  gate : SclGateStmt F T.fp γ
  gOfRel : SclGOfRelStmt
  pendOri : PendOriStmt T F γ

end Stmts

/-! ## 3. The assembly (proved) -/

section Assembly
open QRM11L
variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-- `Pr` at two samples differs at most in `rq`. -/
theorem pr_rq (ω ω' : Disorder) : { F.Pr γ ω' with rq := (F.Pr γ ω).rq } = F.Pr γ ω := rfl

/-- **The pass of the run keeps the relation** (PRIM, PASS). -/
theorem sclRel_pass (hPr : SclPrimStmt F T.fp γ) (hPa : SclPassStmt) {L : ℕ} (ω : Disorder) {t : ℝ}
    (ht : 0 < t) {x x' : I1WRun.WSt L} (h : SclInv t x x') :
    SclRel t (FC.wPassC T.fp (WT F T.fp γ ω) x) (FC.wPassC T.fp (WT F T.fp γ (smulD t ω)) x') := by
  obtain ⟨⟨e, hv⟩, hF, hg⟩ := h
  have hp := hPr L ω t ht x x' e hv hF hg
  exact hPa L (F.Pr γ ω) (F.Pr γ (smulD t ω)) t ht (pr_rq _ _) x.Y x'.Y e hv _ _
    (fun i => (hp i).1) (fun i s => (hp i).2 s)

/-- **One clock of the run keeps the invariant** (PRIM, PASS, STEP, GATE). -/
theorem sclInv_step (hPr : SclPrimStmt F T.fp γ) (hPa : SclPassStmt) (hS : SclStepStmt)
    (hG : SclGateStmt F T.fp γ) {L : ℕ} (hD : DScale (F.D L)) (ω : Disorder) {t : ℝ} (ht : 0 < t)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) {x x' : I1WRun.WSt L} (h : SclInv t x x') :
    SclInv t (FC.wStepC T.fp (WT F T.fp γ ω) (F.D L) ω 0 bs x)
      (FC.wStepC T.fp (WT F T.fp γ (smulD t ω)) (F.D L) (smulD t ω) 0 bs x') := by
  have hZ := sclRel_pass hPr hPa ω ht h
  obtain ⟨⟨e, -⟩, hF, hg⟩ := h
  have hk : x'.Y.st.k = x.Y.st.k := e.k_eq
  refine ⟨?_, ?_, ?_⟩
  · show SclRel t (I1OpStep.opStep (F.Pr γ ω) (F.D L) (PX.RS.cfg F.par x.Y.st.k)
        (FC.wPassC T.fp (WT F T.fp γ ω) x) x.F bs).1
      (I1OpStep.opStep (F.Pr γ (smulD t ω)) (F.D L) (PX.RS.cfg F.par x'.Y.st.k)
        (FC.wPassC T.fp (WT F T.fp γ (smulD t ω)) x') x'.F bs).1
    rw [hk, hF]
    exact hS L _ _ (F.D L) t ht (pr_rq _ _) hD _ _ hZ _ _ bs
  · show (I1OpStep.opStep (F.Pr γ (smulD t ω)) (F.D L) (PX.RS.cfg F.par x'.Y.st.k)
        (FC.wPassC T.fp (WT F T.fp γ (smulD t ω)) x') x'.F bs).2 =
      (I1OpStep.opStep (F.Pr γ ω) (F.D L) (PX.RS.cfg F.par x.Y.st.k)
        (FC.wPassC T.fp (WT F T.fp γ ω) x) x.F bs).2
    rw [hk, hF]
    rfl
  · exact hG L ω t ht _ _ hZ x.gt x'.gt hg bs

/-- **The invariant at every clock of the class's run** (START and the clock statements). -/
theorem sclInv_runD (hSt : SclStartStmt F γ) (hPr : SclPrimStmt F T.fp γ) (hPa : SclPassStmt)
    (hS : SclStepStmt) (hG : SclGateStmt F T.fp γ) {L : ℕ} (hD : DScale (F.D L)) (e : CD.Key)
    (c : T2Class) (ω : Disorder) {t : ℝ} (ht : 0 < t) :
    ∀ k, SclInv t (runD T F γ L e c ω k) (runD T F γ L e c (smulD t ω) k)
  | 0 => by
    refine ⟨sclRel_strip (hSt L _ ω t ht), rfl, fun C => ?_⟩
    show ((1 : ℝ), (0 : ℝ)) = ((1 : ℝ), t * 0)
    rw [mul_zero]
  | k + 1 =>
    sclInv_step hPr hPa hS hG hD ω ht (I1OpRun.birthsAt c.hist k)
      (sclInv_runD hSt hPr hPa hS hG hD e c ω ht k)

/-- **The states after the pass are related at every clock.** -/
theorem sclRel_zD (hSt : SclStartStmt F γ) (hPr : SclPrimStmt F T.fp γ) (hPa : SclPassStmt)
    (hS : SclStepStmt) (hG : SclGateStmt F T.fp γ) {L : ℕ} (hD : DScale (F.D L)) (e : CD.Key)
    (c : T2Class) (ω : Disorder) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    SclRel t (zD T F γ L e c ω k) (zD T F γ L e c (smulD t ω) k) :=
  sclRel_pass hPr hPa ω ht (sclInv_runD hSt hPr hPa hS hG hD e c ω ht k)

/-- **G1: `RunScl` from the seven statements and a scale-invariant rule.** -/
theorem runScl_of_ops (h : SclOps T F γ) (hD : ∀ L, DScale (F.D L)) :
    ∀ L e c, RunScl T F γ L e c := by
  intro L e c ω t ht k
  exact h.gOfRel L t ht _ _ (sclRel_zD h.start h.prim h.pass h.step h.gate (hD L) e c ω ht k)
    (h.pendOri L e c ω k)

/-- **At `T3g`/`F3g`**: the rule is `Dfull` (`QRM11L.dScale_FX`). -/
theorem runScl_F3g {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (h : SclOps (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ) :
    ∀ L e c, RunScl (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L e c :=
  runScl_of_ops h fun L => dScale_FX _ _ L

end Assembly

end QRGLScl
