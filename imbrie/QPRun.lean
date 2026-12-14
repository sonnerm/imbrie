import imbrie.I1YDefs
import imbrie.RPZero
import imbrie.RTWindow
import imbrie.CDMachine

/-! # QPRun · the canonical run as a function of the coupling, and the capped radius `R`

Round QA (2026-12-07), designer DP. Design: `QP_design.md` §2.2; decisions D1–D6 of `QP_DP_log.md`.

**The run.** `RuleFam` fixes everything of the rule except the coupling: the parameter family
`P γ`, `n γ` (the coupling enters through `ε`), the register constants `par`, the box constants
`bp` (`τ_0`, `κ_B`, `K_cmp`, `C_inv`), a diagonalisation rule `D L` and a plus label `plus L` per
volume, the basic range `γb` and the event constants `C_cmp`, `C_dim`. `runAt F γ ω L j` is the
**rule's actual run from the canonical start** (`state_of_proof.md` §8, decisions 11–14,
`FC_design.md` §1.1 (b)): `RP.runStW` with the radius-scaled parameters `RT.withRq`, the gate
`RP.ruleGate`, the (ZN) pass `gpassZ`, from `I1YDefs.startY` with the register `SB.startReg`, at the
origin `o = 0` (`hamiltonian γ L ω = boxHam γ ω 0 L`). This is the run of `FC.rule_run_legalY_of`
(`FCGenRun.lean`), letter for letter. Its formal counterpart `I1JPass.opRunF` / `FC.wRunC` agrees with
it along its own history when no record is refused (`opRunF_eq_of_noRef`, `FC.wRunC_rule`,
`FC.noRefRun_of`); the radius reads the **register** of the actual run, which the formal run does not
carry, so the actual run is the right object here.

**The radius** (`CP2_Register_Readout.md` §1, `CP2_Deterministic.md` §1, RS 3.c.4 with MR Lemma M2):
`r_j(i)` is the integer radius from `i` of the stored register cell through `i` after step `j`
(`0` if `i` lies in no stored cell: a singleton cell);
`capR = sup_j min(L, r_j(i))` on the unit box when `Conv` holds, `L` otherwise;
`R γ = capR` for `0 < |γ| < γb`, `L` otherwise (CP2 assembly §1: the family is fixed before `ν, C`).
`Conv` is the name-free form of "every origin nonzero at creation is eventually retired"
(`ST.Once` of `STFloor.lean`, at the canonical start and general parameters).
**Departure (D2 of the log):** the unit sector is the global `AJGood.UnitBox` (the hypothesis of every
run theorem in Lean), not CP2's `Unit_Λ̂`; off it `R = L`, and the readout uses a null key at the
offending block, wherever it is.

**The compiled machine state** `compile R` of a register (RS 2.4 "the instantiation"): roots = the
waiting objects (waiting, requirement `ν`) and the exposed cores (processed, requirement = tag), cores
= all cores. The seeds of every stage (`seedsAt`), its log (`logAt`) and its raises (`raisesAt`) are
read off the same register steps the run takes. Only definitions and elementary lemmas here. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX.PW PX.RS PX.RP
open Birth.Stage (Numerics)

namespace QPRun

/-- **A rule family**: the rule at every coupling, with the choices that make the run a function of
the sample (`D`, `plus`), the basic small-coupling range and two event constants. -/
structure RuleFam where
  P : ℝ → PX.Params
  n : ℝ → Numerics
  par : PP.RegParams
  bp : BoxPar
  D : ∀ L : ℕ, Diag L
  plus : ∀ L : ℕ, Config L
  γb : ℝ
  Ccmp : ℕ
  Cdim : ℝ

namespace RuleFam

variable (F : RuleFam)

/-- The rule's parameters with the radius-scaled window of the sample (`RT.withRq`, `o = 0`). -/
def Pr (γ : ℝ) (ω : Disorder) : PX.Params := PX.RT.withRq F.bp (F.P γ) ω 0

theorem Pr_a (γ : ℝ) (ω : Disorder) : (F.Pr γ ω).a = (F.P γ).a := rfl

/-- The gate of the run (`RP.ruleGate`). -/
def gate (γ : ℝ) (ω : Disorder) (L : ℕ) : GateRule L := ruleGate F.bp (F.Pr γ ω) ω 0

/-- **The canonical run**: state and register after `j` steps from `startY` (PX clock `j + 1`). -/
def runAt (γ : ℝ) (ω : Disorder) (L : ℕ) (j : ℕ) : GState L × PP.Reg :=
  runStW (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j

/-! ## The capped radius -/

/-- The integer radius from `i` of an interval cell: the largest distance from `i` to an end. -/
def cellRad (c : PP.Iv) (i : ℤ) : ℕ := (max (i - c.lo) (c.hi - i)).toNat

/-- The radius from `i` of the stored register cell through `i` (`0` for a singleton cell). Cells
are pairwise disjoint along the run (`WFReg.cells_disjoint`); the maximum makes the definition
independent of that. -/
def cellRadAt (R : PP.Reg) (i : ℤ) : ℕ :=
  ((R.cells.filter (fun c => decide (c.lo ≤ i ∧ i ≤ c.hi))).map (fun c => cellRad c i)).foldr max 0

/-- No live origin nonzero at creation has grade `≤ N` (as `ST.Cleared`). -/
def Cleared {L : ℕ} (Y : GState L) (N : ℕ) : Prop :=
  ∀ o', Y.geo.live o' = true → (Y.geo.origin o').nz = true → N < (Y.geo.origin o').n

/-- **`Conv`** (RS 3.c.4; `ST.Once` read at the canonical start): for every `N`, at some step `j`
with `N < a_{j+1}` no live origin nonzero at creation has grade `≤ N`. -/
def Conv (γ : ℝ) (ω : Disorder) (L : ℕ) : Prop :=
  ∀ N : ℕ, ∃ j, N < (F.P γ).a (j + 1) ∧ Cleared (F.runAt γ ω L j).1 N

/-- `Λ = [0, L−1]` has a hard site (`|Γ_x| ≥ τ_0`, the mask level of the gate `hardB`). -/
def HardIn (L : ℕ) (ω : Disorder) : Prop := ∃ x : ℕ, x < L ∧ F.bp.τ0 ≤ |transverse ω x|

/-- **The capped radius** `sup_j min(L, r_j(i))` on the unit convergent sector, `L` elsewhere. -/
def capR (γ : ℝ) (L : ℕ) (i : Fin L) (ω : Disorder) : ℕ :=
  if AJGood.UnitBox ω ∧ F.Conv γ ω L then ⨆ j : ℕ, min L (cellRadAt (F.runAt γ ω L j).2 i)
  else L

/-- `γ` is in the basic small-coupling range of the family. -/
def InRange (γ : ℝ) : Prop := 0 < |γ| ∧ |γ| < F.γb

/-- **The radius family** `R γ L i ω` of `twoHalves_of_machine`, fixed before `ν, C`. -/
def R (γ : ℝ) (L : ℕ) (i : Fin L) (ω : Disorder) : ℕ :=
  if F.InRange γ then F.capR γ L i ω else L

theorem capR_le (γ : ℝ) (L : ℕ) (i : Fin L) (ω : Disorder) : F.capR γ L i ω ≤ L := by
  unfold capR
  split_ifs
  · exact ciSup_le fun _ => min_le_left _ _
  · exact le_rfl

theorem R_le (γ : ℝ) (L : ℕ) (i : Fin L) (ω : Disorder) : F.R γ L i ω ≤ L := by
  unfold R
  split_ifs
  · exact F.capR_le γ L i ω
  · exact le_rfl

theorem R_of_inRange {γ : ℝ} (h : F.InRange γ) (L : ℕ) (i : Fin L) (ω : Disorder) :
    F.R γ L i ω = F.capR γ L i ω := by
  simp only [R, h, ↓reduceIte]

/-- Reading `m < capR`: either the unit convergent sector with a step at which the capped cell
radius exceeds `m`, or the other sector with `m < L`. -/
theorem lt_capR {γ : ℝ} {L : ℕ} {i : Fin L} {ω : Disorder} {m : ℕ} (h : m < F.capR γ L i ω) :
    (AJGood.UnitBox ω ∧ F.Conv γ ω L ∧
        ∃ j, m < min L (cellRadAt (F.runAt γ ω L j).2 i)) ∨
      (¬ (AJGood.UnitBox ω ∧ F.Conv γ ω L) ∧ m < L) := by
  unfold capR at h
  split_ifs at h with hc
  · left
    refine ⟨hc.1, hc.2, ?_⟩
    have hb : BddAbove (Set.range fun j : ℕ => min L (cellRadAt (F.runAt γ ω L j).2 i)) :=
      ⟨L, by rintro _ ⟨j, rfl⟩; exact min_le_left _ _⟩
    exact (lt_ciSup_iff hb).mp h
  · exact Or.inr ⟨hc, h⟩

theorem lt_foldr_max {l : List ℕ} {m : ℕ} (h : m < l.foldr max 0) : ∃ r ∈ l, m < r := by
  induction l with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons a l ih =>
    simp only [List.foldr_cons] at h
    rcases lt_max_iff.mp h with h | h
    · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨r, hr, hm⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, hm⟩

/-- A cell radius above `m` comes from a stored cell through `i`. -/
theorem exists_cell_of_lt {R : PP.Reg} {i : ℤ} {m : ℕ} (h : m < cellRadAt R i) :
    ∃ c ∈ R.cells, c.lo ≤ i ∧ i ≤ c.hi ∧ m < cellRad c i := by
  obtain ⟨r, hr, hm⟩ := lt_foldr_max h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hc, hi⟩ := List.mem_filter.mp hc
  simp only [decide_eq_true_eq] at hi
  exact ⟨c, hc, hi.1, hi.2, hm⟩

/-- The radius of a cell through `i` is less than its length. -/
theorem cellRad_lt_len {c : PP.Iv} {i : ℤ} (h1 : c.lo ≤ i) (h2 : i ≤ c.hi) :
    cellRad c i < c.len := by
  unfold cellRad PP.Iv.len
  omega

/-! ## The stages of the run as register steps -/

/-- The seeds of machine stage `j` (`= PX clock j`): the prefix seeds `SB.seeds` at `j = 0`, the
seeds `RS.seedList` of the selection of step `j − 1` otherwise. -/
def seedsAt (γ : ℝ) (ω : Disorder) (L : ℕ) : ℕ → List PP.Seed
  | 0 => PX.SB.seeds (F.Pr γ ω) (F.n γ) ω 0 L
  | j + 1 => seedList (F.Pr γ ω) (F.runAt γ ω L j).1 (F.runAt γ ω L j).2

/-- The log of the register step of machine stage `j` (the prefix's step of `SB.startReg` at
`j = 0`; `RP.regLogG` of step `j − 1` otherwise). -/
def logAt (γ : ℝ) (ω : Disorder) (L : ℕ) : ℕ → List PP.Event
  | 0 => (PP.strongRegLog (cfg F.par 0) (PX.SB.oracle (F.Pr γ ω) (F.n γ) ω 0 L) emptyReg).2
  | j + 1 => (regLogG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω))
      (F.runAt γ ω L j).1 (F.runAt γ ω L j).2).2

/-- The intervals raised at machine stage `j`. -/
def raisesAt (γ : ℝ) (ω : Disorder) (L : ℕ) (j : ℕ) : List PP.Iv :=
  (F.logAt γ ω L j).filterMap fun e => match e with
    | .raise C => some C
    | _ => none

end RuleFam

/-! ## The compiled machine state of a register -/

/-- A waiting object as a machine object (waiting, requirement `ν`). -/
def waitObj (w : PP.Wait) : CD.Object := ⟨w.iv.lo, w.iv.hi, w.iv.le, w.req, true⟩

/-- A core as a machine object (processed, requirement = tag). -/
def coreObj (P : PP.Core) : CD.Object := ⟨P.iv.lo, P.iv.hi, P.iv.le, P.tag, false⟩

/-- **The closed register as a machine state** (RS 2.4): roots = waiting objects and exposed cores,
cores = all cores. -/
def compile (R : PP.Reg) : CD.St :=
  ⟨(R.waiting.map waitObj ++ R.exposedCores.map coreObj).toFinset, (R.cores.map coreObj).toFinset⟩

theorem waitObj_mass (w : PP.Wait) : (waitObj w).mass = w.mass := rfl

theorem coreObj_mass (P : PP.Core) : (coreObj P).mass = P.mass := rfl

theorem waitObj_mem {R : PP.Reg} {w : PP.Wait} (h : w ∈ R.waiting) :
    waitObj w ∈ (compile R).roots := by
  simp only [compile, List.mem_toFinset, List.mem_append, List.mem_map]
  exact Or.inl ⟨w, h, rfl⟩

theorem coreObj_mem {R : PP.Reg} {P : PP.Core} (h : P ∈ R.cores) (he : R.hiddenB P = false) :
    coreObj P ∈ (compile R).roots := by
  simp only [compile, List.mem_toFinset, List.mem_append, List.mem_map]
  refine Or.inr ⟨P, ?_, rfl⟩
  simp only [PP.Reg.exposedCores, List.mem_filter, he, Bool.not_false, and_true]
  exact h

/-- The register step of the canonical run at step `j` is the step recorded by `logAt (j+1)`. -/
theorem runAt_succ_reg (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    (F.runAt γ ω L (j + 1)).2 = (regLogG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω))
      (F.runAt γ ω L j).1 (F.runAt γ ω L j).2).1 := rfl

/-- The start register is the register after the prefix's step recorded by `logAt 0`. -/
theorem runAt_zero_reg (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    (F.runAt γ ω L 0).2 =
      (PP.strongRegLog (cfg F.par 0) (PX.SB.oracle (F.Pr γ ω) (F.n γ) ω 0 L) emptyReg).1 := by
  unfold RuleFam.runAt runStW PX.SB.startReg
  rfl

end QPRun
