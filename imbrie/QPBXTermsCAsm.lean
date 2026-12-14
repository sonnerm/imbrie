import imbrie.QPBXTermsCRec
import imbrie.QPBXYFiber
import imbrie.QPBXFlowWO
import imbrie.QPBXM4C
import imbrie.QPBXAsmF3
import imbrie.QPBXYRule
import imbrie.QPBXAsm
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QUBxTree
import imbrie.QUY1Tree

/-! # QPBXTermsCAsm · the BX assembly over the connector-exposing expansion (TERMS-C, Y6)

Round QA (2026-12-08), package **TERMS-C**; design `handoff_TERMSC.md`, work order
`BX_workorder5_termsC.md`, log `QP_TERMSC_log.md`.

This file re-freezes the BX assembly of `QPBXAsm`/`QPBXWO3`/`QPBXY*`/`QPBXFlowWO` over the
connector-exposing labeled terms `CLEx` (`QPBXTermsC`), reading every term-level functional through
the shadow `toL` (rows, codes, `symW`, `wN`, `rowsAll`, `labHull`, `opsB`, `bitsB`). Nothing in
`LEx`, `flC`, `toTermC` changes, so FLOW-D's OPS-C / BITS-C and the term-level FIBER functionals are
reused verbatim.

* **§1 `LExpC`** (copy of `QPBXA`'s `LEx`-specific part): per actual shell a list of `CLEx` terms and
  a code; `toExpC` merges by code; **`bx_of_piecesC`** (proved).
* **§2 `YRuleC`** (cut, per-node keep over `CLEx`, pivots) and its expansion `toLExpC`
  (`labelingsC (stdPlanC cut) (texShellAtC …)`, code `toTermC … (toL τ)`); SUM (`sumBC_yrule`,
  from `A_eq_sum_ltermsC`, no hypothesis), PIV (`pivBC_yrule`), COUNT from FLOW and the proved
  CODE/WORD (`countBC_of_code`); **`bx_of_yruleC`**, **`bx_F3_of_piecesC`**.
* **§3 Y's rule over `CLEx`** (`YRuleYC`: `QPBXY.cutY` verbatim, `keepYC`/`pivYC` by choice among
  `SelOKC` selections); ROWS and DR from `SelStmtC` (`rows_dr_of_selC`); the budget is unconditional
  (`ers_budgetC`).
* **§4 FIBER's split** (STRUCT, KEPT, WEIGHT, FIBERSYM over `CLEx`, same shape as Y-D's);
  **`fiber_of_splitC`**, `fiber_F3_of_splitC` (proved).
* **§5 ROWS-ALL, DR-SEL** over `CLEx`; **`sel_of_splitC`** (REC-CC is proved: `hRecRowsCC`).
* **§6 FLOW**: `LabRunStmtC`, `OpsRunStmtC`, `BitsRunStmtC`; **`flowStmt_of_partsC`** (proved).
* **§7 TREE-LINK (Y8)**, frozen: `TL` (the exposed region of the root's `CEx` follows the root's
  actual tree `QUBxTree`, node by node, through connectors; creation notes carry their AT node's
  key; every exposed cut note sits at a weak-stop position of class `StopClass23` or is the
  principal note of a crowded colleague, cut). Witness `tl_witness`;
  content check `tl_noCut_crowd` (the cut-nothing rule fails `TL` at a crowded colleague).
* **§8 `bx_F3_C`**: the field `bx` of `Remaining3` from STRUCT, KEPT, WEIGHT, FIBERSYM, OPS-C,
  BITS-C, OPS-RUN, BITS-RUN, LAB-RUN, ROWS-ALL, DR-SEL and the flow constants
  `c_O = 2000`, `c_B = 10⁵`, `c_W = 1.5·10⁵`. MONO, REC, WORD, CODE, SUM, PIV, BUDGET are proved. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX QPRun QPBXM QPT2Cat QPT2Cover QPT2Code QPBXT

namespace QPBXTC

open CLEx

/-! ## 1. Labeled expansions over `CLEx` -/

variable {F : RuleFam} {γ : ℝ}

/-- **A connector-exposing labeled expansion of the actual run**: per actual shell, a list of
`CLEx` terms and a code. -/
structure LExpC (F : RuleFam) (γ : ℝ) where
  lt : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), List (CLEx L)
  code : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), CLEx L → Term

/-- **Theorem A (i) for the expansion.** -/
def SumBC (X : LExpC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
      Weak.A (F.Pr γ ω) (St F γ ω L j) i t = ((X.lt L ω j i t).map lEvalC).sum

section Merge
variable (X : LExpC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
  (t : ShellIx (St F γ ω L j).aIdx)

/-- The surviving (nonzero) terms. -/
def ltsC : List (CLEx L) := (X.lt L ω j i t).filter fun τ => decide (lEvalC τ ≠ 0)

/-- The distinct codes of the surviving terms. -/
def codesC : List Term := ((ltsC X L ω j i t).map (X.code L ω j i t)).dedup

/-- The fiber sum of a code. -/
def fiberC (T : Term) : Op L :=
  (((ltsC X L ω j i t).filter fun τ => decide (X.code L ω j i t τ = T)).map lEvalC).sum

/-- Dropping the zero terms keeps the sum. -/
theorem sum_filter_ne_zeroC (l : List (CLEx L)) :
    ((l.filter fun τ => decide (lEvalC τ ≠ 0)).map lEvalC).sum = (l.map lEvalC).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : lEvalC a = 0
    · rw [List.filter_cons_of_neg (by simp [h]), ih, List.map_cons, List.sum_cons, h, zero_add]
    · rw [List.filter_cons_of_pos (by simp [h]), List.map_cons, List.sum_cons, ih, List.map_cons,
        List.sum_cons]

theorem A_eq_sum_fiberC (hS : SumBC X) :
    Weak.A (F.Pr γ ω) (St F γ ω L j) i t = ((codesC X L ω j i t).map (fiberC X L ω j i t)).sum := by
  rw [hS L ω j i t, ← sum_filter_ne_zeroC, codesC]
  exact (QPBXA.sum_dedup_fiber (X.code L ω j i t) lEvalC (ltsC X L ω j i t)).symm

theorem mem_codesC {T : Term} (h : T ∈ codesC X L ω j i t) :
    ∃ τ ∈ ltsC X L ω j i t, X.code L ω j i t τ = T := by
  have := List.mem_dedup.mp h
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp this
  exact ⟨τ, hτ, rfl⟩

end Merge

/-- **The merged expansion** (uniform `W = ρ n`, erased list `ersMax`), as `QPBXA.toExp`. -/
def toExpC (X : LExpC F γ) (hS : SumBC X) (c : QPBX.Consts) : QPBX.Exp F γ where
  terms := fun L ω j i t =>
    (codesC X L ω j i t).filter fun T => decide (fiberC X L ω j i t T ≠ 0)
  op := fun L ω j i t => fiberC X L ω j i t
  expand := fun L ω j i t _ => by
    rw [A_eq_sum_fiberC X L ω j i t hS]
    convert (QPBXA.sum_filter_ne_zero' (fiberC X L ω j i t) (codesC X L ω j i t)).symm
  surv := fun L ω j i t _ T hT => by
    have := (List.mem_filter.mp hT).2
    simpa using this
  wstop := fun L ω j i _ _ => c.ρ * grade F γ ω L j i
  erased := fun L ω j i _ _ => QPBXA.ersMax c (grade F γ ω L j i)

theorem mem_toExpC {X : LExpC F γ} {hS : SumBC X} {c : QPBX.Consts} {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {T : Term}
    (hT : T ∈ (toExpC X hS c).terms L ω j i t) : T ∈ codesC X L ω j i t :=
  (List.mem_filter.mp hT).1

theorem termBound_toExpC (X : LExpC F γ) (hS : SumBC X) (c : QPBX.Consts) (L : ℕ) (ω : Disorder)
    (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (T : Term) :
    QPBX.termBound (toExpC X hS c) c L ω j i t T =
      QPBXA.ubound c L ω j i t * QPBX.keptFac F γ L ω j i T :=
  rfl

/-- **WEIGHT (fiber form).** -/
def FiberBC (X : LExpC F γ) (c : QPBX.Consts) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ T ∈ codesC X L ω j i t,
      ‖fiberC X L ω j i t T‖ ≤ QPBXA.ubound c L ω j i t * QPBX.keptFac F γ L ω j i T

/-- **COUNT.** -/
def CountBC (X : LExpC F γ) (c : QPBX.Consts) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ((codesC X L ω j i t).length : ℝ) ≤ Real.exp (c.Cbx * grade F γ ω L j i)

/-- Per surviving term, a property of its code. -/
def PerTermC (X : LExpC F γ) (P : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), Term → Prop) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ ltsC X L ω j i t,
      P L ω j i t (X.code L ω j i t τ)

def RowsBC (X : LExpC F γ) : Prop :=
  PerTermC X fun L ω j i _ T => ∀ r ∈ QPBX.keptRows F γ L ω j i T, QPRLT2.RowOK F γ L ω j i r

def PivBC (T2 : T2Par) (X : LExpC F γ) : Prop :=
  PerTermC X fun L ω j i _ T =>
    ∀ b ∈ (toClass (QPBX.recSt F γ L ω j i T)).piv,
      ∀ q ∈ I1OpRun.birthsAt (toClass (QPBX.recSt F γ L ω j i T)).hist b.k, q.2.1 = b.B →
        QPRLT2.locBox T2 F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i))
          (toClass (QPBX.recSt F γ L ω j i T)) ω b.k q ⊆ Qu (key F γ ω L j i)

def DRBC (T2 : T2Par) (X : LExpC F γ) : Prop :=
  PerTermC X fun L ω j i _ T =>
    QPDR.KeptRowsDR T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
      (toClass (QPBX.recSt F γ L ω j i T))

def FlowBC (X : LExpC F γ) (c : QPBX.Consts) : Prop :=
  PerTermC X fun L ω j i _ T =>
    ((compile T.flow).length : ℝ) ≤ c.cO * grade F γ ω L j i ∧
    (((compile T.flow).map fbits).sum : ℝ) ≤ c.cB * grade F γ ω L j i ∧
    (((compile T.flow).map wlen).sum : ℝ) ≤ c.cW * grade F γ ω L j i

section Asm
variable {X : LExpC F γ} {hS : SumBC X} {c : QPBX.Consts}

theorem perTerm_toExpC {P : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), Term → Prop} (h : PerTermC X P) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ T ∈ (toExpC X hS c).terms L ω j i t, P L ω j i t T := by
  intro L ω j i t hf T hT
  obtain ⟨τ, hτ, rfl⟩ := mem_codesC X L ω j i t (mem_toExpC hT)
  exact h L ω j i t hf τ hτ

/-- **`Spec` from the pieces** (as `QPBXA.spec_of_pieces`). -/
theorem spec_of_piecesC {T2 : T2Par} (hS : SumBC X) (hW : FiberBC X c) (hC : CountBC X c)
    (hR : RowsBC X) (hP : PivBC T2 X) (hD : DRBC T2 X) (hF : FlowBC X c) (hCE : 0 ≤ c.CE)
    (hV : 0 ≤ c.V) : QPBX.Spec T2 (toExpC X hS c) c where
  count := fun L ω j i t hf =>
    le_trans (by exact_mod_cast List.length_filter_le _ _) (hC L ω j i t hf)
  weight := fun L ω j i t hf T hT => by
    rw [termBound_toExpC]
    exact hW L ω j i t hf T (mem_toExpC hT)
  wstop_le := fun _ _ _ _ _ _ _ _ => le_rfl
  erased_sum := fun L ω j i t _ _ _ => by
    have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
    have h1 := QPBXA.ersMax_sum_le c (grade F γ ω L j i)
    have h2 : ((⌊c.CE * grade F γ ω L j i⌋₊ : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i :=
      Nat.floor_le (mul_nonneg hCE hn)
    exact le_trans (by exact_mod_cast h1) h2
  erased_len := fun L ω j i t _ _ _ => by
    have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
    show ((QPBXA.ersMax c (grade F γ ω L j i)).length : ℝ) ≤ _
    rw [QPBXA.ersMax_length]
    exact Nat.floor_le (mul_nonneg hV hn)
  rows_ok := perTerm_toExpC (hS := hS) hR
  piv_ok := perTerm_toExpC (hS := hS) hP
  kept_dr := perTerm_toExpC (hS := hS) hD
  flow_ops := fun L ω j i t hf T hT => (perTerm_toExpC (hS := hS) hF L ω j i t hf T hT).1
  flow_bits := fun L ω j i t hf T hT => (perTerm_toExpC (hS := hS) hF L ω j i t hf T hT).2.1
  flow_win := fun L ω j i t hf T hT => (perTerm_toExpC (hS := hS) hF L ω j i t hf T hT).2.2

/-- **`BXTheorem` from the pieces**, over `CLEx`. -/
theorem bx_of_piecesC {T2 : T2Par} (hS : SumBC X) (hW : FiberBC X c) (hC : CountBC X c)
    (hR : RowsBC X) (hP : PivBC T2 X) (hD : DRBC T2 X) (hF : FlowBC X c) (hCE : 0 ≤ c.CE)
    (hV : 0 ≤ c.V) : QPBX.BXTheorem T2 F γ c :=
  ⟨toExpC X hS c, spec_of_piecesC hS hW hC hR hP hD hF hCE hV⟩

end Asm

/-! ## 2. Rules over `CLEx` and their expansion -/

/-- **A Y rule over `CLEx`**: cut, per-term per-node keep (reads the tag only), pivots. -/
structure YRuleC (F : RuleFam) (γ : ℝ) where
  cut : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), Note L → Bool
  keep : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), CLEx L → SInfo L → Bool
  piv : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), PX.FH.BirthRec → Bool

/-- The pivot rule of a shell: the rule's selection restricted to `BoxOK` births. -/
def pivRC (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (b : PX.FH.BirthRec) : Bool :=
  Y.piv L ω j i t b && decide (QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b)

/-- **The connector-exposing expansion of a rule**: the labelings of the connector-exposing root
under the canonical plan, coded by the canonical encoder of the shadow. -/
def toLExpC (Y : YRuleC F γ) : LExpC F γ where
  lt := fun L ω j i t => labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t)
  code := fun L ω j i t τ =>
    QPBXW3.toTermC (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
      (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)

/-- **SUM (proved, no hypothesis).** -/
theorem sumBC_yrule (Y : YRuleC F γ) : SumBC (toLExpC Y) :=
  fun _ ω j i t => A_eq_sum_ltermsC _ F γ ω j i t

/-- **PIV (proved).** -/
theorem pivBC_yrule (T2 : T2Par) (Y : YRuleC F γ) : PivBC T2 (toLExpC Y) := by
  intro L ω j i t _ τ _ b hb q hq hqB
  have hb' : b ∈ (locHist F γ L ω j (key F γ ω L j i)).filter (pivRC Y L ω j i t) := by
    have h := QUBxRowsRef.recSt_piv F γ L ω j i ((toLExpC Y).code L ω j i t τ)
    change b ∈ (QPBX.recSt F γ L ω j i _).piv at hb
    rw [h] at hb
    exact hb
  have hok : QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b := by
    have := (List.mem_filter.mp hb').2
    simp only [pivRC, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hq' : q ∈ I1OpRun.birthsAt (locHist F γ L ω j (key F γ ω L j i)) b.k := by
    have := QUBxRowsRef.recSt_hist F γ L ω j i ((toLExpC Y).code L ω j i t τ)
    change q ∈ I1OpRun.birthsAt (QPBX.recSt F γ L ω j i _).hist b.k at hq
    rw [this] at hq
    exact hq
  rw [QUBxRowsRef.locBox_eq]
  exact hok q hq' hqB

/-- **COUNT from FLOW and CODE** (as `QPBXW3.countB_of_code`). -/
theorem countBC_of_code {X : LExpC F γ} {c : QPBX.Consts} (hcode : QPBXW3.CodeCountStmt)
    (hF : FlowBC X c)
    (hpiv : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), ∃ pv, ∀ τ, (X.code L ω j i t τ).piv = pv)
    (hword : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L), QPBXW3.WordFlow (X.code L ω j i t τ).flow)
    (hn : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → 1 ≤ grade F γ ω L j i)
    (hc0 : 0 ≤ c.cO ∧ 0 ≤ c.cB ∧ 0 ≤ c.cW)
    (hc : (20 * c.cO + 2 * c.cB + 3 * c.cW + 1) * Real.log 2 ≤ c.Cbx) :
    CountBC X c := by
  intro L ω j i t hf
  obtain ⟨pv, hpv⟩ := hpiv L ω j i t
  set n := grade F γ ω L j i with hndef
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn L ω j i t hf
  have hn0 : (0 : ℝ) ≤ n := by linarith
  set a := ⌊c.cO * n⌋₊
  set b := ⌊c.cB * n⌋₊
  set w := ⌊c.cW * n⌋₊
  have hlen := hcode (codesC X L ω j i t) pv a b w (List.nodup_dedup _) (by
    intro T hT
    obtain ⟨τ, hτ, rfl⟩ := mem_codesC X L ω j i t hT
    obtain ⟨h1, h2, h3⟩ := hF L ω j i t hf τ hτ
    exact ⟨hpv τ, hword L ω j i t τ, Nat.le_floor h1, Nat.le_floor h2, Nat.le_floor h3⟩)
  have ha : (a : ℝ) ≤ c.cO * n := Nat.floor_le (mul_nonneg hc0.1 hn0)
  have hb : (b : ℝ) ≤ c.cB * n := Nat.floor_le (mul_nonneg hc0.2.1 hn0)
  have hw : (w : ℝ) ≤ c.cW * n := Nat.floor_le (mul_nonneg hc0.2.2 hn0)
  have hN : ((20 * a + 2 * b + 3 * w + 1 : ℕ) : ℝ) ≤ (20 * c.cO + 2 * c.cB + 3 * c.cW + 1) * n := by
    push_cast; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc ((codesC X L ω j i t).length : ℝ)
      ≤ ((2 ^ (20 * a + 2 * b + 3 * w + 1) : ℕ) : ℝ) := by exact_mod_cast hlen
    _ = Real.exp (((20 * a + 2 * b + 3 * w + 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        ring_nf
    _ ≤ Real.exp (c.Cbx * n) := by
        apply Real.exp_le_exp.mpr
        calc ((20 * a + 2 * b + 3 * w + 1 : ℕ) : ℝ) * Real.log 2
            ≤ (20 * c.cO + 2 * c.cB + 3 * c.cW + 1) * n * Real.log 2 :=
              mul_le_mul_of_nonneg_right hN hl2.le
          _ = (20 * c.cO + 2 * c.cB + 3 * c.cW + 1) * Real.log 2 * n := by ring
          _ ≤ c.Cbx * n := mul_le_mul_of_nonneg_right hc hn0

/-- FIBER at a rule over `CLEx`. -/
def FiberStmtC (Y : YRuleC F γ) (c : QPBX.Consts) : Prop := FiberBC (toLExpC Y) c
/-- FLOW at a rule over `CLEx`. -/
def FlowStmtC (Y : YRuleC F γ) (c : QPBX.Consts) : Prop := FlowBC (toLExpC Y) c
/-- ROWS at a rule over `CLEx`. -/
def RowsStmtC (Y : YRuleC F γ) : Prop := RowsBC (toLExpC Y)
/-- DR-LINK at a rule over `CLEx`. -/
def DRStmtC (T2 : T2Par) (Y : YRuleC F γ) : Prop := DRBC T2 (toLExpC Y)

/-- **ASM at a rule over `CLEx`**: MONO/SUM, CODE, WORD and PIV are proved. -/
theorem bx_of_yruleC {T2 : T2Par} {c : QPBX.Consts} (Y : YRuleC F γ) (hW : FiberStmtC Y c)
    (hF : FlowStmtC Y c) (hR : RowsStmtC Y) (hD : DRStmtC T2 Y)
    (hn : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → 1 ≤ grade F γ ω L j i)
    (hc0 : 0 ≤ c.cO ∧ 0 ≤ c.cB ∧ 0 ≤ c.cW)
    (hc : (20 * c.cO + 2 * c.cB + 3 * c.cW + 1) * Real.log 2 ≤ c.Cbx)
    (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) : QPBX.BXTheorem T2 F γ c :=
  bx_of_piecesC (sumBC_yrule Y) hW
    (countBC_of_code QPBXM4C.hCodeCount hF (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
      (fun L _ _ _ _ τ => hWordFlowCC L _ _ _ _ _ τ) hn hc0 hc)
    hR (pivBC_yrule T2 Y) hD hF hCE hV

section F3Pieces
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **The field `bx` of `Remaining3` from the frozen pieces over `CLEx`.** -/
theorem bx_F3_of_piecesC (Y : ∀ γ : ℝ, YRuleC (QXFinal3.F3 P q) γ)
    (hW : ∀ γ, (QXFinal3.F3 P q).InRange γ → FiberStmtC (Y γ) (QXFinal3.cBX q))
    (hF : ∀ γ, (QXFinal3.F3 P q).InRange γ → FlowStmtC (Y γ) (QXFinal3.cBX q))
    (hR : ∀ γ, (QXFinal3.F3 P q).InRange γ → RowsStmtC (Y γ))
    (hD : ∀ γ, (QXFinal3.F3 P q).InRange γ → DRStmtC (QXFinal3.T3 P q) (Y γ))
    (hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW)
    (hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) := by
  intro γ hγ
  refine bx_of_yruleC (Y γ) (hW γ hγ) (hF γ hγ) (hR γ hγ) (hD γ hγ)
    (QPBXW3.grade_one_F3 hγ) hc0 hc ?_ ?_
  · show (0 : ℝ) ≤ QPConstEx.CET2
    norm_num [QPConstEx.CET2]
  · show (0 : ℝ) ≤ QPConstEx.VT2
    norm_num [QPConstEx.VT2]

end F3Pieces

/-! ## 3. Y's rule over `CLEx` -/

section Sel
variable (F : RuleFam) (γ θ : ℝ) (T2 : T2Par) (c : QPBX.Consts)

/-- The code of a term under a per-node selection and a pivot selection. -/
def codeOfC (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : CLEx L) : Term :=
  QPBXY.codeOf F γ L ω j i pv keep (toL τ)

/-- The erased grades of a term under a per-node selection. -/
def ersOfC (L : ℕ) (ω : Disorder) (keep : SInfo L → Bool) (τ : CLEx L) : List ℕ :=
  QPBXY.ersOf F γ L ω keep (toL τ)

/-- **An admissible selection for one term** (as `QPBXY.SelOK`). -/
structure SelOKC (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (pv : PX.FH.BirthRec → Bool) (τ : CLEx L) (keep : SInfo L → Bool) : Prop where
  sum_le : (((ersOfC F γ L ω keep τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i
  len_le : ((ersOfC F γ L ω keep τ).length : ℝ) ≤ c.V * grade F γ ω L j i
  rows : ∀ r ∈ QPBX.keptRows F γ L ω j i (codeOfC F γ L ω j i pv keep τ),
    QPRLT2.RowOK F γ L ω j i r
  dr : QPDR.KeptRowsDR T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
    (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

/-- The terms of Y's cut at a shell, connectors exposed. -/
def ltYC (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : List (CLEx L) :=
  labelingsC (stdPlanC (QPBXY.cutY F γ θ L ω j i t)) (texShellAtC F γ ω L j i t)

def PivGoodC (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (pv : PX.FH.BirthRec → Bool) : Prop :=
  CapFail F γ L ω j i t → ∀ τ ∈ ltYC F γ θ L ω j i t, lEvalC τ ≠ 0 →
    ∃ keep, SelOKC F γ T2 c L ω j i pv τ keep

/-- Y's pivot selection over `CLEx` (fallback: every birth). -/
def pivYC (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : PX.FH.BirthRec → Bool :=
  if h : ∃ pv, PivGoodC F γ θ T2 c L ω j i t pv then Classical.choose h else fun _ => true

/-- Y's kept/erased status over `CLEx` (fallback: keep every row). -/
def keepYC (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : SInfo L → Bool :=
  if h : ∃ keep, SelOKC F γ T2 c L ω j i (pivYC F γ θ T2 c L ω j i t) τ keep then
    Classical.choose h
  else fun _ => true

/-- **Y's rule over `CLEx`** (cut `QPBXY.cutY` verbatim). -/
def YRuleYC : YRuleC F γ where
  cut := QPBXY.cutY F γ θ
  keep := keepYC F γ θ T2 c
  piv := pivYC F γ θ T2 c

/-- The existence statement behind ROWS and DR. -/
def SelStmtC : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv, PivGoodC F γ θ T2 c L ω j i t pv

theorem selOK_of_selC (h : SelStmtC F γ θ T2 c) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC (YRuleYC F γ θ T2 c)) L ω j i t) :
    SelOKC F γ T2 c L ω j i (pivYC F γ θ T2 c L ω j i t) τ (keepYC F γ θ T2 c L ω j i t τ) := by
  have hm := List.mem_filter.mp hτ
  have hne : lEvalC τ ≠ 0 := by simpa using hm.2
  have hex : ∃ pv, PivGoodC F γ θ T2 c L ω j i t pv := h L ω j i t
  have hp : PivGoodC F γ θ T2 c L ω j i t (pivYC F γ θ T2 c L ω j i t) := by
    unfold pivYC
    split_ifs
    exact Classical.choose_spec hex
  have hk : ∃ keep, SelOKC F γ T2 c L ω j i (pivYC F γ θ T2 c L ω j i t) τ keep :=
    hp hf τ hm.1 hne
  unfold keepYC
  split_ifs
  exact Classical.choose_spec hk

/-- **ROWS and DR at Y's rule over `CLEx` from `SelStmtC`.** -/
theorem rows_dr_of_selC (h : SelStmtC F γ θ T2 c) :
    RowsStmtC (YRuleYC F γ θ T2 c) ∧ DRStmtC T2 (YRuleYC F γ θ T2 c) :=
  ⟨fun _ _ _ _ _ hf _ hτ => (selOK_of_selC F γ θ T2 c h hf hτ).rows,
    fun _ _ _ _ _ hf _ hτ => (selOK_of_selC F γ θ T2 c h hf hτ).dr⟩

/-- **The erased budget of Y's selection over `CLEx`, for every term** (chosen or fallback). -/
theorem ers_budgetC (hCE : 0 ≤ c.CE) (hV : 0 ≤ c.V) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) :
    (((ersOfC F γ L ω (keepYC F γ θ T2 c L ω j i t τ) τ).sum : ℕ) : ℝ) ≤
        c.CE * grade F γ ω L j i ∧
      ((ersOfC F γ L ω (keepYC F γ θ T2 c L ω j i t τ) τ).length : ℝ) ≤
        c.V * grade F γ ω L j i := by
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  unfold keepYC
  split_ifs with hk
  · exact ⟨(Classical.choose_spec hk).sum_le, (Classical.choose_spec hk).len_le⟩
  · show (((QPBXY.ersOf F γ L ω (fun _ => true) (toL τ)).sum : ℕ) : ℝ) ≤ _ ∧
      ((QPBXY.ersOf F γ L ω (fun _ => true) (toL τ)).length : ℝ) ≤ _
    rw [QPBXY.ersOf_true]
    simp only [List.sum_nil, Nat.cast_zero, List.length_nil]
    exact ⟨mul_nonneg hCE hn, mul_nonneg hV hn⟩

end Sel

section YF3
variable (P : DisorderLaw) (q : QXFinal3.Par)

/-- **Y's rule over `CLEx` at `F3`**: stops at `θ = 2/3`, DR parameters `T3 P q`, constants `cBX q`. -/
def YRuleF3C (γ : ℝ) : YRuleC (QXFinal3.F3 P q) γ :=
  YRuleYC (QXFinal3.F3 P q) γ (2 / 3) (QXFinal3.T3 P q) (QXFinal3.cBX q)

end YF3

/-! ## 4. FIBER's split over `CLEx` -/

section Pieces

/-- The erased grades of a term under a rule's selection. -/
def ersYC (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : List ℕ :=
  erasedOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ) (toL τ)

/-- **STRUCT** (mechanical): `‖lEvalC τ‖ ≤ wN K (toL τ) · rowsAll (toL τ)`. At a carrier word,
`wN` has `2^n · Π wN(conn)` and the old shell node `|c| K`; `K` absorbs `|numV| ≤ Σ|s|·2‖·‖ ≤ 8‖·‖`
per connector against `2^n` (KerLoc: the windows `wd l r ⊆ σ.S`, so after the principal label each
numerator is one scalar per block). -/
def StructStmtC (Y : YRuleC F γ) (K : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
        ‖lEvalC τ‖ ≤ QPBXY.wN K (toL τ) * QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ)

/-- **KEPT** (mechanical; REC-CC is proved): rows at most kept factor times erased factor. -/
def KeptStmtC (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
        QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) ≤
          QPBX.keptFac F γ L ω j i ((toLExpC Y).code L ω j i t τ) * QPBXY.eFac F γ (ersYC Y L ω j i t τ)

/-- **WEIGHT** (Theorem B, (1.1), (3.1), §10) at the connector-exposing terms: the interior
connectors are expanded (their stops are cut notes of the root's tree, `TL`), only the root's outer
connectors are opaque old subtrees, paid by `M_t`. -/
def WeightStmtC (Y : YRuleC F γ) (K Cw ρw : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
        QPBXY.wN K (toL τ) ≤ QPBXY.symW (toL τ) * Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
          Real.exp (Cw * grade F γ ω L j i) *
          (F.P γ).ε ^ ((grade F γ ω L j i : ℝ) - ρw * grade F γ ω L j i)

/-- **FIBERSYM** (mechanical): the symmetry weights of one fiber sum to at most `1`. -/
def FiberSymStmtC (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ T ∈ codesC (toLExpC Y) L ω j i t,
        (((ltsC (toLExpC Y) L ω j i t).filter
          fun τ => decide ((toLExpC Y).code L ω j i t τ = T)).map fun τ => QPBXY.symW (toL τ)).sum ≤ 1

/-- The erased budget of a rule over `CLEx`. -/
def BudgetStmtC (Y : YRuleC F γ) (c : QPBX.Consts) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L),
      (((ersYC Y L ω j i t τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i ∧
        ((ersYC Y L ω j i t τ).length : ℝ) ≤ c.V * grade F γ ω L j i

end Pieces

/-- **FIBER from its split, over `CLEx`.** -/
theorem fiber_of_splitC {Y : YRuleC F γ} {c : QPBX.Consts} {K Cw ρw : ℝ} (hK0 : 0 ≤ K)
    (hS : StructStmtC Y K) (hK : KeptStmtC Y) (hW : WeightStmtC Y K Cw ρw) (hF : FiberSymStmtC Y)
    (hB : BudgetStmtC Y c) (hCw : Cw ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) : FiberStmtC Y c := by
  intro L ω j i t hf T hT
  set X := toLExpC Y
  set n := grade F γ ω L j i with hn
  set U := QPBXA.ubound (F := F) (γ := γ) c L ω j i t
  set kf := QPBX.keptFac F γ L ω j i T
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hkf : 0 ≤ kf := QPBXY.keptFac_nonneg F γ L ω j i T
  set fl := (ltsC X L ω j i t).filter fun τ => decide (X.code L ω j i t τ = T)
  have hper : ∀ τ ∈ fl, ‖lEvalC τ‖ ≤ QPBXY.symW (toL τ) * (U * kf) := by
    intro τ hτ
    obtain ⟨hτl, hτc⟩ := List.mem_filter.mp hτ
    have hcode : X.code L ω j i t τ = T := by simpa using hτc
    set eF := QPBXY.eFac F γ (ersYC Y L ω j i t τ)
    have heF : 0 ≤ eF := QPBXY.eFac_nonneg hε0 hτ0 _
    have h1 := hS L ω j i t hf τ hτl
    have h2 := hK L ω j i t hf τ hτl
    rw [hcode] at h2
    have h3 := hW L ω j i t hf τ hτl
    have hwN := QPBXY.wN_nonneg hK0 (toL τ)
    have hsym := QPBXY.symW_pos (toL τ)
    have hexp := Real.exp_pos (Cw * n)
    have hεp := Real.rpow_pos_of_pos hε0 ((n : ℝ) - ρw * n)
    have hM : 0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t := by
      by_contra hneg
      push Not at hneg
      have : QPBXY.symW (toL τ) * Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (Cw * n) *
          (F.P γ).ε ^ ((n : ℝ) - ρw * n) < 0 := by
        have := mul_neg_of_pos_of_neg hsym hneg
        have := mul_neg_of_neg_of_pos this hexp
        exact mul_neg_of_neg_of_pos this hεp
      linarith
    have hub := QPBXA.perTerm_le_ubound (F := F) (γ := γ) c (L := L) (ω := ω) (j := j) (i := i)
      (t := t) hε0 hε1 hτ0 hτ1 hκ hM (ρw * n) (ersYC Y L ω j i t τ)
      (mul_le_mul_of_nonneg_right hρ hn0) (hB L ω j i t τ).1 (hB L ω j i t τ).2
    have hexp' : Real.exp (Cw * n) ≤ Real.exp (c.Cbx * n) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCw hn0)
    calc ‖lEvalC τ‖
        ≤ QPBXY.wN K (toL τ) * QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) := h1
      _ ≤ QPBXY.wN K (toL τ) * (kf * eF) := mul_le_mul_of_nonneg_left h2 hwN
      _ ≤ (QPBXY.symW (toL τ) * Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (Cw * n) *
            (F.P γ).ε ^ ((n : ℝ) - ρw * n)) * (kf * eF) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg hkf heF)
      _ = QPBXY.symW (toL τ) * ((Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (Cw * n) *
            (F.P γ).ε ^ ((n : ℝ) - ρw * n) * eF) * kf) := by ring
      _ ≤ QPBXY.symW (toL τ) * ((Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (c.Cbx * n) *
            (F.P γ).ε ^ ((n : ℝ) - ρw * n) * eF) * kf) := by
          gcongr
      _ ≤ QPBXY.symW (toL τ) * (U * kf) := by
          gcongr
          exact hub
  have hsum : ((fl.map fun τ => ‖lEvalC τ‖)).sum ≤
      (fl.map fun τ => QPBXY.symW (toL τ) * (U * kf)).sum :=
    List.sum_le_sum fun τ hτ => hper τ hτ
  have hU : 0 ≤ U * kf := by
    obtain ⟨τ, hτ, hcode⟩ := mem_codesC X L ω j i t hT
    have hτf : τ ∈ fl := List.mem_filter.mpr ⟨hτ, by simpa using hcode⟩
    have h := (norm_nonneg _).trans (hper τ hτf)
    by_contra hc
    push Not at hc
    have := mul_neg_of_pos_of_neg (QPBXY.symW_pos (toL τ)) hc
    linarith
  have hfac : (fl.map fun τ => QPBXY.symW (toL τ) * (U * kf)).sum =
      (fl.map fun τ => QPBXY.symW (toL τ)).sum * (U * kf) := by
    rw [List.sum_map_mul_right]
  calc ‖fiberC X L ω j i t T‖
      = ‖(fl.map lEvalC).sum‖ := rfl
    _ ≤ (fl.map fun τ => ‖lEvalC τ‖).sum := by
        have := QPBXY.norm_list_sum_le (fl.map lEvalC)
        simpa [List.map_map, Function.comp_def] using this
    _ ≤ (fl.map fun τ => QPBXY.symW (toL τ)).sum * (U * kf) := hsum.trans_eq hfac
    _ ≤ 1 * (U * kf) := mul_le_mul_of_nonneg_right (hF L ω j i t hf T hT) hU
    _ = U * kf := one_mul _

/-- **The budget piece holds for `YRuleYC`.** -/
theorem budget_YRuleYC (F : RuleFam) (γ θ : ℝ) (T2 : T2Par) (c : QPBX.Consts) (hCE : 0 ≤ c.CE)
    (hV : 0 ≤ c.V) : BudgetStmtC (YRuleYC F γ θ T2 c) c :=
  fun L ω j i t τ => ers_budgetC F γ θ T2 c hCE hV L ω j i t τ

section FiberF3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **FIBER at `F3` over `CLEx` from STRUCT, KEPT, WEIGHT and FIBERSYM** (budget proved). -/
theorem fiber_F3_of_splitC {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {K Cw ρw : ℝ}
    (hK0 : 0 ≤ K) (hS : StructStmtC (YRuleF3C P q γ) K) (hK : KeptStmtC (YRuleF3C P q γ))
    (hW : WeightStmtC (YRuleF3C P q γ) K Cw ρw) (hF : FiberSymStmtC (YRuleF3C P q γ))
    (hCw : Cw ≤ QPConstEx.CT2 / 2) (hρ : ρw ≤ QPConstEx.ρT2) :
    FiberStmtC (YRuleF3C P q γ) (QXFinal3.cBX q) := by
  have hε := QXFinal.eps_X hγ
  refine fiber_of_splitC hK0 hS hK hW hF
    (budget_YRuleYC _ _ _ _ _ (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2])
      (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2])) hCw hρ hε.1 hε.2 ?_ ?_ ?_
  · exact QPConstEx.τT_pos _
  · exact QPConstEx.τT_le_one _
  · exact QPConstEx.κT_pos.le

end FiberF3

/-! ## 5. ROWS-ALL and DR-SEL over `CLEx` -/

section Split
variable (F : RuleFam) (γ θ : ℝ) (T2 : T2Par) (c : QPBX.Consts)

/-- **ROWS-ALL**: every row of every exposed kernel node (root, colleagues, shells inside exposed
connectors) is `RowOK`. -/
def RowsAllStmtC : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYC F γ θ L ω j i t,
        ∀ p ∈ shellRows (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ),
          ∀ r ∈ p.2, QPRLT2.RowOK F γ L ω j i r

/-- **DR-SEL**: selections with the budget and DR's certificate. -/
def DRSelStmtC : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), ∃ pv : PX.FH.BirthRec → Bool,
      CapFail F γ L ω j i t → ∀ τ ∈ ltYC F γ θ L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          (((ersOfC F γ L ω keep τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i ∧
          ((ersOfC F γ L ω keep τ).length : ℝ) ≤ c.V * grade F γ ω L j i ∧
          QPDR.KeptRowsDR T2 F γ L (key F γ ω L j i) (grade F γ ω L j i)
            (toClass (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i pv keep τ)))

/-- The kept rows of any selection are `RowOK`, from ROWS-ALL and REC-CC (proved). -/
theorem rowOK_of_allC (hA : RowsAllStmtC F γ θ) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) {τ : CLEx L} (hτ : τ ∈ ltYC F γ θ L ω j i t)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) :
    ∀ r ∈ QPBX.keptRows F γ L ω j i (codeOfC F γ L ω j i pv keep τ),
      QPRLT2.RowOK F γ L ω j i r := by
  intro r hr
  have hp := hRecRowsCC F γ L ω j i t (QPBXY.cutY F γ θ L ω j i t) (fun σ _ => keep σ)
    (QPBXY.pivOf F γ L ω j i pv) τ hτ
  have hr' : r ∈ keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => keep σ) (toL τ) :=
    hp.subset hr
  obtain ⟨p, hp1, hp2⟩ := List.mem_flatMap.mp hr'
  exact hA L ω j i t hf τ hτ p hp1 r (List.mem_of_mem_filter hp2)

/-- **`SelStmtC` from ROWS-ALL and DR-SEL** (REC-CC proved). -/
theorem sel_of_splitC (hA : RowsAllStmtC F γ θ) (hD : DRSelStmtC F γ θ T2 c) :
    SelStmtC F γ θ T2 c := by
  intro L ω j i t
  obtain ⟨pv, hpv⟩ := hD L ω j i t
  refine ⟨pv, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, h1, h2, h3⟩ := hpv hf τ hτ hne
  exact ⟨keep, ⟨h1, h2, rowOK_of_allC F γ θ hA hf hτ pv keep, h3⟩⟩

end Split

/-! ## 6. FLOW over `CLEx` -/

section Flow

/-- **LAB-RUN** at a rule over `CLEx`: the label mass of the shadow is `≤ K_w n`. (Labeled slots:
the root principal slot and the principal slots of the exposed colleague shells, including those
inside exposed connectors; they sit at pairwise incomparable positions of the root's tree, so
`Σ p_t ≤ n`; see `BX_workorder5_termsC.md` §4.) -/
def LabRunStmtC (Y : YRuleC F γ) (Kw : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpC Y) L ω j i t, (QPBXFlow.labHull (toL τ) : ℝ) ≤ Kw * grade F γ ω L j i

/-- **OPS-RUN** at a rule over `CLEx`. -/
def OpsRunStmtC (Y : YRuleC F γ) (Ko : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
        ((4 + QPBXFlow.opsB (toL τ) : ℕ) : ℝ) ≤ Ko * grade F γ ω L j i

/-- **BITS-RUN** at a rule over `CLEx`. -/
def BitsRunStmtC (Y : YRuleC F γ) (Kb : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
        (QPBXFlow.bitsB (toL τ) (CD.lo (key F γ ω L j i) + 1) : ℝ) ≤ Kb * grade F γ ω L j i

/-- **FLOW from the parts, over `CLEx`** (OPS-C, BITS-C at the shadows; WIN-C proved). -/
theorem flowStmt_of_partsC {Y : YRuleC F γ} {c : QPBX.Consts} {Ko Kb Kw : ℝ}
    (hO : QPBXFlow.OpsCStmt) (hB : QPBXFlow.BitsCStmt) (hOR : OpsRunStmtC Y Ko)
    (hBR : BitsRunStmtC Y Kb) (hLR : LabRunStmtC Y Kw) (hKo : Ko ≤ c.cO) (hKb : Kb ≤ c.cB)
    (hKw : 2 * Kw ≤ c.cW) : FlowStmtC Y c := by
  intro L ω j i t hf τ hτ
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hO L (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h2 := hOR L ω j i t hf τ hτ
    have h1' : ((QPT2Code.compile ((toLExpC Y).code L ω j i t τ).flow).length : ℝ) ≤
        ((4 + QPBXFlow.opsB (toL τ) : ℕ) : ℝ) := by exact_mod_cast h1
    exact h1'.trans (h2.trans (mul_le_mul_of_nonneg_right hKo hn))
  · have h1 := hB L (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h2 := hBR L ω j i t hf τ hτ
    have h1' : ((((QPT2Code.compile ((toLExpC Y).code L ω j i t τ).flow).map fbits).sum : ℕ) : ℝ) ≤
        (QPBXFlow.bitsB (toL τ) (CD.lo (key F γ ω L j i) + 1) : ℝ) := by exact_mod_cast h1
    exact h1'.trans (h2.trans (mul_le_mul_of_nonneg_right hKb hn))
  · have h1 := QPBXFlow.win_toTermC_le (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => Y.keep L ω j i t τ σ) (CD.lo (key F γ ω L j i) + 1) (pivRC Y L ω j i t) (toL τ)
    have h2 := hLR L ω j i t hf τ hτ
    have h1' : ((((QPT2Code.compile ((toLExpC Y).code L ω j i t τ).flow).map wlen).sum : ℕ) : ℝ) ≤
        2 * (QPBXFlow.labHull (toL τ) : ℝ) := by exact_mod_cast h1
    have h3 : 2 * (QPBXFlow.labHull (toL τ) : ℝ) ≤ (2 * Kw) * grade F γ ω L j i := by linarith
    exact h1'.trans (h3.trans (mul_le_mul_of_nonneg_right hKw hn))

end Flow

/-! ## 7. TREE-LINK (Y8), frozen -/

section TreeLink
open QUBxTree QUY1Tree

/-- A word node of a connector-exposing expression. -/
def IsWordC {L : ℕ} : CEx L → Prop
  | .word .. => True
  | _ => False

mutual
/-- **The exposed region of a `CEx` follows an actual tree `t`** from the position `p` on (the
cut `cut`, the stop class `Cls` of positions):
* notes, conjugations are transparent; an uncut **creation note** (a note directly over a word)
  carries the key of its AT node (`atKey = noteKey`: clock, mass = grade, creation booking);
* a **cut note** sits at a position of class `Cls` (its subtree is one opaque factor);
* start leaves, tables and residuals sit at AT leaves of the same kind;
* `pinch`/`offd` are diagonal/off-diagonal splits; a colleague principal `offd (note m _)` at a
  **crowded-output leaf** of the same clock and sites has its note cut;
* a word is an AT word with the seed at child `0` and the colleagues (a `gcons` chain) at child `1`;
  a colleague shell's principal is at `0`, its **connectors** (a `ccons` chain) at `1`. -/
inductive TL {L : ℕ} (t : AT) (cut : Note L → Bool) (Cls : List ℕ → Prop) :
    List ℕ → CEx L → Prop
  | noteCut {p : List ℕ} {m : Note L} {e : CEx L} :
      cut m = true → Cls p → TL t cut Cls p (.note m e)
  | note {p : List ℕ} {m : Note L} {e : CEx L} :
      cut m = false → TL t cut Cls p e →
        (IsWordC e → ∃ y, sub t p = some y ∧ QPBXY.atKey y = some (QPBXY.noteKey m)) →
        TL t cut Cls p (.note m e)
  | conj {p : List ℕ} {T : Op L} {e : CEx L} : TL t cut Cls p e → TL t cut Cls p (.conj T e)
  | start {p : List ℕ} {X : Op L} {ms c : ℕ} {iv : Finset ℕ} :
      sub t p = some (.leaf .start ms c iv) → TL t cut Cls p (.leaf .start X)
  | table {p : List ℕ} {X : Op L} {ms c : ℕ} {iv : Finset ℕ} :
      sub t p = some (.leaf .table ms c iv) → TL t cut Cls p (.leaf .table X)
  | res {p : List ℕ} {lg : Bool} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L} {D : Op L} {ms c : ℕ}
      {iv : Finset ℕ} :
      sub t p = some (.leaf .res ms c iv) → TL t cut Cls p (.res lg e n sh D)
  | pinch {p : List ℕ} {e : CEx L} {y : AT} :
      sub t p = some (.split true y) → TL t cut Cls (p ++ [0]) e → TL t cut Cls p (.pinch e)
  | offd {p : List ℕ} {e : CEx L} {y : AT} :
      sub t p = some (.split false y) → TL t cut Cls (p ++ [0]) e → TL t cut Cls p (.offd e)
  | crowd {p : List ℕ} {m : Note L} {e : CEx L} {ms : ℕ} :
      sub t p = some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) → cut m = true →
        TL t cut Cls p (.offd (.note m e))
  | word {p : List ℕ} {c : ℝ} {s : CEx L} {m : ℕ} {sh : Fin m → CEx L} {c' : ℕ} {sk : SK}
      {iv : Finset ℕ} {x : ℕ} {ys gs : AT} :
      sub t p = some (.word c' sk iv x ys gs) → TL t cut Cls (p ++ [0]) s →
        TLG t cut Cls (p ++ [1]) (List.ofFn sh) → TL t cut Cls p (.word c s m sh)
/-- The colleague list of a word follows a `gcons` chain. -/
inductive TLG {L : ℕ} (t : AT) (cut : Note L → Bool) (Cls : List ℕ → Prop) :
    List ℕ → List (CEx L) → Prop
  | nil {p : List ℕ} : sub t p = some .gnil → TLG t cut Cls p []
  | cons {p : List ℕ} {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {d : ℕ} {iv : Finset ℕ}
      {x : ℕ} {pr csT r : AT} :
      sub t p = some (.gcons d iv x pr csT r) → TL t cut Cls (p ++ [0]) prin →
        TLC t cut Cls (p ++ [1]) (List.ofFn cs) → TLG t cut Cls (p ++ [2]) rest →
        TLG t cut Cls p (.shell σ c κ0 prin n nums cs :: rest)
/-- The connector list of a colleague follows a `ccons` chain (connectors are exposed). -/
inductive TLC {L : ℕ} (t : AT) (cut : Note L → Bool) (Cls : List ℕ → Prop) :
    List ℕ → List (CEx L) → Prop
  | nil {p : List ℕ} : sub t p = some .cnil → TLC t cut Cls p []
  | cons {p : List ℕ} {e : CEx L} {rest : List (CEx L)} {y r : AT} :
      sub t p = some (.ccons y r) → TL t cut Cls (p ++ [0]) e → TLC t cut Cls (p ++ [1]) rest →
        TLC t cut Cls p (e :: rest)
end

/-- **Witness**: `TL` is satisfiable (a start record under an uncut note). -/
theorem tl_witness {L : ℕ} (m : Note L) (X : Op L) (ms c : ℕ) (iv : Finset ℕ) :
    TL (.leaf .start ms c iv) (fun _ => false) (fun _ => False) []
      (.note m (.leaf .start X) : CEx L) :=
  .note rfl (.start rfl) (fun h => h.elim)

/-- **Content check**: a rule that cuts nothing fails `TL` at a crowded colleague principal (the
crowded output must be an opaque cut factor). -/
theorem tl_noCut_crowd {L : ℕ} (m : Note L) (e : CEx L) (ms : ℕ) (Cls : List ℕ → Prop) :
    ¬ TL (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) (fun _ => false) Cls []
      (.offd (.note m e) : CEx L) := by
  intro h
  cases h with
  | offd hs _ => simp [sub] at hs
  | crowd _ hc => exact Bool.false_ne_true hc

end TreeLink

/-! ## 8. The field `bx` at Y's rule over `CLEx` -/

section Bx
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **`Remaining3.bx` at Y's rule, connectors exposed**, from the frozen pieces: per `γ` STRUCT,
KEPT, WEIGHT, FIBERSYM (with `C_w ≤ C_T2/2`, `ρ_w ≤ ρ_T2`), OPS-RUN (`2000`), BITS-RUN (`50000`),
LAB-RUN (`35000`), ROWS-ALL and DR-SEL; the term-level OPS-C and BITS-C; the pinned constants
`q.cO = 20000`, `q.cB = 50000`, `q.cW = 70000` (re-pinned 2026-12-08 from `(2000, 10⁵, 1.5·10⁵)`,
budgets then `(2000, 10⁵, 75000)`; `QP_REPIN_log.md`). MONO/SUM, REC-CC, WORD-CC, CODE, PIV,
BUDGET, WIN are proved. -/
theorem bx_F3_C
    (hW : ∀ γ, (QXFinal3.F3 P q).InRange γ → ∃ K Cw ρw : ℝ, 0 ≤ K ∧
      Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧ StructStmtC (YRuleF3C P q γ) K ∧
      KeptStmtC (YRuleF3C P q γ) ∧ WeightStmtC (YRuleF3C P q γ) K Cw ρw ∧
      FiberSymStmtC (YRuleF3C P q γ))
    (hO : QPBXFlow.OpsCStmt) (hB : QPBXFlow.BitsCStmt)
    (hRun : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      OpsRunStmtC (YRuleF3C P q γ) 2000 ∧ BitsRunStmtC (YRuleF3C P q γ) 50000 ∧
        LabRunStmtC (YRuleF3C P q γ) 35000)
    (hS : ∀ γ, (QXFinal3.F3 P q).InRange γ →
      RowsAllStmtC (QXFinal3.F3 P q) γ (2 / 3) ∧
        DRSelStmtC (QXFinal3.F3 P q) γ (2 / 3) (QXFinal3.T3 P q) (QXFinal3.cBX q))
    (hq : q.cO = 20000 ∧ q.cB = 50000 ∧ q.cW = 70000) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ →
      QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q) := by
  have hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW := by
    rw [hq.1, hq.2.1, hq.2.2]; norm_num
  have hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2 := by
    rw [hq.1, hq.2.1, hq.2.2]; exact QPBXFlow.row_new
  refine bx_F3_of_piecesC (YRuleF3C P q) ?_ ?_ ?_ ?_ hc0 hc
  · intro γ hγ
    obtain ⟨K, Cw, ρw, hK0, hCw, hρ, h1, h2, h3, h4⟩ := hW γ hγ
    exact fiber_F3_of_splitC hγ hK0 h1 h2 h3 h4 hCw hρ
  · intro γ hγ
    obtain ⟨h1, h2, h3⟩ := hRun γ hγ
    exact flowStmt_of_partsC hO hB h1 h2 h3 (by show (2000 : ℝ) ≤ q.cO; rw [hq.1]; norm_num)
      (by show (50000 : ℝ) ≤ q.cB; rw [hq.2.1]) (by show 2 * (35000 : ℝ) ≤ q.cW; rw [hq.2.2]; norm_num)
  · intro γ hγ
    exact (rows_dr_of_selC _ _ _ _ _ (sel_of_splitC _ _ _ _ _ (hS γ hγ).1 (hS γ hγ).2)).1
  · intro γ hγ
    exact (rows_dr_of_selC _ _ _ _ _ (sel_of_splitC _ _ _ _ _ (hS γ hγ).1 (hS γ hγ).2)).2

end Bx

end QPBXTC
