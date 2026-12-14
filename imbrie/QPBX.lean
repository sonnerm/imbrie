import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QPDRCert

/-! # QPBX · the actual block expansion and the actual budget (package BX)

Round QA (2026-12-07), package **BX**, a follow-up to T2C / T2C-SC; log `QP_BX_log.md` (the frozen
definitions are copied verbatim at its top).

**What is not done, and why.** Lean has no formal block expansion of the actual run: the stored
operators of `PX.State` carry no provenance tree (a ledger entry is an operator with grade, weight,
booking and anchor; the word index types carry one pass of provenance), so the exposed tree of a
term of the actual shell (CP2-T §1, recursively through all earlier passes, prefix, release and
crowded outputs, with the matrix-unit expansion and the JEB §2.3 cancellations) cannot be computed.
`QPBX.actualBX` is therefore defined **by choice**: an expansion satisfying the BX specification
`Spec` (the honest decomposition of CP2-B (10.1)–(10.2), CP2-T §§1, 4, 6–7, with the properties
RL and DR consume), whenever one exists (`BXTheorem`); that existence is the one hypothesis about
the expansion. Since `actualBX` is a choice, every property of it used downstream must be a field
of `Spec`: nothing beyond `Spec` can be proved about it later.

**Proved from `Spec`**: the fields `budget` (`budget_actual`, re-derived: the sum over terms,
(10.1), (3.1), (9.1), (4.1)), `cert` (via `QPDR.cert_of_kept`), `rl_gate`, `rl_row` (via
`QPRLT2.restHyp`, from `RowsOK`/`PivOK` = fields `rows_ok`/`piv_ok`) of `RestHyp`, and the
three `flow_*` fields of `QPT2Code.CountHyp`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal Matrix.Norms.L2Operator
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code

namespace QPBX

variable {F : RuleFam} {γ : ℝ}

/-! ## The record of a term -/

/-- **The final state of the program of a term** at the record `i` of the state after `j` steps
(every program runs, `QPT2Code.run_prog`; the fallback is never used). -/
def recSt (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (τ : Term) : MSt :=
  (execOps (prog F γ L ω j (key F γ ω L j i) τ) (init (CD.lo (key F γ ω L j i) + 1))).getD
    (init 0)

/-- **The kept rows of a term**: the rows of its record (clock, window, label pair read by the
label-flow machine from the term's exposed tree). -/
def keptRows (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (τ : Term) : List KRow :=
  (recSt F γ L ω j i τ).rows

/-- The actual kept-denominator factor `∏_{kept h} max(1, |F_h(ω)|^{-1})` of a term (in `ℝ`, where
`0⁻¹ = 0`: a row with actual value `0` contributes `1`, not `∞`). -/
def keptFac (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (τ : Term) : ℝ :=
  ∏ k : Fin (keptRows F γ L ω j i τ).length,
    max 1 |QPT2RL.actRow F γ L ω ((keptRows F γ L ω j i τ).get k)|⁻¹

/-! ## The expansion with its weight data, the constants, the specification -/

/-- **An expansion with its weight data**: the terms and operators of `ActualBX` and, per term, its
weak-stop mass `W` (CP2-T (1.1)) and the list of grades `n_h` of its erased inverse copies. -/
structure Exp (F : RuleFam) (γ : ℝ) extends ActualBX F γ where
  wstop : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), Term → ℝ
  erased : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), Term → List ℕ

/-- **The constants of the expansion**: `C_bx` (enumeration and kernel constants, CP2-B §10's
`C_cover`), `ρ` (3.1), `C_E` (9.1), `V` (4.1), and the size constants of the tree program. -/
structure Consts where
  Cbx : ℝ
  ρ : ℝ
  CE : ℝ
  V : ℝ
  cO : ℝ
  cB : ℝ
  cW : ℝ

/-- **The weight of a term** (BX Theorem B with CP2-T (1.1), CP2-B §10):
`M_t e^{C_bx n} ε^{n − W} ∏_{erased h} τ_0^{-1} ε^{−κ n_h} ∏_{kept h} max(1, |F_h|^{-1})`. -/
def termBound (E : Exp F γ) (c : Consts) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : Term) : ℝ :=
  Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (c.Cbx * grade F γ ω L j i) *
    (F.P γ).ε ^ ((grade F γ ω L j i : ℝ) - E.wstop L ω j i t τ) *
    ((E.erased L ω j i t τ).map fun h : ℕ =>
      ((F.n γ).τ0)⁻¹ * (F.P γ).ε ^ (-((F.P γ).κ * (h : ℝ)))).prod *
    keptFac F γ L ω j i τ

/-- **The BX specification** of an expansion, per actual capped shell (principal grade `n`) and per
surviving term `τ` (its record: `recSt … τ`). -/
structure Spec (T : T2Par) (E : Exp F γ) (c : Consts) : Prop where
  /-- BX enumeration: at most `e^{C_bx n}` surviving terms -/
  count : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ((E.terms L ω j i t).length : ℝ) ≤ Real.exp (c.Cbx * grade F γ ω L j i)
  /-- BX Theorem B with (1.1) and the inverse-copy bound: the weight of each term, with the
  kept rows of its own record -/
  weight : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ‖E.op L ω j i t τ‖ ≤ termBound E c L ω j i t τ
  /-- CP2-B (3.1): weak-stop mass `W ≤ ρ n` -/
  wstop_le : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      E.wstop L ω j i t τ ≤ c.ρ * grade F γ ω L j i
  /-- CP2-B (9.1): erased grade `Σ n_h ≤ C_E n` -/
  erased_sum : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      (((E.erased L ω j i t τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i
  /-- CP2-B (4.1): at most `V n` erased inverse copies -/
  erased_len : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ((E.erased L ω j i t τ).length : ℝ) ≤ c.V * grade F γ ω L j i
  /-- RL's `RowOK`: kept rows read at clocks `≤ j` on windows inside the principal's context
  `ctxG` (CP2-T §4.1, CP2-B §§1–2: rows of the principal tree) -/
  rows_ok : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ∀ r ∈ keptRows F γ L ω j i τ, QPRLT2.RowOK F γ L ω j i r
  /-- RL's `PivOK`: the births of the record's history at a pivot's clock and interval have their
  box inside `Q` (CP2-B §8.4: the pivot core's birth box lies in its own assignment guard) -/
  piv_ok : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ∀ b ∈ (toClass (recSt F γ L ω j i τ)).piv,
        ∀ q ∈ I1OpRun.birthsAt (toClass (recSt F γ L ω j i τ)).hist b.k, q.2.1 = b.B →
          QPRLT2.locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) (toClass (recSt F γ L ω j i τ)) ω b.k q ⊆
            Qu (key F γ ω L j i)
  /-- DR's `KeptRowsDR` for the record (CP2-P §6.1, KC (3.3)–(3.10), DR (8.3)–(10.4)): certificate
  data, counts, measurability, slope floors and the split of its kept rows -/
  kept_dr : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      QPDR.KeptRowsDR T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass (recSt F γ L ω j i τ))
  /-- CP2-T (6.3), §1.1: operations of the tree program `≤ c_O n` -/
  flow_ops : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      ((compile τ.flow).length : ℝ) ≤ c.cO * grade F γ ω L j i
  /-- CP2-T §5, (6.1)–(6.2): field digits `≤ c_B n` -/
  flow_bits : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      (((compile τ.flow).map fbits).sum : ℝ) ≤ c.cB * grade F γ ω L j i
  /-- CP2-T (7.1)–(7.3): port windows `≤ c_W n` -/
  flow_win : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ τ ∈ E.terms L ω j i t,
      (((compile τ.flow).map wlen).sum : ℝ) ≤ c.cW * grade F γ ω L j i

/-- **BX Theorem B for the actual run** (CP2-B Theorem CP2-ActualBudget, §10; CP2-T §§1, 4.2, 6–7;
with RL's and DR's inputs on the kept rows and pivots): the actual capped shells have an expansion
meeting the specification with the constants `c`. The one hypothesis of this package. -/
def BXTheorem (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : Prop :=
  ∃ E : Exp F γ, Spec T E c

/-- The fallback (never used under `BXTheorem`): the one-term expansion with no weight data. -/
def trivExp (F : RuleFam) (γ : ℝ) : Exp F γ :=
  { trivialBX F γ with wstop := fun _ _ _ _ _ _ => 0, erased := fun _ _ _ _ _ _ => [] }

/-- **The actual expansion with its weight data**: an expansion meeting the BX specification with
the constants `c`, if one exists (`BXTheorem T F γ c`). -/
def actualExp (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : Exp F γ :=
  if h : BXTheorem T F γ c then Classical.choose h else trivExp F γ

/-- **The actual block expansion** `actualBX T F γ c : QPT2Code.ActualBX F γ` (FROZEN): the terms
and operators of `actualExp T F γ c`. -/
def actualBX (T : T2Par) (F : RuleFam) (γ : ℝ) (c : Consts) : ActualBX F γ :=
  (actualExp T F γ c).toActualBX

variable {T : T2Par}

/-- Under `BXTheorem`, the actual expansion meets the specification. -/
theorem spec_actual {c : Consts} (h : BXTheorem T F γ c) : Spec T (actualExp T F γ c) c := by
  have e : actualExp T F γ c = Classical.choose h := by
    unfold actualExp; simp only [h, ↓reduceDIte]
  rw [e]
  exact Classical.choose_spec h

/-! ## The records of `recs X` are the records of the terms -/

theorem recSt_eq {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {τ : Term} {s : MSt}
    (h : execOps (prog F γ L ω j (key F γ ω L j i) τ) (init (CD.lo (key F γ ω L j i) + 1)) =
      some s) : recSt F γ L ω j i τ = s := by
  unfold recSt; rw [h]; rfl

/-- **Each record of `recs X` is the record of one of its terms.** -/
theorem mem_recs_rec {X : ActualBX F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {p : List QPT2Cat.Op × MSt}
    (hp : p ∈ recs X L ω j i t) :
    ∃ τ ∈ X.terms L ω j i t, p.1 = prog F γ L ω j (key F γ ω L j i) τ ∧
      p.2 = recSt F γ L ω j i τ := by
  obtain ⟨τ, hτ, h1, h2⟩ := mem_recs.mp hp
  exact ⟨τ, hτ, h1, (recSt_eq h2).symm⟩

/-- **The record of each term is in `recs X`.** -/
theorem rec_mem_recs {X : ActualBX F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : Term}
    (hτ : τ ∈ X.terms L ω j i t) :
    (prog F γ L ω j (key F γ ω L j i) τ, recSt F γ L ω j i τ) ∈ recs X L ω j i t := by
  obtain ⟨s, hs, -⟩ := run_prog F γ L ω j (key F γ ω L j i) τ
  refine mem_recs.mpr ⟨τ, hτ, rfl, ?_⟩
  rw [recSt_eq hs]
  exact hs

/-! ## Arithmetic of the weight -/

theorem prod_erased (a ε κ : ℝ) (hε : 0 < ε) :
    ∀ l : List ℕ, (l.map fun h : ℕ => a * ε ^ (-(κ * (h : ℝ)))).prod =
      a ^ l.length * ε ^ (-(κ * ((l.sum : ℕ) : ℝ)))
  | [] => by simp
  | h :: l => by
    rw [List.map_cons, List.prod_cons, prod_erased a ε κ hε l, List.length_cons, List.sum_cons,
      pow_succ, Nat.cast_add, mul_add, neg_add, Real.rpow_add hε]
    ring

theorem keptFac_pos (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (τ : Term) :
    0 < keptFac F γ L ω j i τ :=
  Finset.prod_pos fun _ _ => lt_of_lt_of_le one_pos (le_max_left _ _)

/-- `ofReal (max 1 |x|⁻¹) ≤ max 1 (ofReal |x|)⁻¹` (at `x = 0` the right side is `∞`). -/
theorem ofReal_max_inv_le (x : ℝ) :
    ENNReal.ofReal (max 1 |x|⁻¹) ≤ max 1 (ENNReal.ofReal |x|)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < |x| := abs_pos.mpr hx
    rw [ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos hpos]

/-- The kept factor of a term is at most the kept factor of its class's envelope. -/
theorem ofReal_keptFac_le (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (τ : Term) :
    ENNReal.ofReal (keptFac F γ L ω j i τ) ≤
      ∏ k : Fin (toClass (recSt F γ L ω j i τ)).rows.length,
        max 1 (ENNReal.ofReal |QPT2RL.actRow F γ L ω
          ((toClass (recSt F γ L ω j i τ)).rows.get k)|)⁻¹ := by
  unfold keptFac
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => le_trans zero_le_one (le_max_left _ _))]
  change _ ≤ ∏ k : Fin (keptRows F γ L ω j i τ).length,
    max 1 (ENNReal.ofReal |QPT2RL.actRow F γ L ω ((keptRows F γ L ω j i τ).get k)|)⁻¹
  gcongr with k
  exact ofReal_max_inv_le _

theorem le_foldr_max {α : Type*} {l : List α} {f : α → ℝ≥0∞} {a : α} (ha : a ∈ l) :
    f a ≤ (l.map f).foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem norm_list_sum_le' {E : Type*} [SeminormedAddCommGroup E] :
    ∀ l : List E, ‖l.sum‖ ≤ (l.map norm).sum
  | [] => by simp
  | a :: l => by
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_list_sum_le' l))

/-- The last step of the budget, in `ℝ≥0∞`. -/
theorem ennreal_chain {x a b k : ℝ} {M : ℝ≥0∞} (hx : x ≤ a * b * k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hZ : ENNReal.ofReal b * ENNReal.ofReal k ≤ M) :
    ENNReal.ofReal x ≤ ENNReal.ofReal a * M := by
  refine (ENNReal.ofReal_le_ofReal hx).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha, mul_assoc]
  exact mul_le_mul_right hZ _

/-! ## The actual budget -/

section Budget
variable {E : Exp F γ} {c : Consts} {L : ℕ} {ω : Disorder} {j : ℕ}
  {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}

/-- The uniform part of the weight: `M_t e^{C_bx n} ε^{n − ρn} τ_0^{−⌊Vn⌋} ε^{−κ C_E n}`. -/
def Bu (F : RuleFam) (γ : ℝ) (c : Consts) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) : ℝ :=
  Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (c.Cbx * grade F γ ω L j i) *
    (F.P γ).ε ^ ((grade F γ ω L j i : ℝ) - c.ρ * grade F γ ω L j i) *
    ((F.n γ).τ0)⁻¹ ^ ⌊c.V * grade F γ ω L j i⌋₊ *
    (F.P γ).ε ^ (-((F.P γ).κ * (c.CE * grade F γ ω L j i)))

theorem termBound_eq (τ : Term) (hε0 : 0 < (F.P γ).ε) :
    termBound E c L ω j i t τ =
      Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
        (Real.exp (c.Cbx * grade F γ ω L j i) *
          (F.P γ).ε ^ ((grade F γ ω L j i : ℝ) - E.wstop L ω j i t τ) *
          (((F.n γ).τ0)⁻¹ ^ (E.erased L ω j i t τ).length *
            (F.P γ).ε ^ (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ)))) *
          keptFac F γ L ω j i τ) := by
  unfold termBound
  rw [prod_erased _ _ _ hε0]
  ring

/-- `M_t ≥ 0` at an actual capped shell with a weighted term. -/
theorem tM_nonneg (hS : Spec T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
    (hτ0 : 0 < (F.n γ).τ0) {τ : Term} (hτ : τ ∈ E.terms L ω j i t) :
    0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t := by
  have h0 : 0 ≤ termBound E c L ω j i t τ := (norm_nonneg _).trans (hS.weight L ω j i t hf τ hτ)
  rw [termBound_eq τ hε0] at h0
  have hk := keptFac_pos L ω j i τ
  have h1 := Real.rpow_pos_of_pos hε0 ((grade F γ ω L j i : ℝ) - E.wstop L ω j i t τ)
  have h2 := Real.rpow_pos_of_pos hε0
    (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ)))
  have h3 := pow_pos (inv_pos.mpr hτ0) (E.erased L ω j i t τ).length
  have h4 := Real.exp_pos (c.Cbx * grade F γ ω L j i)
  have hp : 0 < Real.exp (c.Cbx * grade F γ ω L j i) *
      (F.P γ).ε ^ ((grade F γ ω L j i : ℝ) - E.wstop L ω j i t τ) *
      (((F.n γ).τ0)⁻¹ ^ (E.erased L ω j i t τ).length *
        (F.P γ).ε ^ (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ)))) *
      keptFac F γ L ω j i τ := by positivity
  exact nonneg_of_mul_nonneg_left h0 hp

/-- Each term is at most `Bu · keptFac`. -/
theorem norm_op_le (hS : Spec T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1) (hκ : 0 ≤ (F.P γ).κ)
    {τ : Term} (hτ : τ ∈ E.terms L ω j i t) :
    ‖E.op L ω j i t τ‖ ≤ Bu F γ c L ω j i t * keptFac F γ L ω j i τ := by
  refine (hS.weight L ω j i t hf τ hτ).trans ?_
  rw [termBound_eq τ hε0]
  have htM := tM_nonneg hS hf hε0 hτ0 hτ
  set n := grade F γ ω L j i
  have hW := hS.wstop_le L ω j i t hf τ hτ
  have hEs := hS.erased_sum L ω j i t hf τ hτ
  have hEl := hS.erased_len L ω j i t hf τ hτ
  have hτinv : 1 ≤ ((F.n γ).τ0)⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  have h1 : (F.P γ).ε ^ ((n : ℝ) - E.wstop L ω j i t τ) ≤ (F.P γ).ε ^ ((n : ℝ) - c.ρ * n) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith)
  have h2 : ((F.n γ).τ0)⁻¹ ^ (E.erased L ω j i t τ).length ≤
      ((F.n γ).τ0)⁻¹ ^ ⌊c.V * n⌋₊ :=
    pow_le_pow_right₀ hτinv (Nat.le_floor hEl)
  have h3 : (F.P γ).ε ^ (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ))) ≤
      (F.P γ).ε ^ (-((F.P γ).κ * (c.CE * n))) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (neg_le_neg (mul_le_mul_of_nonneg_left hEs hκ))
  have hk := (keptFac_pos L ω j i τ).le
  have he := (Real.exp_pos (c.Cbx * n)).le
  have hA := (Real.rpow_pos_of_pos hε0 ((n : ℝ) - E.wstop L ω j i t τ)).le
  have hC0 := (Real.rpow_pos_of_pos hε0
    (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ)))).le
  have hB0 : 0 ≤ ((F.n γ).τ0)⁻¹ ^ (E.erased L ω j i t τ).length := by positivity
  have hpow : 0 ≤ ((F.n γ).τ0)⁻¹ ^ ⌊c.V * n⌋₊ := by positivity
  have hρpos := (Real.rpow_pos_of_pos hε0 ((n : ℝ) - c.ρ * n)).le
  have key : Real.exp (c.Cbx * n) * (F.P γ).ε ^ ((n : ℝ) - E.wstop L ω j i t τ) *
        (((F.n γ).τ0)⁻¹ ^ (E.erased L ω j i t τ).length *
          (F.P γ).ε ^ (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ)))) *
        keptFac F γ L ω j i τ ≤
      Real.exp (c.Cbx * n) * (F.P γ).ε ^ ((n : ℝ) - c.ρ * n) *
        (((F.n γ).τ0)⁻¹ ^ ⌊c.V * n⌋₊ * (F.P γ).ε ^ (-((F.P γ).κ * (c.CE * n)))) *
        keptFac F γ L ω j i τ := by
    gcongr
  calc Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * (Real.exp (c.Cbx * n) *
          (F.P γ).ε ^ ((n : ℝ) - E.wstop L ω j i t τ) *
          (((F.n γ).τ0)⁻¹ ^ (E.erased L ω j i t τ).length *
            (F.P γ).ε ^ (-((F.P γ).κ * (((E.erased L ω j i t τ).sum : ℕ) : ℝ)))) *
          keptFac F γ L ω j i τ)
      ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * (Real.exp (c.Cbx * n) *
          (F.P γ).ε ^ ((n : ℝ) - c.ρ * n) *
          (((F.n γ).τ0)⁻¹ ^ ⌊c.V * n⌋₊ * (F.P γ).ε ^ (-((F.P γ).κ * (c.CE * n)))) *
          keptFac F γ L ω j i τ) := mul_le_mul_of_nonneg_left key htM
    _ = Bu F γ c L ω j i t * keptFac F γ L ω j i τ := by unfold Bu; ring

/-- `‖A_t‖ ≤ e^{C_bx n} · Bu · keptFac(τ*)` for a term `τ*` of largest kept factor. -/
theorem norm_A_le (hS : Spec T E c) (hf : CapFail F γ L ω j i t) (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1) (hκ : 0 ≤ (F.P γ).κ) :
    ∃ τs ∈ E.terms L ω j i t, 0 ≤ Bu F γ c L ω j i t ∧
      ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
        Real.exp (c.Cbx * grade F γ ω L j i) * Bu F γ c L ω j i t * keptFac F γ L ω j i τs := by
  set X := E.toActualBX
  set terms := X.terms L ω j i t
  have hne : terms ≠ [] := by
    intro h0
    have := recs_ne_nil X hf
    rw [← List.length_pos_iff, recs_length] at this
    rw [show X.terms L ω j i t = [] from h0] at this
    exact absurd this (by simp)
  obtain ⟨τs, hτs, hmax⟩ := terms.toFinset.exists_max_image (keptFac F γ L ω j i)
    ((List.toFinset_nonempty_iff terms).mpr hne)
  rw [List.mem_toFinset] at hτs
  have hB0 : 0 ≤ Bu F γ c L ω j i t := by
    have hle := (norm_nonneg _).trans (norm_op_le hS hf hε0 hε1 hτ0 hτ1 hκ hτs)
    exact nonneg_of_mul_nonneg_left hle (keptFac_pos L ω j i τs)
  refine ⟨τs, hτs, hB0, ?_⟩
  rw [X.expand L ω j i t hf]
  refine (norm_list_sum_le' _).trans ?_
  have h1 : ((terms.map (X.op L ω j i t)).map norm).sum ≤
      (terms.map fun _ => Bu F γ c L ω j i t * keptFac F γ L ω j i τs).sum := by
    rw [List.map_map]
    refine List.sum_le_sum fun τ hτ => ?_
    exact (norm_op_le hS hf hε0 hε1 hτ0 hτ1 hκ hτ).trans (mul_le_mul_of_nonneg_left
      (hmax τ (List.mem_toFinset.mpr hτ)) hB0)
  refine h1.trans ?_
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  have hc := hS.count L ω j i t hf
  have hk := (keptFac_pos L ω j i τs).le
  calc (terms.length : ℝ) * (Bu F γ c L ω j i t * keptFac F γ L ω j i τs)
      ≤ Real.exp (c.Cbx * grade F γ ω L j i) * (Bu F γ c L ω j i t * keptFac F γ L ω j i τs) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg hB0 hk)
    _ = _ := by ring

/-- The exponents: `e^{C_bx n} Bu ≤ (M_t e^{Cn} ε^n) · (ε^{−(ρ+κC_E)n} τ_0^{−⌊Vn⌋})`. -/
theorem exp_Bu_le
    (hC : 2 * c.Cbx ≤ T.K.C) (hρ : c.ρ ≤ T.K.ρ) (hCE : c.CE ≤ T.K.CE) (hV : c.V ≤ T.K.V)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) (htM : 0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t) :
    Real.exp (c.Cbx * grade F γ ω L j i) * Bu F γ c L ω j i t ≤
      (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
          Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
        ((F.P γ).ε ^ (-((kOf T F γ).ρ + (kOf T F γ).κ * (kOf T F γ).CE) *
            (grade F γ ω L j i : ℝ)) *
          (kOf T F γ).τ0 ^ (-(⌊T.K.V * grade F γ ω L j i⌋₊ : ℝ))) := by
  set n := grade F γ ω L j i
  set ε := (F.P γ).ε
  set τ0 := (F.n γ).τ0
  set κ := (F.P γ).κ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hKC : (kOf T F γ).C = T.K.C := rfl
  have hKρ : (kOf T F γ).ρ = T.K.ρ := rfl
  have hKCE : (kOf T F γ).CE = T.K.CE := rfl
  have hKκ : (kOf T F γ).κ = κ := rfl
  have hKτ : (kOf T F γ).τ0 = τ0 := rfl
  rw [hKC, hKρ, hKCE, hKκ, hKτ]
  have hτinv : 1 ≤ τ0⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  have hmM : ⌊c.V * n⌋₊ ≤ ⌊T.K.V * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hV hn)
  have e1 : Real.exp (c.Cbx * n) * Real.exp (c.Cbx * n) ≤ Real.exp (T.K.C * n) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by rw [← add_mul, ← two_mul]; exact mul_le_mul_of_nonneg_right hC hn)
  have e2 : ε ^ ((n : ℝ) - c.ρ * n) * ε ^ (-(κ * (c.CE * n))) ≤
      ε ^ n * ε ^ (-(T.K.ρ + κ * T.K.CE) * (n : ℝ)) := by
    rw [← Real.rpow_add hε0, ← Real.rpow_natCast, ← Real.rpow_add hε0]
    have q1 := mul_le_mul_of_nonneg_right hρ hn
    have q2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCE hn) hκ
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith)
  have e3 : τ0⁻¹ ^ ⌊c.V * n⌋₊ ≤ τ0 ^ (-(⌊T.K.V * n⌋₊ : ℝ)) := by
    rw [Real.rpow_neg hτ0.le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_right₀ hτinv hmM
  have p1 := Real.exp_pos (c.Cbx * n)
  have p2 := Real.rpow_pos_of_pos hε0 ((n : ℝ) - c.ρ * n)
  have p3 := Real.rpow_pos_of_pos hε0 (-(κ * (c.CE * n)))
  have p4 := pow_pos (inv_pos.mpr hτ0) ⌊c.V * n⌋₊
  have p5 := pow_pos hε0 n
  have p6 := Real.rpow_pos_of_pos hε0 (-(T.K.ρ + κ * T.K.CE) * (n : ℝ))
  calc Real.exp (c.Cbx * n) * Bu F γ c L ω j i t
      = Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
          (Real.exp (c.Cbx * n) * Real.exp (c.Cbx * n)) *
          (ε ^ ((n : ℝ) - c.ρ * n) * ε ^ (-(κ * (c.CE * n)))) * τ0⁻¹ ^ ⌊c.V * n⌋₊ := by
        unfold Bu; ring
    _ ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (T.K.C * n) *
          (ε ^ n * ε ^ (-(T.K.ρ + κ * T.K.CE) * (n : ℝ))) *
          τ0 ^ (-(⌊T.K.V * n⌋₊ : ℝ)) := by gcongr
    _ = _ := by ring

end Budget

/-- **The actual budget from the BX specification** (CP2-B (10.2), re-derived: `‖A_t‖ ≤ Σ_τ ‖op τ‖
≤ #terms · max_τ weight(τ)`, then (10.1), (3.1), (9.1), (4.1)), for any expansion meeting `Spec`
with constants dominated by T2B's: `2C_bx ≤ C`, `ρ_bx ≤ ρ`, `C_E^bx ≤ C_E`, `V_bx ≤ V`, at
`0 < ε ≤ 1`, `0 < τ_0 ≤ 1`, `κ ≥ 0`. -/
theorem budget_of_spec {E : Exp F γ} {c : Consts} (hS : Spec T E c)
    (hC : 2 * c.Cbx ≤ T.K.C) (hρ : c.ρ ≤ T.K.ρ) (hCE : c.CE ≤ T.K.CE) (hV : c.V ≤ T.K.V)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
          ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
              Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
            ((recs E.toActualBX L ω j i t).map
              fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr max 0 := by
  intro L ω j i t hf
  obtain ⟨τs, hτs, hB0, hA⟩ := norm_A_le hS hf hε0 hε1 hτ0 hτ1 hκ
  have htM := tM_nonneg hS hf hε0 hτ0 hτs
  have hexp := exp_Bu_le (T := T) hC hρ hCE hV hε0 hε1 hτ0 hτ1 hκ htM
  have hZ := ofReal_keptFac_le L ω j i τs
  have hfold := le_foldr_max (f := fun p : List QPT2Cat.Op × MSt =>
    Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)) (rec_mem_recs (X := E.toActualBX) (t := t) hτs)
  refine ennreal_chain (hA.trans (mul_le_mul_of_nonneg_right hexp (keptFac_pos L ω j i τs).le))
    (mul_nonneg (mul_nonneg htM (Real.exp_pos _).le) (pow_pos hε0 _).le)
    (mul_nonneg (Real.rpow_pos_of_pos hε0 _).le
      (Real.rpow_pos_of_pos (show 0 < (kOf T F γ).τ0 from hτ0) _).le) ?_
  refine le_trans ?_ hfold
  exact mul_le_mul_right hZ _

/-! ## The fields of `RestHyp` and `CountHyp` for `actualBX` -/

section Fields
variable {c : Consts}

/-- **The field `budget` of `QPT2Code.RestHyp T (actualBX T F γ c)`** from `BXTheorem T F γ c` and
the constant conditions. -/
theorem budget_actual (hB : BXTheorem T F γ c)
    (hC : 2 * c.Cbx ≤ T.K.C) (hρ : c.ρ ≤ T.K.ρ) (hCE : c.CE ≤ T.K.CE) (hV : c.V ≤ T.K.V)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
          ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
              Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
            ((recs (actualBX T F γ c) L ω j i t).map
              fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr max 0 :=
  budget_of_spec (spec_actual hB) hC hρ hCE hV hε0 hε1 hτ0 hτ1 hκ

/-- **RL's `RowsOK` for `actualBX`.** -/
theorem rowsOK_actual (hB : BXTheorem T F γ c) : QPRLT2.RowsOK (actualBX T F γ c) := by
  intro L ω j i t hf p hp r hr
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2] at hr
  exact (spec_actual hB).rows_ok L ω j i t hf τ hτ r hr

/-- **RL's `PivOK` for `actualBX`.** -/
theorem pivOK_actual (hB : BXTheorem T F γ c) : QPRLT2.PivOK T (actualBX T F γ c) := by
  intro L ω j i t hf p hp
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2]
  exact (spec_actual hB).piv_ok L ω j i t hf τ hτ

/-- **The field `cert` for `actualBX`** (DR's `cert_of_kept`). -/
theorem cert_actual (hB : BXTheorem T F γ c) (hV : 0 ≤ T.K.V) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ p ∈ recs (actualBX T F γ c) L ω j i t,
          filt T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2) := by
  refine QPDR.cert_of_kept T _ hV ?_
  intro L ω j i t hf p hp
  obtain ⟨τ, hτ, -, h2⟩ := mem_recs_rec hp
  rw [h2]
  exact (spec_actual hB).kept_dr L ω j i t hf τ hτ

/-- **`RestHyp T (actualBX T F γ c)`** from `BXTheorem`, RL's `RLT2Hyp` (independent of the
expansion), `LegalRunHyp` and the constant conditions. -/
theorem restHyp_actual {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (R : QPRLT2.RLT2Hyp T F γ)
    (hB : BXTheorem T F γ c)
    (hC : 2 * c.Cbx ≤ T.K.C) (hρ : c.ρ ≤ T.K.ρ) (hCE : c.CE ≤ T.K.CE) (hV : c.V ≤ T.K.V)
    (hV0 : 0 ≤ T.K.V)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) : RestHyp T (actualBX T F γ c) :=
  QPRLT2.restHyp h hϑ hτ _ R (rowsOK_actual hB) (pivOK_actual hB) (cert_actual hB hV0)
    (budget_actual hB hC hρ hCE hV hε0 hε1 hτ0 hτ1 hκ)

/-- The tree-program fields of `CountHyp` for `actualBX`. -/
theorem flow_actual (hB : BXTheorem T F γ c) :
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBX T F γ c).terms L ω j i t,
          ((compile τ.flow).length : ℝ) ≤ c.cO * grade F γ ω L j i) ∧
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBX T F γ c).terms L ω j i t,
          (((compile τ.flow).map fbits).sum : ℝ) ≤ c.cB * grade F γ ω L j i) ∧
    (∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ∀ τ ∈ (actualBX T F γ c).terms L ω j i t,
          (((compile τ.flow).map wlen).sum : ℝ) ≤ c.cW * grade F γ ω L j i) :=
  ⟨(spec_actual hB).flow_ops, (spec_actual hB).flow_bits, (spec_actual hB).flow_win⟩

end Fields

end QPBX
