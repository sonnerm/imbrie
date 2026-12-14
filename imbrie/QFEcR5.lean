import imbrie.I1QNat
import imbrie.I1RLDefs
import imbrie.QFEcAuditR4
import imbrie.QRS4CInv
import imbrie.QUNearDef
import imbrie.QUNvNF
import imbrie.QUNvRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QFEcR5 · round five, track `engcore` (Opus lead): rate-indexed leaves, the radius-frozen pair

QA workflow, round five, track `engcore`. New file; no existing file edited. Memo: `imbrie/QF_EC_plan_r5.md`.

The statement of record `QFEcFrz.Eng` is NOT changed. This file freezes the LEAVES in a more general form
and states (as `…Stmt` propositions, proved by workers in their own files) the theorems that connect them to
the statement of record.

1. **Rates indexed by the clock (decision D-EC3, settled here).** A `Q`-word seeded by an old pending
   record of grade `p_q` and lettered by a shell of a record of grade `p_g` is amplified by the window,
   `‖ΔA_t‖ ≲ ε^{-κ p_g} ‖Δg‖`. At one rate `us` before and after the pass, the deficit `κ p_g` must be paid by
   `(B − 1 − us) p_q`, which fails when `p_g / p_q > (B − 1 − us)/κ` [paper, memo §2]. Nothing in the word
   type `QULocNF.QWordN` restricts the grade of the seed [Lean, read]. The repair: the pass may DROP the rate,
   `Inv` at `(Wa j, ra j)` before the pass of clock `j` and at `(Wz j, rz j)` after it, with `rz j ≤ ra j`;
   a drop `ra j − rz j ≥ κ + …` pays the deficit independently of `p_q` (scalar statement `QWordRateStmt`).
   The conclusion is `QFEcFrz.Eng` at any common rate `rt` below all the rates (`EngOfLeavesHRStmt`): the
   consumers' statement is unchanged. Constant rates give back the leaves of record of round four
   (`EngLeavesM` ⇒ `EngLeavesHR`, `EngLeavesHRofMStmt`).
2. **Monotonicity in the rate** (proved here): `env_rate_mono`, `aBd_rate_mono`, `inv_rate_mono`.
3. **The radius-frozen pair `twoR`** (a proposal for decision D-EC7, geo's distance profile): the two runs
   of `QFEcFrz.two` with the parameter record (window radii `rq`) and the disorder of the gates (`gB`) of the
   FIRST sample in both runs; the second sample enters only through the start. At `two` every shell reads the
   radius of its window box `boxG` (collar `reach k + 1 ≥ 12358 · a_{k−1}` sites at the parameters of record)
   and every gate scale reads the radius of `boxS` (collar `12355 a_k + reach k + 3`); so no envelope with a
   distance decay of rate `≥ 0.5` per site can hold at `two` [paper, memo §3]. At `twoR` those reads are
   equal in the two runs.

Not proved here: the `…Stmt` propositions (worker tasks), any field of the pass.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFEcR5

open PX.PW I1RLDefs I1QNat QUNear QUNv QUO2aRun QUO2a QRS4C

variable {L : ℕ}

/-! ## 1. Monotonicity of the invariant in the rate -/

/-- **The envelope is antitone in the rate** (and monotone in `W`): the exponent `max(max(p, Pb), f)` is
`≥ 0`. -/
theorem env_rate_mono {W W' ε r r' : ℝ} (hW : 0 ≤ W) (hWW : W ≤ W') (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : r' ≤ r) (α : ℝ) (p Pb : ℕ) (f : ℝ) :
    QPS2.env W ε r α p Pb f ≤ QPS2.env W' ε r' α p Pb f := by
  unfold QPS2.env
  have hm : (0 : ℝ) ≤ max (max (p : ℝ) (Pb : ℝ)) f :=
    le_trans (Nat.cast_nonneg p) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hexp : ε ^ (r * max (max (p : ℝ) (Pb : ℝ)) f) ≤ ε ^ (r' * max (max (p : ℝ) (Pb : ℝ)) f) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (mul_le_mul_of_nonneg_right hr hm)
  have h0 : 0 ≤ ε ^ (r' * max (max (p : ℝ) (Pb : ℝ)) f) := Real.rpow_nonneg hε.le _
  calc W * |α| * ε ^ (r * max (max (p : ℝ) (Pb : ℝ)) f)
      ≤ W * |α| * ε ^ (r' * max (max (p : ℝ) (Pb : ℝ)) f) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hW (abs_nonneg _))
    _ ≤ W' * |α| * ε ^ (r' * max (max (p : ℝ) (Pb : ℝ)) f) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWW (abs_nonneg _)) h0

/-- **A coefficient under an envelope stays under the envelope at a larger constant and a smaller rate**
(no sign condition on `W`: at `W < 0` the coefficient and the weight vanish). -/
theorem le_env_rate {u W W' ε r r' : ℝ} (hu : 0 ≤ u) (hWW : W ≤ W') (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : r' ≤ r) {α : ℝ} {p Pb : ℕ} {f : ℝ} (h : u ≤ QPS2.env W ε r α p Pb f) :
    u ≤ QPS2.env W' ε r' α p Pb f := by
  by_cases hW : 0 ≤ W
  · exact h.trans (env_rate_mono hW hWW hε hε1 hr α p Pb f)
  · rw [not_le] at hW
    have hpos : 0 < ε ^ (r * max (max (p : ℝ) (Pb : ℝ)) f) := Real.rpow_pos_of_pos hε _
    have h0 : W * |α| * ε ^ (r * max (max (p : ℝ) (Pb : ℝ)) f) ≥ 0 := le_trans hu h
    have hα : |α| = 0 := by
      by_contra hne
      have ha : 0 < |α| := lt_of_le_of_ne (abs_nonneg α) (Ne.symm hne)
      have : W * |α| * ε ^ (r * max (max (p : ℝ) (Pb : ℝ)) f) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hW ha) hpos
      linarith
    have hu0 : u = 0 := by
      have : u ≤ 0 := by
        have e : QPS2.env W ε r α p Pb f = 0 := by unfold QPS2.env; rw [hα]; ring
        linarith
      linarith
    unfold QPS2.env
    rw [hα, hu0]
    ring_nf
    exact le_refl _

/-- The bound of an atom is antitone in the rate, monotone in `W` and in the ledger entry of a table. -/
theorem aBd_rate_mono {W W' ε r r' : ℝ} (hW : 0 ≤ W) (hWW : W ≤ W') (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : r' ≤ r) {κ : Type} (φ : κ → Fin L → ℝ) (Y : GState L) {tb tb' : κ → Y.st.aIdx → ℝ} {c : κ}
    {j : Y.st.aIdx} (htb : (Y.st.atom j).IsTable → tb c j ≤ tb' c j) :
    QFEcFrz.aBd W ε r φ Y tb c j ≤ QFEcFrz.aBd W' ε r' φ Y tb' c j := by
  by_cases ht : (Y.st.atom j).IsTable
  · rw [QFEcFrz.aBd_tab ht, QFEcFrz.aBd_tab ht]
    exact htb ht
  · rw [QFEcFrz.aBd_ntab ht, QFEcFrz.aBd_ntab ht]
    exact env_rate_mono hW hWW hε hε1 hr _ _ _ _

/-- **`Inv` is antitone in the rate**, monotone in `W` and in the table entries (same correspondence,
same sectors). -/
theorem inv_rate_mono {W W' ε r r' : ℝ} (hWW : W ≤ W') (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : r' ≤ r) {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {σ : Sec}
    {Y Y' : GState L} {tb tb' : κ → Y.st.aIdx → ℝ} {e : LocIso (UL L) Y Y'}
    (htb : ∀ c ∈ S, ∀ j, (Y.st.atom j).IsTable → tb c j ≤ tb' c j)
    (h : QFEcFrz.Inv W ε r S φ dv σ tb e) : QFEcFrz.Inv W' ε r' S φ dv σ tb' e := by
  obtain ⟨ua, uo, up, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨ua, uo, up, h1, h2, h3, h4, h5, h6, fun c hc j => ?_,
    fun c hc i => le_env_rate (h2 c i) hWW hε hε1 hr (h8 c hc i),
    fun c hc q => le_env_rate (h3 c q) hWW hε hε1 hr (h9 c hc q), h10, h11, h12⟩
  by_cases ht : (Y.st.atom j).IsTable
  · have := h7 c hc j
    rw [QFEcFrz.aBd_tab ht] at this
    rw [QFEcFrz.aBd_tab ht]
    exact this.trans (htb c hc j ht)
  · have := h7 c hc j
    rw [QFEcFrz.aBd_ntab ht] at this
    rw [QFEcFrz.aBd_ntab ht]
    exact le_env_rate (h1 c j) hWW hε hε1 hr this

/-! ## 2. The canonical ledger with clock-indexed constants and rates -/

/-- **The canonical additive ledger before the pass of each clock, with the constant `Wz j` and the rate
`rz j` at the step of clock `j`** (`QFEcPassW.ledAW` when the rate is constant: `ledAR_const`). -/
def ledAR (T : TwoRun L) {κ : Type} (Wz rz : ℕ → ℝ) (ε : ℝ) (φ : κ → Fin L → ℝ) :
    ∀ j : ℕ, κ → (T.rA j).Y.st.aIdx → ℝ
  | 0 => fun _ _ => 0
  | j + 1 => QFEcFrz.ledgNext T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) (Wz j) ε (rz j) φ
      (QFEcFrz.stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j))
      (QFEcFrz.ledgPass (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st)
        (ledAR T Wz rz ε φ j))

/-- The canonical table ledger of a two-run with clock-indexed constants and rates. -/
def ledCR (T : TwoRun L) {κ : Type} (Wz rz : ℕ → ℝ) (ε : ℝ) (φ : κ → Fin L → ℝ) : QFEcFrz.TLedg T κ :=
  ⟨ledAR T Wz rz ε φ, fun j =>
    QFEcFrz.ledgPass (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st) (ledAR T Wz rz ε φ j)⟩

/-- At a constant rate the ledger is the ledger of round four. -/
theorem ledAR_const (T : TwoRun L) {κ : Type} (Wz : ℕ → ℝ) (ε us : ℝ) (φ : κ → Fin L → ℝ) :
    ∀ j, ledAR T Wz (fun _ => us) ε φ j = QFEcPassW.ledAW T Wz ε us φ j
  | 0 => rfl
  | j + 1 => by
      show QFEcFrz.ledgNext _ _ _ _ _ _ _ _ _ _ _ (QFEcFrz.ledgPass _ _ (ledAR T Wz (fun _ => us) ε φ j)) =
        QFEcFrz.ledgNext _ _ _ _ _ _ _ _ _ _ _ (QFEcFrz.ledgPass _ _ (QFEcPassW.ledAW T Wz ε us φ j))
      rw [ledAR_const T Wz ε us φ j]

/-- At `ledCR` the step facts of a clock at `(Wz j, rz j)` are the base facts and `AsgFin`. -/
theorem stepFacts_ledCR (T : TwoRun L) {κ : Type} (Wz rz : ℕ → ℝ) (ε : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (j : ℕ) (hb : QFEcFrz.StepBase T j)
    (hfin : QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)) :
    QFEcFrz.StepFacts T (Wz j) ε (rz j) S φ (ledCR T Wz rz ε φ) j :=
  ⟨hb, QFEcFrz.carry_ledgNext T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) (Wz j) ε (rz j) S φ _ _,
    QFEcFrz.budget_ledgNext T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) (Wz j) ε (rz j) S φ _
      (QFEcFrz.cover_stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) hfin) _⟩

/-! ## 3. The pass leaf with history and rates; the engine -/

section Run
variable (T : TwoRun L)

/-- **The run-level conclusion with clock-indexed constants and rates**: `Inv` at `(Wa j, ra j)` before the
pass of every clock `j ≤ N`, at `(Wz j, rz j)` after the pass of every clock `j < N`. -/
def EngOutR (N : ℕ) (Wa Wz ra rz : ℕ → ℝ) (ε : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ) : Prop :=
  (∀ j, j ≤ N → ∃ e : LocIso (UL L) (T.rA j).Y (T.rB j).Y,
    QFEcFrz.Inv (Wa j) ε (ra j) S φ dv (pl.σ j) (Λ.a j) e) ∧
  ∀ j, j < N → ∃ e1 : LocIso (UL L) (T.zA j) (T.zB j),
    QFEcFrz.Inv (Wz j) ε (rz j) S φ dv (pl.σP j) (Λ.z j) e1

/-- **FROZEN LEAF OF RECORD (round five): the pass with history, clock-indexed constants and rates.** At
clock `j < N`, under the engine's conclusion below `j` and equal registers at `j`, the completed pass
carries `Inv` at `(Wa j, ra j)` to `Inv` at `(Wz j, rz j)`. The rate may drop (`rz j ≤ ra j` in `EngInHR`);
that drop is what pays the window amplification of `Q`-words over old pending seeds (D-EC3). -/
def PassHR {N : ℕ} (ok : T.OK N) (Wa Wz ra rz : ℕ → ℝ) (ε : ℝ) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ) : Prop :=
  ∀ j (hj : j < N), EngOutR T j Wa Wz ra rz ε S φ dv pl Λ → (T.rB j).F = (T.rA j).F →
    ∀ e1 : LocIso (UL L) (T.rA j).Y (T.rB j).Y,
      QFEcFrz.Inv (Wa j) ε (ra j) S φ dv (pl.σ j) (Λ.a j) e1 →
      QFEcFrz.Inv (Wz j) ε (rz j) S φ dv (pl.σP j) (Λ.z j)
        (passIsoN (TwoRun.ctx ok j hj e1) (T.πA j) (T.πB j))

/-- The arithmetic of the constants and rates: `0 ≤ Wz j ≤ Wa (j+1)`, `rz j ≤ ra j`, `ra (j+1) ≤ rz j`,
`0 ≤ rz j`. -/
def CstR (N : ℕ) (Wa Wz ra rz : ℕ → ℝ) : Prop :=
  ∀ j, j < N → 0 ≤ Wz j ∧ Wz j ≤ Wa (j + 1) ∧ rz j ≤ ra j ∧ ra (j + 1) ≤ rz j ∧ 0 ≤ rz j

/-- The leaves of a two-run at a ledger, with rates. -/
def EngInHR (N : ℕ) (Wa Wz ra rz : ℕ → ℝ) (ε : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ) : Prop :=
  ∃ ok : T.OK N, pl.Step N ∧ CstR N Wa Wz ra rz ∧
    QFEcFrz.Start T (Wa 0) ε (ra 0) S φ dv (pl.σ 0) Λ ∧ PassHR T ok Wa Wz ra rz ε S φ dv pl Λ ∧
    ∀ j, j < N → QFEcFrz.StepFacts T (Wz j) ε (rz j) S φ Λ j

/-- The leaves at the canonical ledger with rates (`OK`, plan, constants and rates, `Start`, `PassHR`, and per
clock `StepBase` and `AsgFin`). -/
def EngInCHR (N : ℕ) (Wa Wz ra rz : ℕ → ℝ) (ε : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) (pl : SPlan) : Prop :=
  ∃ ok : T.OK N, pl.Step N ∧ CstR N Wa Wz ra rz ∧
    QFEcFrz.Start T (Wa 0) ε (ra 0) S φ dv (pl.σ 0) (ledCR T Wz rz ε φ) ∧
    PassHR T ok Wa Wz ra rz ε S φ dv pl (ledCR T Wz rz ε φ) ∧
    ∀ j, j < N → QFEcFrz.StepBase T j ∧ QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)

end Run

/-- **TO PROVE (worker `QFEcHr`): the engine with rates.** The induction of `QFEcAuditR4.engineH`, with
`QFEcFrz.step` at `(Wz j, rz j)` and `inv_rate_mono` to `(Wa (j+1), ra (j+1))`. -/
def EngineHRStmt (L : ℕ) : Prop :=
  ∀ (T : TwoRun L) (N : ℕ) (Wa Wz ra rz : ℕ → ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ),
      EngInHR T N Wa Wz ra rz ε S φ dv pl Λ → EngOutR T N Wa Wz ra rz ε S φ dv pl Λ

/-! ## 4. The row level -/

section Row
variable (ρ : QPFRow.FormalRow)

/-- **FROZEN, THE LEAVES OF RECORD OF ROUND FIVE (row level)**: at every pair of `Pr`, constants below `Wt`,
rates above `rt`, and a plan with the leaves `EngInCHR` of the all-frozen pair. -/
def EngLeavesHR (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (Wa Wz ra rz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ) (Wt rt ε : ℝ)
    (φ : ρ.κ → Fin ρ.L → ℝ) : Prop :=
  ∀ x y, Pr x y → (∀ j, j ≤ ρ.clock → Wa x y j ≤ Wt ∧ rt ≤ ra x y j) ∧
    (∀ j, j < ρ.clock → Wz x y j ≤ Wt ∧ rt ≤ rz x y j) ∧
    ∃ pl : SPlan, EngInCHR (QFEcFrz.two ρ cn (fr x) x y) ρ.clock (Wa x y) (Wz x y) (ra x y) (rz x y) ε S φ
      (fun k => |x k - y k|) pl

end Row

/-- **TO PROVE (worker `QFEcHr`): the statement of record from the leaves with rates.** `QFEcFrz.Eng` at the
common bounds `Wt` and `rt` (the canonical ledger `ledC … Wt ε rt φ` dominates `ledCR`: `QFEcFrz.ledgNext`
is monotone in the constant, antitone in the rate, monotone in the entries). -/
def EngOfLeavesHRStmt : Prop :=
  ∀ (ρ : QPFRow.FormalRow) (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (Wa Wz ra rz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ) (Wt rt ε : ℝ)
    (φ : ρ.κ → Fin ρ.L → ℝ), 0 < ε → ε ≤ 1 → 0 ≤ rt →
    EngLeavesHR ρ cn Pr S fr Wa Wz ra rz Wt rt ε φ → QFEcFrz.Eng ρ cn Pr S fr Wt ε rt φ

/-- **TO PROVE (worker `QFEcHr`): the leaves of record of round four are the constant-rate case.** -/
def EngLeavesHRofMStmt : Prop :=
  ∀ (ρ : QPFRow.FormalRow) (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ) (Wt ε us : ℝ)
    (φ : ρ.κ → Fin ρ.L → ℝ), 0 ≤ us →
    QFEcAuditR4.EngLeavesM ρ cn Pr S fr Wa Wz Wt ε us φ →
      EngLeavesHR ρ cn Pr S fr Wa Wz (fun _ _ _ => us) (fun _ _ _ => us) Wt us ε φ

/-! ## 5. The scalar statement behind the rate drop (D-EC3) -/

/-- **TO PROVE (worker `QFEcWr`): a rate drop pays the window amplification of a word, whatever the grade of
its seed.** Shells `i` of grades `tg i ≥ 1` with local columns `Γ^{tg i} cr i ≤ A W ε^{(r − κ) tg i}` (the
record's envelope at rate `r`, amplified by the window `ε^{-κ tg i}`, up to the constant `A`), majorant base
`Γ ≤ ε^{B1}` with `r' ≤ B1`, and the side condition `Σ_i A ε^{(r − κ − r') tg i} ≤ θ`: the sum-form shell
clause of `QFEcMod.word_env_sum` holds at the output rate `r'` and the flat profile, for every seed grade
`ps` (in particular `ps = 0`). At `r' = r` the side condition fails for `κ > 0`, `A ≥ 1`, `θ < 1`. -/
def QWordRateStmt : Prop :=
  ∀ {m : ℕ} (cr : Fin m → ℝ) (tg : Fin m → ℕ) (ps : ℕ) (W θ A Γ ε r r' κ B1 : ℝ),
    0 < ε → ε ≤ 1 → 0 ≤ W → 0 ≤ Γ → Γ ≤ ε ^ B1 → 0 ≤ r' → r' ≤ B1 →
    (∀ i, 0 ≤ cr i) →
    (∀ i, Γ ^ tg i * cr i ≤ A * W * ε ^ ((r - κ) * (tg i : ℝ))) →
    (∑ i, A * ε ^ ((r - κ - r') * (tg i : ℝ))) ≤ θ →
    ∑ i, Γ ^ (ps + ∑ j, tg j) * cr i ≤ θ * W * ε ^ (r' * ((ps + ∑ j, tg j : ℕ) : ℝ))

/-! ## 6. The radius-frozen pair (proposal, decision D-EC7) -/

section RowR
variable (ρ : QPFRow.FormalRow)

/-- **The radius-frozen all-frozen pair**: as `QFEcFrz.two`, but the second run uses the parameter record
(window radii) and the gate disorder of the FIRST sample; the second sample enters through the start only. -/
def twoR (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) : TwoRun ρ.L where
  par := ρ.par'
  par' := ρ.par'
  W := QPFRow.W ρ x
  W' := QPFRow.W ρ x
  R := frzProv p
  R1 := frzProv p
  cn := cn
  ω := ρ.emb x
  ω' := ρ.emb x
  o := 0
  o' := 0
  Y0 := QPFRow.start ρ x
  Y0' := QPFRow.start ρ y
  F0 := I1Geom.reg0
  H := ρ.hist
  hm := SameMeta.refl _
  hpar := rfl

/-- Equal rotation tuples at every clock. -/
theorem twoR_rot (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) (j : ℕ) :
    (twoR ρ cn p x y).tB j = (twoR ρ cn p x y).tA j := by
  funext i
  -- through `p (j, _)`: a bare `rfl` makes the kernel compare the states `zB j`, `zA j` first (~4 s)
  exact (rfl : _ = p (j, ((twoR ρ cn p x y).bs j).get i)).trans rfl

/-- On the diagonal the radius-frozen pair is the all-frozen pair. -/
theorem twoR_diag (cn : TabMode) (p : Bix → Frm ρ.L) (x : ρ.κ → ℝ) :
    twoR ρ cn p x x = QFEcFrz.two ρ cn p x x := rfl

/-- The two runs of `twoR` have the same parameter record and the same gate disorder. -/
theorem twoR_W (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) :
    (twoR ρ cn p x y).W' = (twoR ρ cn p x y).W ∧ (twoR ρ cn p x y).ω' = (twoR ρ cn p x y).ω :=
  ⟨rfl, rfl⟩

/-- **The engine at the radius-frozen pair (proposal)**: `QFEcFrz.EngL`'s body at `twoR`, canonical ledger. -/
def EngRF (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (W ε us : ℝ) (φ : ρ.κ → Fin ρ.L → ℝ) : Prop :=
  ∀ x y, Pr x y → ∃ pl : SPlan,
    QFEcFrz.EngOut (twoR ρ cn (fr x) x y) ρ.clock W ε us S φ (fun k => |x k - y k|) pl
      (QFEcFrz.ledC (twoR ρ cn (fr x) x y) W ε us φ)

end RowR

end QFEcR5
