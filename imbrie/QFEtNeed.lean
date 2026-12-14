import imbrie.QFTyIAudit3
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRS4C
import imbrie.QRS4CInv
import imbrie.QRS4CRead
import imbrie.QRS4CStep
import imbrie.QRS5Step
import imbrie.QUCoreRest
import imbrie.QUCoreRow
import imbrie.QUCoreStep
import imbrie.QUGCbStmt
import imbrie.QUNearDef
import imbrie.QUO2aRun
import imbrie.SLPolar

/-! # QFEtNeed · round four, Type I end of the two-sample engine: what the core rows read (scoping)

QA workflow, lead `engtyi` (Fable), scoping call of round four. Memo: `imbrie/QF_ET_scope_r4.md`. New file;
nothing existing is edited. The engine statement itself belongs to the `engcore` lead; this file states what
Type I's two consumers `QRS4C.SampHP` and `QRS4C.SampTR` need from it, in the weakest form I could find, and
proves "need ⇒ consumer's field".

**§1. The need at one pair** (generic column type `κ`, one correspondence `E : LocIso (UL L) Y Y'`):
* `HPAt m W ε us S φ dv E`: nonnegative coefficients `ua` with the linear NORM bound and the envelope
  `W |α| ε^{us · max(grade, floor)}` **on the high positive atoms only** (their weight is the atom's own `α`: no
  table weight is read, `tW_highPos`).
* `TRAt m S dv u v βFT E j₀`: nonnegative coefficients `wa` with the linear norm bound on the atoms that are
  neither high positive nor `j₀` nor blind at both points, and the sector `Σ 2·wa ≤ βFT` over those atoms. No
  envelope shape is asked: the sector is asked directly.
* `hpAt_of_inv`: `QRS4CInv.SampInvE` (any table constant `Ct`, any sectors `σ`) gives `HPAt`.

**§2. Need ⇒ consumer** (generic `F`, any provider family `Rx`, any table modes `cn`):
* `NeedHP`, **`sampHP_of_need`**: `NeedHP` + `QRS4C.HPSecEnv` (W3's interface, at ANY table constant) ⇒ `SampHP`.
* `hpSecEnv_ct`: `HPSecEnv` does not depend on the table constant.
* `NeedTR`, **`sampTR_of_need`**: `NeedTR ⇒ SampTR` (this is the bridge `sampTR_of_inv` that
  `QR_S4C_log.md` W1.4 lists as missing, in a form that does not fix the envelope).
* `TRSecEnv` (the analogue of `HPSecEnv` for the table half, at `SampInvE`'s envelope), `needTR_of_inv`, and
  the necessary condition **`trSecEnv_item`**: `TRSecEnv` forces `2 · env(atom) ≤ βFT c` for EVERY atom that is
  not high positive, not the core table and not blind at both points. With `SampInvE`'s envelope (tables:
  `W · Ct · |core| · ε^{us · floor over cell ∪ core}`) this is the obstruction for reader tables (memo §4).

**§3. Engine leaves ⇒ the per-pair invariant** (`inv_of_sampIn`, generic `F`), the sector plan `planOf` with
its arithmetic `planOf_step` (the consumer reads no sector, so any pass growth law gives a plan).

**§4. Consumer checks**: `coreDisjunct_R3_need` (the consumer of record `QFTyIAudit3.coreDisjunct_R3`, tables
off, with `hHP` replaced by `NeedHP` + `HPSecEnv`), `coreRowRad_F3g_need` (`QFTyICore.coreRowRad_F3g_S4` at any
provider family and any table modes with BOTH `hHP`, `hTR` replaced by the needs), and `not_h0_off` (the
hypothesis `h₀` of the proved W4 producer `QRS4C.coreTab_two` cannot hold at the tables-off mode of
`coreDisjunct_R3`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QFEtNeed
open QPT1Price QPRLT1 QUO2aRun I1OpStep I1OpRun QUCore
open I1RLDefs QUNear QRD8 ImbrieModel.SLPolar QRS4C

/-! ## 1. The need at one pair -/

section At
variable {L : ℕ}

/-- **On a high positive atom the envelope weight is the atom's own weight** (no table constant). -/
theorem tW_highPos {X : State L} {m : ℕ} {j : X.aIdx} (Ct : ℝ) (h : QUCore.HighPos X m j) :
    tW Ct (X.atom j) = (X.atom j).weight := by
  obtain ⟨p, x, α, I0, hk, -⟩ := h
  simp only [tW, hk]

/-- A conditional is below a bound when both branches are. -/
theorem ite_le_of {p : Prop} [Decidable p] {a b c : ℝ} (h1 : p → a ≤ c) (h2 : ¬ p → b ≤ c) :
    ite p a b ≤ c := by
  split_ifs with h
  · exact h1 h
  · exact h2 h

/-- **What `SampHP` reads of the engine at one pair.** -/
def HPAt (m : ℕ) (W ε us : ℝ) {κ : Type*} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    {Y Y' : GState L} (E : LocIso (UL L) Y Y') : Prop :=
  ∃ ua : κ → Y.st.aIdx → ℝ, (∀ c j, 0 ≤ ua c j) ∧
    (∀ j, QUCore.HighPos Y.st m j →
      ‖(Y'.st.atom (eaU E j)).op - (Y.st.atom j).op‖ ≤ ∑ c ∈ S, ua c j * dv c) ∧
    (∀ c ∈ S, ∀ j, QUCore.HighPos Y.st m j →
      ua c j ≤ QPS2.env W ε us (Y.st.atom j).weight (Y.st.atom j).grade 0 (sFloor (φ c) (aSupp Y j)))

/-- **`SampInvE` gives `HPAt`**, whatever its table constant and its sectors. -/
theorem hpAt_of_inv {m : ℕ} {W ε us Ct : ℝ} {κ : Type*} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ}
    {σ : Sec} {Y Y' : GState L} {E : LocIso (UL L) Y Y'} (h : SampInvE W ε us Ct S φ dv σ E) :
    HPAt m W ε us S φ dv E := by
  obtain ⟨ua, -, -, hua, -, -, hI1, -, -, hI2, -, -, -, -, -⟩ := h
  refine ⟨ua, hua, fun j _ => hI1 j, fun c hc j hj => ?_⟩
  have := hI2 c hc j
  rwa [tW_highPos Ct hj] at this

/-- **What `SampTR` reads of the engine at one pair** (`j₀` is the core table, `u`, `v` the row's labels). -/
def TRAt (m : ℕ) {κ : Type*} (S : Finset κ) (dv : κ → ℝ) (u v : Config L) (βFT : κ → ℝ)
    {Y Y' : GState L} (E : LocIso (UL L) Y Y') (j₀ : Y.st.aIdx) : Prop :=
  ∃ wa : κ → Y.st.aIdx → ℝ, (∀ c j, 0 ≤ wa c j) ∧
    (∀ j, ¬ QUCore.HighPos Y.st m j → j ≠ j₀ → ¬ Blind2 E u v j →
      ‖(Y'.st.atom (eaU E j)).op - (Y.st.atom j).op‖ ≤ ∑ c ∈ S, wa c j * dv c) ∧
    (∀ c ∈ S, ∑ j ∈ Finset.univ.filter
        (fun j => (¬ QUCore.HighPos Y.st m j ∧ j ≠ j₀) ∧ ¬ Blind2 E u v j), 2 * wa c j ≤ βFT c)

end At

/-! ## 2. Need ⇒ consumer -/

section Need
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

variable (F par' γ L e r) in
/-- **NEED (high positive half).** At every radial pair of `D`, a correspondence of the two all-frozen row
states (frames `π x x`) with `HPAt` at the column distances `|x c| |u − 1|`. -/
def NeedHP (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (W ε us : ℝ) (φ : coords e → Fin L → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∃ E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y,
      HPAt m W ε us S φ (fun c => |x c| * |u - 1|) E

/-- **`NeedHP` from the per-pair invariant** (`hinv` of `QRS4C.sampHP_of_inv`, with the table constant allowed
to depend on the pair). -/
theorem needHP_of_inv (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) {W ε us : ℝ} {φ : coords e → Fin L → ℝ}
    (hinv : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ∃ (Ct : ℝ) (σ : Sec) (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y),
        SampInvE W ε us Ct S φ (fun c => |x c| * |u - 1|) σ E) :
    NeedHP F par' γ L e r T D S Rx cn m W ε us φ := by
  intro x hx u hu hux
  obtain ⟨Ct, σ, E, hE⟩ := hinv x hx u hu hux
  exact ⟨E, hpAt_of_inv hE⟩

/-- **`HPSecEnv` does not read the table constant** (the sum runs over high positive atoms, whose envelope
weight is their own `α`). -/
theorem hpSecEnv_ct (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) {W ε us : ℝ} (Ct Ct' : ℝ)
    {φ : coords e → Fin L → ℝ} {βF : coords e → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (h : HPSecEnv F par' γ L e r T D S Rx cn m W ε us Ct φ βF) :
    HPSecEnv F par' γ L e r T D S Rx cn m W ε us Ct' φ βF := by
  intro x hx u hu hux E ua hua henv c hc
  have hs := h x hx u hu hux E
    (fun c j => if QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j
      then ua c j else 0)
    (fun c j => ite_nonneg (hua c j) le_rfl)
    (fun c hc j => ite_le_of
      (fun hj => by
        have := henv c hc j
        rwa [tW_highPos Ct' hj, ← tW_highPos Ct hj] at this)
      (fun _ => QPS2.env_nonneg hW hε _ _ _ _)) c hc
  refine le_of_eq_of_le ?_ hs
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_filter.1 hj).2.1
  simp [hj']

/-- **`SampHP` from the need and W3's interface** (W3's interface at any table constant). -/
theorem sampHP_of_need (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (βF : coords e → ℝ) {W ε us Ct : ℝ}
    {φ : coords e → Fin L → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hneed : NeedHP F par' γ L e r T D S Rx cn m W ε us φ)
    (hsec : HPSecEnv F par' γ L e r T D S Rx cn m W ε us Ct φ βF) :
    SampHP F par' γ L e r T D S Rx cn m βF := by
  intro x hx u hu hux
  obtain ⟨E, ua, hua, hI1, hI2⟩ := hneed x hx u hu hux
  have hs := hsec x hx u hu hux E
    (fun c j => if QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j
      then ua c j else 0)
    (fun c j => ite_nonneg (hua c j) le_rfl)
    (fun c hc j => ite_le_of
      (fun hj => by
        have := hI2 c hc j hj
        rwa [← tW_highPos Ct hj] at this)
      (fun _ => QPS2.env_nonneg hW hε _ _ _ _))
  refine ⟨eaU E, fun c j => if Blind2 E (labL r.2.2.1) (labL r.2.2.2) j then 0 else 2 * ua c j,
    fun j => highPos_eaU E m j, fun c j => ?_, fun j hj => ?_, fun c hc => ?_⟩
  · exact ite_nonneg le_rfl (mul_nonneg (by norm_num) (hua c j))
  · by_cases hb : Blind2 E (labL r.2.2.1) (labL r.2.2.2) j
    · refine (readMove_blind E _ _ j hb.1 hb.2).trans (le_of_eq ?_)
      simp [hb]
    · calc _ ≤ 2 * ‖((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom
              (eaU E j)).op -
            ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).op‖ := dd_sub_le _ _ _ _
        _ ≤ 2 * ∑ c ∈ S, ua c j * (|x c| * |u - 1|) :=
            mul_le_mul_of_nonneg_left (hI1 j hj) (by norm_num)
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp [hb, mul_assoc]
  · refine le_of_eq_of_le ?_ (hs c hc)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j <;>
      by_cases h2 : Blind2 E (labL r.2.2.1) (labL r.2.2.2) j <;> simp [h1, h2]

variable (F par' γ L e r) in
/-- **NEED (table half).** At every radial pair of `D`: a correspondence `E` of the two all-frozen row
states (frames `π x x`), a core table `j₀` (not high positive) reading the all-frozen `lamD` at `x` and whose
image reads it at `y`, and `TRAt` at the column distances `|x c| |u − 1|` and the rates `βFT`. -/
def NeedTR (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (βFT : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∃ (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y)
      (j₀ : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx),
      ¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j₀ ∧
      dd ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j₀).op
          (labL r.2.2.1) (labL r.2.2.2) =
        QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x k τ₀ ∧
      dd ((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom (eaU E j₀)).op
          (labL r.2.2.1) (labL r.2.2.2) =
        QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) k τ₀ ∧
      TRAt m S (fun c => |x c| * |u - 1|) (labL r.2.2.1) (labL r.2.2.2) βFT E j₀

/-- **`SampTR` from the need** (the bridge `sampTR_of_inv` of `QR_S4C_log.md` W1.4, envelope-free). -/
theorem sampTR_of_need (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (βFT : coords e → ℝ) (hneed : NeedTR F par' γ L e r T D S Rx cn τ₀ m βFT) :
    SampTR F par' γ L e r T D S Rx cn τ₀ m βFT := by
  intro x hx u hu hux
  obtain ⟨E, j₀, hnh, hdx, hdy, wa, hwa, hI1, hsec⟩ := hneed x hx u hu hux
  refine ⟨eaU E, j₀, fun c j => if Blind2 E (labL r.2.2.1) (labL r.2.2.2) j then 0 else 2 * wa c j,
    fun j => highPos_eaU E m j, hnh, hdx, hdy, fun c j => ?_, fun j hj hj0 => ?_, fun c hc => ?_⟩
  · exact ite_nonneg le_rfl (mul_nonneg (by norm_num) (hwa c j))
  · by_cases hb : Blind2 E (labL r.2.2.1) (labL r.2.2.2) j
    · refine (readMove_blind E _ _ j hb.1 hb.2).trans (le_of_eq ?_)
      simp [hb]
    · calc _ ≤ 2 * ‖((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom
              (eaU E j)).op -
            ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).op‖ := dd_sub_le _ _ _ _
        _ ≤ 2 * ∑ c ∈ S, wa c j * (|x c| * |u - 1|) :=
            mul_le_mul_of_nonneg_left (hI1 j hj hj0 hb) (by norm_num)
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp [hb, mul_assoc]
  · refine le_of_eq_of_le ?_ (hsec c hc)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j <;>
      by_cases h0 : j = j₀ <;>
      by_cases h2 : Blind2 E (labL r.2.2.1) (labL r.2.2.2) j <;> simp [h1, h0, h2]

variable (F par' γ L e r) in
/-- **The table sector from the envelope** (the analogue of `QRS4C.HPSecEnv` for the table half, at
`SampInvE`'s envelope with the table constant `Ct`): for every pair, every correspondence, every `j₀` reading
`lamD` at both points and every coefficient family under the envelope, twice the coefficients of the atoms
that are not high positive, not `j₀` and not blind at both points sum, per column, to at most `βFT c`. -/
def TRSecEnv (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (W ε us Ct : ℝ) (φ : coords e → Fin L → ℝ) (βFT : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∀ (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y)
      (j₀ : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx)
      (ua : coords e → (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx → ℝ),
      (∀ c j, 0 ≤ ua c j) →
      (∀ c ∈ S, ∀ j, ua c j ≤ QPS2.env W ε us
        (tW Ct ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j))
        ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).grade 0
        (sFloor (φ c) (aSupp
          (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y j))) →
      dd ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j₀).op
          (labL r.2.2.1) (labL r.2.2.2) =
        QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x k τ₀ →
      dd ((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom (eaU E j₀)).op
          (labL r.2.2.1) (labL r.2.2.2) =
        QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) k τ₀ →
      ∀ c ∈ S, ∑ j ∈ Finset.univ.filter (fun j =>
          (¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j ∧ j ≠ j₀) ∧
            ¬ Blind2 E (labL r.2.2.1) (labL r.2.2.2) j), 2 * ua c j ≤ βFT c

/-- **`NeedTR` from the per-pair invariant, the two-point core table and the table sector.** `hct` is the
conclusion of `QRS4C.coreTab_two` at every pair and every correspondence. -/
theorem needTR_of_inv (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (βFT : coords e → ℝ) {W ε us Ct : ℝ} {φ : coords e → Fin L → ℝ}
    (hinv : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ∃ (σ : Sec) (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y),
        SampInvE W ε us Ct S φ (fun c => |x c| * |u - 1|) σ E)
    (hct : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ∀ E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y,
      ∃ j₀ : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx,
        ¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j₀ ∧
        dd ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j₀).op
            (labL r.2.2.1) (labL r.2.2.2) =
          QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x k τ₀ ∧
        dd ((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom (eaU E j₀)).op
            (labL r.2.2.1) (labL r.2.2.2) =
          QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) k τ₀)
    (hsec : TRSecEnv F par' γ L e r T D S Rx cn τ₀ m W ε us Ct φ βFT) :
    NeedTR F par' γ L e r T D S Rx cn τ₀ m βFT := by
  intro x hx u hu hux
  obtain ⟨σ, E, ua, -, -, hua, -, -, hI1, -, -, hI2, -, -, -, -, -⟩ := hinv x hx u hu hux
  obtain ⟨j₀, hnh, hdx, hdy⟩ := hct x hx u hu hux E
  exact ⟨E, j₀, hnh, hdx, hdy, ua, hua, fun j _ _ _ => hI1 j,
    hsec x hx u hu hux E j₀ ua hua hI2 hdx hdy⟩

/-- **Necessary condition of `TRSecEnv`.** Every atom that is not high positive, not the core table and not
blind at both points must have twice its own `SampInvE` envelope below the rate `βFT c`, for every column
`c ∈ S`. (Take the coefficient family equal to the envelope on that atom and `0` elsewhere.) -/
theorem trSecEnv_item (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    {W ε us Ct : ℝ} {φ : coords e → Fin L → ℝ} {βFT : coords e → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hsec : TRSecEnv F par' γ L e r T D S Rx cn τ₀ m W ε us Ct φ βFT)
    {x : coords e → ℝ} (hx : x ∈ D) {u : ℝ} (hu : 0 < u) (hux : dil S u x ∈ D)
    (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y)
    (j₀ : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx)
    (hdx : dd ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j₀).op
          (labL r.2.2.1) (labL r.2.2.2) =
        QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x k τ₀)
    (hdy : dd ((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom (eaU E j₀)).op
          (labL r.2.2.1) (labL r.2.2.2) =
        QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) k τ₀)
    (j : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx)
    (hj : ¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j)
    (hj0 : j ≠ j₀) (hb : ¬ Blind2 E (labL r.2.2.1) (labL r.2.2.2) j) {c : coords e} (hc : c ∈ S) :
    2 * QPS2.env W ε us (tW Ct ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j))
        ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).grade 0
        (sFloor (φ c) (aSupp
          (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y j)) ≤
      βFT c := by
  have key := hsec x hx u hu hux E j₀
    (fun c' j' => if j' = j then QPS2.env W ε us
        (tW Ct ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j'))
        ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j').grade 0
        (sFloor (φ c') (aSupp
          (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y j'))
      else 0)
    (fun c' j' => ite_nonneg (QPS2.env_nonneg hW hε _ _ _ _) le_rfl)
    (fun c' _ j' => ite_le_of (fun _ => le_rfl) (fun _ => QPS2.env_nonneg hW hε _ _ _ _)) hdx hdy c hc
  refine le_trans ?_ key
  have hmem : j ∈ Finset.univ.filter (fun j' =>
      (¬ QUCore.HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j' ∧ j' ≠ j₀) ∧
        ¬ Blind2 E (labL r.2.2.1) (labL r.2.2.2) j') :=
    Finset.mem_filter.2 ⟨Finset.mem_univ j, ⟨hj, hj0⟩, hb⟩
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun i _ => ?_) hmem)
  · simp
  · exact mul_nonneg (by norm_num) (ite_nonneg (QPS2.env_nonneg hW hε _ _ _ _) le_rfl)

end Need

/-! ## 3. Engine leaves ⇒ the per-pair invariant; the sector plan -/

section Leaves
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

/-- **The per-pair invariant from the leaves of every pair** (`QRS4C.SampIn`: `OK`, a plan, `SampStart`,
`SampPass`, `SStepFacts`), by the proved step leaf `QRS4C.sampStepLemmaW`. The conclusion is `hinv` of
`QRS4C.sampHP_of_inv` and of `needTR_of_inv`. -/
theorem inv_of_sampIn (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {W ε us Ct : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hus : 0 ≤ us) {φ : coords e → Fin L → ℝ}
    (hin : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      SampIn F par' γ L e r cn (piM F par' γ L e r T Rx cn x x) W ε us Ct S φ x (dil S u x)
        (fun c => |x c| * |u - 1|)) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ∃ (σ : Sec) (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y),
        SampInvE W ε us Ct S φ (fun c => |x c| * |u - 1|) σ E :=
  fun x hx u hu hux => sampInv_row' F par' γ L e r sampStepLemmaW hW hε hε1 hus (hin x hx u hu hux)

/-- The budgets before the passes of a plan generated by a start budget `σ0` and a pass growth law `g`
(`g j σ` = the budget after the pass of clock `j` started at `σ`). -/
def planσ (σ0 : Sec) (g : ℕ → Sec → Sec) : ℕ → Sec
  | 0 => σ0
  | j + 1 => ⟨(g j (planσ σ0 g j)).a + (g j (planσ σ0 g j)).p,
      (g j (planσ σ0 g j)).o + (g j (planσ σ0 g j)).p, (g j (planσ σ0 g j)).p⟩

/-- **The sector plan of a start budget and a pass growth law.** -/
def planOf (σ0 : Sec) (g : ℕ → Sec → Sec) : SPlan where
  σ := planσ σ0 g
  σP := fun j => g j (planσ σ0 g j)

/-- **Its step arithmetic holds at every clock** (with equality). -/
theorem planOf_step (σ0 : Sec) (g : ℕ → Sec → Sec) (N : ℕ) : (planOf σ0 g).Step N := by
  intro j _
  refine ⟨le_of_eq ?_, le_of_eq ?_, le_of_eq ?_⟩ <;> simp [planOf, planσ]

theorem planOf_zero (σ0 : Sec) (g : ℕ → Sec → Sec) : (planOf σ0 g).σ 0 = σ0 := rfl

theorem planOf_pass (σ0 : Sec) (g : ℕ → Sec → Sec) (j : ℕ) :
    (planOf σ0 g).σP j = g j ((planOf σ0 g).σ j) := rfl

end Leaves

/-! ## 4. Consumer checks -/

/-- **The proved W4 producer cannot be applied at the tables-off mode**: its hypothesis
`h₀ : cn k q = true` fails for `cn := fun _ _ => false`, the mode of `QFTyIAudit3.coreDisjunct_R3`. -/
theorem not_h0_off (k : ℕ) (q : Trip) : ¬ ((fun _ _ => false : TabMode) k q = true) := by
  simp

section Core
open QPRLK
open QUGCbStmt QRS5
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **Consumer check (tables off, the consumer of record).** `QFTyIAudit3.coreDisjunct_R3` with `hHP`
replaced by the need `NeedHP` and W3's interface `HPSecEnv` (envelope parameters `We εe ue Cte φe`,
independent of S2's `W ε us`). Every other input verbatim. -/
theorem coreDisjunct_R3_need {P : DisorderLaw} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hneC : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hs : QFTyIR3.StripNeedC Crec P)
    (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))
    (T : Bix → Prop) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m : ℕ) (βF β₁ βFT β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hTT : ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q'))
    (hlam : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k τ₀)
    {We εe ue Cte : ℝ} {φe : coords e → Fin L → ℝ} (hWe : 0 ≤ We) (hεe : 0 ≤ εe)
    (hneed : NeedHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) m We εe ue φe)
    (hsecHP : HPSecEnv (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) m We εe ue Cte φe βF)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hTR : QRS4C.SampTR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ m βFT)
    (hlamS : QRRR.LamSensHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ I d wL)
    (hwL : ∀ b ∈ I, 0 ≤ wL b)
    (hprod₂ : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c)
    (hclos₂ : ∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^
        ((QXFinal3.F3g Crec P QUConst.qStar).bp.κB * M.m)) :
    Nonempty (QCPair.CoreRowRad (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) :=
  QFTyIAudit3.coreDisjunct_R3 hγ hneC hs M T τ₀ m βF β₁ βFT β₂ hW hε hk huv hBS huv' hTT hlam
    (sampHP_of_need T _ M.S _ _ m βF hWe hεe hneed hsecHP)
    hinv hd hend hprod hclos hTR hlamS hwL hprod₂ hclos₂ β_nonneg budget

/-- **Consumer check (any provider family, any table modes).** `QFTyICore.coreRowRad_F3g_S4` with BOTH `hHP`
and `hTR` replaced by the needs (`NeedHP` + `HPSecEnv`, `NeedTR`). Every other input verbatim; in particular
`hres` (`ProvIn` at the mode `cn`) and `hF` stay hypotheses. With a mode `cn` that writes the core's table
canonically, `NeedTR`'s clauses on `j₀` are `QRS4C.coreTab_two`. -/
def coreRowRad_F3g_need {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {P : DisorderLaw}
    {q : QXFinal3.Par} {n : ℕ} {r : RowKey''} {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P q) γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m : ℕ) (βF β₁ βFT β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty)
    (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r)
    (hk : k < jOf (QXFinal3.F3g Crec P q).par e)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3g Crec P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hres : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil M.S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil M.S u x) (Rx (dil M.S u x)) cn ∧
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil M.S u x)
        (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T Rx cn x (dil M.S u x)) cn)
    (hF : ∀ x ∈ D, Fx x = FeR (QXFinal3.F3g Crec P q) par' γ L e r.1 (Rx x) cn x)
    (hlam : ∀ x ∈ D, QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P q) par' γ L e r.1 (Rx x) cn x k τ₀)
    {We εe ue Cte : ℝ} {φe : coords e → Fin L → ℝ} (hWe : 0 ≤ We) (hεe : 0 ≤ εe)
    (hneed : NeedHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn m We εe ue φe)
    (hsecHP : HPSecEnv (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn m We εe ue Cte φe βF)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP D M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hneedT : NeedTR (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn τ₀ m βFT)
    (hlamS : QRRR.LamSensHP (QXFinal3.F3g Crec P q) par' γ L e r.1 T D M.S Rx cn τ₀ I d wL)
    (hwL : ∀ b ∈ I, 0 ≤ wL b)
    (hprod₂ : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S,
      (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c)
    (hclos₂ : ∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P q).P γ).ε ^ ((QXFinal3.F3g Crec P q).bp.κB * M.m)) :
    QCPair.CoreRowRad (QXFinal3.F3g Crec P q) γ e n D Fx :=
  QFTyICore.coreRowRad_F3g_S4 M Fx T Rx cn τ₀ m βF β₁ βFT β₂ hW hε hγ hne hD hk huv hBS huv' hTT hloc
    hres hF hlam (sampHP_of_need T D M.S Rx cn m βF hWe hεe hneed hsecHP) hinv hd hend hprod hclos
    (sampTR_of_need T D M.S Rx cn τ₀ m βFT hneedT) hlamS hwL hprod₂ hclos₂ β_nonneg budget

end Core

end QFEtNeed
