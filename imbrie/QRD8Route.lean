import imbrie.QPD8bRad
import imbrie.QPD8cSplit
import imbrie.QPS2Inv
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRSplit
import imbrie.QUO2aRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUCoreRest

/-! # QRD8Route · `HighPosRadR` from the frame route, and the core row with the table remainder (D8)

Round of 2026-12-09, item D8 (`QR_D8_log.md`). New file; nothing upstream edited.

**1. `HighPosRadR` (D8B's route form) reduced to the four frame-route components** (S1's bundle shape).
Write `Ψ(z, p)` for the high positive read of the copy at `z` with EVERY birth frozen at the frame tuple `p`
(`psiHP`), and `π x y` for the frames that the intermediate run `M` (`QPD8b.ringFrz`: tested births in-run with
`Rx y`, ring births frozen at the frames of the run at `x`) produces at `y` (`piM`). Proved:
* `hpRead_eq_psiHP`: every provider run's read is `Ψ` at its own frames (P3a (ii), all births frozen);
* `piM_base`: `π x x` is the frame tuple of the run at `x` itself;
* `piM_ring`: at a ring birth (`¬ T b`) `π x y b = π x x b`: ring frames never move (so a frame distance `d`
  vanishing off the tested births is admissible);
* `sensHP_of_itemInv`: S2's per-item invariant `QPS2.ItemInv` between the two all-frozen copies at `y` gives
  the sensitivity of the high positive read, weight `2 W ε^{us·P_b}` per unit frame distance (the invariant's
  sector (I3) and `QUNv.highPos_sub_le`);
* **`highPosRadR_of_frames`**: frozen pair bound `FrozenHP` (S4) + `ItemInv` (S2) + endpoint bound (P6/D7) +
  product/closure ⇒ `QPD8b.HighPosRadR`;
* **`highPosRad_of_frames`**: with `QPD8b.RingInertHP` (S5, taken as a hypothesis in exactly the form
  `QPD8b.highPosRad_of_route` consumes) ⇒ `QUCore.HighPosRad`.

**2. The core row without `OtherTablesBlind`.** `QUCore.coreRowRad_of_highPos` needs the identity
`FeR − lamD = highPos` (`hid`), which holds only under `QCDesc.OtherTablesBlind`; in case (ii) of
`QCRouteC.classify_routeC` (later tables reading the core's block: `LaterTableItems`) the remainder has a table
part (`QPD8c.feR_sub_lam_highPos_tabRest`). Here:
* `remR x := FeR − lamD − highPos` (the table remainder), `remR_eq_tabRest` (it is `QPD8c.tabRest` at the
  core's table), `remR_eq_zero_of_blind`;
* `TabRestRad` (R4 in radial form: the two-point radial modulus of `remR`), `tabRestRad_zero_of_blind`;
* **`coreRowRad_of_rem`**: M4 block, `hF`, `hlam`, `HighPosRad` (rates `β₁`) and `TabRestRad` (rates `β₂`),
  budget on `β₁ + β₂` ⇒ `QCPair.CoreRowRad` (no `hid`, no `OtherTablesBlind`);
* **`coreRowRad_route`**: the assembly: `RingInertHP` + the four frame components + `TabRestRad` ⇒
  `QCPair.CoreRowRad`, the core-row disjunct of `radD` (`QPMergeTop.DanFieldsQC.radD`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL Matrix ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QRD8
open QPT1Price QPRLT1 QPDR ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QUCore QPD8b

/-! ## 1. Frozen read and the frames of the intermediate run -/

section Frames
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

variable (F par' γ L e r) in
/-- **`Ψ(z, p)`**: the high positive read at the row's clock of the copy at `z` with every birth frozen at
`p`. -/
def psiHP (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (z : coords e → ℝ)
    (p : Bix → unitaryGroup (Config L) ℂ) : ℝ :=
  hpRead (F := F) (par' := par') (γ := γ) (r := r) (frzProv p) cn m₁ z

variable (F par' γ L e r) in
/-- **`π x y`**: the frames of the intermediate run `M` (`ringFrz … x y`) along its run at `y`. -/
def piM (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (x y : coords e → ℝ) :
    Bix → unitaryGroup (Config L) ℂ :=
  framesR F par' γ L e r (ringFrz F par' γ L e r T Rx cn x y) cn y

theorem mixProv_true (p : Bix → unitaryGroup (Config L) ℂ) (R : Prov L) :
    mixProv (fun _ => True) (frzProv p) R = frzProv p := by
  funext j q Z
  simp [mixProv]

/-- **Every provider run's read is `Ψ` at its own frames** (P3a (ii) with all births frozen). -/
theorem hpRead_eq_psiHP (R : Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (y : coords e → ℝ) :
    hpRead (F := F) (par' := par') (γ := γ) (r := r) R cn m₁ y =
      psiHP F par' γ L e r cn m₁ y (framesR F par' γ L e r R cn y) := by
  unfold psiHP hpRead
  rw [← mixProv_true (framesR F par' γ L e r R cn y) R, runR_freeze]

/-- **`π x x` is the frame tuple of the run at `x`.** -/
theorem piM_base (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (x : coords e → ℝ) :
    piM F par' γ L e r T Rx cn x x = framesR F par' γ L e r (Rx x) cn x := by
  funext b
  have hrun : ∀ N, runR F par' γ L e r (ringFrz F par' γ L e r T Rx cn x x) cn x N =
      runR F par' γ L e r (Rx x) cn x N := fun N => runR_ringFrz_base T Rx cn x N
  show ringFrz F par' γ L e r T Rx cn x x b.1 b.2
      (FC.wPassC par' (WT F par' γ (ofBox e x))
        (runR F par' γ L e r (ringFrz F par' γ L e r T Rx cn x x) cn x b.1)) =
    Rx x b.1 b.2 (FC.wPassC par' (WT F par' γ (ofBox e x)) (runR F par' γ L e r (Rx x) cn x b.1))
  rw [hrun b.1]
  by_cases hT : T (b.1, b.2)
  · simp only [ringFrz, mixProv, hT, ↓reduceIte]
  · simp only [ringFrz, mixProv, hT, ↓reduceIte]
    rfl

/-- **Ring frames never move**: at a birth outside `T`, `π x y b = π x x b`. -/
theorem piM_ring (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (x y : coords e → ℝ)
    {b : Bix} (hb : ¬ T b) :
    piM F par' γ L e r T Rx cn x y b = piM F par' γ L e r T Rx cn x x b := by
  rw [piM_base]
  show ringFrz F par' γ L e r T Rx cn x y b.1 b.2 _ = _
  have hb' : ¬ T (b.1, b.2) := hb
  simp only [ringFrz, mixProv, hb', ↓reduceIte]
  rfl

end Frames

/-! ## 2. Sensitivity of the high positive read from S2's per-item invariant -/

section Sens
variable {L : ℕ}

/-- **S2 ⇒ sensitivity of `highPos`**: if two states satisfy `QPS2.ItemInv` over the columns `I` with
distances `d ≥ 0`, the high positive reads at any floor differ by at most `Σ_{b∈I} 2 W ε^{us P_b} d_b`. -/
theorem sensHP_of_itemInv {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : Bix → ℝ} (hd : ∀ b ∈ I, 0 ≤ d b) {Y Y' : GState L}
    (h : QPS2.ItemInv W ε us Pf φ I d Y Y') (m : ℕ) (u v : Config L) :
    |highPos Y'.st m u v - highPos Y.st m u v| ≤
      ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * d b := by
  obtain ⟨e, ua, -, -, hua, -, -, hA, -, -, -, -, -, hsec, -, -⟩ := h
  have h1 := QUNv.highPos_sub_le e (ηa := fun j => ∑ b ∈ I, ua b j * d b) hA m u v
  refine h1.trans ?_
  have hnn : ∀ j, 0 ≤ ∑ b ∈ I, ua b j * d b :=
    fun j => Finset.sum_nonneg fun b hb => mul_nonneg (hua b j) (hd b hb)
  have h2 : ∑ j ∈ Finset.univ.filter (fun j => HighPos Y.st m j), ∑ b ∈ I, ua b j * d b ≤
      ∑ j, ∑ b ∈ I, ua b j * d b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hnn j
  have h3 : ∑ j, ∑ b ∈ I, ua b j * d b = ∑ b ∈ I, (∑ j, ua b j) * d b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  have h4 : ∑ b ∈ I, (∑ j, ua b j) * d b ≤ ∑ b ∈ I, W * ε ^ (us * (Pf b : ℝ)) * d b :=
    Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hsec b hb) (hd b hb)
  have h5 : 2 * ∑ b ∈ I, W * ε ^ (us * (Pf b : ℝ)) * d b =
      ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * d b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  linarith

end Sens

/-! ## 3. `HighPosRadR` from the frame route -/

section Route
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

variable (F par' γ L e r) in
/-- **S4 for the high positive read (frozen pair bound)**: with every birth frozen at the frames of the run at
`x`, the high positive read moves by at most `ρ_S(βF)` from `x` to `dil S u x`. -/
def FrozenHP (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (βF : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    |psiHP F par' γ L e r cn m₁ (dil S u x) (piM F par' γ L e r T Rx cn x x) -
        psiHP F par' γ L e r cn m₁ x (piM F par' γ L e r T Rx cn x x)| ≤
      (∑ c ∈ S, βF c * |x c|) * |u - 1|

variable (F par' γ L e r) in
/-- **S2 at the pair** (the per-item invariant between the two all-frozen copies at `y = dil S u x`, base
frames `π x x`, moved frames `π x y`, column distances `d x y`). -/
def ItemInvHP (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (W ε us : ℝ) (Pf : Bix → ℕ) (φ : Bix → Fin L → ℝ)
    (I : Finset Bix) (d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    QPS2.ItemInv W ε us Pf φ I (d x (dil S u x))
      (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y
      (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x (dil S u x))) cn (dil S u x)
        (jOf F.par e)).Y

/-- **P6 at the pair** (endpoint bound of the column distances). -/
def EndHP (D : Set (coords e → ℝ)) (S : Finset (coords e)) (I : Finset Bix)
    (d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ) (Me : Bix → (coords e → ℝ) → coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ b ∈ I,
    d x (dil S u x) b ≤ (∑ c ∈ S, Me b (dil S u x) c * |x c|) * |u - 1|

/-- **`HighPosRadR` from the frame route**: S4 (`FrozenHP`), S2 (`ItemInvHP`), P6 (`EndHP`), the product
`2 W ε^{us P_b} Me_b(y, c) ≤ N_b(c)` and the closure `βF c + Σ_b N_b(c) ≤ β c`. -/
theorem highPosRadR_of_frames (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (βF β : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N : Bix → coords e → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hfro : FrozenHP F par' γ L e r T D S Rx cn m₁ βF)
    (hinv : ItemInvHP F par' γ L e r T D S Rx cn W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : EndHP D S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ S, βF c + ∑ b ∈ I, N b c ≤ β c) :
    HighPosRadR F par' γ L e r T D S Rx cn m₁ β := by
  intro x hx u hu hux
  set y := dil S u x with hy
  set p0 := piM F par' γ L e r T Rx cn x x with hp0
  set p1 := piM F par' γ L e r T Rx cn x y with hp1
  -- the two reads as `Ψ`
  have eA : hpRead (F := F) (par' := par') (γ := γ) (r := r) (ringFrz F par' γ L e r T Rx cn x y) cn m₁ y =
      psiHP F par' γ L e r cn m₁ y p1 := hpRead_eq_psiHP _ cn m₁ y
  have eB : hpRead (F := F) (par' := par') (γ := γ) (r := r) (Rx x) cn m₁ x =
      psiHP F par' γ L e r cn m₁ x p0 := by
    rw [hpRead_eq_psiHP, hp0, piM_base]
  rw [eA, eB]
  -- sensitivity
  have hs : |psiHP F par' γ L e r cn m₁ y p1 - psiHP F par' γ L e r cn m₁ y p0| ≤
      ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * d x y b :=
    sensHP_of_itemInv (hd x y) (hinv x hx u hu hux) (m₁ y) _ _
  have hsum : ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * d x y b ≤
      (∑ c ∈ S, (∑ b ∈ I, N b c) * |x c|) * |u - 1| := by
    have hw : ∀ b, 0 ≤ 2 * W * ε ^ (us * (Pf b : ℝ)) := fun b => by
      have := Real.rpow_nonneg hε (us * (Pf b : ℝ)); positivity
    have h1 : ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * d x y b ≤
        ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * ((∑ c ∈ S, Me b y c * |x c|) * |u - 1|) :=
      Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hend x hx u hu hux b hb) (hw b)
    have h2 : ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * ((∑ c ∈ S, Me b y c * |x c|) * |u - 1|) =
        (∑ c ∈ S, (∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c) * |x c|) * |u - 1| := by
      have hl : ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * ((∑ c ∈ S, Me b y c * |x c|) * |u - 1|) =
          ∑ b ∈ I, ∑ c ∈ S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c * |x c| * |u - 1| := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      have hr : (∑ c ∈ S, (∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c) * |x c|) * |u - 1| =
          ∑ c ∈ S, ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c * |x c| * |u - 1| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [hl, hr, Finset.sum_comm]
    have h3 : ∑ c ∈ S, (∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c) * |x c| ≤
        ∑ c ∈ S, (∑ b ∈ I, N b c) * |x c| :=
      Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum fun b hb => hprod b hb y hux c hc) (abs_nonneg _)
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  have hf := hfro x hx u hu hux
  have htot : (∑ c ∈ S, βF c * |x c|) * |u - 1| + (∑ c ∈ S, (∑ b ∈ I, N b c) * |x c|) * |u - 1| ≤
      (∑ c ∈ S, β c * |x c|) * |u - 1| := by
    rw [← add_mul, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun c hc => ?_) (abs_nonneg _)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hclos c hc) (abs_nonneg _)
  calc |psiHP F par' γ L e r cn m₁ y p1 - psiHP F par' γ L e r cn m₁ x p0|
      ≤ |psiHP F par' γ L e r cn m₁ y p1 - psiHP F par' γ L e r cn m₁ y p0| +
          |psiHP F par' γ L e r cn m₁ y p0 - psiHP F par' γ L e r cn m₁ x p0| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- **`HighPosRad` from the frame route and the ring half**: `QPD8b.RingInertHP` (S5) is the only
non-frame-route input; the bridge is `QPD8b.highPosRad_of_route`. -/
theorem highPosRad_of_frames (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (βF β : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N : Bix → coords e → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hring : RingInertHP F par' γ L e r T D S Rx cn m₁)
    (hfro : FrozenHP F par' γ L e r T D S Rx cn m₁ βF)
    (hinv : ItemInvHP F par' γ L e r T D S Rx cn W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : EndHP D S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ S, βF c + ∑ b ∈ I, N b c ≤ β c) :
    HighPosRad F par' γ L e r D S Rx cn m₁ β :=
  highPosRad_of_route T D S Rx cn m₁ β hring
    (highPosRadR_of_frames T D S Rx cn m₁ βF β hW hε hfro hinv hd hend hprod hclos)

end Route

/-! ## 4. The core row with the table remainder -/

section Rem
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey}

variable (F par' γ L e r) in
/-- **The table remainder** `FeR − lamD − highPos` of the copy at `x`. -/
def remR (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) (x : coords e → ℝ) : ℝ :=
  FeR F par' γ L e r (Rx x) cn x - lamD F par' γ L e r (Rx x) cn x k τ₀ -
    highPos (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (m₁ x) (labL r.2.2.1) (labL r.2.2.2)

variable (F par' γ L e r) in
/-- **R4 in radial form**: the two-point radial modulus `β₂` of the table remainder on `D`. -/
def TabRestRad (D : Set (coords e → ℝ)) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L)
    (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m₁ : (coords e → ℝ) → ℕ)
    (β₂ : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    |remR F par' γ L e r Rx cn τ₀ m₁ (dil S u x) - remR F par' γ L e r Rx cn τ₀ m₁ x| ≤
      (∑ c ∈ S, β₂ c * |x c|) * |u - 1|

/-- **The table remainder is `QPD8c.tabRest` at the core's table** (hypotheses of
`QPD8c.feR_sub_lam_highPos_tabRest`, floor `m₁ x ≤ a_{K₁}`). -/
theorem remR_eq_tabRest (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k)) (m₁ : (coords e → ℝ) → ℕ)
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r (Rx x) cn x k)
      (regC F par' γ L e r (Rx x) cn x k) (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r (Rx x) cn x k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hsupp : QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r (Rx x) cn x k).st)
    (hmono : Monotone (WT F par' γ (ofBox e x)).P.a)
    (hm : m₁ x ≤ (WT F par' γ (ofBox e x)).P.a (runR F par' γ L e r (Rx x) cn x (k + 1)).Y.st.k) :
    ∃ j₀, ((runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st.atom j₀).IsTable ∧
      remR F par' γ L e r Rx cn τ₀ m₁ x =
        QPD8c.tabRest (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st j₀ (labL r.2.2.1)
          (labL r.2.2.2) := by
  obtain ⟨j₀, hj, he⟩ := QPD8c.feR_sub_lam_highPos_tabRest F par' γ L e r (Rx x) cn x hk τ₀ h₀ hlast hs
    hK hQ hS huv hsupp hmono hm
  refine ⟨j₀, hj, ?_⟩
  unfold remR
  rw [he]
  ring

/-- Under `OtherTablesBlind` the table remainder vanishes. -/
theorem remR_eq_zero_of_blind (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k)) (m₁ : (coords e → ℝ) → ℕ)
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = true)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r (Rx x) cn x k)
      (regC F par' γ L e r (Rx x) cn x k) (birthsAt (decH r.1) k))
    {S' : Finset (Fin L)}
    (hK : MFI.SupportedOn S' (birthOp (F.Pr γ (ofBox e x))
      (QCRem.zR F par' γ L e r (Rx x) cn x k) (tC τ₀) (tB τ₀)))
    (hQ : clip L (tB τ₀) ⊆ S') (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hsupp : QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r (Rx x) cn x k).st)
    (hmono : Monotone (WT F par' γ (ofBox e x)).P.a)
    (hob : ∀ j₀, QCDesc.OtherTablesBlind (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st
      (labL r.2.2.1) (labL r.2.2.2) j₀)
    (hm : m₁ x ≤ (WT F par' γ (ofBox e x)).P.a (runR F par' γ L e r (Rx x) cn x (k + 1)).Y.st.k) :
    remR F par' γ L e r Rx cn τ₀ m₁ x = 0 := by
  obtain ⟨j₀, -, he⟩ := remR_eq_tabRest Rx cn x hk τ₀ m₁ h₀ hlast hs hK hQ hS huv hsupp hmono hm
  rw [he]
  exact QPD8c.tabRest_eq_zero (hob j₀)

/-- `TabRestRad` holds with zero rates when the remainder vanishes on `D` (e.g. `OtherTablesBlind` on `D`). -/
theorem tabRestRad_zero (D : Set (coords e → ℝ)) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L)
    (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m₁ : (coords e → ℝ) → ℕ)
    (h0 : ∀ x ∈ D, remR F par' γ L e r Rx cn τ₀ m₁ x = 0) :
    TabRestRad F par' γ L e r D S Rx cn τ₀ m₁ (fun _ => 0) := by
  intro x hx u hu hux
  rw [h0 x hx, h0 _ hux]
  simp

/-- **The radial core row with the table remainder** (no `hid`, no `OtherTablesBlind`): M4 block on `D`,
`Fx = FeR` and `eigΛ = lamD` on `D`, `HighPosRad` at rates `β₁`, `TabRestRad` at rates `β₂`, budget on
`β₁ + β₂`. -/
def coreRowRad_of_rem {D : Set (coords e → ℝ)} (M : QUDRBirth.CoreM4 F γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) (β₁ β₂ : coords e → ℝ)
    (hF : ∀ x ∈ D, Fx x = FeR F par' γ L e r (Rx x) cn x)
    (hlam : ∀ x ∈ D, eigΛ M.K M.ia M.ib x = lamD F par' γ L e r (Rx x) cn x k τ₀)
    (hrad : HighPosRad F par' γ L e r D M.S Rx cn m₁ β₁)
    (hrem : TabRestRad F par' γ L e r D M.S Rx cn τ₀ m₁ β₂)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤ 1 / 5 * (F.P γ).ε ^ (F.bp.κB * M.m)) :
    QCPair.CoreRowRad F γ e n D Fx where
  S := M.S
  S_ne := M.S_ne
  m := M.m
  m_le := M.m_le
  d := M.d
  K := M.K
  K_herm := M.K_herm
  K_hom := M.K_hom
  ia := M.ia
  ib := M.ib
  N := M.N
  N_nonneg := M.N_nonneg
  norm := M.norm
  test := M.test
  β := fun c => β₁ c + β₂ c
  β_nonneg := β_nonneg
  budget := budget
  rad := by
    intro x hx u hu hux
    have e1 : Fx x - eigΛ M.K M.ia M.ib x =
        highPos (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (m₁ x) (labL r.2.2.1)
          (labL r.2.2.2) + remR F par' γ L e r Rx cn τ₀ m₁ x := by
      rw [hF x hx, hlam x hx]; unfold remR; ring
    have e2 : Fx (dil M.S u x) - eigΛ M.K M.ia M.ib (dil M.S u x) =
        highPos (runR F par' γ L e r (Rx (dil M.S u x)) cn (dil M.S u x) (jOf F.par e)).Y.st
          (m₁ (dil M.S u x)) (labL r.2.2.1) (labL r.2.2.2) +
          remR F par' γ L e r Rx cn τ₀ m₁ (dil M.S u x) := by
      rw [hF _ hux, hlam _ hux]; unfold remR; ring
    rw [e1, e2]
    have h1 := hrad x hx u hu hux
    have h2 := hrem x hx u hu hux
    have h3 : (∑ c ∈ M.S, β₁ c * |x c|) * |u - 1| + (∑ c ∈ M.S, β₂ c * |x c|) * |u - 1| =
        (∑ c ∈ M.S, (β₁ c + β₂ c) * |x c|) * |u - 1| := by
      rw [← add_mul, ← Finset.sum_add_distrib]
      refine congrArg (· * |u - 1|) (Finset.sum_congr rfl fun c _ => ?_)
      ring
    rw [← h3]
    calc _ = |(highPos (runR F par' γ L e r (Rx (dil M.S u x)) cn (dil M.S u x) (jOf F.par e)).Y.st
                (m₁ (dil M.S u x)) (labL r.2.2.1) (labL r.2.2.2) -
              highPos (runR F par' γ L e r (Rx x) cn x (jOf F.par e)).Y.st (m₁ x) (labL r.2.2.1)
                (labL r.2.2.2)) +
            (remR F par' γ L e r Rx cn τ₀ m₁ (dil M.S u x) - remR F par' γ L e r Rx cn τ₀ m₁ x)| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **THE ASSEMBLY (core row of an earlier core, route form).** The core-row disjunct of
`QPMergeTop.DanFieldsQC.radD` on a domain `D` from: the M4 block facts (`hF`, `hlam`), the ring half
`QPD8b.RingInertHP` (S5), the frame route of the high positive read (`FrozenHP` S4, `ItemInvHP` S2, `EndHP` P6,
product, closure), and the table remainder `TabRestRad` (R4); budget on `β₁ + β₂`. -/
def coreRowRad_route {D : Set (coords e → ℝ)} (M : QUDRBirth.CoreM4 F γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) (m₁ : (coords e → ℝ) → ℕ) (βF β₁ β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N : Bix → coords e → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hF : ∀ x ∈ D, Fx x = FeR F par' γ L e r (Rx x) cn x)
    (hlam : ∀ x ∈ D, eigΛ M.K M.ia M.ib x = lamD F par' γ L e r (Rx x) cn x k τ₀)
    (hring : RingInertHP F par' γ L e r T D M.S Rx cn m₁)
    (hfro : FrozenHP F par' γ L e r T D M.S Rx cn m₁ βF)
    (hinv : ItemInvHP F par' γ L e r T D M.S Rx cn W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : EndHP D M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hrem : TabRestRad F par' γ L e r D M.S Rx cn τ₀ m₁ β₂)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤ 1 / 5 * (F.P γ).ε ^ (F.bp.κB * M.m)) :
    QCPair.CoreRowRad F γ e n D Fx :=
  coreRowRad_of_rem M Fx Rx cn τ₀ m₁ β₁ β₂ hF hlam
    (highPosRad_of_frames T D M.S Rx cn m₁ βF β₁ hW hε hring hfro hinv hd hend hprod hclos)
    hrem β_nonneg budget

end Rem

end QRD8
