import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPD8bRad
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRRT
import imbrie.QRS5Step
import imbrie.QUCoreRest
import imbrie.QUCoreRow
import imbrie.QUCoreStep
import imbrie.QUCoreTab
import imbrie.QUGCbStmt
import imbrie.QUNearDef
import imbrie.QUO2aRun

/-! # QRRR · `QRR4F.ReadRep` at `F3`: what it is, and its reduction to the frame route

Round of 2026-12-09. Log: `imbrie/QR_RR_log.md`. New file; nothing upstream edited.

**1. `ReadRep` is exactly the route form `TabRestRadR`.** `ReadRep` asks for SOME read families `S₁`, `S₀`
whose totals are the two table remainders and whose response is radially bounded. One reader with `1 × 1`
slices `M = 0`, `V = r • 1`, `U = 0` has total exactly `r` (gap-free Weyl with shift `r`) and response
`|r₁ − r₀|` (`trivS_val`, `trivS_resp`). So `TabRestRadR ⇒ ReadRep` (**`readRep_of_route`**), and with
`QRR4F.tabRestRadR_of_slices` the two are equivalent (the converse `readRep_iff_route` was removed as unused in
the restructure of 2026-12-11). The Weyl layer of `ReadRep`
carries no content of its own: what has to be proved is `TabRestRadR`, and with `RingInertTR` (exact,
`QRRT.ringInertTR_F3`) that is `QRD8.TabRestRad` itself.

**2. `TabRestRadR` on the frame route** (the pattern of `QRD8.highPosRadR_of_frames`). `ψT(z, p)` is the table
remainder of the copy at `z` with EVERY birth frozen at `p` (`psiTR`). Every provider run's remainder is `ψT`
at its own frames (`remR_eq_psiTR`, P3a with all births frozen). Then
`|ψT(y, π x y) − ψT(x, π x x)| ≤ |ψT(y, π x y) − ψT(y, π x x)| + |ψT(y, π x x) − ψT(x, π x x)|`:
* the second term is the frozen pair bound `FrozenTR` (S4 class, the twin of `QRD8.FrozenHP`);
* the first is frame sensitivity. Its `FeR` and `highPos` parts follow from the SAME `QRD8.ItemInvHP` the core
  row already consumes (`feR_sub_le_of_itemInv`, `QRD8.sensHP_of_itemInv`), weight `4 W ε^{us P_b}` per unit
  frame distance. Its `lamD` part is `LamSensHP` (S2 class, E4 type), which follows by Weyl on slices from a
  birth-matrix bound `BirthSensHP` (**`lamSensHP_of_birth`**).
**`tabRestRadR_of_frames`**: `FrozenTR` + `ItemInvHP` + `LamSensHP` + `EndHP` + product/closure ⇒
`TabRestRadR`.

**3. The core row at `F3`** (**`coreRowRad_F3''`**): `QRRT.coreRowRad_F3'` with `ReadRep` discharged by 1 + 2,
and the static fact `hmeet` derived from `u ≠ v` and D8's `huv`, `hQ`, `hS` (**`hmeet_of_huv`**). New inputs
in place of `ReadRep`: `FrozenTR` (S4), `LamSensHP` (S2) and the closure of `β₂`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QRRR
open QPT1Price QPRLT1 QPRLK ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun I1WRun QUCore QPD8b QUNear QRD8

/-! ## 1. `ReadRep` is the route form -/

section Triv

theorem herm_zero_add_smul (r : ℝ) : ((0 : Matrix Unit Unit ℂ) + (r : ℂ) • 1).IsHermitian := by
  rw [zero_add]
  show ((r : ℂ) • (1 : Matrix Unit Unit ℂ))ᴴ = (r : ℂ) • 1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

theorem herm_zero_add_zero : ((0 : Matrix Unit Unit ℂ) + 0).IsHermitian := by
  rw [zero_add]
  exact Matrix.isHermitian_zero

/-- **The trivial read family of value `r`**: one reader, `1 × 1` slices `M = 0`, `V = r • 1`, `U = 0`. -/
def trivS (r : ℝ) : QRR4F.ReadSlices (ρ := Unit) (ι := fun _ => Unit) (fun _ => ()) where
  M := fun _ => 0
  V := fun _ => (r : ℂ) • 1
  U := fun _ => 0
  hV := fun _ => herm_zero_add_smul r
  hU := fun _ => herm_zero_add_zero

/-- Its total read is `r` (Weyl with shift `r`, gap-free). -/
theorem trivS_val (r : ℝ) : (trivS r).val {()} = r := by
  unfold QRR4F.ReadSlices.val
  rw [Finset.sum_singleton]
  show QUGaugeBorel.eig ((0 : Matrix Unit Unit ℂ) + (r : ℂ) • 1) () -
      QUGaugeBorel.eig ((0 : Matrix Unit Unit ℂ) + 0) () = r
  rw [QUGaugeBorel.eig_of (herm_zero_add_smul r), QUGaugeBorel.eig_of herm_zero_add_zero]
  have h := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le (herm_zero_add_smul r) herm_zero_add_zero r ()
  have e0 : (0 : Matrix Unit Unit ℂ) + (r : ℂ) • 1 - (0 + 0) - (r : ℂ) • 1 = 0 := by abel
  rw [e0, norm_zero] at h
  have := abs_nonpos_iff.mp h
  linarith

/-- Its response against another trivial family is `|r₁ − r₀|`. -/
theorem trivS_resp (r₁ r₀ : ℝ) :
    QRR4F.respR (trivS r₁) (trivS r₀) {()} (fun _ => 0) ≤ |r₁ - r₀| := by
  unfold QRR4F.respR
  rw [Finset.sum_singleton]
  show 2 * ‖(0 : Matrix Unit Unit ℂ) - 0 - ((0 : ℝ) : ℂ) • 1‖ + ‖(r₁ : ℂ) • (1 : Matrix Unit Unit ℂ) -
      (r₀ : ℂ) • 1‖ + ‖(0 : Matrix Unit Unit ℂ) - 0‖ ≤ |r₁ - r₀|
  have e1 : (r₁ : ℂ) • (1 : Matrix Unit Unit ℂ) - (r₀ : ℂ) • 1 = ((r₁ - r₀ : ℝ) : ℂ) • 1 := by
    rw [← sub_smul]; push_cast; rfl
  rw [e1]
  simp only [Complex.ofReal_zero, zero_smul, sub_self, norm_zero, mul_zero, zero_add, add_zero]
  refine (norm_smul_le _ _).trans ?_
  rw [norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]

end Triv

section Rep
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

/-- **`TabRestRadR ⇒ ReadRep`** with the trivial family (one reader, `1 × 1` slices). -/
theorem readRep_of_route (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) (β₂ : coords e → ℝ)
    (h : QRR4F.TabRestRadR F par' γ L e r T D S Rx cn τ₀ m₁ β₂) :
    QRR4F.ReadRep F par' γ L e r T D S Rx cn τ₀ m₁ β₂ {()} (fun _ : Unit => Unit) (fun _ => ()) := by
  intro x hx u hu hux
  refine ⟨trivS (QRD8.remR F par' γ L e r (fun _ => ringFrz F par' γ L e r T Rx cn x (dil S u x)) cn τ₀ m₁
      (dil S u x)), trivS (QRD8.remR F par' γ L e r Rx cn τ₀ m₁ x), fun _ => 0,
    (trivS_val _).symm, (trivS_val _).symm, (trivS_resp _ _).trans (h x hx u hu hux)⟩

end Rep

/-! ## 2. Sensitivity lemmas (state level) -/

section Sens
variable {L : ℕ}

/-- **S2 ⇒ sensitivity of the row value `E_ref(u) − E_ref(v)`**: under `QPS2.ItemInv` over the columns `I`,
it moves by at most `Σ_{b∈I} 2 W ε^{us P_b} d_b` (every atom read once, sector (I3)). -/
theorem feR_sub_le_of_itemInv {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : Bix → ℝ} (hd : ∀ b ∈ I, 0 ≤ d b) {Y Y' : GState L}
    (h : QPS2.ItemInv W ε us Pf φ I d Y Y') (u v : Config L) :
    |(Weak.eref Y'.st u - Weak.eref Y'.st v) - (Weak.eref Y.st u - Weak.eref Y.st v)| ≤
      ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * d b := by
  obtain ⟨e, ua, -, -, hua, -, -, hA, -, -, -, -, -, hsec, -, -⟩ := h
  have hsum : ∀ X : State L, Weak.eref X u - Weak.eref X v = ∑ j, dd (X.atom j).op u v := by
    intro X
    rw [QCTab.eref_eq_sum, QCTab.eref_eq_sum, ← Finset.sum_sub_distrib]
    rfl
  rw [hsum, hsum]
  have h1 : ∑ j, dd (Y'.st.atom j).op u v = ∑ j, dd (Y'.st.atom (eaU e j)).op u v :=
    (Equiv.sum_comp (eaU e) (fun j => dd (Y'.st.atom j).op u v)).symm
  rw [h1, ← Finset.sum_sub_distrib]
  have h2 : |∑ j, (dd (Y'.st.atom (eaU e j)).op u v - dd (Y.st.atom j).op u v)| ≤
      ∑ j, 2 * ∑ b ∈ I, ua b j * d b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← QUNv.dd_sub]
    exact (QUCore.abs_dd_le _ u v).trans (mul_le_mul_of_nonneg_left (hA j) zero_le_two)
  refine h2.trans ?_
  have h3 : ∑ j, 2 * ∑ b ∈ I, ua b j * d b = 2 * ∑ b ∈ I, (∑ j, ua b j) * d b := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  have h4 : ∑ b ∈ I, (∑ j, ua b j) * d b ≤ ∑ b ∈ I, W * ε ^ (us * (Pf b : ℝ)) * d b :=
    Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hsec b hb) (hd b hb)
  have h5 : 2 * ∑ b ∈ I, W * ε ^ (us * (Pf b : ℝ)) * d b =
      ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * d b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h3]
  linarith

/-- **Sensitivity of the table remainder's formula** `(E_ref(u) − E_ref(v)) − λ − highPos` between two states
under `ItemInv`, given a bound `Σ wL d` on the motion of `λ`: weight `4 W ε^{us P_b} + wL_b`. -/
theorem rem_sub_le_of_itemInv {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d wL : Bix → ℝ} (hd : ∀ b ∈ I, 0 ≤ d b) {Y Y' : GState L}
    (h : QPS2.ItemInv W ε us Pf φ I d Y Y') {l l' : ℝ} (hl : |l' - l| ≤ ∑ b ∈ I, wL b * d b)
    (m m' : ℕ) (hm : m' = m) (u v : Config L) :
    |((Weak.eref Y'.st u - Weak.eref Y'.st v) - l' - highPos Y'.st m' u v) -
        ((Weak.eref Y.st u - Weak.eref Y.st v) - l - highPos Y.st m u v)| ≤
      ∑ b ∈ I, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * d b := by
  subst hm
  have h1 := feR_sub_le_of_itemInv hd h u v
  have h2 := QRD8.sensHP_of_itemInv hd h m' u v
  have e : ∑ b ∈ I, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * d b =
      ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * d b + ∑ b ∈ I, 2 * W * ε ^ (us * (Pf b : ℝ)) * d b +
        ∑ b ∈ I, wL b * d b := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  have habs : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c => by
    have := abs_sub (a - b) c
    have := abs_sub a b
    linarith
  have ee : ((Weak.eref Y'.st u - Weak.eref Y'.st v) - l' - highPos Y'.st m' u v) -
      ((Weak.eref Y.st u - Weak.eref Y.st v) - l - highPos Y.st m' u v) =
      ((Weak.eref Y'.st u - Weak.eref Y'.st v) - (Weak.eref Y.st u - Weak.eref Y.st v)) - (l' - l) -
        (highPos Y'.st m' u v - highPos Y.st m' u v) := by ring
  rw [ee]
  refine (habs _ _ _).trans ?_
  linarith

/-- **Weyl on slices for the core's eigenvalue difference**: two Hermitian birth matrices `K`, `K'` give
`|Δ(λ_a − λ_b)| ≤ 2 ‖K' − K‖` at any block, guard, context and labels. -/
theorem lamDiff_sub_le {K K' : Op L} (hK : K.IsHermitian) (hK' : K'.IsHermitian) (B S : Finset (Fin L))
    (y : I1FEmb.Cfg (S \ B)) (a b : BHFibers.Inside B) :
    |(I1WRun.lam K' B S y a - I1WRun.lam K' B S y b) - (I1WRun.lam K B S y a - I1WRun.lam K B S y b)| ≤
      2 * ‖K' - K‖ := by
  rw [I1UGate.lam_eq_eig hK, I1UGate.lam_eq_eig hK']
  have hsl : ‖BHFibers.slice B K' (ctxOut B S y) - BHFibers.slice B K (ctxOut B S y)‖ ≤ ‖K' - K‖ := by
    rw [← QUO2b.slice_sub]
    exact QUO2b.norm_slice_le B (K' - K) _
  have w : ∀ i, |(I1UGate.slice_herm hK' (ctxOut B S y)).eigenvalues i -
      (I1UGate.slice_herm hK (ctxOut B S y)).eigenvalues i| ≤ ‖K' - K‖ := fun i => by
    have h := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le (I1UGate.slice_herm hK' (ctxOut B S y))
      (I1UGate.slice_herm hK (ctxOut B S y)) 0 i
    simp only [sub_zero, Complex.ofReal_zero, zero_smul] at h
    exact h.trans hsl
  have wa := w a
  have wb := w b
  have ee : ((I1UGate.slice_herm hK' (ctxOut B S y)).eigenvalues a -
      (I1UGate.slice_herm hK' (ctxOut B S y)).eigenvalues b) -
      ((I1UGate.slice_herm hK (ctxOut B S y)).eigenvalues a -
        (I1UGate.slice_herm hK (ctxOut B S y)).eigenvalues b) =
      ((I1UGate.slice_herm hK' (ctxOut B S y)).eigenvalues a -
        (I1UGate.slice_herm hK (ctxOut B S y)).eigenvalues a) -
      ((I1UGate.slice_herm hK' (ctxOut B S y)).eigenvalues b -
        (I1UGate.slice_herm hK (ctxOut B S y)).eigenvalues b) := by ring
  rw [ee]
  refine (abs_sub _ _).trans ?_
  linarith

/-- Radial closure: weights `w ≥ 0` times radially bounded distances, product `w_b Me_b(c) ≤ N_b(c)`. -/
theorem sum_rad {α : Type*} {I : Finset Bix} {S : Finset α} (w dd : Bix → ℝ) (hw : ∀ b ∈ I, 0 ≤ w b)
    (Me : Bix → α → ℝ) (N : Bix → α → ℝ) (x : α → ℝ) (u : ℝ)
    (hdd : ∀ b ∈ I, dd b ≤ (∑ c ∈ S, Me b c * |x c|) * |u - 1|)
    (hprod : ∀ b ∈ I, ∀ c ∈ S, w b * Me b c ≤ N b c) :
    ∑ b ∈ I, w b * dd b ≤ (∑ c ∈ S, (∑ b ∈ I, N b c) * |x c|) * |u - 1| := by
  have h1 : ∑ b ∈ I, w b * dd b ≤ ∑ b ∈ I, w b * ((∑ c ∈ S, Me b c * |x c|) * |u - 1|) :=
    Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hdd b hb) (hw b hb)
  have h2 : ∑ b ∈ I, w b * ((∑ c ∈ S, Me b c * |x c|) * |u - 1|) =
      (∑ c ∈ S, (∑ b ∈ I, w b * Me b c) * |x c|) * |u - 1| := by
    have hl : ∑ b ∈ I, w b * ((∑ c ∈ S, Me b c * |x c|) * |u - 1|) =
        ∑ b ∈ I, ∑ c ∈ S, w b * Me b c * |x c| * |u - 1| := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hr : (∑ c ∈ S, (∑ b ∈ I, w b * Me b c) * |x c|) * |u - 1| =
        ∑ c ∈ S, ∑ b ∈ I, w b * Me b c * |x c| * |u - 1| := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hl, hr, Finset.sum_comm]
  have h3 : ∑ c ∈ S, (∑ b ∈ I, w b * Me b c) * |x c| ≤ ∑ c ∈ S, (∑ b ∈ I, N b c) * |x c| :=
    Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun b hb => hprod b hb c hc) (abs_nonneg _)
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))

end Sens

/-! ## 3. The frame route for `TabRestRadR` -/

section Route
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

variable (F par' γ L e r) in
/-- **`ψT(z, p)`**: the table remainder of the copy at `z` with every birth frozen at `p`. -/
def psiTR (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m₁ : (coords e → ℝ) → ℕ)
    (z : coords e → ℝ) (p : Bix → unitaryGroup (Config L) ℂ) : ℝ :=
  QRD8.remR F par' γ L e r (fun _ => frzProv p) cn τ₀ m₁ z

/-- **Every provider run's table remainder is `ψT` at its own frames** (P3a, all births frozen). -/
theorem remR_eq_psiTR (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) (m₁ : (coords e → ℝ) → ℕ) (y : coords e → ℝ) :
    QRD8.remR F par' γ L e r Rx cn τ₀ m₁ y =
      psiTR F par' γ L e r cn τ₀ m₁ y (framesR F par' γ L e r (Rx y) cn y) := by
  have hrun : ∀ N, runR F par' γ L e r (frzProv (framesR F par' γ L e r (Rx y) cn y)) cn y N =
      runR F par' γ L e r (Rx y) cn y N := fun N => by
    have h := runR_freeze (F := F) (par' := par') (γ := γ) (L := L) (e := e) (r := r)
      (fun _ => True) (Rx y) cn y N
    rwa [QRD8.mixProv_true] at h
  unfold psiTR QRD8.remR FeR QUCore.lamD QCRem.lamR QCRem.zR
  simp only [hrun]

variable (F par' γ L e r) in
/-- **S4 for the table remainder (frozen pair bound)**: with every birth frozen at the frames of the run at
`x`, the table remainder moves by at most `ρ_S(βF)` from `x` to `dil S u x`. The twin of `QRD8.FrozenHP`. -/
def FrozenTR (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) (βF : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    |psiTR F par' γ L e r cn τ₀ m₁ (dil S u x) (piM F par' γ L e r T Rx cn x x) -
        psiTR F par' γ L e r cn τ₀ m₁ x (piM F par' γ L e r T Rx cn x x)| ≤
      (∑ c ∈ S, βF c * |x c|) * |u - 1|

variable (F par' γ L e r) in
/-- **S2 for the core's eigenvalue difference** (E4 type): between the two all-frozen copies at
`y = dil S u x` (frames `π x x`, `π x y`), `lamD` moves by at most `Σ_{b∈I} wL_b d_b`. -/
def LamSensHP (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (I : Finset Bix) (d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ) (wL : Bix → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    |QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x (dil S u x))) cn (dil S u x) k τ₀ -
        QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) k τ₀| ≤
      ∑ b ∈ I, wL b * d x (dil S u x) b

variable (F par' γ L e r) in
/-- The core's birth matrix in the all-frozen copy at `y` with frames `p` (post-pass state of clock `k`). -/
def birthK (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (y : coords e → ℝ)
    (p : Bix → unitaryGroup (Config L) ℂ) : Op L :=
  birthOp (F.Pr γ (ofBox e y)) (QCRem.zR F par' γ L e r (frzProv p) cn y k)
    ((birthsAt (decH r.1) k).get τ₀.1).1 ((birthsAt (decH r.1) k).get τ₀.1).2.1

variable (F par' γ L e r) in
/-- **S2 for the core's birth matrix** between the two all-frozen copies at `y = dil S u x`: both Hermitian,
and `‖K(π x y) − K(π x x)‖ ≤ Σ_{b∈I} wB_b d_b`. -/
def BirthSensHP (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (I : Finset Bix) (d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ) (wB : Bix → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    (birthK F par' γ L e r cn τ₀ (dil S u x) (piM F par' γ L e r T Rx cn x x)).IsHermitian ∧
    (birthK F par' γ L e r cn τ₀ (dil S u x) (piM F par' γ L e r T Rx cn x (dil S u x))).IsHermitian ∧
    ‖birthK F par' γ L e r cn τ₀ (dil S u x) (piM F par' γ L e r T Rx cn x (dil S u x)) -
        birthK F par' γ L e r cn τ₀ (dil S u x) (piM F par' γ L e r T Rx cn x x)‖ ≤
      ∑ b ∈ I, wB b * d x (dil S u x) b

/-- **`LamSensHP` from the birth-matrix bound** (Weyl on slices): weight `wL = 2 wB`. -/
theorem lamSensHP_of_birth (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (I : Finset Bix) (d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ) (wB : Bix → ℝ)
    (h : BirthSensHP F par' γ L e r T D S Rx cn τ₀ I d wB) :
    LamSensHP F par' γ L e r T D S Rx cn τ₀ I d (fun b => 2 * wB b) := by
  intro x hx u hu hux
  obtain ⟨h0, h1, hn⟩ := h x hx u hu hux
  have hw := lamDiff_sub_le h0 h1 (clip L ((birthsAt (decH r.1) k).get τ₀.1).2.1)
    (clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (QUCore.datOf (k, (birthsAt (decH r.1) k).get τ₀.1) (labL r.2.2.1) (labL r.2.2.2)).yc
    (QUCore.datOf (k, (birthsAt (decH r.1) k).get τ₀.1) (labL r.2.2.1) (labL r.2.2.2)).za
    (QUCore.datOf (k, (birthsAt (decH r.1) k).get τ₀.1) (labL r.2.2.1) (labL r.2.2.2)).zb
  have e2 : ∑ b ∈ I, 2 * wB b * d x (dil S u x) b = 2 * ∑ b ∈ I, wB b * d x (dil S u x) b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e2]
  refine le_trans ?_ (hw.trans (mul_le_mul_of_nonneg_left hn zero_le_two))
  exact le_of_eq rfl

/-- **`TabRestRadR` from the frame route**: S4 (`FrozenTR`), S2 (`ItemInvHP`, the core row's own, and
`LamSensHP`), P6 (`EndHP`), the product `(4 W ε^{us P_b} + wL_b) Me_b(y, c) ≤ N_b(c)` and the closure
`βF c + Σ_b N_b(c) ≤ β₂ c`. -/
theorem tabRestRadR_of_frames (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) (βF β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hfro : FrozenTR F par' γ L e r T D S Rx cn τ₀ m₁ βF)
    (hinv : ItemInvHP F par' γ L e r T D S Rx cn W ε us Pf φ I d)
    (hlamS : LamSensHP F par' γ L e r T D S Rx cn τ₀ I d wL) (hwL : ∀ b ∈ I, 0 ≤ wL b)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : EndHP D S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ S, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ S, βF c + ∑ b ∈ I, N b c ≤ β₂ c) :
    QRR4F.TabRestRadR F par' γ L e r T D S Rx cn τ₀ m₁ β₂ := by
  intro x hx u hu hux
  set y := dil S u x with hy
  set p0 := piM F par' γ L e r T Rx cn x x with hp0
  set p1 := piM F par' γ L e r T Rx cn x y with hp1
  have eA : QRD8.remR F par' γ L e r (fun _ => ringFrz F par' γ L e r T Rx cn x y) cn τ₀ m₁ y =
      psiTR F par' γ L e r cn τ₀ m₁ y p1 :=
    remR_eq_psiTR (fun _ => ringFrz F par' γ L e r T Rx cn x y) cn τ₀ m₁ y
  have eB : QRD8.remR F par' γ L e r Rx cn τ₀ m₁ x = psiTR F par' γ L e r cn τ₀ m₁ x p0 := by
    rw [remR_eq_psiTR, hp0, piM_base]
  rw [eA, eB]
  have hs : |psiTR F par' γ L e r cn τ₀ m₁ y p1 - psiTR F par' γ L e r cn τ₀ m₁ y p0| ≤
      ∑ b ∈ I, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * d x y b :=
    rem_sub_le_of_itemInv (hd x y) (hinv x hx u hu hux) (hlamS x hx u hu hux) (m₁ y) (m₁ y) rfl _ _
  have hw : ∀ b ∈ I, 0 ≤ 4 * W * ε ^ (us * (Pf b : ℝ)) + wL b := fun b hb => by
    have := Real.rpow_nonneg hε (us * (Pf b : ℝ))
    have := hwL b hb
    positivity
  have hsum := sum_rad (S := S) (fun b => 4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) (d x y) hw
    (fun b c => Me b y c) N x u (hend x hx u hu hux) (fun b hb c hc => hprod b hb y hux c hc)
  have hf := hfro x hx u hu hux
  have htot : (∑ c ∈ S, βF c * |x c|) * |u - 1| + (∑ c ∈ S, (∑ b ∈ I, N b c) * |x c|) * |u - 1| ≤
      (∑ c ∈ S, β₂ c * |x c|) * |u - 1| := by
    rw [← add_mul, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun c hc => ?_) (abs_nonneg _)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hclos c hc) (abs_nonneg _)
  calc |psiTR F par' γ L e r cn τ₀ m₁ y p1 - psiTR F par' γ L e r cn τ₀ m₁ x p0|
      ≤ |psiTR F par' γ L e r cn τ₀ m₁ y p1 - psiTR F par' γ L e r cn τ₀ m₁ y p0| +
          |psiTR F par' γ L e r cn τ₀ m₁ y p0 - psiTR F par' γ L e r cn τ₀ m₁ x p0| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- **`ReadRep` from the frame route** (trivial read family). -/
theorem readRep_of_frames (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) (βF β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hfro : FrozenTR F par' γ L e r T D S Rx cn τ₀ m₁ βF)
    (hinv : ItemInvHP F par' γ L e r T D S Rx cn W ε us Pf φ I d)
    (hlamS : LamSensHP F par' γ L e r T D S Rx cn τ₀ I d wL) (hwL : ∀ b ∈ I, 0 ≤ wL b)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : EndHP D S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ S, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ S, βF c + ∑ b ∈ I, N b c ≤ β₂ c) :
    QRR4F.ReadRep F par' γ L e r T D S Rx cn τ₀ m₁ β₂ {()} (fun _ : Unit => Unit) (fun _ => ()) :=
  readRep_of_route T D S Rx cn τ₀ m₁ β₂
    (tabRestRadR_of_frames T D S Rx cn τ₀ m₁ βF β₂ hW hε hfro hinv hlamS hwL hd hend hprod hclos)

/-- **Consistency witness** for the two new residuals: on a one-point domain `FrozenTR` and `LamSensHP`
hold with zero rates (it checks typing and joint satisfiability, NOT the residuals on `DStar`). -/
theorem frame_residuals_singleton (T : Bix → Prop) (x₀ : coords e → ℝ) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (m₁ : (coords e → ℝ) → ℕ) (I : Finset Bix) (d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ) :
    FrozenTR F par' γ L e r T {x₀} S Rx cn τ₀ m₁ (fun _ => 0) ∧
      LamSensHP F par' γ L e r T {x₀} S Rx cn τ₀ I d (fun _ => 0) := by
  refine ⟨fun x hx u _ hux => ?_, fun x hx u _ hux => ?_⟩
  · rw [Set.mem_singleton_iff] at hx hux
    rw [hux, ← hx]
    simp
  · rw [Set.mem_singleton_iff] at hx hux
    have h : dil S u x = x := by rw [hux, hx]
    rw [h]
    simp

end Route

/-! ## 4. The static core fact `hmeet` from `huv` -/

section Meet
variable {L : ℕ}

/-- **The changed sites meet the core's guard** when the labels differ, agree off the core's block, and the
block lies in the guard (D8's `huv`, and `hQ.trans hS`). -/
theorem hmeet_of_huv {r : RowKey} {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k))
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (hne : (labL r.2.2.1 : Config L) ≠ labL r.2.2.2) :
    (QUGCbStmt.chg (L := L) r ∩ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hiB : i ∈ clip L (tB τ₀) := by
    by_contra h
    exact hi (huv i h)
  refine ⟨i, Finset.mem_inter.2 ⟨?_, hBS hiB⟩⟩
  unfold QUGCbStmt.chg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hi

end Meet

/-! ## 5. The core row at `F3` with `ReadRep` discharged -/

section Core
open QUGCbStmt QRS5
variable {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **`coreRowRad_F3''`**: the radial core row at `F3` from `ProvIn` of the pair (both ring halves, S5) and
the D8 frame-route inputs, with `ReadRep` discharged by the frame route (`readRep_of_frames`) and `hmeet`
derived (`hmeet_of_huv`). Inputs in place of `ReadRep`: `FrozenTR` (S4), `LamSensHP` (S2) and the closure of
`β₂`; `hinv`, `hd`, `hend` are shared with the high positive half. -/
def coreRowRad_F3'' {P : DisorderLaw} {q : QXFinal3.Par} {n : ℕ} {r : RowKey''} {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 (QXFinal3.F3 P q) γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m₁ : (coords e → ℝ) → ℕ) (βF β₁ βFT β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hγ : (QXFinal3.F3 P q).InRange γ)
    (hne : (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty)
    (hD : D ⊆ Dr'' (QXFinal3.F3 P q) par' γ L e n r)
    (hk : k < jOf (QXFinal3.F3 P q).par e)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3 P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hres : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil M.S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3 P q) par' γ L e r.1 (dil M.S u x) (Rx (dil M.S u x)) cn ∧
      QRS5Z.ProvIn (QXFinal3.F3 P q) par' γ L e r.1 (dil M.S u x)
        (QPD8b.ringFrz (QXFinal3.F3 P q) par' γ L e r.1 T Rx cn x (dil M.S u x)) cn)
    (hF : ∀ x ∈ D, Fx x = FeR (QXFinal3.F3 P q) par' γ L e r.1 (Rx x) cn x)
    (hlam : ∀ x ∈ D, QPDR.eigΛ M.K M.ia M.ib x = QUCore.lamD (QXFinal3.F3 P q) par' γ L e r.1 (Rx x) cn x k τ₀)
    (hfro : QRD8.FrozenHP (QXFinal3.F3 P q) par' γ L e r.1 T D M.S Rx cn m₁ βF)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3 P q) par' γ L e r.1 T D M.S Rx cn W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP D M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hfroT : FrozenTR (QXFinal3.F3 P q) par' γ L e r.1 T D M.S Rx cn τ₀ m₁ βFT)
    (hlamS : LamSensHP (QXFinal3.F3 P q) par' γ L e r.1 T D M.S Rx cn τ₀ I d wL)
    (hwL : ∀ b ∈ I, 0 ≤ wL b)
    (hprod₂ : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S,
      (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c)
    (hclos₂ : ∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3 P q).P γ).ε ^ ((QXFinal3.F3 P q).bp.κB * M.m)) :
    QCPair.CoreRowRad (QXFinal3.F3 P q) γ e n D Fx :=
  QRRT.coreRowRad_F3' M Fx T Rx cn τ₀ m₁ βF β₁ β₂ {()} (fun _ : Unit => Unit) (fun _ => ()) hW hε hγ hne hD
    hk (hmeet_of_huv τ₀ huv hBS huv') hTT hloc hres hF hlam hfro hinv hd hend hprod hclos
    (readRep_of_frames T D M.S Rx cn τ₀ m₁ βFT β₂ hW hε hfroT hinv hlamS hwL hd hend hprod₂ hclos₂)
    β_nonneg budget

end Core

end QRRR
