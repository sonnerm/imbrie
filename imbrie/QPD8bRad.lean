import imbrie.QUCoreRest
import imbrie.QPD7Run
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUO2aRun

/-! # QPD8bRad · `HighPosRad` in route form (D8, second round, task 3)

`QUCore.HighPosRad` (absolute two-point radial bound on the high positive read of the row's state) is refuted
by one radial jump (`QPD8.not_highPosRad_of_jump`); on paper a ring gap closing on the domain gives one. Here
the route form against the intermediate run of `5e286780`:

* `ringFrz T Rx cn x y`: the intermediate provider at `y`: births of `T` (the tested births) keep the provider
  `Rx y`; every other (ring) birth is FROZEN at the frame the run at `x` produced (`framesR … (Rx x) cn x`).
* **`HighPosRadR`** (the route form): `|highPos(M at y) − highPos(own at x)| ≤ (Σ_{c∈S} β_c |x_c|) |u − 1|`,
  `y = dil S u x`, M the run with `ringFrz`. Ring rotations are common to the two sides: a ring gap closing
  between `x` and `y` does not enter.
* **`RingInertHP`** (the ring half, a same-input statement at `y`): `highPos(own at y) = highPos(M at y)`.
  This is S5 (ring inertness at item level, `QUGCfRun.locEq_zone`) read on the high positive atoms; NOT
  proved here (its tested providers are not frozen, so `locEq_zone`'s `hT` does not apply as stated).
* **`highPosRad_of_route`**: `RingInertHP` and `HighPosRadR` give `HighPosRad`, the exact input of
  `QUCore.coreRowRad_of_highPos` (`hrad`). So the consumer accepts the route form through this bridge.
* Base point: `runR_ringFrz_base` (at `y = x` the intermediate run IS the run, `QUO2aRun.runR_freeze`), so
  `ringInertHP` holds on the diagonal and `HighPosRadR` at `u = 1` is `0 ≤ 0` (`highPosRadR_base`).
* Witness / trap: `ringInertHP_all` (with `T` = every birth, `RingInertHP` is trivial and `HighPosRadR` IS
  `HighPosRad`: the cheap instance gives nothing; `T` must be the tested set, `QUO2a.Tst`).
* The jump refuter still applies to the route form (`not_highPosRadR_of_jump`): what changes is the SOURCE of
  jumps: ring gap closings are absent by construction; tested gap closings are excluded by the domain;
  remaining sources are listed in the log (gauge phases: handled below; value-dependent skeleton decisions
  such as the crowded admission test W7ᶜ: NOT checked).

**Gauge invariance (the P3b-type input).** `RS.Diag.spectral` is a per-matrix choice, so even at open tested
gaps the tested rotations of M at `y` and of the own run at `x` can differ by a phase. D7's factorised gauge
relation (`QPD7.run_relF`) carries `g = cjG Ψ a`; here:
* `highPos_cjG`: the high positive read of a phase-conjugated state is the read of the state (kinds unchanged,
  diagonal entries unchanged);
* **`highPos_runF`**: two runs related by D7's clock hypotheses (`StepHypF`) have the same high positive read
  at every clock. This is `QPD7.eref_runF` for `highPos`: the gauge step of the route form is consumable from
  D7 with no new statement.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL Matrix ImbrieModel PX PX.PW QPRun

namespace QPD8b
open QPT1Price QPRLT1 QUO2aRun QUCore ImbrieModel.SLPolar

/-! ## 1. Gauge invariance of the high positive read -/

section Gauge
variable {L : ℕ}

/-- **The high positive read of a phase-conjugated state is the read of the state.** -/
theorem highPos_cjG (Ψ : QPGauge.Phase (Config L)) (Y : GState L)
    (gs : Fin Y.st.part.n → unitaryGroup (Config L) ℂ) (U : unitaryGroup (Config L) ℂ) (m : ℕ)
    (u v : Config L) : highPos (QUP3.cjG Ψ Y gs U).st m u v = highPos Y.st m u v := by
  unfold highPos
  refine Finset.sum_congr rfl fun j _ => ?_
  show dd (QPGauge.cj Ψ.U (Y.st.atom j).op) u v = dd (Y.st.atom j).op u v
  unfold dd
  rw [QPGauge.cj_diag_entry, QPGauge.cj_diag_entry]

variable (par : I1FRun.Params) (W : I1WRun.WPar) (RA RG : Prov L) (cnG : TabMode) (ω : Disorder)
  (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **Two runs related by D7's factorised clock hypotheses have the same high positive read** at clock `N`
(`QPD7.eref_runF` for `highPos`). -/
theorem highPos_runF (N : ℕ) (h0 : I1VFrame.FA Y0.st)
    (hs : ∀ j < N, QPD7.StepHypF W RA RG cnG j (I1OpRun.birthsAt H j) (QUP3.ZA par W RA ω o Y0 F0 H j)
      (QUP3.ZG par W RG cnG ω o Y0 F0 H j)
      (QUP3.regAt W (I1OpRun.birthsAt H j) (wRunR par W RA (fun _ _ => false) ω o Y0 F0 H j)))
    (m : ℕ) (u v : Config L) :
    highPos (wRunR par W RG cnG ω o Y0 F0 H N).Y.st m u v =
      highPos (wRunR par W RA (fun _ _ => false) ω o Y0 F0 H N).Y.st m u v := by
  obtain ⟨Ψ, ⟨⟨gs, U, hY, -⟩, -, -⟩, -, -⟩ := QPD7.run_relF par W RA RG cnG ω o Y0 F0 H N h0 hs N le_rfl
  rw [hY, highPos_cjG]

end Gauge

/-! ## 2. The route form -/

section Route
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

variable (F par' γ L e r) in
/-- **The intermediate provider at `y`**: births of `T` take `Rx y`, the other (ring) births are frozen at the
frames of the run at `x`. -/
def ringFrz (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (x y : coords e → ℝ) :
    Prov L :=
  mixProv T (Rx y) (frzProv (framesR F par' γ L e r (Rx x) cn x))

/-- The high positive read of the row's state of a provider run. -/
abbrev hpRead (R : Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (y : coords e → ℝ) : ℝ :=
  highPos (runR F par' γ L e r R cn y (jOf F.par e)).Y.st (m₁ y) (labL r.2.2.1) (labL r.2.2.2)

variable (F par' γ L e r) in
/-- **`HighPosRad` in route form**: the intermediate run at `y = dil S u x` (ring rotations of `x`) against
the run at `x`. -/
def HighPosRadR (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (β : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    |hpRead (F := F) (par' := par') (γ := γ) (r := r) (ringFrz F par' γ L e r T Rx cn x (dil S u x)) cn m₁
        (dil S u x) -
      hpRead (F := F) (par' := par') (γ := γ) (r := r) (Rx x) cn m₁ x| ≤
      (∑ c ∈ S, β c * |x c|) * |u - 1|

variable (F par' γ L e r) in
/-- **The ring half** (same input `y`): the own run at `y` and the intermediate run at `y` have the same high
positive read. S5 read on the high positive atoms; NOT proved here. -/
def RingInertHP (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    hpRead (F := F) (par' := par') (γ := γ) (r := r) (Rx (dil S u x)) cn m₁ (dil S u x) =
      hpRead (F := F) (par' := par') (γ := γ) (r := r) (ringFrz F par' γ L e r T Rx cn x (dil S u x)) cn m₁
        (dil S u x)

/-- **The bridge to the consumer**: the ring half and the route form give `QUCore.HighPosRad`, the input
`hrad` of `QUCore.coreRowRad_of_highPos`. -/
theorem highPosRad_of_route (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (β : coords e → ℝ)
    (hring : RingInertHP F par' γ L e r T D S Rx cn m₁)
    (hroute : HighPosRadR F par' γ L e r T D S Rx cn m₁ β) :
    HighPosRad F par' γ L e r D S Rx cn m₁ β := by
  intro x hx u hu hux
  have h := hroute x hx u hu hux
  rw [← hring x hx u hu hux] at h
  exact h

/-- **At the base point the intermediate run is the run** (P3a (ii), `QUO2aRun.runR_freeze`). -/
theorem runR_ringFrz_base (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode)
    (x : coords e → ℝ) (N : ℕ) :
    runR F par' γ L e r (ringFrz F par' γ L e r T Rx cn x x) cn x N = runR F par' γ L e r (Rx x) cn x N := by
  have h : ringFrz F par' γ L e r T Rx cn x x =
      mixProv (fun b => ¬ T b) (frzProv (framesR F par' γ L e r (Rx x) cn x)) (Rx x) := by
    funext j q Z
    by_cases hT : T (j, q) <;> simp [ringFrz, mixProv, hT]
  rw [h, runR_freeze]

/-- **The route form at `u = 1`** reads `0 ≤ 0`: consistent on the diagonal. -/
theorem highPosRadR_base (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode)
    (m₁ : (coords e → ℝ) → ℕ) (x : coords e → ℝ) :
    hpRead (F := F) (par' := par') (γ := γ) (r := r) (ringFrz F par' γ L e r T Rx cn x x) cn m₁ x =
      hpRead (F := F) (par' := par') (γ := γ) (r := r) (Rx x) cn m₁ x := by
  unfold hpRead
  rw [runR_ringFrz_base]

/-- **The trap**: with `T` = every birth the ring half is trivial and the route form is `HighPosRad`
itself. The consumer must instantiate `T` with the tested births (`QUO2a.Tst`). -/
theorem ringInertHP_all (D : Set (coords e → ℝ)) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L)
    (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) :
    RingInertHP F par' γ L e r (fun _ => True) D S Rx cn m₁ := by
  intro x _ u _ _
  have h : ringFrz F par' γ L e r (fun _ => True) Rx cn x (dil S u x) = Rx (dil S u x) := by
    funext j q Z
    simp [ringFrz, mixProv]
  rw [h]

theorem highPosRadR_all_iff (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (β : coords e → ℝ) :
    HighPosRadR F par' γ L e r (fun _ => True) D S Rx cn m₁ β ↔ HighPosRad F par' γ L e r D S Rx cn m₁ β := by
  have h : ∀ x y, ringFrz F par' γ L e r (fun _ => True) Rx cn x y = Rx y := by
    intro x y
    funext j q Z
    simp [ringFrz, mixProv]
  constructor
  · intro hr x hx u hu hux
    have := hr x hx u hu hux
    rw [h] at this
    exact this
  · intro hr x hx u hu hux
    rw [h]
    exact hr x hx u hu hux

/-- **The route form is still refuted by a jump** of the intermediate read along a radial line (any rate). -/
theorem not_highPosRadR_of_jump (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) (β : coords e → ℝ)
    {x : coords e → ℝ} (hx : x ∈ D) {c : ℝ} (hc : 0 < c)
    (hj : ∀ δ > 0, ∃ u : ℝ, 0 < u ∧ |u - 1| < δ ∧ dil S u x ∈ D ∧
      c ≤ |hpRead (F := F) (par' := par') (γ := γ) (r := r)
            (ringFrz F par' γ L e r T Rx cn x (dil S u x)) cn m₁ (dil S u x) -
          hpRead (F := F) (par' := par') (γ := γ) (r := r) (Rx x) cn m₁ x|) :
    ¬ HighPosRadR F par' γ L e r T D S Rx cn m₁ β := by
  intro h
  set K := ∑ c ∈ S, β c * |x c|
  have hK : 0 < |K| + 1 := by positivity
  obtain ⟨u, hu, hu1, hux, hcu⟩ := hj (c / (|K| + 1)) (div_pos hc hK)
  have h1 := h x hx u hu hux
  have h2 : K * |u - 1| ≤ |K| * |u - 1| := mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)
  have h3 : |K| * |u - 1| ≤ |K| * (c / (|K| + 1)) :=
    mul_le_mul_of_nonneg_left hu1.le (abs_nonneg K)
  have h4 : |K| * (c / (|K| + 1)) < c := by
    rw [mul_div_assoc', div_lt_iff₀ hK]
    nlinarith [abs_nonneg K]
  linarith

end Route

end QPD8b
