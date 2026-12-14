import imbrie.QUGCbStmt
import imbrie.QUAudDR
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLKey
import imbrie.QPDRA2Ext

/-! # QUGCePair · from inertness to the row's pair bound: what `QUAudDR.LateFreeExStmt` still needs

Round of 2026-12-07 20:00, row `QUGCe`. Log: `imbrie/QU_GCE_log.md` (§1 F4, §4).

The late-clock design (`handoff_DRO2.md`, route A) writes the row value as `Fe x = Φ x (π x)` with a
frame-parametrised value `Φ` and a comparison tuple `π`, and closes the pair bound by
`QUGCbStmt.pairLip_of_frames_inert`, which asks inertness of `Φ y` in the coordinates OFF the tested
births FOR ARBITRARY TUPLES (`hinert`). Here:

* `pairLip_mono` (a pair bound at a smaller rate is one at a larger rate);
* **`FrameInertRow`**: the frame-route data at one row and one pivot `d` (based gauge P3a, frozen-frame
  bound P4 for `Φ(·, p) − a·x_k`, inertness in Φ-form, sensitivity P5 and endpoint bound P6 for the tested
  births only, and the rate budget `β + Σ_T J_b M_b ≤ 2/5`);
* **`pairLip_row_of_frames`**: the row's bound `PairLip … (2/5) Dr'' (Fe − a·x_k)` from `FrameInertRow`;
* **`lateFreeEx_of_frames`**: `QUAudDR.LateFreeExStmt F par' γ` from `FrameInertRow` at one pivot of every
  row of a later clock with a changed free site. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QUGCePair

open QPT1Price QPRLK QPDRA2

/-- A pair bound at a rate is one at every larger rate. -/
theorem pairLip_mono {κ : Type*} {A : κ → Set ℝ} {S : Finset κ} {β β' : κ → ℝ} {D : Set (κ → ℝ)}
    {g : (κ → ℝ) → ℝ} (h : PairLip A S β D g) (hb : ∀ c ∈ S, β c ≤ β' c) : PairLip A S β' D g := by
  intro x hx y hy hr
  refine (h x hx y hy hr).trans ?_
  unfold rho
  exact Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right (hb c hc) (abs_nonneg _)

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)

/-- **The frame route at one row and one pivot `d`** (route A of `handoff_DRO2.md`, with inertness in
Φ-form). Data: an index set of births `ι` with the tested ones `T`, a frame space `Fm`, the
frame-parametrised row value `Φ`, the comparison tuple `π`, weights `J`, `M`, a rate `β`. Clauses: the based
gauge `Fe = Φ(·, π ·)` on `Dr''` (P3a); the frozen-frame bound of `Φ(·, p) − a·x_k` for every tuple `p` (P4);
**inertness of `Φ y` off `T` for arbitrary tuples**; the sensitivity in the tested frames (P5); the endpoint
bound of the tested frames (P6); the rate budget at the pivot coordinate. -/
def FrameInertRow (r : RowKey'') (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) : Prop :=
  ∃ (ι Fm : Type) (_ : PseudoMetricSpace Fm) (T : Finset ι)
    (Φ : (coords e → ℝ) → (ι → Fm) → ℝ) (π : (coords e → ℝ) → ι → Fm) (J M : ι → ℝ)
    (β : coords e → ℝ),
    (∀ b ∈ T, 0 ≤ J b) ∧
    (∀ x ∈ Dr'' F par' γ L e n r, QUT1Ref.Fe F par' γ L e r.1 x = Φ x (π x)) ∧
    (∀ p : ι → Fm, PairLip (QPDRA.Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} β
      (Dr'' F par' γ L e n r)
      (fun x => Φ x p - QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd))) ∧
    (∀ y ∈ Dr'' F par' γ L e n r, ∀ p p' : ι → Fm, (∀ b ∈ T, p b = p' b) → Φ y p = Φ y p') ∧
    (∀ y ∈ Dr'' F par' γ L e n r, ∀ p p' : ι → Fm, (∀ b, b ∉ T → p b = p' b) →
      |Φ y p - Φ y p'| ≤ ∑ b ∈ T, J b * dist (p b) (p' b)) ∧
    (∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (QPDRA.Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} x y → ∀ b ∈ T,
        dist (π y b) (π x b) ≤ M b * rho {QUT1Zero.kOf e d hd} (fun _ => 1) x y) ∧
    β (QUT1Zero.kOf e d hd) + ∑ b ∈ T, J b * M b ≤ 2 / 5

variable {F par' γ L e n}

/-- **The row's pair bound from the frame route** (`QUGCbStmt.pairLip_of_frames_inert` applied to
`Φ(·, p) − a·x_k`, then the rate budget). -/
theorem pairLip_row_of_frames {r : RowKey''} {d : Fin L} {hd : ((d : ℕ) : ℤ) ∈ CD.box e}
    (h : FrameInertRow F par' γ L e n r d hd) :
    PairLip (QPDRA.Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} (fun _ => 2 / 5)
      (Dr'' F par' γ L e n r)
      (fun x => QUT1Ref.Fe F par' γ L e r.1 x - QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd)) := by
  obtain ⟨ι, Fm, inst, T, Φ, π, J, M, β, hJ, hg, hfro, hinert, hsens, hend, hrate⟩ := h
  have hP := QUGCbStmt.pairLip_of_frames_inert (A := QPDRA.Ar (F.n γ).τ0 e r.1)
    (S := {QUT1Zero.kOf e d hd}) (β := β) (D := Dr'' F par' γ L e n r)
    (g := fun x => QUT1Ref.Fe F par' γ L e r.1 x - QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd)) T
    (fun x p => Φ x p - QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd)) π J M hJ
    (fun x hx => by simp only [hg x hx])
    hfro
    (fun y hy p p' hpp => by simp only [hinert y hy p p' hpp])
    (fun y hy p p' hpp => by
      have h1 := hsens y hy p p' hpp
      have e1 : (Φ y p - QUPreAe.aOf r.1 d * y (QUT1Zero.kOf e d hd)) -
          (Φ y p' - QUPreAe.aOf r.1 d * y (QUT1Zero.kOf e d hd)) = Φ y p - Φ y p' := by ring
      rw [e1]
      exact h1)
    hend
  refine pairLip_mono hP fun c hc => ?_
  rw [Finset.mem_singleton] at hc
  subst hc
  exact hrate

/-- **`QUAudDR.LateFreeExStmt` from the frame route**: at every witnessed row of a later clock with a
changed free site, some changed free site carries `FrameInertRow`. -/
theorem lateFreeEx_of_frames
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      (∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d) →
      ∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d ∧
        ∃ hd : ((d : ℕ) : ℤ) ∈ CD.box e, FrameInertRow F par' γ L e n r d hd) :
    QUAudDR.LateFreeExStmt F par' γ := by
  intro L e n r hr h0 hex
  obtain ⟨d, hd, hdb, hrow⟩ := h L e n r hr h0 hex
  exact ⟨d, hd, hdb, pairLip_row_of_frames hrow⟩

end Row

end QUGCePair
