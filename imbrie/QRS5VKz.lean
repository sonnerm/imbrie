import imbrie.QPRLT1
import imbrie.QPT1Price
import imbrie.QRS5V
import imbrie.QUGCeZone
import imbrie.QUO2aRun

/-! # QRS5VKz · the zone boxes `Kz` do not depend on the point

Round of 2026-12-09, item S5V, prefix `QRS5V`. Log: `imbrie/QR_S5V_log.md`. New file.

`Kz r x j = boxZ (partF x) (ringCells x) (rho x j)`. Each ingredient is point independent:
* `rho` reads the schedule `a`, which is `(F.P γ).a` at every sample (`rfl`);
* the partition of a provider run at any clock is the start partition (clock 0, `rfl`) or `sPart` of the
  register (after a step, `rfl`), and the register is combinatorial (`QPD7.wRunR_kF`): **`part_runR_point`**
  (any two providers, table modes and points);
* `Ring` reads its box through the scale only (`Iff.rfl`).

Hence **`Kz_point`**: `Kz r x j = Kz r y j`. Used for `FrzOut` (the frames of `ringFrz` are produced
in the run at `x` and read against the zone at `y`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS

namespace QRS5V

open QUO2aRun QPT1Price QPRLT1 QUGCeZone

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **The partition of a provider run is the same for every provider, table mode and point.** -/
theorem part_runR_point (r : RowKey) (R1 R2 : Prov L) (cn1 cn2 : TabMode) (x y : coords e → ℝ) (N : ℕ) :
    (runR F par' γ L e r R1 cn1 x N).Y.st.part = (runR F par' γ L e r R2 cn2 y N).Y.st.part := by
  cases N with
  | zero => exact (rfl : _ = Partition.single L).trans rfl
  | succ n =>
    have h := QPD7.wRunR_kF par' par' (QPT1Def.WT F par' γ (ofBox e x)) (QPT1Def.WT F par' γ (ofBox e y))
      rfl R1 R2 cn1 cn2 (ofBox e x) (ofBox e y) 0 0 (QUGCeRun.startL F par' γ L e r x)
      (QUGCeRun.startL F par' γ L e r y) I1Geom.reg0 (decH r.1) ((rfl : _ = 1).trans rfl) (n + 1)
    show I1OpStep.sPart L (runR F par' γ L e r R1 cn1 x (n + 1)).F =
      I1OpStep.sPart L (runR F par' γ L e r R2 cn2 y (n + 1)).F
    unfold runR
    rw [h.2]

/-- **The final partition does not depend on the point.** -/
theorem partF_point (r : RowKey) (x y : coords e → ℝ) : partF F par' γ L e r x = partF F par' γ L e r y := by
  unfold partF
  rw [← runR_own (F := F) (par' := par') (γ := γ) (L := L) (e := e) (r := r) x,
    ← runR_own (F := F) (par' := par') (γ := γ) (L := L) (e := e) (r := r) y]
  exact part_runR_point r _ _ _ _ x y _

/-- Membership in `Kz`, stated through the cell index of the site. -/
theorem mem_Kz_iff (r : RowKey) (x : coords e → ℝ) (j : ℕ) (z : Fin L) :
    z ∈ Kz F par' γ L e r x j ↔ ∀ (k : ℕ) (q : PP.Iv × PP.Iv × PP.Iv), QUGCbStmt.Ring F γ L e r x k q →
      ∀ w ∈ clip L q.2.2, rho F γ e x j <
        Nat.dist ((partF F par' γ L e r x).cellOf z : ℕ) ((partF F par' γ L e r x).cellOf w : ℕ) := by
  unfold Kz boxZ ringCells
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h k q hR w hw
    refine h _ ⟨k, q, hR, ⟨w, Finset.mem_inter.2 ⟨(partF F par' γ L e r x).mem_cellOf w, hw⟩⟩⟩
  · rintro h c ⟨k, q, hR, w, hw⟩
    rw [Finset.mem_inter] at hw
    have := h k q hR w hw.2
    rwa [(partF F par' γ L e r x).cellOf_eq hw.1] at this

/-- **`Kz` does not depend on the point.** -/
theorem Kz_point (r : RowKey) (x y : coords e → ℝ) (j : ℕ) :
    Kz F par' γ L e r x j = Kz F par' γ L e r y j := by
  ext z
  rw [mem_Kz_iff, mem_Kz_iff, partF_point (F := F) (par' := par') (γ := γ) (L := L) (e := e) r x y]
  rfl

/-! ## `FrzOut` from the own run at `x` -/

section Frz
open ImbrieModel.SLPolar

/-- **`FrzOut` holds** as soon as the own provider at `x` has `PairIn` and `ProvRest'` (`x` a point of the
same witnessed row): its frame of a birth is the own rotation at the pass state of the run at `x`, whose
`RotSupp.out` at `Kz x (k+1)` (`rot_own`) is the claim, `Kz` being the same at `x` and `y`. -/
theorem frzOut_of {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {x : coords e → ℝ} (RRx : QRS5P.RowReg F par' γ L e r x) (Sx : QRS5S.PairIn F par' γ L e r x)
    (Px : ProvRest' F par' γ L e r x (ownAt F γ L e x)) (T : Bix → Prop) (y : coords e → ℝ) :
    FrzOut F par' γ L e r T x y := by
  intro k hk c hc _ hB
  have h := (rot_own hL hW RRx Sx Px k hk).out c hc hB
  rw [Kz_point (F := F) (par' := par') (γ := γ) (L := L) (e := e) r x y] at h
  exact h

/-- **The `hres` input of D8's core row for any rule family with `LegalRunHyp`** (`QRRR.coreRowRad_F3''`,
`QRS5Z.ringInertHP_F3`) at `Rx = ownAt`, `cn = false`, from the provider-independent `PairIn` and the
per-provider `ProvRest'` only: `step`, `rot` and `FrzOut` are discharged. -/
theorem hres_D8_gen {F : QPRun.RuleFam} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {n : ℕ} {r : QPRLK.RowKey''} (hne : (QPRLK.rowBase'' F par' γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)} (hD : D ⊆ QPRLK.Dr'' F par' γ L e n r) (S : Finset (coords e))
    (T : Bix → Prop)
    (hTT : ∀ y ∈ D, ∀ j q', QUGCbStmt.Tested F γ L e r.1 y j q' → T (j, q'))
    (hpair : ∀ y ∈ D, QRS5S.PairIn F par' γ L e r.1 y)
    (hown : ∀ y ∈ D, ProvRest' F par' γ L e r.1 y (ownAt F γ L e y))
    (hfrz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ProvRest' F par' γ L e r.1 (dil S u x)
        (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QRS5Z.ProvIn F par' γ L e r.1 (dil S u x) (ownAt F γ L e (dil S u x)) (fun _ _ => false) ∧
        QRS5Z.ProvIn F par' γ L e r.1 (dil S u x)
          (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
          (fun _ _ => false) := by
  intro x hx u hu hux
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hne
  have RRy := QRS5P.rowReg hL hne (hD hux)
  have hfo := frzOut_of hL hW (QRS5P.rowReg hL hne (hD hx)) (hpair x hx) (hown x hx) T (dil S u x)
  exact ⟨provIn_own' hL hW RRy (hpair _ hux) (hown _ hux),
    provIn_ringFrz' hL hW RRy T (hTT _ hux) hfo (hpair _ hux) (hfrz x hx u hu hux)⟩

end Frz

end QRS5V
