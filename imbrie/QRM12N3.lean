import imbrie.QRM12N
import imbrie.QRRASpine
import imbrie.QUO2aRun
import imbrie.QPFRowII
import imbrie.QPS2JRun
import imbrie.QPFRowRad
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertPL
import imbrie.QPT2CatDef
import imbrie.QPRun

/-! # QRM12N3 · M12 W5 and W7 reduced to their analytic content (generic row, any pair set)

Log: `QR_M12N_log.md`. New file; no existing file edited.

* **W5** (`sensOff_of_S2Res`): `SensOff` (P5 in Φ form off the homogeneous births, the `sens` leaf of
  `QRM12N.RestLeaf`) from S2's residual `QRRA.S2Res` at every pair, with weights
  `16·1813(1+C) ε^{160 Pf b}`. `S2Res` is the SAME open leaf as Type I S2 (`QRRA.sensStmt_routeA_F3`); with the
  homogeneous births removed only `Pf` at the non-homogeneous births matters. Stated on any `FormalRow` and any pair
  set: the Type II instance is `rowC`/`JointP`, the Type I instance `rowI`/`RadP` (`sensOff_of_S2Res_rad`).
* **W7** (`wDecayOff_of_count`): the decay form off `Hom` at point-independent weights and moduli is exactly a
  per-tag count of the normalised products `J_b M_b(k) / wDecay(P_b, φ(k)) ≤ D̄` (`TagCount`).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QRM12N
open MBL ImbrieModel PX QUO2aRun QPFRow QPS2

section W5
variable {ρ : FormalRow}

/-- The S2 weights (`QRRA.sensGR_AC`). -/
def jS2 (C ε : ℝ) (Pf : Bix → ℕ) : Bix → (ρ.κ → ℝ) → ℝ :=
  fun b _ => 16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (Pf b : ℝ))

/-- **W5 from S2's residual** (generic row, any pair set). -/
theorem sensOff_of_S2Res (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D)
    (htc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (QUO2aRun.modeOf ρ.tst) x j)
    {Hom : Bix → Prop} (hH : HomAt ρ Pr Hom) {C ε Γ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ (160 : ℝ)) (Pf : Bix → ℕ) (φ : Bix → Fin ρ.L → ℝ) (θP θS : ℕ → ℝ)
    (hθP : ∀ k, 0 ≤ θP k) (hθS : ∀ k, 0 ≤ θS k)
    (hsum : ∑ k ∈ range ρ.clock, thetaPS θP θS k ≤ 1 / 2)
    (h : ∀ x y, Pr x y → QRRA.S2Res (QRRA.routeAC ρ) (fun _ _ => id) x y C ε Γ Pf φ θP θS) :
    SensOff (QRRA.routeAC ρ) D Pr Hom (jS2 C ε Pf) :=
  sensOff_of_sensGR hD hPd htc hH
    (QRRA.sensGR_AC ρ hC hε hε1 hΓ0 hΓ Pf φ θP θS hθP hθS hsum h)

/-- The Type I instance: radial pairs are the joint pairs of the one-block map. -/
theorem sensOff_of_S2Res_rad (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)} (S : Finset ρ.κ)
    (htc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (QUO2aRun.modeOf ρ.tst) x j)
    {Hom : Bix → Prop} (hH : HomAt ρ (QPFRowRad.RadP D S) Hom) {C ε Γ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ (160 : ℝ)) (Pf : Bix → ℕ) (φ : Bix → Fin ρ.L → ℝ)
    (θP θS : ℕ → ℝ) (hθP : ∀ k, 0 ≤ θP k) (hθS : ∀ k, 0 ≤ θS k)
    (hsum : ∑ k ∈ range ρ.clock, thetaPS θP θS k ≤ 1 / 2)
    (h : ∀ x y, QPFRowRad.RadP D S x y → QRRA.S2Res (QRRA.routeAC ρ) (fun _ _ => id) x y C ε Γ Pf φ θP θS) :
    SensOff (QRRA.routeAC ρ) D (QPFRowRad.RadP D S) Hom (jS2 C ε Pf) :=
  sensOff_of_S2Res hD (fun _ _ hxy => ⟨hxy.1, hxy.2.1⟩) htc hH hC hε hε1 hΓ0 hΓ Pf φ θP θS hθP hθS hsum h

end W5

section W7
variable {ρ : FormalRow}

/-- **W7's content: the per-tag count** of the normalised products, off `Hom`, at every coordinate of `S`. -/
def TagCount (rt : RouteG ρ) (S : Finset ρ.κ) (Jc : Bix → ℝ) (Mc : Bix → ρ.κ → ℝ) (Ld : QPGeoFz.Ledg)
    (φ : ρ.κ → ℝ) (Hom : Bix → Prop) : Prop :=
  ∀ k ∈ S, ∀ j, ∑ b ∈ (IxG rt).filter (fun b => QPGeoFz.tagB ρ b = j ∧ ¬ Hom b),
    Jc b * Mc b k / QPGeoFz.wDecay Ld (QPGeoFz.tagB ρ b) (φ k) ≤ Ld.Dbar

theorem wDecay_pos {Ld : QPGeoFz.Ledg} (hA : 0 < Ld.A) (hε : 0 < Ld.ε) (P : ℕ) (φ : ℝ) :
    0 < QPGeoFz.wDecay Ld P φ := by
  unfold QPGeoFz.wDecay
  have h1 := Real.rpow_pos_of_pos hε (Ld.us * max ((P : ℝ) + 1) φ)
  have h2 := Real.rpow_pos_of_pos hε (-(Ld.lam * (P : ℝ)))
  positivity

/-- **W7 from the count** (point-independent weights and moduli). -/
theorem wDecayOff_of_count {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {S : Finset ρ.κ} {Jc : Bix → ℝ}
    {Mc : Bix → ρ.κ → ℝ} {Ld : QPGeoFz.Ledg} {φ : ρ.κ → ℝ} {Hom : Bix → Prop} (hA : 0 < Ld.A)
    (hε : 0 < Ld.ε) (hJ : ∀ b, 0 ≤ Jc b) (hM : ∀ b k, 0 ≤ Mc b k) (h : TagCount rt S Jc Mc Ld φ Hom) :
    WDecayOff rt D S (fun b _ => Jc b) (fun b _ k => Mc b k) Ld φ Hom := by
  refine ⟨fun b k => Jc b * Mc b k / QPGeoFz.wDecay Ld (QPGeoFz.tagB ρ b) (φ k), fun b _ _ k _ => ?_, h,
    fun b _ _ y _ k _ => ?_⟩
  · exact div_nonneg (mul_nonneg (hJ b) (hM b k)) (wDecay_pos hA hε _ _).le
  · rw [div_mul_cancel₀ _ (wDecay_pos hA hε _ _).ne']

/-- **The count gives back the decay form** (converse; so `TagCount` is the exact content of `WDecayOff` at
point-independent data, any choice of multiplicities). -/
theorem count_of_wDecayOff {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {S : Finset ρ.κ} {Jc : Bix → ℝ}
    {Mc : Bix → ρ.κ → ℝ} {Ld : QPGeoFz.Ledg} {φ : ρ.κ → ℝ} {Hom : Bix → Prop} (hA : 0 < Ld.A)
    (hε : 0 < Ld.ε) {y : ρ.κ → ℝ} (hy : y ∈ D)
    (h : WDecayOff rt D S (fun b _ => Jc b) (fun b _ k => Mc b k) Ld φ Hom) : TagCount rt S Jc Mc Ld φ Hom := by
  obtain ⟨dw, -, hcnt, hb⟩ := h
  intro k hk j
  refine le_trans (Finset.sum_le_sum fun b hb' => ?_) (hcnt k hk j)
  have hb'' := Finset.mem_filter.1 hb'
  rw [div_le_iff₀ (wDecay_pos hA hε _ _)]
  exact hb b hb''.1 hb''.2.2 y hy k hk

end W7


/-! ## The homogeneity leaf (paper: `QR_YSH_log.md` H1, M11L's `BirthLocOwnR` + `RunScl` on the gauge copy) -/

section HomLeaf
open QPFRowRad QPBXTCCert QPBXTCCertP QPT2Cat QPRun
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ)

/-- The births homogeneous for an own witness: birth box inside the own pivot's birth box and inside the sample
box (none for a free own block). -/
def HomOwn (L : ℕ) (e : CD.Key) : OwnW → PX.FH.BirthRec → Prop
  | .core bv, b => QUBxRowsRef.bbox F γ L b.k b.S ⊆ QUBxRowsRef.bbox F γ L bv.k bv.S ∧
      QUBxRowsRef.bbox F γ L b.k b.S ⊆ QuC e
  | .free _, _ => False

/-- **OPEN (paper-true, H1)**: at the cone-demoted row of `v`, joint pairs of `v`'s group, every frozen birth
whose birth box lies in the own pivot's birth box is homogeneous at every pair. -/
def HomOwnStmt {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} {C : I1BRun.Consts} {dstar : ℝ}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW) : Prop :=
  HomAt (rowC T F γ sp L e c (c.rows.get v))
    (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
    (fun kb => HomOwn F γ L e o (QPFRow.bixRec kb))

end HomLeaf

end QRM12N
