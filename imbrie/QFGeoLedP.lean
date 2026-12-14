import imbrie.QFGeoAgg
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertPL
import imbrie.QPFRow
import imbrie.QPFRowRad
import imbrie.QPGeoFzRows
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM12N
import imbrie.QUO2aRun

/-! # QFGeoLedP · W7 in sum form from the product-form tag ledger

QA workflow, geo, round 3, task geo-r3-ledp. Log: `imbrie/QF_GEO_geo-r3-ledp.md`. New file; no existing file edited.

The product form `wProd` of the decay weight splits the exponent `us · max(P + 1, φ)` as
`r φ + (us − r)(P + 1)` (an upper bound for the decay weight `QPGeoFz.wDecay`). The product form with per-tag
counts `≤ D̄` sums to `ε^{r φ}` by the ledger (`QPFRowRate.frame_le_of_tags`), which gives the sum form
`QFGeoAgg.WSumOff` at the budget `ε^{r φ(k)}`, and the consumer check `QFGeoAgg.RestLeafS`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QFGeoLedP
open ImbrieModel QUO2aRun QPFRow QPRun QRM12N

/-- The product form of the decay weight: `A ε^{r φ} ε^{(us − r)(P + 1)} ε^{−lam P}`. -/
def wProd (Ld : QPGeoFz.Ledg) (Pb : ℕ) (φ : ℝ) : ℝ :=
  Ld.A * Ld.ε ^ (Ld.r * φ) * Ld.ε ^ ((Ld.us - Ld.r) * ((Pb : ℝ) + 1)) * Ld.ε ^ (-(Ld.lam * (Pb : ℝ)))

/-- `WDecayOff` with the product form of the weight. -/
def WProdOff {ρ : FormalRow} (rt : RouteG ρ) (D : Set (ρ.κ → ℝ)) (S : Finset ρ.κ)
    (J : Bix → (ρ.κ → ℝ) → ℝ) (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) (Ld : QPGeoFz.Ledg) (φ : ρ.κ → ℝ)
    (Hom : Bix → Prop) : Prop :=
  ∃ dw : Bix → ρ.κ → ℝ, (∀ b ∈ IxG rt, ¬ Hom b → ∀ k ∈ S, 0 ≤ dw b k) ∧
    (∀ k ∈ S, ∀ j, ∑ b ∈ (IxG rt).filter (fun b => QPGeoFz.tagB ρ b = j ∧ ¬ Hom b), dw b k ≤ Ld.Dbar) ∧
    ∀ b ∈ IxG rt, ¬ Hom b → ∀ y ∈ D, ∀ k ∈ S,
      J b y * M b y k ≤ dw b k * wProd Ld (QPGeoFz.tagB ρ b) (φ k)

section Gen
variable {ρ : FormalRow}

set_option linter.unusedVariables false in
/-- **(H3)** The product form with a closing ledger gives the sum form at the budget `ε^{r φ}`. -/
theorem wSumOff_of_wProdOff {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {S : Finset ρ.κ}
    {J : Bix → (ρ.κ → ℝ) → ℝ} {M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ} {Ld : QPGeoFz.Ledg} {φ : ρ.κ → ℝ}
    {Hom : Bix → Prop} (h0 : 0 < Ld.ε) (h1 : Ld.ε < 1) (hA : 0 ≤ Ld.A) (hDb : 0 ≤ Ld.Dbar)
    (hr : 0 ≤ Ld.r) (hru : Ld.r ≤ Ld.us) (hlam : Ld.lam < Ld.us - Ld.r)
    (hconst : Ld.Dbar * Ld.A * Ld.ε ^ (Ld.us - Ld.r) ≤ 1 - Ld.ε ^ (Ld.us - Ld.r - Ld.lam))
    (h : WProdOff rt D S J M Ld φ Hom) :
    QFGeoAgg.WSumOff rt D S J M Hom (fun k => Ld.ε ^ (Ld.r * φ k)) := by
  obtain ⟨dw, hd0, hcnt, hb⟩ := h
  refine ⟨fun b k => dw b k * wProd Ld (QPGeoFz.tagB ρ b) (φ k), hb, fun k hk => ?_⟩
  have hE : 0 ≤ Ld.ε ^ (Ld.r * φ k) := Real.rpow_nonneg h0.le _
  have hterm : ∀ b ∈ (IxG rt).filter (fun b => ¬ Hom b),
      dw b k * wProd Ld (QPGeoFz.tagB ρ b) (φ k) =
        Ld.ε ^ (Ld.r * φ k) * (dw b k * QCBudSum.term Ld.ε (Ld.us - Ld.r) Ld.lam Ld.A
          (QPGeoFz.tagB ρ b)) := by
    intro b _
    unfold wProd QCBudSum.term
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hfr := QPFRowRate.frame_le_of_tags ((IxG rt).filter (fun b => ¬ Hom b)) (QPGeoFz.tagB ρ)
    (fun b => dw b k) (X := 1) h0 h1 hA hDb hlam 0 (fun _ _ => Nat.zero_le _)
    (fun j => by
      have e : ((IxG rt).filter (fun b => ¬ Hom b)).filter (fun b => QPGeoFz.tagB ρ b = j) =
          (IxG rt).filter (fun b => QPGeoFz.tagB ρ b = j ∧ ¬ Hom b) := by
        rw [Finset.filter_filter]
        refine Finset.filter_congr fun b _ => ?_
        exact and_comm
      rw [e]
      exact hcnt k hk j)
    (by rw [pow_zero, mul_one, mul_one]; exact hconst)
  calc Ld.ε ^ (Ld.r * φ k) * _ ≤ Ld.ε ^ (Ld.r * φ k) * 1 := mul_le_mul_of_nonneg_left hfr hE
    _ = _ := mul_one _

/-- **(H4)** The sum form is monotone in the budget on `S`. -/
theorem wSumOff_mono {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {S : Finset ρ.κ}
    {J : Bix → (ρ.κ → ℝ) → ℝ} {M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ} {Hom : Bix → Prop}
    {bud bud' : ρ.κ → ℝ} (h : QFGeoAgg.WSumOff rt D S J M Hom bud) (hle : ∀ k ∈ S, bud k ≤ bud' k) :
    QFGeoAgg.WSumOff rt D S J M Hom bud' := by
  obtain ⟨N, h1, h2⟩ := h
  exact ⟨N, h1, fun k hk => (h2 k hk).trans (hle k hk)⟩

end Gen

section Leaf
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat

/-- **(H5) Consumer check**: the product form at a free ledger `Ld`, with the room hypothesis, gives
`QFGeoAgg.RestLeafS`. -/
theorem restLeafS_of_prod (T : T2Par) (F : RuleFam) (γ : ℝ) (Λp : LeadProv) (C : I1BRun.Consts)
    (dstar : ℝ) (sp : ℕ → ℝ) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW) (Ld : QPGeoFz.Ledg)
    (h0 : 0 < Ld.ε) (h1 : Ld.ε < 1) (hA : 0 ≤ Ld.A) (hDb : 0 ≤ Ld.Dbar) (hr : 0 ≤ Ld.r)
    (hru : Ld.r ≤ Ld.us) (hlam : Ld.lam < Ld.us - Ld.r)
    (hconst : Ld.Dbar * Ld.A * Ld.ε ^ (Ld.us - Ld.r) ≤ 1 - Ld.ε ^ (Ld.us - Ld.r - Ld.lam))
    (Hom : Bix → Prop)
    (J : Bix → ((rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) → ℝ)
    (θ : Bix → (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ)
    (β' : (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ)
    (hs : SensOff (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (QPGateL.domRGap T F γ L e c) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) Hom J)
    (hr' : QRRA.RelModGC (rowC T F γ sp L e c (c.rows.get v))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QPDR.piv (P.d.pivot (P.d.group v))) θ)
    (hf : FrozenGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v))) β')
    (hw : WProdOff (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (QPGateL.domRGap T F γ L e c)
      (QPDR.piv (P.d.pivot (P.d.group v))) J (QRM12.Mθ (rowC T F γ sp L e c (c.rows.get v)) 2 θ) Ld
      (fun k => floorK C dstar (P.kind v k)) Hom)
    (hroom : ∀ k ∈ QPDR.piv (P.d.pivot (P.d.group v)),
      β' k + Ld.ε ^ (Ld.r * floorK C dstar (P.kind v k)) ≤ betaFz C dstar (P.kind v k)) :
    QFGeoAgg.RestLeafS T F γ Λp C dstar sp P v o := by
  refine ⟨Hom, J, θ, β', hs, hr', hf, ?_⟩
  exact wSumOff_mono (wSumOff_of_wProdOff h0 h1 hA hDb hr hru hlam hconst hw)
    (fun k hk => by have := hroom k hk; linarith)

end Leaf

end QFGeoLedP
