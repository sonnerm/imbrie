import imbrie.QFGeoFar
import imbrie.QRM12N2
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPFRow
import imbrie.QPFRowRad
import imbrie.QPGeoFzRows
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM12N
import imbrie.QUO2aRun
import imbrie.QXFinal3

/-! # QFGeoNoCone · `RestLeaf` at a negative cone spread: W4, W5, W7 are vacuous, the leaf is `FrozenGR` alone

QA workflow, geo, round 2, Fable lead (audit call). Log: `imbrie/QF_GEO_log_r2F.md` part B §B5. New file; no
existing file edited.

**What is checked.** The consumer `QFGeoAuditR1Top.geoField_of_t2s` takes `RestRec … sp` with the cone spread
`sp : ℕ → ℝ` a FREE argument (no sign or size condition). `RestLeaf` is stated at the cone-demoted row
`rowC … sp … = withTst (rowII …) (inCone sp h)`, whose frozen births are the tested births inside the read cone
`inCone sp h` of radius `coneR sp k t = Σ_{k ≤ i < t} sp i`. At `sp ≡ −1` the radius is negative for every birth
below the row's clock, so NO birth is frozen: `IxG (routeAC ρ) = ∅`. Then
* W5 `SensOff` holds with `J = 0` (`Φ` reads the frame tuple only at the frozen births: `QFGeoFar.phiR_congr_ixG`),
* W4 `RelModGC` holds with any `θ` (a statement about the frozen births),
* W7 `WDecayOff` holds (empty sums; needs `0 ≤ Ld.Dbar`),
and `RestLeaf` is W6 `FrozenGR` alone, at the row in which every birth runs in-run.

So the three leaves W4, W5, W7 are not consequences the `geo` field needs: they are the price of freezing
births, and the field accepts the choice of freezing none (`restRec_negSp`). What that choice costs is that W6
is then the whole two-sample comparison of the row's run, in-run rotations of the pivots included. No route
decision is taken here; the lemma fixes what `RestRec` asks at its weakest spread.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QFGeoNoCone
open ImbrieModel QUO2aRun QPFRow QPRun QRM12N

/-! ## 1. A route with no frozen birth -/

section Gen
variable {ρ : FormalRow}

/-- No tested birth below the row's clock: the route `routeAC` freezes nothing. -/
theorem ixG_empty (h : ∀ b ∈ bixG ρ, ¬ ρ.tst b) : ∀ b, b ∉ IxG (QRRA.routeAC ρ) :=
  fun b hb => h b (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hb).2

/-- **W5 with no frozen birth**: `SensOff` at the zero weights, any `Hom`. -/
theorem sensOff_of_empty (hE : ∀ b, b ∉ IxG (QRRA.routeAC ρ)) (D : Set (ρ.κ → ℝ))
    (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (Hom : Bix → Prop) :
    SensOff (QRRA.routeAC ρ) D Pr Hom (fun _ _ => 0) := by
  refine ⟨fun _ _ _ _ _ => le_rfl, fun x y _ => ?_⟩
  rw [QFGeoFar.phiR_congr_ixG (QRRA.routeAC ρ) y (p := piR (QRRA.routeAC ρ) x y)
    (p' := piR (QRRA.routeAC ρ) x x) (fun b hb => absurd hb (hE b)), sub_self, abs_zero]
  exact Finset.sum_nonneg fun b _ => by simp

/-- **W4 with no frozen birth**: `RelModGC` at any modulus. -/
theorem relModGC_of_empty (hE : ∀ b, b ∉ IxG (QRRA.routeAC ρ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (S : Finset ρ.κ) (θ : Bix → ρ.κ → ℝ) : QRRA.RelModGC ρ Pr S θ :=
  fun _ _ _ b hb => absurd hb (hE b)

/-- **W7 with no frozen birth**: `WDecayOff` at any weights, moduli and floor. -/
theorem wDecayOff_of_empty (hE : ∀ b, b ∉ IxG (QRRA.routeAC ρ)) (D : Set (ρ.κ → ℝ)) (S : Finset ρ.κ)
    (J : Bix → (ρ.κ → ℝ) → ℝ) (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) {Ld : QPGeoFz.Ledg} (hDb : 0 ≤ Ld.Dbar)
    (φ : ρ.κ → ℝ) (Hom : Bix → Prop) : WDecayOff (QRRA.routeAC ρ) D S J M Ld φ Hom :=
  ⟨fun _ _ => 0, fun _ _ _ _ _ => le_rfl,
    fun _ _ _ => (Finset.sum_eq_zero fun _ _ => rfl).le.trans hDb,
    fun b hb => absurd hb (hE b)⟩

end Gen

/-! ## 2. The negative spread -/

/-- At the spread `−1` no birth below the clock of the row is in the read cone. -/
theorem not_inCone_neg {h : QPT2Cat.KRow} {kb : Bix} (hk : kb.1 < h.t) :
    ¬ QRM12.inCone (fun _ => (-1 : ℝ)) h kb := by
  rintro ⟨q, _, y, _, hle⟩
  have hc : QRM12.coneR (fun _ => (-1 : ℝ)) kb.1 h.t < 0 := by
    unfold QRM12.coneR
    exact Finset.sum_neg (fun _ _ => by norm_num) ⟨kb.1, Finset.mem_Ico.2 ⟨le_rfl, hk⟩⟩
  linarith [abs_nonneg (((q - y : ℤ) : ℝ))]

section Leaf
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {Λp : LeadProv} {C : I1BRun.Consts} {dstar : ℝ} {Ld : Ledg}

/-- The cone-demoted row at the spread `−1` has no tested birth below its clock. -/
theorem tst_rowC_neg (L : ℕ) (e : CD.Key) (c : T2Class) (h : QPT2Cat.KRow) :
    ∀ b ∈ bixG (rowC T F γ (fun _ => (-1 : ℝ)) L e c h),
      ¬ (rowC T F γ (fun _ => (-1 : ℝ)) L e c h).tst b :=
  fun _ hb ht => not_inCone_neg (h := h) ((mem_bixG _).1 hb).1 ht.2

/-- **`RestLeaf` from W6 alone when the row has no tested birth below its clock** (any spread). -/
theorem restLeaf_of_frozen_of_empty {sp : ℕ → ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW) (hDb : 0 ≤ Ld.Dbar)
    (hE : ∀ b ∈ bixG (rowC T F γ sp L e c (c.rows.get v)), ¬ (rowC T F γ sp L e c (c.rows.get v)).tst b)
    (hF : FrozenGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v)))
      (fun k => betaFz C dstar (P.kind v k))) :
    RestLeaf T F γ Λp C dstar Ld sp P v o :=
  ⟨fun _ => False, fun _ _ => 0, fun _ _ => 0, sensOff_of_empty (ixG_empty hE) _ _ _,
    relModGC_of_empty (ixG_empty hE) _ _ _, hF, wDecayOff_of_empty (ixG_empty hE) _ _ _ _ hDb _ _⟩

/-- **`RestLeaf` at the spread `−1` is W6 alone.** -/
theorem restLeaf_negSp {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) (o : OwnW) (hDb : 0 ≤ Ld.Dbar)
    (hF : FrozenGR (QRRA.routeAC (rowC T F γ (fun _ => (-1 : ℝ)) L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v)))
      (fun k => betaFz C dstar (P.kind v k))) :
    RestLeaf T F γ Λp C dstar Ld (fun _ => (-1 : ℝ)) P v o :=
  restLeaf_of_frozen_of_empty P v o hDb (tst_rowC_neg L e c (c.rows.get v)) hF

end Leaf

/-! ## 3. `RestRec` at the spread `−1` -/

section Rec
open QPBXTCCert QPBXTCCertP QXFinal3 QPFRowRad QPGeoFz
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`RestRec` at the spread `−1` from W6 at every record class, admissible plan, row and own witness**
(the statement the consumer `QFGeoAuditR1Top.geoField_of_t2s` accepts at `sp := fun _ => -1`). -/
theorem restRec_negSp (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ)
    (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (Ld : Ledg) (hDb : 0 ≤ Ld.Dbar)
    (hF : AllRec (F3g Crec P q) γ cut fun L e n c =>
      ∀ Pl : Plan (T3g Crec P q) (F3g Crec P q) γ L e n c C dstar, AdmP G Pl → ∀ v o, OwnAt G Pl v o →
        FrozenGR (QRRA.routeAC (rowC (T3g Crec P q) (F3g Crec P q) γ (fun _ => (-1 : ℝ)) L e c (c.rows.get v)))
          (JointP (QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L e c) (Pl.d.pivot (Pl.d.group v)))
          (OwnW.lead (QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) L e c (c.rows.get v) o)
          (QPDR.piv (Pl.d.pivot (Pl.d.group v))) (fun k => betaFz C dstar (Pl.kind v k))) :
    RestRec (Crec := Crec) P q γ cut G C dstar Ld (fun _ => (-1 : ℝ)) := by
  intro L ω j i t hcap pv τ hτ hne keep Pl hP v o ho
  exact restLeaf_negSp Pl v o hDb (hF L ω j i t hcap pv τ hτ hne keep Pl hP v o ho)

end Rec

end QFGeoNoCone
