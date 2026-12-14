import imbrie.QFGeoNoCone
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertPL
import imbrie.QPDRA2Ext
import imbrie.QPFRow
import imbrie.QPFRowGenEnd
import imbrie.QPFRowRad
import imbrie.QPGeoFzRows
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM12N
import imbrie.QUO2aRun

/-! # QFGeoAgg · the frame route in SUM form: W7 as an aggregate closure at the frozen shares

QA workflow, geo, round 3, Fable lead. Log: `imbrie/QF_GEO_log_r3F.md` §§2–3. New file; no existing file edited.

**Decision D-G1 (taken here).** The target of record of `RestRec` is W6 on the rows with no frozen birth
(spread `−1`), i.e. the joint pair bound of `val − lead` at the frozen shares `betaFz`
(`QFGeoNoConeTop.geoField_of_frozen0_S`, round 2). The frame route at a cone spread `sp` is kept as the METHOD
that proves this pair bound, with its last leaf W7 re-frozen:

* old (`QRM12N.WDecayOff`): per frozen birth `b` and coordinate `k`,
  `J_b · M_b(k) ≤ dw_b(k) · A ε^{us·max(P_b + 1, φ(k))} ε^{−lam P_b}`, per-tag sums of `dw` at most `D̄`. Round 2
  found this probably false at some births (blocks longer than twice their tag; clock 0–2 births touching both
  ends), because it asks the rate `us = 160` per unit of the floor `φ(k)`.
* new (`WSumOff`): numbers `N_b(k) ≥ J_b · M_b(k)` whose SUM over the frozen births outside `Hom` is at most the
  room `betaFz(kind k) − β'(k)` left by the frozen share `β'` of W6 at the spread `sp`. The field needs the rate
  `r ≈ 1` per unit of the floor, not `160`.

**Why the consumer accepts it.** `QPGeoFz.RowBoundD` (the frozen consumer) holds as soon as the joint pair bound
of `val − lead` holds at the rates `betaFz` (`QPGeoFz.rowBoundD_of_pair`: a route with no frozen birth). The pair
bound is produced at ANY route by the root lemma `QPFRowRad.bound_of_GR`, which reads the weights only through
the closure `β' + Σ_b N_b ≤ rate`. `val` does not read the tested set, so the bound proved on the cone-demoted
row is the bound on the row with nothing frozen.

**Content.**
* §1 generic row: `WSumOff`; `pair_of_frames` (gauge, slice context, (TC), W5 `SensOff`, W4 `RelModGC`, W6
  `FrozenGR` at a share `β'`, and `WSumOff` with room `β − β'` give the pair bound of `val − lead` at `β`);
  `frozen0_of_pair` (on a route with no frozen birth the pair bound is `FrozenGR`).
* §2 Type II: `RestLeafS` (the re-frozen analytic leaf of one row, FROZEN here) and `frozen0_of_restLeafS`:
  `RestLeafS` at a spread `sp`, with the three support fields at `sp` and the gauge field at the spread `−1`,
  gives W6 at the spread `−1` at the shares `betaFz`.

What is lost against `RestLeaf`: the frame share `frameFz` (the total must fit in `betaFz` instead of
`betaFz + frameFz`; a factor `3/2` on core and `up` kinds, `4/3` on free). What is gained: the per-birth decay
form and its per-tag count are gone.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset

namespace QFGeoAgg
open ImbrieModel QUO2aRun QPFRow QPFRowGen QPRun QPDRA2 QRM12N

/-! ## 1. Generic row -/

section Gen
open QPFRowRad
variable {ρ : FormalRow}

/-- **W7 in sum form, off the homogeneous births** (FROZEN shape): numbers `N_b(k)` above the products
`J_b(y) · M_b(y, k)` at every frozen birth outside `Hom`, point of `D` and coordinate of `S`, whose sum over the
frozen births outside `Hom` is at most the budget `bud k` at every coordinate of `S`. -/
def WSumOff (rt : RouteG ρ) (D : Set (ρ.κ → ℝ)) (S : Finset ρ.κ) (J : Bix → (ρ.κ → ℝ) → ℝ)
    (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) (Hom : Bix → Prop) (bud : ρ.κ → ℝ) : Prop :=
  ∃ N : Bix → ρ.κ → ℝ,
    (∀ b ∈ IxG rt, ¬ Hom b → ∀ y ∈ D, ∀ k ∈ S, J b y * M b y k ≤ N b k) ∧
    ∀ k ∈ S, ∑ b ∈ (IxG rt).filter (fun b => ¬ Hom b), N b k ≤ bud k

/-- **The frame route in sum form gives the pair bound of `val − lead`.** On `routeAC ρ`: the gauge, the slice
context and (TC) on `D`, W5 off `Hom`, the relative modulus (W4), W6 at a share `β'`, and the sum form of the
products with room `β − β'`. -/
theorem pair_of_frames (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)}
    (hgap : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 2)
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D)
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {β' β : ρ.κ → ℝ}
    {Hom : Bix → Prop} {J : Bix → (ρ.κ → ℝ) → ℝ} {θ : Bix → ρ.κ → ℝ}
    (gauge : GaugeGR (QRRA.routeAC ρ) D Pr)
    (ctx : ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b)
    (tc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (sens : SensOff (QRRA.routeAC ρ) D Pr Hom J)
    (rel : QRRA.RelModGC ρ Pr S θ)
    (frozen : FrozenGR (QRRA.routeAC ρ) Pr lead S β')
    (hsum : WSumOff (QRRA.routeAC ρ) D S J (QRM12.Mθ ρ 2 θ) Hom (fun k => β k - β' k)) :
    ∀ x y, Pr x y → |(val ρ y - lead y) - (val ρ x - lead x)| ≤ rho S β x y := by
  obtain ⟨N, hprod, hcl⟩ := hsum
  have hp : ProdGR (QRRA.routeAC ρ) D S (offJ Hom J) (QRM12.Mθ ρ 2 θ)
      (fun b k => if Hom b then 0 else N b k) := by
    intro b hb y hy k hk
    show offJ Hom J b y * _ ≤ (if Hom b then 0 else N b k)
    unfold offJ
    by_cases hH : Hom b
    · simp [hH]
    · simpa [hH] using hprod b hb hH y hy k hk
  have hc : ClosureG (QRRA.routeAC ρ) S β' (fun b k => if Hom b then 0 else N b k) β := by
    intro k hk
    have h := hcl k hk
    have e : ∑ b ∈ IxG (QRRA.routeAC ρ), (if Hom b then 0 else N b k) =
        ∑ b ∈ (IxG (QRRA.routeAC ρ)).filter (fun b => ¬ Hom b), N b k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hH : Hom b <;> simp [hH]
    show β' k + ∑ b ∈ IxG (QRRA.routeAC ρ), (if Hom b then 0 else N b k) ≤ β k
    rw [e]
    linarith
  exact bound_of_GR (Lam := fun y _ => lead y) hPd gauge (leadGaugeGR_const _ D Pr lead)
    (sensPsiGR_of_sensGR _ lead (sensGR_off sens))
    (QRM12.endGR_P6_ACD ρ (by norm_num) hD hgap θ hPd ctx tc rel) hp frozen hc

/-- **On a route with no frozen birth the pair bound of `val − lead` is W6** (`Φ` is the row's own value there,
by the gauge field). -/
theorem frozen0_of_pair (hE : ∀ b, b ∉ IxG (QRRA.routeAC ρ)) {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D)
    (gauge : GaugeGR (QRRA.routeAC ρ) D Pr) {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {β : ρ.κ → ℝ}
    (hpair : ∀ x y, Pr x y → |(val ρ y - lead y) - (val ρ x - lead x)| ≤ rho S β x y) :
    FrozenGR (QRRA.routeAC ρ) Pr lead S β := by
  intro x y hxy
  have hy : val ρ y = PhiR (QRRA.routeAC ρ) y (piR (QRRA.routeAC ρ) x y) := basedGR gauge hxy
  have hx : val ρ x = PhiR (QRRA.routeAC ρ) x (piR (QRRA.routeAC ρ) x x) :=
    basedGR_self gauge (hPd x y hxy).1
  rw [QFGeoFar.phiR_congr_ixG (QRRA.routeAC ρ) y (p := piR (QRRA.routeAC ρ) x x)
    (p' := piR (QRRA.routeAC ρ) x y) (fun b hb => absurd hb (hE b)), ← hy, ← hx]
  exact hpair x y hxy

end Gen

/-! ## 2. Type II: the re-frozen leaf and its consumer check -/

section Leaf
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ)

/-- **The analytic leaves of one row in sum form** (FROZEN here; replaces `QRM12N.RestLeaf` as the method's
leaf): at the cone-demoted row of spread `sp`, on `D_c^{gap}` and the joint pairs of the row's group, there are a
set `Hom`, weights `J` with P5 off `Hom` (W5), a relative modulus `θ` (W4), a share `β'` with P4 in Φ form (W6),
and the sum form of the products `J · Mθ` off `Hom` with room `betaFz (kind) − β'` (W7 in sum form). -/
def RestLeafS {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) (o : OwnW) : Prop :=
  let ρ := rowC T F γ sp L e c (c.rows.get v)
  let D := QPGateL.domRGap T F γ L e c
  let Pr := JointP D (P.d.pivot (P.d.group v))
  ∃ (Hom : Bix → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) (θ : Bix → ρ.κ → ℝ) (β' : ρ.κ → ℝ),
    SensOff (QRRA.routeAC ρ) D Pr Hom J ∧
    QRRA.RelModGC ρ Pr (QPDR.piv (P.d.pivot (P.d.group v))) θ ∧
    FrozenGR (QRRA.routeAC ρ) Pr (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v)))
      β' ∧
    WSumOff (QRRA.routeAC ρ) D (QPDR.piv (P.d.pivot (P.d.group v))) J (QRM12.Mθ ρ 2 θ) Hom
      (fun k => betaFz C dstar (P.kind v k) - β' k)

variable {T F γ Λp C dstar sp}

/-- **Consumer check: `RestLeafS` at a spread `sp` gives W6 at the spread `−1` at the shares `betaFz`**, from
the three support fields of the row at `sp` and the gauge field at the spread `−1`. Its conclusion is the
hypothesis of `QFGeoNoCone.restLeaf_negSp` verbatim. -/
theorem frozen0_of_restLeafS (hϑ : T.ϑ = T.fp.ϑ) {L : ℕ} (hD : QPGauge.Canon (F.D L)) {e : CD.Key} {n : ℕ}
    {c : T2Class} (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW)
    (g1 : GaugeGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))))
    (c1 : ∀ x ∈ QPGateL.domRGap T F γ L e c,
      ∀ b ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))),
        SlicesOnGuardG (rowC T F γ sp L e c (c.rows.get v)) x b)
    (t1 : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (rowC T F γ sp L e c (c.rows.get v)).clock,
      QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v))
        (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j)
    (g0 : GaugeGR (QRRA.routeAC (rowC T F γ (fun _ => (-1 : ℝ)) L e c (c.rows.get v)))
      (QPGateL.domRGap T F γ L e c) (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))))
    (h : RestLeafS T F γ Λp C dstar sp P v o) :
    FrozenGR (QRRA.routeAC (rowC T F γ (fun _ => (-1 : ℝ)) L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v)))
      (fun k => betaFz C dstar (P.kind v k)) := by
  obtain ⟨Hom, J, θ, β', hs, hr, hf, hw⟩ := h
  have hPd : ∀ x y, JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)) x y →
      x ∈ QPGateL.domRGap T F γ L e c ∧ y ∈ QPGateL.domRGap T F γ L e c :=
    fun _ _ hxy => ⟨hxy.1, hxy.2.1⟩
  have hpair := pair_of_frames (ρ := rowC T F γ sp L e c (c.rows.get v))
    (β := fun k => betaFz C dstar (P.kind v k)) hD
    (fun x hx b _ hb => testGap2_domRGap hϑ (c.rows.get v) x hx b hb.1) hPd g1 c1 t1 hs hr hf hw
  exact frozen0_of_pair (QFGeoNoCone.ixG_empty (QFGeoNoCone.tst_rowC_neg L e c (c.rows.get v))) hPd g0
    hpair

end Leaf

end QFGeoAgg
