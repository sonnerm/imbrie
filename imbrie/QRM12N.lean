import imbrie.QRM12W4b
import imbrie.QRM12I
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPFRowII
import imbrie.QPFRowGenEnd
import imbrie.QPRun
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPGeoFzRows
import imbrie.QPT2CatCode
import imbrie.QPFRowRad
import imbrie.QUBxRowsDR

/-! # QRM12N · M12: the nested-pivot audit, homogeneous births, W1 (`Lam`, `leadG`), the reduced bundle

Round of 2026-12-09 (night), Opus. Log: `QR_M12N_log.md`. New file; no existing file edited.

**§1 Audit (nested and dead cores).**
* `owner_unique`, `coreOwn_group_disjoint`: inside one Hölder group two rows never share a coordinate of their
  own blocks (the group's pivot map is a function, and `CoreOwnAtP` is an iff on `bbox`). So two NESTED pivots
  (`B₁ ⊆ B*`, hence `bbox₁ ⊆ bbox*`) are never own blocks of two rows of the same group. Across groups they may
  be (`SMTypeII`: "blocks of different groups may coincide"); the certificate handles groups separately and no
  M12 field of one row reads another group's blocks.
* `own_not_absorbed`, `coreOwn_not_absorbed`: a safe own pivot (`safeK` clause (i)) is never absorbed before the
  row's clock: no birth `b'` with `b.k < b'.k < h.t` contains its quantum interval. So the own pivot of a row is
  never a dead core at that row.

**§2 Homogeneous births.** `piR_hom`: on `routeAC`, a frozen birth whose gauge-copy matrix at the pair `(x, y)`
is a positive multiple of its matrix at `x` has the same comparison frame at `(x, y)` as at `(x, x)` (aligned
frames are scale free, `QRM12W4b.rotAc_smul_pos`). Consequently (`sensGR_off`, `wDecay_off`) the sensitivity
weight of such a birth can be taken `0`, and `WDecay` then asks nothing at it. This is how an inner (possibly
dead) core nested in the own block (`bbox_{b'} ⊆ bbox_v`, `QR_YSH_log.md` H1) is handled.

**§3 W1.** The frame-independent leading part `Lam y _ := lead y` (`leadGaugeGR_const`); with it the Ψ forms
of S2/S4 are the Φ forms `SensGR` / `FrozenGR` (the Type I shapes). `rowData_lead`, `rowData_hom`: a `RowData`
from gauge, ctx, tc, the Φ-form S2 OFF the homogeneous births, the relative modulus, the Φ-form S4, and the
decay form OFF the homogeneous births.

**§4 W8 (generic part).** `frozenDataIIC_of_leaves`: `FrozenDataIIC` from the per-row leaves.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QRM12N
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1WRun QUO2aRun QUO2a QPFRow QPFRowGen QPRun

/-! ## 1. The nested-pivot audit -/

section Audit
open QPBXTCCert QPBXTCCertP QPGeoFz QPT2Cat
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- **The owner of a pivot coordinate in a group is unique.** -/
theorem owner_unique {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar)
    {v w : Fin c.rows.length} (hg : P.d.group v = P.d.group w) {k : crd (QuC e)}
    (hv : P.d.pivot (P.d.group v) k = some v) (hw : P.d.pivot (P.d.group w) k = some w) : v = w := by
  rw [hg] at hv
  exact Option.some.inj (hv.symm.trans hw)

/-- **Own blocks of two rows of one group are disjoint**: a coordinate at a site of both birth boxes forces
`v = w`. In particular nested pivots (`bbox_{b} ⊆ bbox_{b'}`) are never own blocks of two rows of one group. -/
theorem coreOwn_group_disjoint {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    {P : Plan T F γ L e n c C dstar} {v w : Fin c.rows.length} {b b' : PX.FH.BirthRec}
    (hv : CoreOwnAtP G P v b) (hw : CoreOwnAtP G P w b') (hg : P.d.group v = P.d.group w)
    {k : crd (QuC e)} (hkb : k.1.1 ∈ QUBxRowsRef.bbox F γ L b.k b.S)
    (hkb' : k.1.1 ∈ QUBxRowsRef.bbox F γ L b'.k b'.S) : v = w :=
  owner_unique P hg ((hv.2.2.2.2.1 k).2 (Or.inl hkb)) ((hw.2.2.2.2.1 k).2 (Or.inl hkb'))

/-- The quantum interval of a birth is nonempty. -/
theorem qS_nonempty (b : PX.FH.BirthRec) : (qS b).Nonempty :=
  ⟨b.B.lo, Finset.mem_Icc.2 ⟨le_rfl, b.B.le⟩⟩

/-- **A safe pivot is not absorbed before the row's clock** (`safeK` (i)): no birth of the history recorded
strictly between the pivot and the row's clock contains its quantum interval. -/
theorem own_not_absorbed {dstar : ℝ} {h : KRow} {b b' : PX.FH.BirthRec} (hs : safeK F γ dstar c h b)
    (hb' : b' ∈ c.hist) (hk : b.k < b'.k) (ht : b'.k < h.t) (hsub : qS b ⊆ qS b') : False := by
  have hd := hs.1 b' hb' hk ht
  obtain ⟨y, hy⟩ := qS_nonempty b
  exact Finset.disjoint_left.1 hd (hsub hy) hy

/-- **The own pivot of a row is never a dead core at that row** (any geometry whose `safe` implies `safeK`). -/
theorem coreOwn_not_absorbed {G : DRGeoP} {dstar' : ℝ} (hG : ∀ c h b, G.safe c h b → safeK F γ dstar' c h b)
    {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar} {v : Fin c.rows.length}
    {b b' : PX.FH.BirthRec} (hv : CoreOwnAtP G P v b) (hb' : b' ∈ c.hist) (hk : b.k < b'.k)
    (ht : b'.k < (c.rows.get v).t) (hsub : qS b ⊆ qS b') : False :=
  own_not_absorbed (hG _ _ _ hv.2.2.2.1) hb' hk ht hsub

end Audit

/-! ## 2. Homogeneous births: frames fixed, weights zero -/

section Hom
variable {ρ : FormalRow}

/-- **The comparison frame of a homogeneous frozen birth does not move** (`routeAC`, canonical rule, (TC) at the
base point). -/
theorem piR_hom (hD : QPGauge.Canon (ρ.F.D ρ.L)) {x y : ρ.κ → ℝ}
    (htc : ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j) {b : Bix} (hb : b ∈ IxG (QRRA.routeAC ρ))
    {u : ℝ} (hu : 0 < u) (hK : QRRA.KgCG ρ x y b = (u : ℂ) • KbG ρ x b) :
    piR (QRRA.routeAC ρ) x y b = piR (QRRA.routeAC ρ) x x b := by
  have hbx := Finset.mem_filter.1 hb
  have hT : ρ.tst b := hbx.2
  have hbc : b.1 < ρ.clock := ((mem_bixG ρ).1 hbx.1).1
  have hK0 : QRRA.KgCG ρ x x b = KbG ρ x b := by
    show birthOp (W ρ x).P (QRRA.ZgCG ρ x x b.1) b.2.1 b.2.2.1 = _
    rw [QRRA.zgCG_base ρ hD (fun j' hj' => htc j' (lt_trans hj' hbc))]
  have e1 := QRRA.piR_routeAC ρ x y hT
  have e2 := QRRA.piR_routeAC ρ x x hT
  rw [hK, QRM12W4b.rotAc_smul_pos _ _ _ hu] at e1
  rw [hK0] at e2
  exact Subtype.ext (by
    show ((piR (QRRA.routeAC ρ) x y b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ).val =
      ((piR (QRRA.routeAC ρ) x x b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ).val
    rw [e1, e2])

/-- **Homogeneity at a pair set**: every birth of `Hom` has, at every pair, a gauge-copy matrix that is a
positive multiple of its matrix at the base point. (On paper, `QR_YSH_log.md` H1: births with
`bbox_{b} ⊆ bbox_v`, from M11L's `BirthLocOwnR` and `RunScl` extended to the gauge copy.) -/
def HomAt (ρ : FormalRow) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (Hom : Bix → Prop) : Prop :=
  ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), Hom b →
    ∃ u : ℝ, 0 < u ∧ QRRA.KgCG ρ x y b = (u : ℂ) • KbG ρ x b

/-- The weights with the homogeneous births set to `0`. -/
def offJ (Hom : Bix → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) : Bix → (ρ.κ → ℝ) → ℝ :=
  fun b y => if Hom b then 0 else J b y

/-- **P5 (Φ form) off the homogeneous births**: the sum runs over the frozen births outside `Hom` only. -/
def SensOff (rt : RouteG ρ) (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (Hom : Bix → Prop)
    (J : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  (∀ b ∈ IxG rt, ¬ Hom b → ∀ y ∈ D, 0 ≤ J b y) ∧
    ∀ x y, Pr x y → |PhiR rt y (piR rt x y) - PhiR rt y (piR rt x x)| ≤
      ∑ b ∈ (IxG rt).filter (fun b => ¬ Hom b), J b y * dist (piR rt x y b) (piR rt x x b)

/-- `SensOff` is `SensGR` at the zeroed weights. -/
theorem sensGR_off {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {Hom : Bix → Prop} {J : Bix → (ρ.κ → ℝ) → ℝ} (h : SensOff rt D Pr Hom J) :
    QPFRowRad.SensGR rt D Pr (offJ Hom J) := by
  refine ⟨fun b hb y hy => ?_, fun x y hxy => ?_⟩
  · unfold offJ
    split_ifs with hH
    · exact le_rfl
    · exact h.1 b hb hH y hy
  · refine (h.2 x y hxy).trans (le_of_eq ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold offJ
    split_ifs <;> simp

/-- **`SensGR` at the zeroed weights gives `SensOff`** when the homogeneous births do not move (the converse;
so `SensOff` is the exact content of P5 once `Hom` is fixed). -/
theorem sensOff_of_sensGR (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {Hom : Bix → Prop} {J : Bix → (ρ.κ → ℝ) → ℝ}
    (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D)
    (htc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j) (hH : HomAt ρ Pr Hom)
    (h : QPFRowRad.SensGR (QRRA.routeAC ρ) D Pr J) : SensOff (QRRA.routeAC ρ) D Pr Hom J := by
  refine ⟨fun b hb _ y hy => h.1 b hb y hy, fun x y hxy => (h.2 x y hxy).trans (le_of_eq ?_)⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hn : Hom b
  · obtain ⟨u, hu, hK⟩ := hH x y hxy b hb hn
    rw [piR_hom hD (htc x (hPd x y hxy).1) hb hu hK, dist_self, mul_zero]
    simp [hn]
  · simp [hn]

/-- **The decay form off the homogeneous births.** -/
def WDecayOff (rt : RouteG ρ) (D : Set (ρ.κ → ℝ)) (S : Finset ρ.κ) (J : Bix → (ρ.κ → ℝ) → ℝ)
    (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) (Ld : QPGeoFz.Ledg) (φ : ρ.κ → ℝ) (Hom : Bix → Prop) : Prop :=
  ∃ dw : Bix → ρ.κ → ℝ, (∀ b ∈ IxG rt, ¬ Hom b → ∀ k ∈ S, 0 ≤ dw b k) ∧
    (∀ k ∈ S, ∀ j, ∑ b ∈ (IxG rt).filter (fun b => QPGeoFz.tagB ρ b = j ∧ ¬ Hom b), dw b k ≤ Ld.Dbar) ∧
    ∀ b ∈ IxG rt, ¬ Hom b → ∀ y ∈ D, ∀ k ∈ S,
      J b y * M b y k ≤ dw b k * QPGeoFz.wDecay Ld (QPGeoFz.tagB ρ b) (φ k)

/-- `WDecayOff` gives `WDecay` at the zeroed weights. -/
theorem wDecay_off {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {S : Finset ρ.κ} {J : Bix → (ρ.κ → ℝ) → ℝ}
    {M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ} {Ld : QPGeoFz.Ledg} {φ : ρ.κ → ℝ} {Hom : Bix → Prop}
    (h : WDecayOff rt D S J M Ld φ Hom) : QPGeoFz.WDecay rt D S (offJ Hom J) M Ld φ := by
  obtain ⟨dw, h0, hcnt, hb⟩ := h
  refine ⟨fun b k => if Hom b then 0 else dw b k, fun b hb' k hk => ?_, fun k hk j => ?_,
    fun b hb' y hy k hk => ?_⟩
  · show 0 ≤ (if Hom b then 0 else dw b k)
    split_ifs with hH
    · exact le_rfl
    · exact h0 b hb' hH k hk
  · refine le_of_eq_of_le ?_ (hcnt k hk j)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hH : Hom b <;> by_cases ht : QPGeoFz.tagB ρ b = j <;> simp [hH, ht]
  · show offJ Hom J b y * M b y k ≤ (if Hom b then 0 else dw b k) * _
    unfold offJ
    by_cases hH : Hom b
    · simp [hH]
    · simpa [hH] using hb b hb' hH y hy k hk

end Hom

/-! ## 3. W1: the frame-independent leading part, and the reduced bundle -/

section W1
open QPFRowRad QPGeoFz QUBxRowsDR
variable {ρ : FormalRow}

/-- **`RowData` with `Lam y _ := lead y`** (W1 closed by `leadGaugeGR_const`; S2/S4 in Φ form). -/
def rowData_lead {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {lead : (ρ.κ → ℝ) → ℝ}
    {S : Finset ρ.κ} {kind : ρ.κ → PK} {C : I1BRun.Consts} {dstar : ℝ} {Ld : Ledg}
    (J : Bix → (ρ.κ → ℝ) → ℝ) (θ : Bix → ρ.κ → ℝ)
    (gauge : GaugeGR (QRRA.routeAC ρ) D Pr)
    (sens : SensGR (QRRA.routeAC ρ) D Pr J)
    (ctx : ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b)
    (tc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (rel : QRRA.RelModGC ρ Pr S θ)
    (frozen : FrozenGR (QRRA.routeAC ρ) Pr lead S (fun k => betaFz C dstar (kind k)))
    (decay : WDecay (QRRA.routeAC ρ) D S J (QRM12.Mθ ρ 2 θ) Ld (fun k => floorK C dstar (kind k))) :
    QRM12.RowData ρ D Pr lead S kind C dstar Ld where
  Lam := fun y _ => lead y
  J := J
  θ := θ
  gauge := gauge
  leadG := leadGaugeGR_const _ D Pr lead
  sens := sensPsiGR_of_sensGR _ lead sens
  ctx := ctx
  tc := tc
  rel := rel
  frozen := frozen
  decay := decay

/-- **`RowData` from the reduced leaves**: S2 (Φ form) and the decay form asked only OFF a set `Hom` of
homogeneous births. -/
def rowData_hom {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {lead : (ρ.κ → ℝ) → ℝ}
    {S : Finset ρ.κ} {kind : ρ.κ → PK} {C : I1BRun.Consts} {dstar : ℝ} {Ld : Ledg}
    (Hom : Bix → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) (θ : Bix → ρ.κ → ℝ)
    (gauge : GaugeGR (QRRA.routeAC ρ) D Pr)
    (sens : SensOff (QRRA.routeAC ρ) D Pr Hom J)
    (ctx : ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b)
    (tc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (rel : QRRA.RelModGC ρ Pr S θ)
    (frozen : FrozenGR (QRRA.routeAC ρ) Pr lead S (fun k => betaFz C dstar (kind k)))
    (decay : WDecayOff (QRRA.routeAC ρ) D S J (QRM12.Mθ ρ 2 θ) Ld (fun k => floorK C dstar (kind k)) Hom) :
    QRM12.RowData ρ D Pr lead S kind C dstar Ld :=
  rowData_lead (offJ Hom J) θ gauge (sensGR_off sens) ctx tc rel frozen (wDecay_off decay)

end W1

/-! ## 4. W8, generic part: `FrozenDataIIC` from the per-row leaves -/

section W8
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat QUBxRowsDR QPFRow
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ)
  (Ld : Ledg) (sp : ℕ → ℝ)

/-- The cone-demoted row of `FrozenDataIIC`. -/
abbrev rowC (L : ℕ) (e : CD.Key) (c : T2Class) (h : KRow) : FormalRow :=
  QRM12.withTst (rowII T F γ L e c h) (QRM12.inCone sp h)

/-- **The analytic leaves of one row (W4–W7), reduced** (FROZEN here): at the cone-demoted row, `D = D_c^{gap}`,
joint pairs of the row's group, the row's leading part `lead`, there are a set `Hom` of births homogeneous at
every pair (`HomAt`, unused by the conclusion but the reason the off-forms are true), weights `J` with P5 OFF
`Hom` (W5), a relative modulus `θ` (W4), P4 in Φ form at the frozen shares (W6), and the decay form OFF `Hom`
(W7). -/
def RestLeaf {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) (o : OwnW) : Prop :=
  let ρ := rowC T F γ sp L e c (c.rows.get v)
  let D := QPGateL.domRGap T F γ L e c
  let Pr := JointP D (P.d.pivot (P.d.group v))
  ∃ (Hom : Bix → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) (θ : Bix → ρ.κ → ℝ),
    SensOff (QRRA.routeAC ρ) D Pr Hom J ∧
    QRRA.RelModGC ρ Pr (QPDR.piv (P.d.pivot (P.d.group v))) θ ∧
    FrozenGR (QRRA.routeAC ρ) Pr (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v)))
      (fun k => betaFz C dstar (P.kind v k)) ∧
    WDecayOff (QRRA.routeAC ρ) D (QPDR.piv (P.d.pivot (P.d.group v))) J (QRM12.Mθ ρ 2 θ) Ld
      (fun k => floorK C dstar (P.kind v k)) Hom

/-- **The support leaves of one row (W2/W3)** at the cone-demoted row on `D_c^{gap}`. -/
def SuppLeaf {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) : Prop :=
  let ρ := rowC T F γ sp L e c (c.rows.get v)
  let D := QPGateL.domRGap T F γ L e c
  GaugeGR (QRRA.routeAC ρ) D (JointP D (P.d.pivot (P.d.group v))) ∧
    (∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b) ∧
    (∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)

/-- **W8 (generic)**: `FrozenDataIIC` from the support and the reduced analytic leaves at every admissible plan,
row and own witness. -/
theorem frozenDataIIC_of_leaves {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (hS : ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ v, SuppLeaf T F γ C dstar sp P v)
    (hR : ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ v o, OwnAt G P v o →
      RestLeaf T F γ Λp C dstar Ld sp P v o) :
    QRM12.FrozenDataIIC T F γ G Λp C dstar Ld sp L e n c := by
  intro P hA v o ho
  obtain ⟨hg, hc, ht⟩ := hS P hA v
  obtain ⟨Hom, J, θ, hs, hr, hf, hd⟩ := hR P hA v o ho
  exact ⟨rowData_hom Hom J θ hg hs hc ht hr hf hd⟩

end W8

end QRM12N
