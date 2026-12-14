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
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QXFinal3

/-! # QFInrSepII · (SEP) for Type II rows (FROZEN): ring births are invisible to the read of a kept row

Inert lead (Opus), round 2. New file; nothing existing is edited. Log: `QF_INR_log_r2.md` §9.

**What (SEP) is for.** The open analytic leaves of the `geo` input (`QRM12N.RestLeaf`, W4–W7) read the row at the
cone-demoted row `rowC`, route `QRRA.routeAC` (frozen births `T`: pivots in the cone), through
`Φ y p = FeG (mixProv T (frzProv p) (ownG y))`: every birth outside `T` runs in-run at the input `y`. W5
(`SensOff`: same `y`, frame tuples `π x y` and `π x x`) and W6 (`FrozenGR`: inputs `y` and `x` at `π x x`) both let
the RING births respond in-run: births whose birth box is not inside `Qu e`, exactly the births that
`QFGeoFrz.GapQ` does not gap-test. Their frames have no gap control. (SEP) says they do not matter.

**Frozen statement.**
* `RingQ F γ L e b`: the birth box of `b` is not inside `Qu e`.
* `phiRing rt Ring q y p`: `Φ` at `y` with frames `p` on `T` and the ring births frozen at the frames `q`.
* `SepRow rt Pr Ring`: at every pair `x y` of `Pr`, for `z ∈ {x, y}` and `p ∈ {π x x, π x y}`:
  `phiRing rt Ring (frPhi rt (π x x) z) y p = Φ y p`, where `frPhi rt p z` are the frames of the `Φ`-run at `z`.
* `SepRec`: `SepRow` at every record class, admissible plan and row, with the quantifiers of `QRM12N.RestRec`.
It is the Type II analogue of `QPD8b.RingInertHP` (Type I: proved at `F3g` through S5's zone machinery; the port
is mapped in `QF_INR_port.md`).

**Consumer checks (Lean, this file).**
* `phiRing_self`: freezing the ring births of a run at its own frames is the identity (`QPFRow.FeG_freeze`);
* `frozenGR_iff_ring`, `sensOff_iff_ring`: under `SepRow`, W6 and W5 are equivalent to their ring-frozen forms
  `FrozenRingGR`, `SensRingOff`, in which every ring birth carries the same frames on both sides;
* `restLeaf_iff_ring`, `restRec_of_ring`, `restRecRing_of`: under `SepRec`, `RestRec` is equivalent to
  `RestRecRing` (W5 and W6 ring-frozen; W4 and W7 unchanged).

**Truth: [paper], not proved here.** The S5 zone argument at `rowC`: the two runs at `y` differ only at ring
births; a ring birth changes the state only on its own cells, and the change spreads by at most one atom span per
clock; a ring guard lies outside `ctxG`; kept-row windows are `≥ 9 a + 1` sites inside `ctxG`
(`QFInrAudit2.rowsAllMarginCx`). Budget: `QFInrBud` (cells: every nested row and every ring birth within four
clocks of a root row), `QFInrAtSp` (a linear site bound on atom supports, for the deep ring births at root rows).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset

namespace QFInrSepII
open ImbrieModel QUO2aRun QUO2a QPFRow QPRun

/-! ## 1. Ring births and the ring-frozen `Φ` -/

/-- **The ring births of a Type II row at the key `e`**: the birth box is not inside `Qu e` (exactly the
births that `QFGeoFrz.GapQ` does not gap-test). -/
def RingQ (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (b : Bix) : Prop :=
  ¬ QUBxRowsRef.bbox F γ L b.1 b.2.2.2 ⊆ QPT2Cat.Qu e

section Row
open QPFRowRad
variable {ρ : FormalRow}

/-- The provider of `Φ` at the frame tuple `p` and the input `y`. -/
abbrev phiProv (rt : RouteG ρ) (p : Bix → Frm ρ.L) (y : ρ.κ → ℝ) : Prov ρ.L :=
  mixProv rt.T (frzProv p) (ownG ρ y)

theorem phiR_eq (rt : RouteG ρ) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) :
    PhiR rt y p = FeG ρ (phiProv rt p y) rt.cn y := rfl

/-- The frames of the `Φ`-run at `z` with the frame tuple `p`. -/
abbrev frPhi (rt : RouteG ρ) (p : Bix → Frm ρ.L) (z : ρ.κ → ℝ) : Bix → Frm ρ.L :=
  framesG ρ (phiProv rt p z) rt.cn z

/-- **`Φ` at `y` with the ring births frozen at the frames `q`.** -/
def phiRing (rt : RouteG ρ) (Ring : Bix → Prop) (q : Bix → Frm ρ.L) (y : ρ.κ → ℝ)
    (p : Bix → Frm ρ.L) : ℝ :=
  FeG ρ (mixProv Ring (frzProv q) (phiProv rt p y)) rt.cn y

/-- Freezing the ring births of the `Φ`-run at `y` at its own frames changes nothing. -/
theorem phiRing_self (rt : RouteG ρ) (Ring : Bix → Prop) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) :
    phiRing rt Ring (frPhi rt p y) y p = PhiR rt y p :=
  FeG_freeze ρ Ring (phiProv rt p y) rt.cn y

/-- **(SEP) at a row (FROZEN).** At every pair `x y` of `Pr`: inserting the ring frames of the `Φ`-run at `x`
or at `y` (frame tuple `π x x`) into the `Φ`-run at `y` with the frame tuple `π x x` or `π x y` does not change
the row's read. -/
def SepRow (rt : RouteG ρ) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (Ring : Bix → Prop) : Prop :=
  ∀ x y, Pr x y → ∀ z, (z = x ∨ z = y) → ∀ p, (p = piR rt x x ∨ p = piR rt x y) →
    phiRing rt Ring (frPhi rt (piR rt x x) z) y p = PhiR rt y p

/-- **P4 with the ring births frozen** at the frames of the `Φ`-run at `x` (frame tuple `π x x`), both sides. -/
def FrozenRingGR (rt : RouteG ρ) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (Ring : Bix → Prop)
    (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ) (β : ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y →
    |(phiRing rt Ring (frPhi rt (piR rt x x) x) y (piR rt x x) - lead y) -
        (phiRing rt Ring (frPhi rt (piR rt x x) x) x (piR rt x x) - lead x)| ≤ QPDRA2.rho S β x y

/-- **Consumer check, W6**: under (SEP), `FrozenGR` is its ring-frozen form. -/
theorem frozenGR_iff_ring {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {Ring : Bix → Prop}
    (h : SepRow rt Pr Ring) (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ) (β : ρ.κ → ℝ) :
    FrozenGR rt Pr lead S β ↔ FrozenRingGR rt Pr Ring lead S β := by
  have e : ∀ x y, Pr x y →
      phiRing rt Ring (frPhi rt (piR rt x x) x) y (piR rt x x) = PhiR rt y (piR rt x x) ∧
        phiRing rt Ring (frPhi rt (piR rt x x) x) x (piR rt x x) = PhiR rt x (piR rt x x) :=
    fun x y hxy => ⟨h x y hxy x (Or.inl rfl) _ (Or.inl rfl), phiRing_self rt Ring x _⟩
  constructor
  · intro hf x y hxy
    rw [(e x y hxy).1, (e x y hxy).2]
    exact hf x y hxy
  · intro hf x y hxy
    have := hf x y hxy
    rw [(e x y hxy).1, (e x y hxy).2] at this
    exact this

/-- **P5 OFF `Hom` with the ring births frozen** at the frames of the `Φ`-run at `x`, in both runs. -/
def SensRingOff (rt : RouteG ρ) (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (Ring : Bix → Prop) (Hom : Bix → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  (∀ b ∈ IxG rt, ¬ Hom b → ∀ y ∈ D, 0 ≤ J b y) ∧
    ∀ x y, Pr x y →
      |phiRing rt Ring (frPhi rt (piR rt x x) x) y (piR rt x y) -
          phiRing rt Ring (frPhi rt (piR rt x x) x) y (piR rt x x)| ≤
        ∑ b ∈ (IxG rt).filter (fun b => ¬ Hom b), J b y * dist (piR rt x y b) (piR rt x x b)

/-- **Consumer check, W5**: under (SEP), `SensOff` is its ring-frozen form. -/
theorem sensOff_iff_ring {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {Ring : Bix → Prop} (h : SepRow rt Pr Ring) (Hom : Bix → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) :
    QRM12N.SensOff rt D Pr Hom J ↔ SensRingOff rt D Pr Ring Hom J := by
  have e : ∀ x y, Pr x y →
      phiRing rt Ring (frPhi rt (piR rt x x) x) y (piR rt x y) = PhiR rt y (piR rt x y) ∧
        phiRing rt Ring (frPhi rt (piR rt x x) x) y (piR rt x x) = PhiR rt y (piR rt x x) :=
    fun x y hxy => ⟨h x y hxy x (Or.inl rfl) _ (Or.inr rfl), h x y hxy x (Or.inl rfl) _ (Or.inl rfl)⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x y hxy => ?_⟩
    rw [(e x y hxy).1, (e x y hxy).2]
    exact h2 x y hxy
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x y hxy => ?_⟩
    have := h2 x y hxy
    rw [(e x y hxy).1, (e x y hxy).2] at this
    exact this

end Row

/-! ## 2. At every record class -/

section Rec
open QPFRowRad QPGeoFz QPBXTCCert QPBXTCCertP QPT2Cat QXFinal3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **(SEP) at every record class (FROZEN, OPEN)**: the quantifiers of `QRM12N.RestRec`; at the cone-demoted
row of every row `v` of every admissible plan, on the joint pairs of `v`'s group in `D_c^{gap}`, with the ring
births `RingQ` (birth box not inside `Qu e`). -/
def SepRec (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) (G : DRGeoP)
    (C : I1BRun.Consts) (dstar : ℝ) (sp : ℕ → ℝ) : Prop :=
  AllRec (F3g Crec P q) γ cut fun L e n c =>
    ∀ Pl : Plan (T3g Crec P q) (F3g Crec P q) γ L e n c C dstar, AdmP G Pl → ∀ v : Fin c.rows.length,
      SepRow (QRRA.routeAC (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L e c (c.rows.get v)))
        (JointP (QPGateL.domRGap (T3g Crec P q) (F3g Crec P q) γ L e c) (Pl.d.pivot (Pl.d.group v)))
        (RingQ (F3g Crec P q) γ L e)

/-- **`RestLeaf` with W5 and W6 in ring-frozen form** (W4 `RelModGC` and W7 `WDecayOff` verbatim). -/
def RestLeafRing (T : T2Par) (F : RuleFam) (γ : ℝ) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ)
    (Ld : Ledg) (sp : ℕ → ℝ) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) (o : OwnW) : Prop :=
  let ρ := QRM12N.rowC T F γ sp L e c (c.rows.get v)
  let D := QPGateL.domRGap T F γ L e c
  let Pr := JointP D (P.d.pivot (P.d.group v))
  ∃ (Hom : Bix → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) (θ : Bix → ρ.κ → ℝ),
    SensRingOff (QRRA.routeAC ρ) D Pr (RingQ F γ L e) Hom J ∧
    QRRA.RelModGC ρ Pr (QPDR.piv (P.d.pivot (P.d.group v))) θ ∧
    FrozenRingGR (QRRA.routeAC ρ) Pr (RingQ F γ L e) (OwnW.lead Λp L e c (c.rows.get v) o)
      (QPDR.piv (P.d.pivot (P.d.group v))) (fun k => betaFz C dstar (P.kind v k)) ∧
    QRM12N.WDecayOff (QRRA.routeAC ρ) D (QPDR.piv (P.d.pivot (P.d.group v))) J (QRM12.Mθ ρ 2 θ) Ld
      (fun k => floorK C dstar (P.kind v k)) Hom

/-- **Consumer check at one row**: under (SEP), `RestLeaf` is `RestLeafRing`. -/
theorem restLeaf_iff_ring (T : T2Par) (F : RuleFam) (γ : ℝ) (Λp : LeadProv) (C : I1BRun.Consts)
    (dstar : ℝ) (Ld : Ledg) (sp : ℕ → ℝ) {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (o : OwnW)
    (h : SepRow (QRRA.routeAC (QRM12N.rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) (RingQ F γ L e)) :
    QRM12N.RestLeaf T F γ Λp C dstar Ld sp P v o ↔ RestLeafRing T F γ Λp C dstar Ld sp P v o := by
  constructor
  · rintro ⟨Hom, J, θ, hs, hr, hf, hd⟩
    exact ⟨Hom, J, θ, (sensOff_iff_ring h Hom J).1 hs, hr, (frozenGR_iff_ring h _ _ _).1 hf, hd⟩
  · rintro ⟨Hom, J, θ, hs, hr, hf, hd⟩
    exact ⟨Hom, J, θ, (sensOff_iff_ring h Hom J).2 hs, hr, (frozenGR_iff_ring h _ _ _).2 hf, hd⟩

/-- **`RestRec` with W5 and W6 in ring-frozen form.** -/
def RestRecRing (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) (G : DRGeoP)
    (C : I1BRun.Consts) (dstar : ℝ) (Ld : Ledg) (sp : ℕ → ℝ) : Prop :=
  AllRec (F3g Crec P q) γ cut fun L e n c =>
    ∀ Pl : Plan (T3g Crec P q) (F3g Crec P q) γ L e n c C dstar, AdmP G Pl → ∀ v o, OwnAt G Pl v o →
      RestLeafRing (T3g Crec P q) (F3g Crec P q) γ (QRM11.prov (T3g Crec P q) (F3g Crec P q) γ) C dstar Ld sp
        Pl v o

/-- **Consumer check at every record class**: (SEP) and the ring-frozen leaves give `RestRec`. -/
theorem restRec_of_ring (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ)
    (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (Ld : Ledg) (sp : ℕ → ℝ)
    (hS : SepRec P q γ cut G C dstar sp) (hR : RestRecRing P q γ cut G C dstar Ld sp) :
    QRM12N.RestRec P q γ cut G C dstar Ld sp := by
  intro L ω j i t hf pv τ hτ hl keep Pl hA v o ho
  exact (restLeaf_iff_ring _ _ _ _ _ _ _ _ Pl v o (hS L ω j i t hf pv τ hτ hl keep Pl hA v)).2
    (hR L ω j i t hf pv τ hτ hl keep Pl hA v o ho)

/-- **The converse**: under (SEP), `RestRec` gives the ring-frozen leaves (nothing is lost). -/
theorem restRecRing_of (P : DisorderLaw) (q : Par) (γ : ℝ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ)
    (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (Ld : Ledg) (sp : ℕ → ℝ)
    (hS : SepRec P q γ cut G C dstar sp) (hR : QRM12N.RestRec P q γ cut G C dstar Ld sp) :
    RestRecRing P q γ cut G C dstar Ld sp := by
  intro L ω j i t hf pv τ hτ hl keep Pl hA v o ho
  exact (restLeaf_iff_ring _ _ _ _ _ _ _ _ Pl v o (hS L ω j i t hf pv τ hτ hl keep Pl hA v)).1
    (hR L ω j i t hf pv τ hτ hl keep Pl hA v o ho)

end Rec

end QFInrSepII
