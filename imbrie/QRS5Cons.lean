import imbrie.QRS5Zone
import imbrie.QUGCfForm
import imbrie.QPD8bRad
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QUGCbStmt
import imbrie.QUGCeZone
import imbrie.I1WRun
import imbrie.QLRun

/-! # QRS5Cons · the consumers of S5 from the zone-relative hypotheses `ZoneInTR`

Round of 2026-12-09, item S5, prefix `QRS5`. Log: `imbrie/QR_S5_log.md`.

* **`ringInertEnd_of_zoneR`**, **`ringInertEnd_qStarR`**: `QUP4.RingInertEndStmt` (the `hi` of
  `QUP4.frozenFree_F3`) from `ZoneInTR` of QUP4's pair (route B's run of base `x` at `y`, the all-frozen
  run at `y`).
* **`ringInertHP_of_zoneR`**, **`ringInertHP_F3`**, **`ringInertHP_own_F3`**: D8's ring half `QPD8b.RingInertHP`, EXACTLY the
  `hring` argument of `QPD8b.highPosRad_of_route`, from `ZoneInTR` of the pair (own run at `y`,
  `QPD8b.ringFrz … x y`) at the points of `D`, the tested births lying in `T`, and the own provider being
  local at the tested births. The tested providers are NOT frozen:
  this is the in-run variant (`QP_D8B_log.md` §3).
* **`testedBirthOp_eq_zoneR`**: the birth-matrix form (content of the planner's `RingInertKStmt`, E2 of
  `QU_PLAN_END.md`, not a Lean statement): at every clock before the row's and every tested birth whose
  guard lies in the box `Kz (j+1)`, the two runs have the same birth matrix. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QRS5

open QPT1Price QPRLT1 QPRLK QUO2aRun QUO2a QUGCbStmt QUGCeZone I1WRun PX.FC QLRun
open ImbrieModel.SLPolar

/-- `a_{k} ≥ 1` at `F3` (the schedule is `aT`). -/
theorem aR_pos_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (e : CD.Key) (y : coords e → ℝ)
    (k : ℕ) : 0 < aR (QXFinal3.F3 P q) γ e y k :=
  QPConstEx.aT_pos k

/-! ## 1. QUP4's endpoint inertness -/

section P4
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
  (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)

/-- **`QUP4.RingInertEndStmt` from the zone-relative hypotheses of the pair** (at every row and
`x, y ∈ Dr''`), `ClockStmt`, the count and `a_{jOf+1} ≥ 1`. The tested agreement is QUGCf's
`provB_tested_eq` (both give `π x x`). -/
theorem ringInertEnd_of_zoneR (hc : QPDRO1.ClockStmt F γ)
    (hcount : ∀ (e : CD.Key) (x : coords e → ℝ), CountOK F γ e x)
    (hpos : ∀ (e : CD.Key) (x : coords e → ℝ), 0 < aR F γ e x (jOf F.par e + 1))
    (hz : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
        ZoneInTR F par' γ L e r.1 y (QUP4.provB F par' γ pv L e n r x y)
          (frzProv (QUP4.endFr F par' γ pv L e n r x)) (modeOf (Tst F γ L e r.1))) :
    QUP4.RingInertEndStmt F par' γ pv := by
  intro L e n r hne h0 x hx y hy
  rw [QUP4.phi_eq_feR]
  exact feR_eq_zoneR hc hne hy (hcount e y) (hpos e y)
    (fun j q ht Z Z' => QUGCfForm.provB_tested_eq F par' γ pv (x := x) ht Z Z')
    (hz L e n r hne h0 x hx y hy)

/-- **The same at `F3 P qStar` with `qStar.par1`**, exactly the hypothesis `hi` of `QUP4.frozenFree_F3`,
from `ZoneInTR` of the pair. -/
theorem ringInertEnd_qStarR {P : DisorderLaw} {γ : ℝ}
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
    (hz : ∀ L e n (r : RowKey''),
      (rowBase'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P QUConst.qStar).par e ≠ 0 →
      ∀ x ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ y ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
        ZoneInTR (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 y
          (QUP4.provB (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv L e n r x y)
          (frzProv (QUP4.endFr (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv L e n r x))
          (modeOf (Tst (QXFinal3.F3 P QUConst.qStar) γ L e r.1))) :
    QUP4.RingInertEndStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv :=
  ringInertEnd_of_zoneR (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv
    (QPDRO1.clockStmt_F3 P QUConst.qStar γ) (count_F3 P QUConst.qStar γ)
    (fun e x => aR_pos_F3 P QUConst.qStar γ e x _) hz

end P4

/-! ## 2. D8's ring half `RingInertHP` -/

section HP
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **`QPD8b.RingInertHP` from the zone-relative hypotheses**, in exactly the form
`QPD8b.highPosRad_of_route` consumes. At every pair `x`, `y = dil S u x` of `D ⊆ Dr''`: `ZoneInTR` of the
own run at `y` (`Rx y`) and the intermediate run `ringFrz … x y` (tested births `Rx y`, the others frozen
at the frames of the run at `x`); every tested birth at `y` lies in `T`; `Rx y` agrees at the tested births
with a provider that reads the state only through the birth matrix; `ClockStmt`, the count and
`a_{jOf+1} ≥ 1` at the points of `D`. -/
theorem ringInertHP_of_zoneR (hc : QPDRO1.ClockStmt F γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) (T : Bix → Prop) (D : Set (coords e → ℝ))
    (hD : D ⊆ Dr'' F par' γ L e n r) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L)
    (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ)
    (hcount : ∀ y ∈ D, CountOK F γ e y) (hpos : ∀ y ∈ D, 0 < aR F γ e y (jOf F.par e + 1))
    (hTT : ∀ y ∈ D, ∀ j q, Tested F γ L e r.1 y j q → T (j, q))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT F par' γ (ofBox e y)).P R0 ∧
      ∀ j q, Tested F γ L e r.1 y j q → ∀ Z : GState L, Rx y j q Z = R0 j q Z)
    (hz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ZoneInTR F par' γ L e r.1 (dil S u x) (Rx (dil S u x))
        (QPD8b.ringFrz F par' γ L e r.1 T Rx cn x (dil S u x)) cn) :
    QPD8b.RingInertHP F par' γ L e r.1 T D S Rx cn m₁ := by
  intro x hx u hu hux
  obtain ⟨R0, hR0, hR⟩ := hloc _ hux
  exact hp_eq_zoneR_loc hc hne (hD hux) (hcount _ hux) (hpos _ hux) hR0
    (fun j q ht Z => ⟨hR j q ht Z, by
      unfold QPD8b.ringFrz mixProv
      simp only [hTT _ hux j q ht, ↓reduceIte]
      exact hR j q ht Z⟩) (hz x hx u hu hux) (m₁ _)

/-- **`QPD8b.RingInertHP` at `F3`** (`ClockStmt`, the count and `a ≥ 1` proved there). -/
theorem ringInertHP_F3 (P : DisorderLaw) (q : QXFinal3.Par) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (hD : D ⊆ Dr'' (QXFinal3.F3 P q) par' γ L e n r) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3 P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ZoneInTR (QXFinal3.F3 P q) par' γ L e r.1 (dil S u x) (Rx (dil S u x))
        (QPD8b.ringFrz (QXFinal3.F3 P q) par' γ L e r.1 T Rx cn x (dil S u x)) cn) :
    QPD8b.RingInertHP (QXFinal3.F3 P q) par' γ L e r.1 T D S Rx cn m₁ :=
  ringInertHP_of_zoneR (QPDRO1.clockStmt_F3 P q γ) hne T D hD S Rx cn m₁
    (fun y _ => count_F3 P q γ e y) (fun y _ => aR_pos_F3 P q γ e y _) hTT hloc hz

/-- **The own provider is local**: `RingInertHP` at `F3` for `Rx = ownAt`, `T = Tst` (the tested set the
consumer must use, `QPD8b.ringInertHP_all`), from `ZoneInTR` of the pairs only. -/
theorem ringInertHP_own_F3 (P : DisorderLaw) (q : QXFinal3.Par) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty)
    (D : Set (coords e → ℝ)) (hD : D ⊆ Dr'' (QXFinal3.F3 P q) par' γ L e n r) (S : Finset (coords e))
    (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ)
    (hz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ZoneInTR (QXFinal3.F3 P q) par' γ L e r.1 (dil S u x) (ownAt (QXFinal3.F3 P q) γ L e (dil S u x))
        (QPD8b.ringFrz (QXFinal3.F3 P q) par' γ L e r.1 (Tst (QXFinal3.F3 P q) γ L e r.1)
          (ownAt (QXFinal3.F3 P q) γ L e) cn x (dil S u x)) cn) :
    QPD8b.RingInertHP (QXFinal3.F3 P q) par' γ L e r.1 (Tst (QXFinal3.F3 P q) γ L e r.1) D S
      (ownAt (QXFinal3.F3 P q) γ L e) cn m₁ :=
  ringInertHP_F3 P q hne _ D hD S _ cn m₁
    (fun y _ j q' ht => (tst_iff (QXFinal3.F3 P q) γ L e r.1 y (j, q')).2 ht)
    (fun _ _ => ⟨_, ownProv_local _ _, fun _ _ _ _ => rfl⟩) hz

end HP

/-! ## 3. The birth-matrix form (`RingInertKStmt`, provider form) -/

section Birth
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **The tested birth matrices of the two runs agree** (`ZoneInTR`, frozen equal tested providers): at
every clock `j` before the row's and every birth of the clock whose guard lies in `Kz (j+1)` (`B ∩ Λ ≠ ∅`),
the birth matrices of the two intermediate states are equal. -/
theorem testedBirthOp_eq_zoneR {r : RowKey} {y : coords e → ℝ} {R1 R2 : Prov L} {cn : TabMode}
    (hT : ∀ j q, Tested F γ L e r y j q → ∀ Z Z' : GState L, R1 j q Z = R2 j q Z')
    (Z : ZoneInTR F par' γ L e r y R1 R2 cn) {j : ℕ} (hj : j < jOf F.par e)
    {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ (decH r.1).trips j) (hB : (clip L c.2.1).Nonempty)
    (hS : clip L c.2.2 ⊆ Kz F par' γ L e r y (j + 1)) :
    birthOp (WT F par' γ (ofBox e y)).P
        (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R2 cn y j)) c.1 c.2.1 =
      birthOp (WT F par' γ (ofBox e y)).P
        (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R1 cn y j)) c.1 c.2.1 := by
  have hrun := runTZ_of_zone Z fun j _ _ c ht _ _ => hT j c ht _ _
  have hc' := hrun.clock j hj
  have hloc := locEq_zoneR hT Z j hj.le
  obtain ⟨ev, hv⟩ := QPLR.locEq_trans (QUZ.C.passLocZ (hrun.mK j) hc'.pass hloc) hc'.lg'.symm
  have hbq := QPGLoc.b_eq_of (P := (WT F par' γ (ofBox e y)).P) (P' := (WT F par' γ (ofBox e y)).P)
    rfl ev.k_eq
  exact QPGLoc.birthOp_eq ev hv hbq (QPRLV2.AsgIn.mono ((Z.clock j hj).gs.asg c hc hB hS) hS)
    (QPRLV2.AsgIn.mono ((Z.clock j hj).gs'.asg c hc hB hS) hS)

end Birth

end QRS5
