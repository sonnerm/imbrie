import imbrie.QUGCfRun
import imbrie.QUO2aStmt
import imbrie.QUGCePair
import imbrie.QUP4Stmt
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLKey
import imbrie.QPDRA2Ext
import imbrie.QUO2aRun
import imbrie.QUGCbStmt
import imbrie.QUGCeZone

/-! # QUGCfForm · ring-birth inertness in the forms the frame route consumes

Round of 2026-12-07 21:00, extra worker `QUGCf`. Log: `imbrie/QU_GCF_log.md`.

From `QUGCfRun.feR_eq_zone` (two providers that agree on the tested births give the same row value,
under the zone hypotheses `ZoneInT` of the two provider runs):

* **QUP4's form** (`QU_P4_log.md`, "FIXED"): `provB`, `endFr`, `Psi`, **`RingInertEndStmt`** (verbatim:
  in the route-B frozen run at `y`, the in-run ring rotations can be replaced by those the same run
  produced at `x`), **`ringInertEnd_of_zone`** (from `ZoneInT` of the pair at every `x, y`; the agreement
  on the tested births is PROVED: both runs freeze them at `π x x`), `ringInertEnd_F3`,
  `ringInertEnd_qStar` (exactly the `hi` of `QUP4.frozenFree_F3`), **`ringInertEnd_qStar6`** (the same from
  `QUGCfRun.ZoneInT6`, the local-run clauses in `ZoneIn6`'s register form), `frozenFree_F3_of_zone6`
  (`QUP4.frozenFree_F3` with `hi` discharged), and `ringInert_item` (item-level agreement in the zone);
  at rows with no
  tested birth, **`fe_eq_frozenRing_of_noTested`**: `Fe y = FeR (all births frozen at the local run's own
  rotations at x) y`;
* **the Φ form** for QUO2a's `Φ` with any frozen set containing the tested births (route A: all births;
  route B: the tested ones): **`phi_eq_of_zone`**: `Φ y p = Φ y p'` for tuples agreeing on the tested
  births whose provider runs satisfy `ZoneInT`;
* **the root lemma with inertness asked only where it is used** (`QUGCbStmt.pairLip_of_frames_inert`
  asks `hinert` for ARBITRARY tuples, which the provider form does not give: an arbitrary unitary in a
  tested coordinate is not local): **`pairLip_of_frames_inertOn`** (only at the tuples
  `pt = (π y on T, π x off T)` against `π y`), `FrameInertRowOn`, **`lateFreeEx_of_framesOn`**
  (`QUAudDR.LateFreeExStmt` from the frame route with the restricted clause). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QUGCfForm

open QPT1Price QPRLK QPDRA2 QUO2aRun QUO2a QUGCfRun QUGCbStmt QUGCeZone

/-! ## 1. QUP4's form -/

section P4
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
  (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)

/-- **The two providers of `QUP4.RingInertEndStmt` agree on the tested births**: route B's provider of base
`x` at `y` and the all-frozen provider both give `π x x`, whatever the state. -/
theorem provB_tested_eq {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {x y : coords e → ℝ} {j : ℕ}
    {q : PP.Iv × PP.Iv × PP.Iv} (ht : Tested F γ L e r.1 y j q) (Z Z' : GState L) :
    QUP4.provB F par' γ pv L e n r x y j q Z =
      frzProv (QUP4.endFr F par' γ pv L e n r x) j q Z' := by
  have hT : Tst F γ L e r.1 (j, q) := (tst_iff F γ L e r.1 y (j, q)).2 ht
  unfold QUP4.endFr framesR framesW
  unfold QUP4.provB mixProv frzProv
  simp only [hT, ↓reduceIte]
  rfl

/-- **`QUP4.RingInertEndStmt` from the zone hypotheses of the pair** (at every row and `x, y ∈ Dr''`:
`ZoneInT` of route B's run of base `x` at `y` and the all-frozen run at `y`), `QPDRO1.ClockStmt` and the
count. The agreement on the tested births is proved (`provB_tested_eq`); the ring rotations enter only
through the supports `RotSupp` (clauses `rot`, `rot'` of `ZoneInT.clock`). -/
theorem ringInertEnd_of_zone (hc : QPDRO1.ClockStmt F γ)
    (hcount : ∀ (e : CD.Key) (x : coords e → ℝ), CountOK F γ e x)
    (hz : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
        ZoneInT F par' γ L e r.1 y (QUP4.provB F par' γ pv L e n r x y)
          (frzProv (QUP4.endFr F par' γ pv L e n r x)) (modeOf (Tst F γ L e r.1))) :
    QUP4.RingInertEndStmt F par' γ pv := by
  intro L e n r hne h0 x hx y hy
  rw [QUP4.phi_eq_feR]
  exact feR_eq_zone hc hne hy (hcount e y) (fun j q ht Z Z' => provB_tested_eq F par' γ pv (x := x) ht Z Z')
    (hz L e n r hne h0 x hx y hy)

/-- **`QUP4.RingInertEndStmt` at `F3`** (`ClockStmt` and the count proved there), in the form
`QUP4.frozenFree_F3` takes it (`P := P`, `q := QUConst.qStar`, `par' := QUConst.qStar.par1`). -/
theorem ringInertEnd_F3 (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ)
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
    (hz : ∀ L e n (r : RowKey''), (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e ≠ 0 →
      ∀ x ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r, ∀ y ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r,
        ZoneInT (QXFinal3.F3 P q) par' γ L e r.1 y (QUP4.provB (QXFinal3.F3 P q) par' γ pv L e n r x y)
          (frzProv (QUP4.endFr (QXFinal3.F3 P q) par' γ pv L e n r x))
          (modeOf (Tst (QXFinal3.F3 P q) γ L e r.1))) :
    QUP4.RingInertEndStmt (QXFinal3.F3 P q) par' γ pv :=
  ringInertEnd_of_zone (QXFinal3.F3 P q) par' γ pv (QPDRO1.clockStmt_F3 P q γ) (count_F3 P q γ) hz

/-- **The same at `F3 P qStar` with `qStar.par1`**, exactly the hypothesis `hi` of `QUP4.frozenFree_F3`. -/
theorem ringInertEnd_qStar {P : DisorderLaw} {γ : ℝ}
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
    (hz : ∀ L e n (r : RowKey''),
      (rowBase'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P QUConst.qStar).par e ≠ 0 →
      ∀ x ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ y ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
        ZoneInT (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 y
          (QUP4.provB (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv L e n r x y)
          (frzProv (QUP4.endFr (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv L e n r x))
          (modeOf (Tst (QXFinal3.F3 P QUConst.qStar) γ L e r.1))) :
    QUP4.RingInertEndStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv :=
  ringInertEnd_F3 P QUConst.qStar QUConst.qStar.par1 γ pv hz

/-- **The same from the register form `ZoneInT6`** (the local-run clauses as in `QUGCeGuard.ZoneIn6`). -/
theorem ringInertEnd_qStar6 {P : DisorderLaw} {γ : ℝ}
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
    (hz : ∀ L e n (r : RowKey''),
      (rowBase'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P QUConst.qStar).par e ≠ 0 →
      ∀ x ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ y ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
        ZoneInT6 (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 y
          (QUP4.provB (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv L e n r x y)
          (frzProv (QUP4.endFr (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv L e n r x))
          (modeOf (Tst (QXFinal3.F3 P QUConst.qStar) γ L e r.1))) :
    QUP4.RingInertEndStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv :=
  ringInertEnd_qStar pv fun L e n r hne h0 x hx y hy => zoneInT_of_6 (hz L e n r hne h0 x hx y hy)

/-- **P4 (route B) at `F3 P qStar` with the endpoint inertness discharged by the zone hypotheses**
(`QUP4.frozenFree_F3` with `hi := ringInertEnd_qStar6 pv hz`). -/
theorem frozenFree_F3_of_zone6 {P : DisorderLaw} {γ : ℝ}
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
    (hz : ∀ L e n (r : RowKey''),
      (rowBase'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P QUConst.qStar).par e ≠ 0 →
      ∀ x ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ y ∈ Dr'' (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
        ZoneInT6 (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 y
          (QUP4.provB (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv L e n r x y)
          (frzProv (QUP4.endFr (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv L e n r x))
          (modeOf (Tst (QXFinal3.F3 P QUConst.qStar) γ L e r.1)))
    (hx : QUP4.RefExcessStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ pv QUP4.βP4) :
    FrozenFreeStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (routeB (QXFinal3.F3 P QUConst.qStar) γ pv) QUP4.βP4 :=
  QUP4.frozenFree_F3 pv (ringInertEnd_qStar6 pv hz) hx

/-- **Item-level ring inertness for QUP4's pair at `y`**: route B's run of base `x` at `y` (tested births at
`π x x`, ring births in-run at `y`) and the all-frozen run at `y` (every birth at `endFr x`) agree on the items
lying in the zone box `Kz j` (same names, same operators: `LocEq`) at every clock `j ≤ jOf`, from `ZoneInT6` of the
pair. The ring rotations of the two runs differ; the difference reaches no item of the zone. -/
theorem ringInert_item {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {x y : coords e → ℝ}
    (hz : ZoneInT6 F par' γ L e r.1 y (QUP4.provB F par' γ pv L e n r x y)
      (frzProv (QUP4.endFr F par' γ pv L e n r x)) (modeOf (Tst F γ L e r.1))) :
    ∀ j ≤ jOf F.par e, QLRun.LocEq (Kz F par' γ L e r.1 y j)
      (runR F par' γ L e r.1 (QUP4.provB F par' γ pv L e n r x y) (modeOf (Tst F γ L e r.1)) y j).Y
      (QUP4.runPsi F par' γ pv L e n r x y j).Y :=
  locEq_zone6 (fun _ _ ht Z Z' => provB_tested_eq F par' γ pv (x := x) ht Z Z') hz

/-- **At a row with no tested birth** (QUP4's displayed special case, `QUP4.inert_noTested_iff`): `Fe y` is the
row value of the copy at `y` in which every birth is frozen at the rotation the local run produced at `x`, from
`ZoneInT` of the local run at `y` and that copy (run's tables). -/
theorem fe_eq_frozenRing_of_noTested (hc : QPDRO1.ClockStmt F γ) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty) {x y : coords e → ℝ}
    (hy : y ∈ Dr'' F par' γ L e n r) (hcount : CountOK F γ e y) (hno : ∀ b, ¬ Tst F γ L e r.1 b)
    (Z : ZoneInT F par' γ L e r.1 y (ownAt F γ L e y)
      (frzProv (framesR F par' γ L e r.1 (ownAt F γ L e x) (fun _ _ => false) x)) (fun _ _ => false)) :
    QUT1Ref.Fe F par' γ L e r.1 y =
      FeR F par' γ L e r.1 (frzProv (framesR F par' γ L e r.1 (ownAt F γ L e x) (fun _ _ => false) x))
        (fun _ _ => false) y := by
  rw [← FeR_own]
  exact feR_eq_zone hc hne hy hcount
    (fun j q ht _ _ => absurd ((tst_iff F γ L e r.1 y (j, q)).2 ht) (hno (j, q))) Z

end P4

/-! ## 2. The Φ form (any frozen set containing the tested births) -/

section Phi
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **`Φ y p = Φ y p'` for two frame tuples that agree on the tested births**, when the frozen set `Tf`
contains the tested births (route A: every birth; route B: the tested ones) and the two provider runs at
`y` satisfy `ZoneInT`. -/
theorem phi_eq_of_zone (hc : QPDRO1.ClockStmt F γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ} (hy : y ∈ Dr'' F par' γ L e n r)
    (hcount : CountOK F γ e y) (Tf : Bix → Prop) (cn : TabMode)
    (hTf : ∀ b, Tst F γ L e r.1 b → Tf b) {p p' : Bix → Frm L}
    (hpp : ∀ b, Tst F γ L e r.1 b → p b = p' b)
    (Z : ZoneInT F par' γ L e r.1 y (mixProv Tf (frzProv p) (ownAt F γ L e y))
      (mixProv Tf (frzProv p') (ownAt F γ L e y)) cn) :
    Phi F par' γ L e r.1 Tf cn y p = Phi F par' γ L e r.1 Tf cn y p' := by
  refine feR_eq_zone hc hne hy hcount (fun j q ht Z1 Z2 => ?_) Z
  have hT : Tst F γ L e r.1 (j, q) := (tst_iff F γ L e r.1 y (j, q)).2 ht
  simp only [mixProv, frzProv, hTf _ hT, ↓reduceIte]
  exact hpp _ hT

end Phi

/-! ## 3. The root lemma with inertness only where it is used -/

section Root
variable {κ ι Fm : Type*} [PseudoMetricSpace Fm]

/-- **`QUGCbStmt.pairLip_of_frames_inert` with inertness asked only at the tuples it uses**: at
`pt = (π y on T, π x off T)` against `π y`, for `x, y ∈ D` related along `S`. -/
theorem pairLip_of_frames_inertOn {A : κ → Set ℝ} {S : Finset κ} {β : κ → ℝ} {D : Set (κ → ℝ)}
    {g : (κ → ℝ) → ℝ} (T : Finset ι) (Φ : (κ → ℝ) → (ι → Fm) → ℝ) (π : (κ → ℝ) → ι → Fm)
    (J M : ι → ℝ) (hJ : ∀ b ∈ T, 0 ≤ J b)
    (hg : ∀ x ∈ D, g x = Φ x (π x))
    (hfro : ∀ p : ι → Fm, PairLip A S β D (fun x => Φ x p))
    (hinert : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y →
      Φ y (fun b => if b ∈ T then π y b else π x b) = Φ y (π y))
    (hsens : ∀ y ∈ D, ∀ p p' : ι → Fm, (∀ b, b ∉ T → p b = p' b) →
      |Φ y p - Φ y p'| ≤ ∑ b ∈ T, J b * dist (p b) (p' b))
    (hend : ∀ x ∈ D, ∀ y ∈ D, Rel A S x y → ∀ b ∈ T,
      dist (π y b) (π x b) ≤ M b * rho S (fun _ => 1) x y) :
    PairLip A S (fun c => β c + ∑ b ∈ T, J b * M b) D g := by
  intro x hx y hy hr
  set pt : ι → Fm := fun b => if b ∈ T then π y b else π x b with hpt
  have e1 : g y = Φ y pt := by
    rw [hg y hy]
    exact (hinert x hx y hy hr).symm
  have e2 : |Φ y pt - Φ y (π x)| ≤ (∑ b ∈ T, J b * M b) * rho S (fun _ => 1) x y := by
    refine (hsens y hy pt (π x) fun b hb => by simp only [hpt, hb, ↓reduceIte]).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    have hd : dist (pt b) (π x b) = dist (π y b) (π x b) := by simp only [hpt, hb, ↓reduceIte]
    rw [hd, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hend x hx y hy hr b hb) (hJ b hb)
  have e3 := hfro (π x) x hx y hy hr
  simp only at e3
  rw [QPDRL.rho_add, QPDRL.rho_const_mul, e1, hg x hx]
  calc |Φ y pt - Φ x (π x)| = |(Φ y pt - Φ y (π x)) + (Φ y (π x) - Φ x (π x))| := by ring_nf
    _ ≤ |Φ y pt - Φ y (π x)| + |Φ y (π x) - Φ x (π x)| := abs_add_le _ _
    _ ≤ (∑ b ∈ T, J b * M b) * rho S (fun _ => 1) x y + rho S β x y := add_le_add e2 e3
    _ = rho S β x y + (∑ b ∈ T, J b * M b) * rho S (fun _ => 1) x y := by ring

end Root

section RowOn
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)

/-- **`QUGCePair.FrameInertRow` with the inertness clause restricted to the tuples the root lemma uses**
(`pairLip_of_frames_inertOn`). -/
def FrameInertRowOn (r : RowKey'') (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) : Prop :=
  ∃ (ι Fm : Type) (_ : PseudoMetricSpace Fm) (T : Finset ι)
    (Φ : (coords e → ℝ) → (ι → Fm) → ℝ) (π : (coords e → ℝ) → ι → Fm) (J M : ι → ℝ)
    (β : coords e → ℝ),
    (∀ b ∈ T, 0 ≤ J b) ∧
    (∀ x ∈ Dr'' F par' γ L e n r, QUT1Ref.Fe F par' γ L e r.1 x = Φ x (π x)) ∧
    (∀ p : ι → Fm, PairLip (QPDRA.Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} β
      (Dr'' F par' γ L e n r)
      (fun x => Φ x p - QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd))) ∧
    (∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (QPDRA.Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} x y →
      Φ y (fun b => if b ∈ T then π y b else π x b) = Φ y (π y)) ∧
    (∀ y ∈ Dr'' F par' γ L e n r, ∀ p p' : ι → Fm, (∀ b, b ∉ T → p b = p' b) →
      |Φ y p - Φ y p'| ≤ ∑ b ∈ T, J b * dist (p b) (p' b)) ∧
    (∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (QPDRA.Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} x y → ∀ b ∈ T,
        dist (π y b) (π x b) ≤ M b * rho {QUT1Zero.kOf e d hd} (fun _ => 1) x y) ∧
    β (QUT1Zero.kOf e d hd) + ∑ b ∈ T, J b * M b ≤ 2 / 5

variable {F par' γ L e n}

/-- **The row's pair bound from the frame route with the restricted inertness clause.** -/
theorem pairLip_row_of_framesOn {r : RowKey''} {d : Fin L} {hd : ((d : ℕ) : ℤ) ∈ CD.box e}
    (h : FrameInertRowOn F par' γ L e n r d hd) :
    PairLip (QPDRA.Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} (fun _ => 2 / 5)
      (Dr'' F par' γ L e n r)
      (fun x => QUT1Ref.Fe F par' γ L e r.1 x - QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd)) := by
  obtain ⟨ι, Fm, inst, T, Φ, π, J, M, β, hJ, hg, hfro, hinert, hsens, hend, hrate⟩ := h
  have hP := pairLip_of_frames_inertOn (A := QPDRA.Ar (F.n γ).τ0 e r.1)
    (S := {QUT1Zero.kOf e d hd}) (β := β) (D := Dr'' F par' γ L e n r)
    (g := fun x => QUT1Ref.Fe F par' γ L e r.1 x - QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd)) T
    (fun x p => Φ x p - QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd)) π J M hJ
    (fun x hx => by simp only [hg x hx])
    hfro
    (fun x hx y hy hr => by simp only [hinert x hx y hy hr])
    (fun y hy p p' hpp => by
      have h1 := hsens y hy p p' hpp
      have e1 : (Φ y p - QUPreAe.aOf r.1 d * y (QUT1Zero.kOf e d hd)) -
          (Φ y p' - QUPreAe.aOf r.1 d * y (QUT1Zero.kOf e d hd)) = Φ y p - Φ y p' := by ring
      rw [e1]
      exact h1)
    hend
  refine QUGCePair.pairLip_mono hP fun c hc => ?_
  rw [Finset.mem_singleton] at hc
  subst hc
  exact hrate

/-- **`QUAudDR.LateFreeExStmt` from the frame route with the restricted inertness clause.** -/
theorem lateFreeEx_of_framesOn
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      (∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d) →
      ∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d ∧
        ∃ hd : ((d : ℕ) : ℤ) ∈ CD.box e, FrameInertRowOn F par' γ L e n r d hd) :
    QUAudDR.LateFreeExStmt F par' γ := by
  intro L e n r hr h0 hex
  obtain ⟨d, hd, hdb, hrow⟩ := h L e n r hr h0 hex
  exact ⟨d, hd, hdb, pairLip_row_of_framesOn hrow⟩

end RowOn

end QUGCfForm
