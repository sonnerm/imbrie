import imbrie.QUO2aStmt
import imbrie.QUP4Mat
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPDRA2Ext
import imbrie.QUO2aRun
import imbrie.QXFinal3

/-! # QUP4Stmt · P4 for route B: endpoint inertness, the all-frozen run, and its excess

Round of 2026-12-07 21:00, row `QUP4` (`UP_BRIEF2.md`). Log: `QU_P4_log.md` (the inertness form is fixed at
its top). Target: `QUO2a.FrozenFreeStmt (QUO2a.routeB F γ pv) βf` at `F3 P qStar` with `βf < 2/5`.

**The reduction (§§1–2, on the actual definitions).** At a row, base point `x`, moved point `y`:
* `provB x y`: route B's provider (tested births frozen at `π x x`, ring births in-run at `y`);
  `Φ y (π x x)` is its row value (`phi_eq_feR`, `rfl`);
* `endFr x`: EVERY birth's rotation as the route-B run produced it at `x`;
* `Psi x y`: the row value at `y` of the ALL-FROZEN run (every birth frozen at `endFr x`; no rotation reads
  the sample `y`).
`psi_self` (P3a, `QUO2aRun.FeR_freeze`): `Psi x x = Φ x (π x x)`. Hence (**`frozenFree_of_inert`**)
`FrozenFreeStmt (routeB F γ pv) βf` follows from
* `RingInertEndStmt` (ONE named inertness hypothesis, provider form: `Φ y (π x x) = Psi x y` on `Dr''`;
  at rows with no tested birth it reads `Fe y = FeR (all frozen at the local run's own rotations at x) y`,
  `inert_noTested_iff`), and
* `AllFrozenFreeStmt βf` (the pair bound for `y ↦ Psi x y`, whose rotations are constant along the line).

**Vacuity and truth (§3).** `inert_of_noRing`: at a row whose births are all tested the inertness holds (it
carries content exactly at ring births). `psi_eq_fe_of_noBirth`: at a row with no birth at all the all-frozen
run is the local run, `Psi x y = Fe y`, so `AllFrozenFreeStmt` there IS the late statement (the later-clock
analogue of the first clock: passes only). Neither hypothesis is the conclusion at a row with a birth.

**The final read and the excess (§§4–5).** `allFrozen_of_refExcess`: `AllFrozenFreeStmt βf` from
`RefExcessStmt βf` (the reference `D` of the all-frozen row state moves, beyond the bare field term
`Δh_d · Zop d`, by at most `βf/2 · |Δh_d|` in operator norm; `QUP4Mat.eref_read`, no support hypothesis).
`refExcess_of_parts`: `RefExcessStmt βf` from `ExcessPartsStmt βf`, a clock-by-clock form (telescoping, no
correspondence between the states at `x` and `y` needed): the start (`s`), each completed pass (increment of
the reference, `π_j`), each strong step (increment, `σ_j`), with `s + Σ (π_j + σ_j) ≤ βf/2`. It is LOSSY at
nested births (an item is counted again at each reassignment), so the `F3` theorems take `RefExcessStmt`; the
lossless induction is per item (`QUP4Step`).

**Free sites and frozen frames (§6).** `cov_wRunC`, **`free_not_in_block`**: a free site (no core of the row's
register contains it) lies in the block `clip L B` of NO birth of the local history (cores are only absorbed
into larger cores, `PP.Reg.commitOne`): it can be a control of a birth, never a quantum site. `ProvCtrl` (the
comparison provider is controlled on the birth's block: QUO2b's `provA` is, by construction), **`endFr_ctrl`**,
`endFr_comm_zop`: then every frame of the all-frozen run is `controlled (clip L B)` and commutes with `Zop d`,
so the field of a free site enters every table affinely (`QUP4Mat.canonTab_add_zop`, `conj_excess`). (In
route B the tables that can carry the pivot's field atom are the canonical tables of tested births, which are
frame-free: a ring cell misses the changed sites under QUGCe's count, `QUGCeZone.ringCell_far`. `ProvCtrl`
makes the commutation of the step's product frame with `Zop d` uniform, as `QUP4Step.step_excess_pair` uses it.)

**At `F3 P qStar` (§7).** `βP4 = 3/10 < 2/5`; **`frozenFree_F3`**, **`late_free_B_F3`**, `late_free_B_field`
(the field `late_free` of `QUFin.RemainingNow` with P4 replaced by `RingInertEndStmt` + `RefExcessStmt`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QUP4
open QPT1Price QPRLT1 QPDRA QPRLK QPDRA2 ImbrieModel.SLPolar QUO2aRun QUO2a QUP4Mat

/-! ## 1. Route B at a row: the provider of base `x`, the frames at `x`, the all-frozen run -/

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
  (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
  (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')

/-- **Route B's provider of base `x` at the point `y`**: the tested births frozen at the comparison frames
`π x x`, the ring births in-run at `y` (the run's own rotation `sRot` at the states of `y`). -/
def provB (x y : coords e → ℝ) : Prov L :=
  mixProv (Tst F γ L e r.1) (frzProv (piRt F par' γ (routeB F γ pv) L e n r x x)) (ownAt F γ L e y)

/-- **Every birth's rotation as the route-B run produced it at `x`** (tested: `π x x b`; ring: `sRot` at the
run's state at `x`). -/
def endFr (x : coords e → ℝ) : Bix → Frm L :=
  framesR F par' γ L e r.1 (provB F par' γ pv L e n r x x) (modeOf (Tst F γ L e r.1)) x

/-- **The all-frozen run at `y`**: every birth frozen at `endFr x`, route B's table modes. -/
def runPsi (x y : coords e → ℝ) : ℕ → I1WRun.WSt L :=
  runR F par' γ L e r.1 (frzProv (endFr F par' γ pv L e n r x)) (modeOf (Tst F γ L e r.1)) y

/-- **Its row value** at `y`. -/
def Psi (x y : coords e → ℝ) : ℝ :=
  FeR F par' γ L e r.1 (frzProv (endFr F par' γ pv L e n r x)) (modeOf (Tst F γ L e r.1)) y

/-- `Φ y (π x x)` is the row value of route B's provider of base `x` at `y`. -/
theorem phi_eq_feR (x y : coords e → ℝ) :
    PhiRt F par' γ (routeB F γ pv) L e r y (piRt F par' γ (routeB F γ pv) L e n r x x) =
      FeR F par' γ L e r.1 (provB F par' γ pv L e n r x y) (modeOf (Tst F γ L e r.1)) y :=
  rfl

/-- **P3a at the base point: `Psi x x = Φ x (π x x)`** (freezing every birth at the rotations the run itself
produced at `x` does not change the run, `QUO2aRun.FeR_freeze`). -/
theorem psi_self (x : coords e → ℝ) :
    Psi F par' γ pv L e n r x x =
      PhiRt F par' γ (routeB F γ pv) L e r x (piRt F par' γ (routeB F γ pv) L e n r x x) := by
  rw [phi_eq_feR]
  unfold Psi endFr
  have h : frzProv (framesR F par' γ L e r.1 (provB F par' γ pv L e n r x x)
      (modeOf (Tst F γ L e r.1)) x) =
      mixProv (fun _ => True) (frzProv (framesR F par' γ L e r.1 (provB F par' γ pv L e n r x x)
        (modeOf (Tst F γ L e r.1)) x)) (provB F par' γ pv L e n r x x) := by
    funext j q Z
    simp [mixProv]
  rw [h, FeR_freeze]

end Row

/-! ## 2. The two statements and the reduction -/

section Stmts
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
  (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)

/-- **FROZEN (named hypothesis). Inertness of the ring births at the endpoints, provider form.** At every
two points `x, y` of `Dr''` of a witnessed later-clock row: in route B's run at `y` (tested births frozen at
`π x x`, canonical tables), replacing the in-run rotations of the ring births by the rotations the same run
produced at `x` does not change the row value. (Only line-connected pairs are used by P4.) -/
def RingInertEndStmt : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      PhiRt F par' γ (routeB F γ pv) L e r y (piRt F par' γ (routeB F γ pv) L e n r x x) =
        Psi F par' γ pv L e n r x y

/-- **FROZEN. The pair bound of the all-frozen run** at a changed free site (chosen): along `h_d`,
`Psi x · − a h_d` moves by at most `βf |Δh_d|` between `x` and any point of `Dr''` on its `h_d`-line. -/
def AllFrozenFreeStmt (βf : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    (∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d) →
    ∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d ∧
      ∃ hd : ((d : ℕ) : ℤ) ∈ CD.box e,
        ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
          Rel (Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} x y →
          |(Psi F par' γ pv L e n r x y - QUPreAe.aOf r.1 d * y (QUT1Zero.kOf e d hd)) -
              (Psi F par' γ pv L e n r x x - QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd))| ≤
            rho {QUT1Zero.kOf e d hd} (fun _ => βf) x y

/-- **P4 (route B) from endpoint inertness and the all-frozen bound.** -/
theorem frozenFree_of_inert {βf : ℝ} (hi : RingInertEndStmt F par' γ pv)
    (ha : AllFrozenFreeStmt F par' γ pv βf) : FrozenFreeStmt F par' γ (routeB F γ pv) βf := by
  intro L e n r hr h0 hex
  obtain ⟨d, hd, hdb, hb⟩ := ha L e n r hr h0 hex
  refine ⟨d, hd, hdb, fun x hx y hy hrel => ?_⟩
  rw [hi L e n r hr h0 x hx y hy, ← psi_self F par' γ pv L e n r x]
  exact hb x hx y hy hrel

end Stmts

/-! ## 3. Vacuity and truth checks -/

section Vac
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
  (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}

/-- **Inertness is automatic at a row whose births are all tested** (then the two runs compared have the
same rotation at every executed birth): the hypothesis carries content exactly at the ring births. -/
theorem inert_of_noRing
    (hT : ∀ j < jOf F.par e, ∀ q ∈ I1OpRun.birthsAt (decH r.1.1) j, Tst F γ L e r.1 (j, q))
    (x y : coords e → ℝ) :
    PhiRt F par' γ (routeB F γ pv) L e r y (piRt F par' γ (routeB F γ pv) L e n r x x) =
      Psi F par' γ pv L e n r x y := by
  rw [phi_eq_feR]
  unfold Psi FeR
  rw [runR_congr F par' γ L e r.1 (R1 := provB F par' γ pv L e n r x y)
    (R2 := frzProv (endFr F par' γ pv L e n r x)) (cn1 := modeOf (Tst F γ L e r.1))
    (cn2 := modeOf (Tst F γ L e r.1)) y (jOf F.par e)
    (fun j hj q hq Z => by
      have ht := hT j hj q hq
      simp only [provB, mixProv, frzProv, endFr, framesR, framesW, ht, ↓reduceIte]
      rfl)
    (fun _ _ _ _ => rfl)]

/-- **At a row with no birth before its clock the all-frozen run is the local run**: `Psi x y = Fe y`. So
there `AllFrozenFreeStmt` IS the late statement (passes only: the later-clock analogue of the first clock). -/
theorem psi_eq_fe_of_noBirth
    (hB : ∀ j < jOf F.par e, I1OpRun.birthsAt (decH r.1.1) j = []) (x y : coords e → ℝ) :
    Psi F par' γ pv L e n r x y = QUT1Ref.Fe F par' γ L e r.1 y := by
  rw [← FeR_own F par' γ L e r.1 y]
  unfold Psi FeR
  rw [runR_congr F par' γ L e r.1 (R1 := frzProv (endFr F par' γ pv L e n r x))
    (R2 := ownAt F γ L e y) (cn1 := modeOf (Tst F γ L e r.1)) (cn2 := fun _ _ => false) y
    (jOf F.par e)
    (fun j hj q hq _ => absurd (hB j hj ▸ hq) List.not_mem_nil)
    (fun j hj q hq => absurd (hB j hj ▸ hq) List.not_mem_nil)]

/-- **Vacuity: QUGCa's frozen-frame inertness form is automatic for route B's `Φ`** (route B's `Φ` reads no
ring frame by construction, `QUO2a.routeB_reads_tested`), so it carries no content there: the ring-birth
content of route B sits in the ring births' IN-RUN rotations, which `RingInertEndStmt` addresses. -/
theorem ringInertΦ_routeB (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') :
    QUGCaRoot.RingInertΦStmt F par' γ L e n r
      (fun y p => PhiRt F par' γ (routeB F γ pv) L e r y p) := by
  intro y _ p p' h
  refine routeB_reads_tested F par' γ pv r y fun b hb => h b ?_ ?_
  · obtain ⟨hq, hj, -⟩ := hb
    unfold QUGCaRoot.bix
    exact Finset.mem_biUnion.2 ⟨b.1, Finset.mem_range.2 hj,
      Finset.mem_image.2 ⟨b.2, List.mem_toFinset.2 hq, rfl⟩⟩
  · unfold QUGCaRoot.Tested
    rw [QUDRBirth.zL_k]
    exact hb.2.2

/-- **The inertness at a row with no tested birth, in the explicit form of the log**: route B freezes
nothing there, so `RingInertEndStmt` at `(x, y)` says: the row value at `y` equals that of the provider copy
at `y` in which every birth is frozen at the rotation the actual local run produced at `x`. -/
theorem inert_noTested_iff (h : ∀ b, ¬ Tst F γ L e r.1 b) (x y : coords e → ℝ) :
    (PhiRt F par' γ (routeB F γ pv) L e r y (piRt F par' γ (routeB F γ pv) L e n r x x) =
        Psi F par' γ pv L e n r x y) ↔
      QUT1Ref.Fe F par' γ L e r.1 y =
        FeR F par' γ L e r.1 (frzProv (framesR F par' γ L e r.1 (ownAt F γ L e x) (fun _ _ => false) x))
          (fun _ _ => false) y := by
  have hm : modeOf (Tst F γ L e r.1) = fun _ _ => false := by
    funext j q
    exact decide_eq_false (h (j, q))
  have hp : provB F par' γ pv L e n r x x = ownAt F γ L e x := by
    funext j q Z
    simp only [provB, mixProv, h (j, q), ↓reduceIte]
  rw [routeB_eq_fe_of_noTested F par' γ pv r y _ h]
  unfold Psi endFr
  rw [hp, hm]

end Vac

/-! ## 4. The final read: the excess of the reference of the all-frozen row state -/

section Read
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
  (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)

/-- The reference of the all-frozen run of base `x` at `y`, at the clock `j`. -/
abbrev refJ {L : ℕ} {e : CD.Key} (n : ℕ) (r : RowKey'') (x y : coords e → ℝ) (j : ℕ) : Op L :=
  (runPsi F par' γ pv L e n r x y j).Y.st.D

/-- The reference after the completed pass of the clock `j` (the intermediate state of the step). -/
abbrev refP {L : ℕ} {e : CD.Key} (n : ℕ) (r : RowKey'') (x y : coords e → ℝ) (j : ℕ) : Op L :=
  (FC.wPassC par' (WT F par' γ (ofBox e y)) (runPsi F par' γ pv L e n r x y j)).st.D

/-- **FROZEN (the jet target). The excess of the all-frozen row state**: at a changed free site (chosen),
for `x, y ∈ Dr''` on one `h_d`-line, the reference `D` of the all-frozen run's state at the row's clock moves,
beyond the bare field term `(y_d − x_d) · Zop d`, by at most `βf/2 · |y_d − x_d|` (operator norm). -/
def RefExcessStmt (βf : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    (∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d) →
    ∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d ∧
      ∃ hd : ((d : ℕ) : ℤ) ∈ CD.box e,
        ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
          Rel (Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} x y →
          ‖refJ F par' γ pv n r x y (jOf F.par e) - refJ F par' γ pv n r x x (jOf F.par e) -
              ((y (QUT1Zero.kOf e d hd) - x (QUT1Zero.kOf e d hd) : ℝ) : ℂ) • Zop d‖ ≤
            βf / 2 * |y (QUT1Zero.kOf e d hd) - x (QUT1Zero.kOf e d hd)|

/-- `Psi` is the reference-energy difference of the all-frozen row state. -/
theorem psi_eq_eref {L : ℕ} {e : CD.Key} (n : ℕ) (r : RowKey'') (x y : coords e → ℝ) :
    Psi F par' γ pv L e n r x y =
      Weak.eref (runPsi F par' γ pv L e n r x y (jOf F.par e)).Y.st (labL r.1.2.2.1) -
        Weak.eref (runPsi F par' γ pv L e n r x y (jOf F.par e)).Y.st (labL r.1.2.2.2) :=
  rfl

/-- **The final read: `AllFrozenFreeStmt βf` from `RefExcessStmt βf`.** -/
theorem allFrozen_of_refExcess {βf : ℝ} (h : RefExcessStmt F par' γ pv βf) :
    AllFrozenFreeStmt F par' γ pv βf := by
  intro L e n r hr h0 hex
  obtain ⟨d, hd, hdb, hb⟩ := h L e n r hr h0 hex
  refine ⟨d, hd, hdb, fun x hx y hy hrel => ?_⟩
  set k := QUT1Zero.kOf e d hdb
  have hR := eref_read (runPsi F par' γ pv L e n r x x (jOf F.par e)).Y.st
    (runPsi F par' γ pv L e n r x y (jOf F.par e)).Y.st (labL r.1.2.2.1) (labL r.1.2.2.2) d
    (y k - x k)
  have hE := hb x hx y hy hrel
  have hrho : rho {k} (fun _ => βf) x y = βf * |y k - x k| := by
    unfold rho
    rw [Finset.sum_singleton, abs_sub_comm]
  rw [hrho, psi_eq_eref, psi_eq_eref]
  have e1 : (Weak.eref (runPsi F par' γ pv L e n r x y (jOf F.par e)).Y.st (labL r.1.2.2.1) -
        Weak.eref (runPsi F par' γ pv L e n r x y (jOf F.par e)).Y.st (labL r.1.2.2.2) -
          QUPreAe.aOf r.1 d * y k) -
      (Weak.eref (runPsi F par' γ pv L e n r x x (jOf F.par e)).Y.st (labL r.1.2.2.1) -
        Weak.eref (runPsi F par' γ pv L e n r x x (jOf F.par e)).Y.st (labL r.1.2.2.2) -
          QUPreAe.aOf r.1 d * x k) =
      ((Weak.eref (runPsi F par' γ pv L e n r x y (jOf F.par e)).Y.st (labL r.1.2.2.1) -
        Weak.eref (runPsi F par' γ pv L e n r x y (jOf F.par e)).Y.st (labL r.1.2.2.2)) -
          (spinSign ((labL r.1.2.2.1 : Config L) d) - spinSign ((labL r.1.2.2.2 : Config L) d)) *
            (y k - x k)) -
      (Weak.eref (runPsi F par' γ pv L e n r x x (jOf F.par e)).Y.st (labL r.1.2.2.1) -
        Weak.eref (runPsi F par' γ pv L e n r x x (jOf F.par e)).Y.st (labL r.1.2.2.2)) := by
    simp only [QUPreAe.aOf]
    ring
  rw [e1]
  refine hR.trans ?_
  have : 2 * (βf / 2 * |y k - x k|) = βf * |y k - x k| := by ring
  rw [← this]
  exact mul_le_mul_of_nonneg_left hE (by norm_num)

end Read

/-! ## 5. The clock-by-clock form of the excess (telescoping; no correspondence of the two states) -/

section Parts
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
  (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)

/-- **Telescoping of an excess over clocks**: states `f` with intermediate states `g` at two points. -/
theorem excess_telescope {L : ℕ} (fx fy gx gy : ℕ → Op L) (Z : Op L) (N : ℕ) :
    ‖fy N - fx N - Z‖ ≤ ‖fy 0 - fx 0 - Z‖ +
      ∑ j ∈ Finset.range N, ‖(gy j - fy j) - (gx j - fx j)‖ +
      ∑ j ∈ Finset.range N, ‖(fy (j + 1) - gy j) - (fx (j + 1) - gx j)‖ := by
  have e : fy N - fx N - Z = (fy 0 - fx 0 - Z) +
      ∑ j ∈ Finset.range N, (((gy j - fy j) - (gx j - fx j)) +
        ((fy (j + 1) - gy j) - (fx (j + 1) - gx j))) := by
    have h1 : ∑ j ∈ Finset.range N, (((gy j - fy j) - (gx j - fx j)) +
        ((fy (j + 1) - gy j) - (fx (j + 1) - gx j))) =
        ∑ j ∈ Finset.range N, ((fy (j + 1) - fx (j + 1)) - (fy j - fx j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      abel
    rw [h1, Finset.sum_range_sub (fun j => fy j - fx j)]
    abel
  rw [e]
  calc ‖(fy 0 - fx 0 - Z) + ∑ j ∈ Finset.range N, (((gy j - fy j) - (gx j - fx j)) +
        ((fy (j + 1) - gy j) - (fx (j + 1) - gx j)))‖
      ≤ ‖fy 0 - fx 0 - Z‖ + ∑ j ∈ Finset.range N, ‖((gy j - fy j) - (gx j - fx j)) +
        ((fy (j + 1) - gy j) - (fx (j + 1) - gx j))‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ ‖fy 0 - fx 0 - Z‖ + ∑ j ∈ Finset.range N, (‖(gy j - fy j) - (gx j - fx j)‖ +
        ‖(fy (j + 1) - gy j) - (fx (j + 1) - gx j)‖) :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ => norm_add_le _ _)
    _ = _ := by rw [Finset.sum_add_distrib]; ring

/-- **FROZEN (the residual, clock by clock).** At a changed free site (chosen), budgets `s`, `π_j`, `σ_j`
with `s + Σ_{j < jOf} (π_j + σ_j) ≤ βf/2`, and for `x, y ∈ Dr''` on one `h_d`-line (`t = y_d − x_d`):
* (start) the reference of the local START moves by at most `s |t|` beyond `t · Zop d`;
* (pass `j`) the increment of the reference over the completed pass of clock `j` (promoted atoms) moves by
  at most `π_j |t|`;
* (step `j`) the increment over the strong step of clock `j` (new tables minus assigned atoms) moves by at
  most `σ_j |t|`.
All three are statements about the all-frozen run (`runPsi`), whose rotations are constant along the line.
**LOSSY (not proposed as the residual):** an atom's excess is counted again (up to twice) at every strong
step in which it, or a table containing it, is assigned; at rows with nested births of depth `K` the
telescoped budget is about `(1 + 2K)` times the per-item one, so this form can fail at `βP4` where
`RefExcessStmt` holds. The lossless clock induction carries per-item excesses (`QUP4Step.step_excess_pair`). -/
def ExcessPartsStmt (βf : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    (∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d) →
    ∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d ∧
      ∃ hd : ((d : ℕ) : ℤ) ∈ CD.box e, ∃ (s : ℝ) (πb σb : ℕ → ℝ),
        s + ∑ j ∈ Finset.range (jOf F.par e), (πb j + σb j) ≤ βf / 2 ∧
        ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
          Rel (Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} x y →
          ‖refJ F par' γ pv n r x y 0 - refJ F par' γ pv n r x x 0 -
              ((y (QUT1Zero.kOf e d hd) - x (QUT1Zero.kOf e d hd) : ℝ) : ℂ) • Zop d‖ ≤
            s * |y (QUT1Zero.kOf e d hd) - x (QUT1Zero.kOf e d hd)| ∧
          (∀ j < jOf F.par e,
            ‖(refP (L := L) F par' γ pv n r x y j - refJ (L := L) F par' γ pv n r x y j) -
                (refP (L := L) F par' γ pv n r x x j - refJ (L := L) F par' γ pv n r x x j)‖ ≤
              πb j * |y (QUT1Zero.kOf e d hd) - x (QUT1Zero.kOf e d hd)|) ∧
          (∀ j < jOf F.par e,
            ‖(refJ (L := L) F par' γ pv n r x y (j + 1) - refP (L := L) F par' γ pv n r x y j) -
                (refJ (L := L) F par' γ pv n r x x (j + 1) - refP (L := L) F par' γ pv n r x x j)‖ ≤
              σb j * |y (QUT1Zero.kOf e d hd) - x (QUT1Zero.kOf e d hd)|)

/-- **`RefExcessStmt` from its clock-by-clock form.** -/
theorem refExcess_of_parts {βf : ℝ} (h : ExcessPartsStmt F par' γ pv βf) :
    RefExcessStmt F par' γ pv βf := by
  intro L e n r hr h0 hex
  obtain ⟨d, hd, hdb, s, πb, σb, hsum, hb⟩ := h L e n r hr h0 hex
  refine ⟨d, hd, hdb, fun x hx y hy hrel => ?_⟩
  obtain ⟨hS, hP, hT⟩ := hb x hx y hy hrel
  set k := QUT1Zero.kOf e d hdb
  set t := |y k - x k|
  have ht : 0 ≤ t := abs_nonneg _
  refine (excess_telescope (refJ (L := L) F par' γ pv n r x x) (refJ (L := L) F par' γ pv n r x y)
    (refP (L := L) F par' γ pv n r x x) (refP (L := L) F par' γ pv n r x y) _ (jOf F.par e)).trans ?_
  calc _ ≤ s * t + ∑ j ∈ Finset.range (jOf F.par e), πb j * t +
        ∑ j ∈ Finset.range (jOf F.par e), σb j * t := by
        refine add_le_add (add_le_add hS ?_) ?_
        · exact Finset.sum_le_sum fun j hj => hP j (Finset.mem_range.1 hj)
        · exact Finset.sum_le_sum fun j hj => hT j (Finset.mem_range.1 hj)
    _ = (s + ∑ j ∈ Finset.range (jOf F.par e), (πb j + σb j)) * t := by
        rw [Finset.sum_add_distrib, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        ring
    _ ≤ βf / 2 * t := mul_le_mul_of_nonneg_right hsum ht

end Parts

/-! ## 6. Free sites lie in no birth's block; frozen frames are controlled -/

section Free

/-- `B` is covered by a core of the register `R`. -/
def Cov (R : PP.Reg) (B : PP.Iv) : Prop := ∃ c ∈ R.cores, B.Sub c.iv

theorem iv_sub_refl (B : PP.Iv) : B.Sub B := ⟨le_rfl, le_rfl⟩

theorem iv_sub_trans {A B C : PP.Iv} (h1 : A.Sub B) (h2 : B.Sub C) : A.Sub C :=
  ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

/-- A commit keeps every covered block covered (an absorbed core is inside the new one). -/
theorem cov_commitOne {R : PP.Reg} {B : PP.Iv} (h : Cov R B) (c : PP.StepCfg) (C B' S : PP.Iv) :
    Cov (PP.Reg.commitOne c R C B' S) B := by
  obtain ⟨P, hP, hs⟩ := h
  by_cases hPB : P.iv.Sub B'
  · exact ⟨⟨B', c.a, S⟩, List.mem_append_right _ (List.mem_singleton_self _), iv_sub_trans hs hPB⟩
  · refine ⟨P, List.mem_append_left _ (List.mem_filter.2 ⟨hP, ?_⟩), hs⟩
    simp [hPB]

/-- A commit covers its own block. -/
theorem cov_commitOne_self (R : PP.Reg) (c : PP.StepCfg) (C B S : PP.Iv) :
    Cov (PP.Reg.commitOne c R C B S) B :=
  ⟨⟨B, c.a, S⟩, List.mem_append_right _ (List.mem_singleton_self _), iv_sub_refl B⟩

theorem cov_commitBs (c : PP.StepCfg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    ∀ (R : PP.Reg) (B : PP.Iv), Cov R B → Cov (I1OpStep.commitBs c R bs) B := by
  induction bs with
  | nil => intro R B h; exact h
  | cons q bs ih =>
    intro R B h
    exact ih _ _ (cov_commitOne h c q.1 q.2.1 q.2.2)

theorem cov_commitBs_mem (c : PP.StepCfg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    ∀ (R : PP.Reg) (q : PP.Iv × PP.Iv × PP.Iv), q ∈ bs → Cov (I1OpStep.commitBs c R bs) q.2.1 := by
  induction bs with
  | nil => intro R q hq; exact absurd hq List.not_mem_nil
  | cons q' bs ih =>
    intro R q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact cov_commitBs c bs _ _ (cov_commitOne_self R c q.1 q.2.1 q.2.2)
    · exact ih _ q hq

/-- **Along a completed run, the block of every executed birth stays covered by a core of the register.** -/
theorem cov_wRunC {L : ℕ} (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) :
    ∀ N, ∀ j < N, ∀ q ∈ I1OpRun.birthsAt H j, Cov (FC.wRunC par W D ω o Y0 F0 H N).F q.2.1 := by
  intro N
  induction N with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ N ih =>
    intro j hj q hq
    rw [FC.wRunC_succ]
    show Cov (I1OpStep.cc (I1OpStep.commitBs _ (FC.wRunC par W D ω o Y0 F0 H N).F
      (I1OpRun.birthsAt H N))) q.2.1
    unfold Cov
    rw [I1OpStep.cc_cores]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact cov_commitBs _ _ _ _ (ih j hj q hq)
    · exact cov_commitBs_mem _ _ _ q hq

theorem clip_mono {L : ℕ} {B I : PP.Iv} (h : B.Sub I) : clip L B ⊆ clip L I := by
  intro i hi
  rw [mem_clip] at hi ⊢
  exact ⟨h.1.trans hi.1, hi.2.trans h.2⟩

/-- **A free site lies in the block of no birth of the local history** (it can be a control of a birth, a
site of its cell, but never a quantum site of its block). -/
theorem free_not_in_block {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}
    {r : RowKey''} {x : coords e → ℝ} {d : Fin L} (hfree : QPDRL.FreeSite F par' γ L e r x d)
    {j : ℕ} (hj : j < jOf F.par e) {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ I1OpRun.birthsAt (decH r.1.1) j) : d ∉ clip L q.2.1 := by
  obtain ⟨c, hc, hs⟩ := cov_wRunC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
    (FC.fstartY (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L))
    I1Geom.reg0 (decH r.1.1) (jOf F.par e) j hj q hq
  exact fun hd => hfree c hc (clip_mono hs hd)

/-- **The comparison provider is controlled on the birth's block** (QUO2b's aligned provider `provA` is, by
construction: `QUO2b.rotAc = BHFibers.controlled`). -/
def ProvCtrl (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L) : Prop :=
  ∀ L e n (r : RowKey'') (x : coords e → ℝ) (j : ℕ) (q : Trip) (Z : GState L),
    ∃ U, pv L e n r x j q Z = BHFibers.controlled (clip L q.2.1) U

/-- **Every frame of the all-frozen run is controlled on its birth's block** (tested: the comparison
provider; ring: the run's own `sRot`). -/
theorem endFr_ctrl {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L} (hc : ProvCtrl pv)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (x : coords e → ℝ) (b : Bix) :
    ∃ U, (endFr F par' γ pv L e n r x b : Matrix.unitaryGroup (Config L) ℂ) =
      BHFibers.controlled (clip L b.2.2.1) U := by
  by_cases ht : Tst F γ L e r.1 b
  · simp only [endFr, framesR, framesW, provB, mixProv, frzProv, ht, ↓reduceIte, piRt, piF,
      gaugeProv, routeB]
    exact hc L e n r x _ _ _
  · simp only [endFr, framesR, framesW, provB, mixProv, ht, ↓reduceIte, ownAt, ownProv,
      I1OpStep.sRot]
    exact ⟨_, rfl⟩

/-- **Hence every frozen frame commutes with the field direction of a free site.** -/
theorem endFr_comm_zop {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L} (hc : ProvCtrl pv)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (x : coords e → ℝ) (b : Bix) {d : Fin L}
    (hd : d ∉ clip L b.2.2.1) :
    Commute ((show Matrix.unitaryGroup (Config L) ℂ from endFr F par' γ pv L e n r x b) : Op L)
      (Zop d) := by
  obtain ⟨U, hU⟩ := endFr_ctrl hc x b
  have h := controlled_comm_zop hd U
  rw [← hU] at h
  exact h

end Free

/-! ## 7. At `F3 P qStar` -/

section F3
open QXFinal3

/-- **The frozen-frame rate of P4**: `3/10`, leaving `1/10` for the frame terms `Σ_b N_b` of `FreeClosure`. -/
def βP4 : ℝ := 3 / 10

theorem βP4_lt : βP4 < 2 / 5 := by norm_num [βP4]

theorem βP4_pos : 0 < βP4 := by norm_num [βP4]

/-- **P4 (route B) at `F3 P qStar`** from the endpoint inertness and the excess of the all-frozen row state. -/
theorem frozenFree_F3 {P : DisorderLaw} {γ : ℝ}
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
    (hi : RingInertEndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ pv)
    (hx : RefExcessStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ pv βP4) :
    FrozenFreeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (routeB (F3 P QUConst.qStar) γ pv) βP4 :=
  frozenFree_of_inert _ _ _ pv hi (allFrozen_of_refExcess _ _ _ pv hx)

/-- **The late free statement at `F3 P qStar` on route B**, with P4 replaced by the endpoint inertness and
the excess of the all-frozen row state (the other frozen statements of QUO2a unchanged; `FreeClosure` at
`βP4`). -/
theorem late_free_B_F3 {P : DisorderLaw} {γ : ℝ}
    {pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L}
    {Jf : WtFam} {Mf : EndFam} {Nf : SumFam}
    (hg : GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (routeB (F3 P QUConst.qStar) γ pv))
    (hs : SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (routeB (F3 P QUConst.qStar) γ pv) Jf)
    (he : EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (routeB (F3 P QUConst.qStar) γ pv) Mf)
    (hp : ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (routeB (F3 P QUConst.qStar) γ pv)
      Jf Mf Nf)
    (hc : FreeClosure (F3 P QUConst.qStar) QUConst.qStar.par1 γ (routeB (F3 P QUConst.qStar) γ pv)
      βP4 Nf)
    (hi : RingInertEndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ pv)
    (hx : RefExcessStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ pv βP4) :
    QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  late_free_F3 hg (frozenFree_F3 pv hi hx) hs he hp hc

/-- **The field `late_free` of `QUFin.RemainingNow`** on route B, every coupling in range. -/
theorem late_free_B_field {P : DisorderLaw}
    (pv : ℝ → (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
    (Jf : ℝ → WtFam) (Mf : ℝ → EndFam) (Nf : ℝ → SumFam)
    (hg : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (routeB (F3 P QUConst.qStar) γ (pv γ)))
    (hs : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (routeB (F3 P QUConst.qStar) γ (pv γ)) (Jf γ))
    (he : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (routeB (F3 P QUConst.qStar) γ (pv γ)) (Mf γ))
    (hp : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (routeB (F3 P QUConst.qStar) γ (pv γ))
        (Jf γ) (Mf γ) (Nf γ))
    (hc : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      FreeClosure (F3 P QUConst.qStar) QUConst.qStar.par1 γ (routeB (F3 P QUConst.qStar) γ (pv γ))
        βP4 (Nf γ))
    (hi : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      RingInertEndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (pv γ))
    (hx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      RefExcessStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (pv γ) βP4) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  fun γ hγ => late_free_B_F3 (hg γ hγ) (hs γ hγ) (he γ hγ) (hp γ hγ) (hc γ hγ) (hi γ hγ) (hx γ hγ)

end F3

end QUP4
