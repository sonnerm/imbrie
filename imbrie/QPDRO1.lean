import imbrie.QPDRL
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey

/-! # QPDRO1 · package DR-O1: is `QPDRL.BirthsInQStmt` true? (caveat C1 of DRLATE)

Log: `QP_DRO1_log.md`.

**Verdict: `BirthsInQStmt` is not a consequence of the definitions** (false in general). It holds
for the births whose guard lies in the principal's context `I_g = ctxG` (no-cut closure: the box
collar `pad_k` of a birth of PX clock `k` is at most the reach `h_{X.k−1}` of the principal's clock,
`pad_le_reach`), and fails for every *ring birth*: a birth of the local history (guard `S` meets
`Q`, `Hist.restrict`) whose guard comes within `pad_k` of an end of `Q` (`boxS_not_sub_resBox`):
nothing in `rowBase''`/`Dr''` excludes births in the collar `Q ∖ I_g` of the principal.

Proved here:
* `mem_boxOf`, `boxOf_sub` (sites of a box; monotonicity);
* `pad_le_reach` (`K_cmp a_k + h_{k−1} + C_inv a_k + 3 ≤ h_{k'−1}` for `k0 ≤ k < k'`, `a_k ≥ 1`);
* **`boxS_sub_boxG`** (the true half: a birth guard inside `ctxG` has its box inside `boxG`);
* **`boxS_not_sub_resBox`**, `boxS_not_sub_resBox_left` (the false half: a guard within `pad` of an
  end of `Q`, away from the chain's end, has its box outside `Q`);
* **`birthsInQ_of_ctx`**, **`birthsInQ_F3`**: `BirthsInQStmt` from `ClockStmt` (true at `F3`,
  `clockStmt_F3`) and the named geometric hypothesis `BirthsInCtxStmt` (no ring births).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QPT1Def

namespace QPDRO1
open QPT1Price QPRLT1 QPRLK

/-! ## 1. Boxes as sets of sites -/

/-- **The sites of a box** `boxOf 0 L J r`, when the collared interval meets the chain. -/
theorem mem_boxOf {L : ℕ} {J : PP.Iv} {r : ℕ} {y : ℤ} (hL : 0 < L) (h1 : J.lo - r ≤ (L : ℤ) - 1)
    (h2 : 0 ≤ J.hi + r) :
    y ∈ (boxOf 0 L J r).sites ↔ max (J.lo - r) 0 ≤ y ∧ y ≤ min (J.hi + r) ((L : ℤ) - 1) := by
  have hJ := J.le
  unfold boxOf Birth.Geometry.Ival.clip Birth.Geometry.Ival.sites absIv Birth.Geometry.Ival.ofEnds
    Birth.Geometry.Ival.pad Birth.Geometry.Ival.hi
  simp only [zero_add, Finset.mem_Icc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.ofNat_toNat]
  rw [max_eq_left (by omega : (0 : ℤ) ≤ J.hi - J.lo)]
  have h1' : J.lo - ↑r + (J.hi - J.lo + 2 * ↑r) = J.hi + ↑r := by ring
  rw [h1', max_eq_left (by omega : (0 : ℤ) ≤ min (J.hi + ↑r) (↑L - 1) - max (J.lo - ↑r) 0),
    add_sub_cancel]

/-- **Boxes are monotone** in the interval and the collar. -/
theorem boxOf_sub {L : ℕ} {J J' : PP.Iv} {r r' : ℕ} (hL : 0 < L) (hlo : J'.lo ≤ J.lo) (hhi : J.hi ≤ J'.hi)
    (hr : r ≤ r') (h1 : J.lo - r ≤ (L : ℤ) - 1) (h2 : 0 ≤ J.hi + r) :
    (boxOf 0 L J r).sites ⊆ (boxOf 0 L J' r').sites := by
  intro y hy
  rw [mem_boxOf hL h1 h2] at hy
  rw [mem_boxOf hL (by omega) (by omega)]
  omega

/-! ## 2. The collar of a birth box against the reach -/

/-- **The collar of a birth box at PX clock `k` is at most the reach before any later clock `k'`**:
`K_cmp a_k + h_{k−1} + C_inv a_k + 3 ≤ h_{k'−1}` (`h_k = h_{k−1} + (C_inv + K_cmp + 3) a_k`). -/
theorem pad_le_reach (bp : BoxPar) (P : PX.Params) {k k' : ℕ} (hk : k < k') (h0 : bp.k0 ≤ k)
    (ha : 1 ≤ P.a k) :
    bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) ≤ reach bp P k' := by
  have hs : reach bp P (k + 1) = reach bp P k + (bp.Cinv + bp.Kcmp + 3) * P.a k := by
    unfold reach
    rw [Finset.sum_Ico_succ_top (by omega)]
  have hm : reach bp P (k + 1) ≤ reach bp P k' := by
    unfold reach
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
      (fun _ _ _ => Nat.zero_le _)
  have h3 : 3 ≤ 3 * P.a k := by omega
  have : bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) ≤ reach bp P (k + 1) := by
    rw [hs, add_mul, add_mul]
    omega
  omega

/-! ## 3. The two halves of the geometry -/

/-- **The true half (no-cut closure)**: a birth of PX clock `k < X.k` whose guard `S` lies in the
principal's context `I_g = ctxG` has its box `Q_B = boxS … S` inside the principal's box
`Q_g = boxG` (= `Q` for a principal of the row). -/
theorem boxS_sub_boxG (bp : BoxPar) (P : PX.Params) {L : ℕ} (R : PP.Reg) (X : State L)
    (i : X.ord.idx) (S : PP.Iv) {k : ℕ} (hk : k < X.k) (h0 : bp.k0 ≤ k) (ha : 1 ≤ P.a k)
    (hlo : (ctxG P R X i).lo ≤ S.lo) (hhi : S.hi ≤ (ctxG P R X i).hi)
    (hL : 0 < L) (hS1 : S.lo ≤ (L : ℤ) - 1) (hS2 : 0 ≤ S.hi) :
    (I1WRun.boxS bp P 0 L k S).sites ⊆ (boxG bp P 0 R X i).sites := by
  unfold I1WRun.boxS boxG
  have hp := pad_le_reach bp P hk h0 ha
  exact boxOf_sub hL hlo hhi (by omega) (by omega) (by omega)

/-- **The false half (ring births), right end**: if the guard's collar passes the right end of `Q`
inside the chain, the box is not inside `Q`. Applies to every guard meeting `Q` within `pad` of
`hi e` (e.g. `S.hi = hi e`). -/
theorem boxS_not_sub_resBox (bp : BoxPar) (P : PX.Params) (L : ℕ) (k : ℕ) (S : PP.Iv)
    (e : CD.Key) (hS2 : 0 ≤ S.hi)
    (hout : CD.hi e < S.hi + (bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) : ℕ))
    (hin : S.hi + (bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) : ℕ) ≤ (L : ℤ) - 1) :
    ¬ (I1WRun.boxS bp P 0 L k S).sites ⊆ resBox e := by
  intro h
  have hJ := S.le
  set r : ℕ := bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3)
  have hy : S.hi + r ∈ (I1WRun.boxS bp P 0 L k S).sites := by
    unfold I1WRun.boxS
    rw [mem_boxOf (by omega) (by omega) (by omega)]
    omega
  have := h hy
  simp only [resBox, Finset.mem_Icc] at this
  omega

/-- **The false half, left end.** -/
theorem boxS_not_sub_resBox_left (bp : BoxPar) (P : PX.Params) (L : ℕ) (k : ℕ) (S : PP.Iv)
    (e : CD.Key) (hS1 : S.lo ≤ (L : ℤ) - 1)
    (hout : S.lo - (bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) : ℕ) < CD.lo e + 1)
    (hin : 0 ≤ S.lo - (bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) : ℕ)) :
    ¬ (I1WRun.boxS bp P 0 L k S).sites ⊆ resBox e := by
  intro h
  have hJ := S.le
  set r : ℕ := bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3)
  have hy : S.lo - r ∈ (I1WRun.boxS bp P 0 L k S).sites := by
    unfold I1WRun.boxS
    rw [mem_boxOf (by omega) (by omega) (by omega)]
    omega
  have := h hy
  simp only [resBox, Finset.mem_Icc] at this
  omega

/-! ## 4. `BirthsInQStmt` from the absence of ring births -/

section Stmt
variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **Clock facts of the family**: the reach starts at PX clock `≤ 1` and the scales are `≥ 1`.
True at `F3` (`clockStmt_F3`). -/
def ClockStmt : Prop := F.bp.k0 ≤ 1 ∧ ∀ ω i, 1 ≤ (F.Pr γ ω).a i

/-- **NAMED HYPOTHESIS (no ring births)**: at every point of `Dr''`, every birth of the local history
at a clock `< jOf` has its guard inside the context `I_g = ctxG` of a principal of the row (and
meets the chain). This is the absorption/no-cut content that `BirthsInQStmt` needs; it is **false
in general**: the local history holds every birth whose guard meets `Q` (`locKey`, `Hist.restrict`),
including those in the collar `Q ∖ I_g` (see `boxS_not_sub_resBox`). Non-vacuity: it is not the
conclusion (it constrains guards against `ctxG`, not boxes against `Q`), and it fails as soon as the
witness history has a birth of clock `< jOf` whose guard meets `Q` but not `I_g`. -/
def BirthsInCtxStmt : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
    ∀ j < jOf F.par e, ∀ q ∈ I1OpRun.birthsAt (decH r.1.1) j, ∀ x ∈ Dr'' F par' γ L e n r,
      ∃ i, IsPrin'' F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
          (runL F par' γ L e r.1 x (jOf F.par e)).F r.2 i ∧
        (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r.1 x (jOf F.par e)).F
            (runL F par' γ L e r.1 x (jOf F.par e)).Y.st i).lo ≤ q.2.2.lo ∧
        q.2.2.hi ≤ (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r.1 x (jOf F.par e)).F
            (runL F par' γ L e r.1 x (jOf F.par e)).Y.st i).hi ∧
        0 < L ∧ q.2.2.lo ≤ (L : ℤ) - 1 ∧ 0 ≤ q.2.2.hi

/-- The box of a principal of the row is `Q` as a set of sites. -/
theorem boxG_sites_eq {ω : Disorder} {e : CD.Key} {n L : ℕ} {X : State L} {R : PP.Reg}
    {i : X.ord.idx} (h : IsPrin F γ ω e n X R i) :
    (boxG F.bp (F.Pr γ ω) 0 R X i).sites = resBox e := by
  obtain ⟨-, -, hlo, hhi⟩ := h
  unfold Birth.Geometry.Ival.sites resBox
  rw [hlo, hhi]

/-- **`BirthsInQStmt` from the clock facts and the absence of ring births.** -/
theorem birthsInQ_of_ctx (hc : ClockStmt F γ) (h : BirthsInCtxStmt F par' γ) :
    QPDRL.BirthsInQStmt F par' γ := by
  intro L e n r hr j hj q hq x hx
  obtain ⟨i, hi, hlo, hhi, hL, hS1, hS2⟩ := h L e n r hr j hj q hq x hx
  rw [← boxG_sites_eq F γ hi.1]
  have hk1 : (QUDRBirth.zL F par' γ L e r.1 j x).st.k = j + 1 := QUDRBirth.zL_k F par' γ L e r.1 j x
  have hk2 : (runL F par' γ L e r.1 x (jOf F.par e)).Y.st.k = jOf F.par e + 1 :=
    QPRLBox.clock_runT F par' γ L (ofBox e x) (maskL e r.1) (decH r.1.1) (jOf F.par e)
  rw [hk1]
  exact boxS_sub_boxG F.bp (F.Pr γ (ofBox e x)) _ _ i q.2.2 (by omega) (by have := hc.1; omega)
    (hc.2 _ _) hlo hhi hL hS1 hS2

end Stmt

/-! ## 5. At `F3` -/

/-- **The clock facts hold at `F3`** (`k_0 = 1`, `a = aT ≥ 1`). -/
theorem clockStmt_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    ClockStmt (QXFinal3.F3 P q) γ :=
  ⟨le_rfl, fun _ i => QPConstEx.aT_pos i⟩

/-- **`BirthsInQStmt` at `F3`** from the single named geometric hypothesis `BirthsInCtxStmt`
(no ring births; false in general, see the module doc and `QP_DRO1_log.md`). -/
theorem birthsInQ_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ)
    (h : BirthsInCtxStmt (QXFinal3.F3 P q) q.par1 γ) :
    QPDRL.BirthsInQStmt (QXFinal3.F3 P q) q.par1 γ :=
  birthsInQ_of_ctx _ _ _ (clockStmt_F3 P q γ) h

end QPDRO1
