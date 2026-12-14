import imbrie.QPD4Wit
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.I1RLDefs
import imbrie.QXFinal3
import imbrie.QPConstExGeom
import imbrie.QPConstExRule
import imbrie.QPConstExFam

/-! # QPD5 · D5: `CanonLow` (R3) at canonical witnesses, reduced to a diameter bound for low pending extents

Roadmap item D5 (`QA_ROADMAP.md`). Log: `QP_D5_log.md`.

After the D4 repair the only open input of `QPD4.CanonLowC` is (R3) at canonical witnesses
(`QPD4.canonLowC_iff_R3`): `QUDom.LowPendIn` of the own local state `QCDom.zOwn … k` on the agreement box
`KmB … j k`, for the tested births of clock `k`. This file reduces it to ONE run statement about the own local
state, with no box, no guard and no witness in it:

* `LowDiam P Z δ`: every nonzero pending record of `Z` of grade `< b` (at the state's clock) has an extent
  (`phys base`) of diameter `≤ δ`.
* **`lowPendIn_of_diam`** (generic): `InterOK Z` ((P2) and `book ⊆ base`), `LowDiam P Z δ` and every guard of
  `bs` inside the inner box of depth `d + δ` give `LowPendIn P Z bs (inner Q d)`. The nonempty origin interval
  is (P2)'s anchor; the support is `pSupp ⊆ phys base` (`pSupp_sub_base`).
* **`margin_D5`**: at `F3` (`c_p = 4000`, `r0 = 0`, gate depth `gdB`) the box radius of a birth of clock `k`
  exceeds the depth of `Km k` by at least `7700 a_{k+1}` (`7726 a_1 + 2` at clock 0, `8169 a_{k+2} − 213 a_{k+1}`
  after).
* **`clip_tested`**: a tested guard of clock `k` lies in `inner (resBox e) (dKm k + 7700 a_{k+1})` (`Tst`'s
  box clause, `QULd.clip_inner_of_boxS`, `margin_D5`).
* `interOK_zOwn`, `k_zOwn`: (P2) and `book ⊆ base` on the own local state (`QULh.interC_loc`), and its clock
  is `k + 1` (`QUSur.runM_loc`), so its grade bound is `b = a_{k+2}`.
* **`LowDiamC`** (the residual, named): at every canonical witness and clock `k < j`, `LowDiam` on the own
  local state with `δ = 4000 · b = 4000 a_{k+2}`.
* **`canonLowC_of_lowDiam`**: `LowDiamC → QPD4.CanonLowC`; **`witAgreeC_of_lowDiam`**: with the two operator
  clauses, `QPD4.WitAgreeC` (through `QPD4.witAgreeC_qStar`).

The residual is a statement about the run alone: "a nonzero pending record of grade `< b` has an extent of
diameter `≤ 4000 b`". The extent of a word grows with its number of shells, and its grade too
(`QPD5Word`: `m · min (a, a′) ≤ grade`, physical shell volume `≤ C_ph · grade`); see the log for the paper
argument and its gaps.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QPD5
open QPT1Price QPRLT1 QPRLK QUO2aRun QUO2a I1RLDefs QXFinal3

/-! ## 1. Generic: `LowPendIn` from a diameter bound -/

section Gen
variable {L : ℕ}

/-- **The low pending extents have diameter `≤ δ`**: every nonzero pending record of `Z` of grade `< b` (at
the state's clock) has its extent `phys base` within `δ` sites of itself. -/
def LowDiam (P : PX.Params) (Z : GState L) (δ : ℕ) : Prop :=
  ∀ q : Z.st.pend.idx, (Z.st.pend.entry q).grade < P.b Z.st.k → (Z.st.pend.entry q).op ≠ 0 →
    ∀ y ∈ Z.st.part.phys (Z.st.pend.entry q).base, ∀ y' ∈ Z.st.part.phys (Z.st.pend.entry q).base,
      (y.val : ℤ) ≤ y'.val + δ

theorem LowDiam.mono {P : PX.Params} {Z : GState L} {δ δ' : ℕ} (h : LowDiam P Z δ) (hδ : δ ≤ δ') :
    LowDiam P Z δ' := fun q hg h0 y hy y' hy' => by
  have := h q hg h0 y hy y' hy'
  have : (δ : ℤ) ≤ δ' := by exact_mod_cast hδ
  omega

/-- Under (P2) and `book ⊆ base`, the support of a pending record is its extent. -/
theorem pSupp_sub_base {Z : GState L} (hi : I1RLRun.InterOK Z) (q : Z.st.pend.idx) :
    pSupp Z q ⊆ Z.st.part.phys (Z.st.pend.entry q).base := by
  have hI := hi.1.sub q
  unfold pSupp
  exact Finset.insert_subset (hI (hi.1.anchor q))
    (Finset.union_subset (Finset.union_subset (Z.st.part.phys_mono (hi.2 q)) le_rfl) hI)

/-- **`LowPendIn` from a diameter bound**: if every guard of `bs` lies in the inner box of depth `d + δ` and the
low nonzero pending extents have diameter `≤ δ`, the low nonzero pending records whose extent meets a guard lie
in the inner box of depth `d`, with a nonempty origin interval ((P2)'s anchor). -/
theorem lowPendIn_of_diam {P : PX.Params} {Z : GState L} {bs : List Trip} {Q : Finset ℤ} {d δ : ℕ}
    (hi : I1RLRun.InterOK Z) (hD : LowDiam P Z δ)
    (hS : ∀ b ∈ bs, clip L b.2.2 ⊆ QULd.inner L Q (d + δ)) :
    QUDom.LowPendIn P Z bs (QULd.inner L Q d) := by
  intro b hb q hg h0 hm
  obtain ⟨x, hx⟩ := hm
  rw [Finset.mem_inter] at hx
  have hxin := hS b hb hx.2
  refine ⟨(pSupp_sub_base hi q).trans fun y hy => ?_, ⟨_, hi.1.anchor q⟩⟩
  exact QULd.inner_nbhd hxin (hD q hg h0 y hy x hx.1) (hD q hg h0 x hx.1 y hy)

end Gen

/-! ## 2. The margin at `F3` -/

section Margin
open QPConstEx

/-- **The guard margin left for the pending extents** at `F3` (`c_p = 4000`, `r0 = 0`, gate depth `gdB`): the
box radius of a birth of clock `k` is at least the depth of `Km k` plus `7700 a_{k+1}`. -/
theorem margin_D5 (ρ0 : ℝ≥0) (ε : ℝ) : ∀ k,
    QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk parT) QULq.gdB k + 7700 * aT (k + 1) ≤
      (bpT ρ0).Kcmp * (PT ε).a (k + 1) +
        (reach (bpT ρ0) (PT ε) (k + 1) + (bpT ρ0).Cinv * (PT ε).a (k + 1) + 3)
  | 0 => by
    rw [QULk.reach_F3]
    show max 0 25161 + 4000 * aT 1 + 7700 * aT 1 ≤ 12145 * aT 1 + (12358 * QULk.ST 0 + 210 * aT 1 + 3)
    rw [QULk.ST_zero, max_eq_right (by omega : (0 : ℕ) ≤ 25161)]
    simp only [aT]
    omega
  | k + 1 => by
    rw [QULq.dKm_succ_B (by norm_num) (by norm_num) k, QULk.reach_F3]
    show 12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) + 4000 * aT (k + 2) +
        7700 * aT (k + 2) ≤ 12145 * aT (k + 2) + (12358 * QULk.ST (k + 1) + 210 * aT (k + 2) + 3)
    rw [QULk.ST_succ]
    have h1 : aT (k + 1) ≤ aT (k + 2) := (aT_lt_succ (k + 1)).le
    omega

/-- `4000 b_{k+1} = 4000 a_{k+2} ≤ 7700 a_{k+1}` (`10 a_{k+2} ≤ 19 a_{k+1}`). -/
theorem b_le_margin (k : ℕ) : 4000 * aT (k + 2) ≤ 7700 * aT (k + 1) := by
  have h : 10 * aT (k + 2) ≤ 19 * aT (k + 1) := (aT_ratio_nat (k + 1)).2
  omega

end Margin

section Star
variable {P : DisorderLaw} {γ : ℝ}

/-- **A tested guard of clock `k` lies `7700 a_{k+1}` sites inside `Km k`**: `Tst`'s box clause
(`boxS (k + 1) S ⊆ resBox e`), `QULd.clip_inner_of_boxS`, `margin_D5`. -/
theorem clip_tested {L : ℕ} {e : CD.Key} {r : RowKey''} {k : ℕ} {b : Trip}
    (hb : b ∈ QCDom.testedAt (QPD4.F3s P) γ L e r k) :
    clip L b.2.2 ⊆ QULd.inner L (resBox e)
      (QULk.dKm 0 (QULd.pF 4000) (QUGSep.gk (QPD4.F3s P).par) QULq.gdB k + 7700 * QPConstEx.aT (k + 1)) := by
  have hT : Tst (QPD4.F3s P) γ L e r.1 (k, b) := of_decide_eq_true (List.mem_filter.1 hb).2
  exact (QULd.clip_inner_of_boxS hT.2.2).trans
    (QULd.inner_anti (margin_D5 P.densityBound (QPConstEx.epsOf γ) k))

/-- **(P2) and `book ⊆ base` on the own local state** at a row witness, clock `k < j + 1`
(`QULh.interC_loc`). -/
theorem interOK_zOwn (hγ : (QPD4.F3s P).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hW : RowWit (QPD4.F3s P) QUConst.qStar.par1 γ L e r.1 ω H μ j) (hk : k < j + 1) :
    I1RLRun.InterOK
      (QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k) := by
  rw [QUDom.zOwn_eq]
  exact QULh.interC_loc (QPD4.legal3 hγ) hW hk

/-- **The clock of the own local state after the pass of clock `k` is `k + 1`** (`QUSur.runM_loc`), so its
grade bound is `b = a_{k+2}`. -/
theorem k_zOwn (hγ : (QPD4.F3s P).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hW : RowWit (QPD4.F3s P) QUConst.qStar.par1 γ L e r.1 ω H μ j) (hk : k < j + 1) :
    (QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k).st.k =
      k + 1 := by
  rw [QUDom.zOwn_eq]
  exact (QUSur.runM_loc (QPD4.legal3 hγ) hW ((QPD4.F3s P).D L) (QPT2Moment.sample (coords e) ω) k
    (by omega)).k

/-- **The residual of D5 (named, open)**: at every canonical witness and clock `k < j`, the nonzero pending
records of grade `< b` of the own local state after the pass of clock `k` have extents of diameter
`≤ 4000 b` (`b = a_{k+2}` at that state). -/
def LowDiamC (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey'') : Prop :=
  ∀ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
    QPD4.CanonWit P γ L e r.1 ω H μ j → ∀ k < j,
      LowDiam ((QPD4.F3s P).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
        (QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k)
        (4000 * ((QPD4.F3s P).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))).b
          (QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k).st.k)

/-- **(R3) at a canonical witness from the diameter bound** (any `δ ≤ 7700 a_{k+1}`). -/
theorem lowPendIn_canon (hγ : (QPD4.F3s P).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hW : RowWit (QPD4.F3s P) QUConst.qStar.par1 γ L e r.1 ω H μ j) (hk : k < j) {δ : ℕ}
    (hδ : δ ≤ 7700 * QPConstEx.aT (k + 1))
    (hD : LowDiam ((QPD4.F3s P).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
      (QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k) δ) :
    QUDom.LowPendIn ((QPD4.F3s P).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
      (QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k)
      (QCDom.testedAt (QPD4.F3s P) γ L e r k)
      (QUFinP.KmB P QUConst.qStar 4000 0 L e j k) :=
  lowPendIn_of_diam (interOK_zOwn hγ hW (Nat.lt_succ_of_lt hk)) (hD.mono hδ) fun _ hb => clip_tested hb

/-- **D5 reduced: `CanonLowC` from the diameter bound `LowDiamC`.** -/
theorem canonLowC_of_lowDiam (hγ : (QPD4.F3s P).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''}
    (h : LowDiamC P γ L e r) : QPD4.CanonLowC P γ L e r := by
  refine (QPD4.canonLowC_iff_R3 hγ).2 fun ω H μ j hw k hk => ?_
  have hD := h ω H μ j hw k hk
  rw [k_zOwn hγ hw.1 (Nat.lt_succ_of_lt hk)] at hD
  exact lowPendIn_canon hγ hw.1 hk (b_le_margin k) hD

/-- **`WitAgreeC` from the two operator clauses and the diameter bound** (`QPD4.witAgreeC_qStar`). -/
theorem witAgreeC_of_lowDiam (hγ : (QPD4.F3s P).InRange γ)
    (opIn : ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
      QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t)
    (opInF : ∀ L e r ω H μ j,
      RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
        QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
          (QPT2Moment.sample (coords e) ω) t)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (hL : 0 < L) (h : LowDiamC P γ L e r) :
    QPD4.WitAgreeC (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r :=
  QPD4.witAgreeC_qStar hγ opIn opInF hL (canonLowC_of_lowDiam hγ h)

end Star

end QPD5
