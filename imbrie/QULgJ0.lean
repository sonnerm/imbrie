import imbrie.QULgRep
import imbrie.QULgF0
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.I1RLDefs

/-! # QULgJ0 · at step `0` `RowRest` and `iv` contradict each other at a hard right end of `Q`

Round of 2026-12-07 19:00, worker QULg (item 3, `T2Loc`); log `QU_LG_log.md`. Mechanism first noted
by worker QULd (`QU_LD_log.md`, status 19:40); formalised here.

At step `j = 0` (PX clock `1`) the reach is `0` (`k₀ = 1` at `F3`: `bpT … = ⟨12145, 210, τ, κ, 1⟩`), so
the box is the principal's context padded by ONE site: `hi e = ctxG.hi + 1`. Let `x = hi e` be hard at
`ω`, `x + 1 < L`, `h_{x+1}(ω) ≠ 0`, prefix depth `≥ 2`.

* `RowRest` at the row `⟨t = 0, I = [x − 1, x − 1]⟩` (`RowOK`: its window is the last site of `ctxG`):
  the full start has the positive atom at the hard site `x`, booked on `buf {x} = {x − 1, x, x + 1}`
  (`QULa.exists_posIx`, `start_posAtom_book`); it meets the window, so its support lies in `K 0`:
  `x + 1 ∈ K 0`.
* `T2Runs`' `iv` at clock `0` is a `LocEq (K 0)` between the two starts. The bare field atom at `x + 1`
  (support `{x + 1} ⊆ K 0`, the only atom of its kind) then has the same operator in both starts
  (`QULeftMech.op_eq_of_locEq`): `h_{x+1}(ext (QuC e) ω) = h_{x+1}(ω)`. But `x + 1 ∉ QuC e ⊆ box e`,
  where the class sample has field `0`. Contradiction with `h_{x+1}(ω) ≠ 0`.

So `QPLR.T2Loc` is false at such a shell (`not_t2Loc_j0`), and so is QULb's REPAIRED `T2LocR`
(`not_t2LocR_j0`): the mechanism reads only `RowRest` and `iv`, which the repair keeps. The positive
atom's OPERATOR is supported on `{x}`, which does not meet the window: the defect is in `WinClos.clos`,
which asks every atom whose BOOKING meets the window to lie in `K`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RP QPT2Cat QPT2Cover QPRLT2 I1RLDefs

namespace QULg

variable {T : T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ}

/-! ## 1. The bare field atoms of a start -/

/-- The support of the bare field atom `h_i Z_i` of a formal start is `{i}`. -/
theorem aSupp_field (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) (i : Fin L) :
    aSupp (FC.fstartY P n μ ω o L plus) (Sum.inl (Sum.inl i)) = {i} := by
  show (Partition.single L).phys ((Partition.single L).meeting (bareSites (Sum.inl i))) ∪
    bareSites (Sum.inl i) = _
  rw [QULeftMech.single_phys_meeting, Finset.union_self]
  rfl

theorem spinSign_ne_zero (b : Fin 2) : spinSign b ≠ 0 := by
  unfold spinSign; split_ifs <;> norm_num

/-- The bare field atom determines the field. -/
theorem field_eq_of_bareTerm_eq {ω ω' : Disorder} {i : Fin L}
    (h : (bareTerm ω' 0 (Sum.inl i) : Op L) = bareTerm ω 0 (Sum.inl i)) :
    field ω' (i.val : ℤ) = field ω (i.val : ℤ) := by
  have h1 := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  simp only [bareTerm, Matrix.diagonal_apply_eq, zero_add] at h1
  have h2 : field ω' (i.val : ℤ) * spinSign (0 : Fin 2) = field ω (i.val : ℤ) * spinSign (0 : Fin 2) := by
    exact_mod_cast h1
  exact mul_right_cancel₀ (spinSign_ne_zero _) h2

/-- **`LocEq` between two formal starts at a box containing `i` forces equal fields at `i`.** -/
theorem field_eq_of_locEq_start {P P' : Params} {n n' : Birth.Stage.Numerics} {μ μ' : ℤ → Bool}
    {ω ω' : Disorder} {plus plus' : Config L} {K : Finset (Fin L)} (i : Fin L) (hK : i ∈ K)
    (h : QLRun.LocEq K (FC.fstartY P n μ ω 0 L plus) (FC.fstartY P' n' μ' ω' 0 L plus')) :
    field ω' (i.val : ℤ) = field ω (i.val : ℤ) := by
  have hsub : aSupp (FC.fstartY P n μ ω 0 L plus) (Sum.inl (Sum.inl i)) ⊆ K := by
    rw [aSupp_field]
    exact Finset.singleton_subset_iff.2 hK
  exact field_eq_of_bareTerm_eq (QULeftMech.op_eq_of_locEq h (Sum.inl (Sum.inl i)) hsub
    (Sum.inl (Sum.inl i)) (fun k hk => QULeftMech.start_kind_bare (Sum.inl i) k hk))

/-! ## 2. The positive atom at a hard right end meets the last window of the context -/

/-- **At a hard site `x` (`x + 1 < L`) of the start, `x + 1` lies in every box `K` closing a window
that contains `x − 1`** (`WinClos.clos` at the positive atom booked on `buf {x}`). -/
theorem succ_mem_of_winClos {P : Params} (hK : 2 ≤ PX.SB.K P) {n : Birth.Stage.Numerics}
    {μ : ℤ → Bool} {ω : Disorder} {plus : Config L} {x : Fin L} (hx : μ (0 + (x.val : ℤ)) = true)
    (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L) {K Iw : Finset (Fin L)}
    (hIw : (⟨x.val - 1, by omega⟩ : Fin L) ∈ Iw)
    (hW : QPRLV2Row.WinClos K Iw (I1OpStep.strip (FC.fstartY P n μ ω 0 L plus))) :
    (⟨x.val + 1, hxL⟩ : Fin L) ∈ K := by
  obtain ⟨ip, hip⟩ := QULa.exists_posIx (L := L) hK x hx
  have hb := QULa.start_posAtom_book (n := n) (ω := ω) (plus := plus) ip hip
  have hph : (I1OpStep.strip (FC.fstartY P n μ ω 0 L plus)).st.part.phys
      ((I1OpStep.strip (FC.fstartY P n μ ω 0 L plus)).st.atom (Sum.inr ip)).book =
        (PX.SB.buf (Birth.Geometry.Ival.point (x.val : ℤ)) : Finset (Fin L)) :=
    (phys_single (L := L) _).trans hb
  have hsupp : ∀ y : Fin L, y ∈ (PX.SB.buf (Birth.Geometry.Ival.point (x.val : ℤ)) : Finset (Fin L)) →
      y ∈ aSupp (I1OpStep.strip (FC.fstartY P n μ ω 0 L plus)) (Sum.inr ip) := by
    intro y hy
    unfold aSupp
    rw [hph]
    exact Finset.mem_union_left _ hy
  have hm1 : (⟨x.val - 1, by omega⟩ : Fin L) ∈
      (PX.SB.buf (Birth.Geometry.Ival.point (x.val : ℤ)) : Finset (Fin L)) :=
    QULa.mem_buf_point (x := x) (y := ⟨x.val - 1, by omega⟩)
      (by show ((x.val - 1 : ℕ) : ℤ) + 1 ≥ (x.val : ℤ); omega)
      (by show ((x.val - 1 : ℕ) : ℤ) ≤ (x.val : ℤ) + 1; omega)
  have hp1 : (⟨x.val + 1, hxL⟩ : Fin L) ∈
      (PX.SB.buf (Birth.Geometry.Ival.point (x.val : ℤ)) : Finset (Fin L)) :=
    QULa.mem_buf_point (x := x) (y := ⟨x.val + 1, hxL⟩)
      (by show ((x.val + 1 : ℕ) : ℤ) + 1 ≥ (x.val : ℤ); omega)
      (by show ((x.val + 1 : ℕ) : ℤ) ≤ (x.val : ℤ) + 1; omega)
  have hnd : ¬ Disjoint (aSupp (I1OpStep.strip (FC.fstartY P n μ ω 0 L plus)) (Sum.inr ip)) Iw :=
    Finset.not_disjoint_iff.2 ⟨_, hsupp _ hm1, hIw⟩
  exact hW.clos (Sum.inr ip) hnd (hsupp _ hp1)

/-! ## 3. The refutations -/

/-- The field of the class sample is `0` right of `hi e`. -/
theorem field_ext_right {e : CD.Key} {ω : Disorder} {y : ℤ} (hy : CD.hi e < y) :
    field (ext (QuC e) ω) y = 0 := by
  have hS : y ∉ QuC e := by
    intro hm
    have := QuC_subset_box e hm
    simp only [CD.box, Finset.mem_Icc] at this
    omega
  rw [ext_apply]
  simp [field, hS]

/-- **The step-0 contradiction, on a `TwoRuns`-shaped relation**: from `RowRest`'s window closure at the
full start and a clock-0 `LocEq` between the two starts. -/
theorem j0_contra {L : ℕ} {ω : Disorder} {i : (St F γ ω L 0).ord.idx} (hK : 2 ≤ PX.SB.K (F.P γ))
    (c : T2Class) (x : Fin L) (hxe : (x.val : ℤ) = CD.hi (key F γ ω L 0 i))
    (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L)
    (hhard : PX.SB.mask (F.n γ) ω (x.val : ℤ) = true) (hh : field ω ((x.val : ℤ) + 1) ≠ 0)
    {K0 : Finset (Fin L)}
    (hW : QPRLV2Row.WinClos K0 (QPRLV2Row.winSites L ⟨(x.val : ℤ) - 1, (x.val : ℤ) - 1, le_rfl⟩)
      (QPT2RL.fullRun T F γ L ω 0 0).Y)
    (hiv : QLRun.LocEq K0 (Y0F T F γ L ω)
      (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L 0 i)) ω)).P (F.n γ)
        (maskFn (Qu (key F γ ω L 0 i)) c) (ext (QuC (key F γ ω L 0 i)) ω) 0 L (F.plus L))) :
    False := by
  have hx' : PX.SB.mask (F.n γ) ω (0 + (x.val : ℤ)) = true := by simpa using hhard
  have hIw : (⟨x.val - 1, by omega⟩ : Fin L) ∈
      QPRLV2Row.winSites L ⟨(x.val : ℤ) - 1, (x.val : ℤ) - 1, le_rfl⟩ := by
    simp only [QPRLV2Row.winSites, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hmem := succ_mem_of_winClos (P := (wpar T F γ ω).P) hK hx' hx1 hxL hIw hW
  have hf := field_eq_of_locEq_start ⟨x.val + 1, hxL⟩ hmem hiv
  have e : (((⟨x.val + 1, hxL⟩ : Fin L).val : ℕ) : ℤ) = (x.val : ℤ) + 1 := by simp
  rw [e, field_ext_right (by omega)] at hf
  exact hh hf.symm

/-- **`QPLR.T2Loc` is false** at one actual capped shell at step `0` whose key's right end `x = hi e`
(the site right of the context) is hard at `ω`, with `x + 1 < L`, `h_{x+1}(ω) ≠ 0` (prefix depth `≥ 2`). -/
theorem not_t2Loc_j0 (hK : 2 ≤ PX.SB.K (F.P γ)) {L : ℕ} {ω : Disorder}
    {i : (St F γ ω L 0).ord.idx} {t : ShellIx (St F γ ω L 0).aIdx} (hf : CapFail F γ L ω 0 i t)
    (x : Fin L) (hxe : (x.val : ℤ) = CD.hi (key F γ ω L 0 i))
    (hxc : (x.val : ℤ) - 1 = (ctxG (F.Pr γ ω) (F.runAt γ ω L 0).2 (St F γ ω L 0) i).hi)
    (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L)
    (hhard : PX.SB.mask (F.n γ) ω (x.val : ℤ) = true) (hh : field ω ((x.val : ℤ) + 1) ≠ 0) :
    ¬ QPLR.T2Loc T F γ := by
  rintro ⟨K, Km, hr, hw, -⟩
  set e := key F γ ω L 0 i with he
  have hc : LocData F γ L ω 0 e (actClass F γ L ω 0 e) := locData_actClass L ω 0 e
  have hrow : RowOK F γ L ω 0 i ⟨0, ⟨(x.val : ℤ) - 1, (x.val : ℤ) - 1, le_rfl⟩, ∅, ∅⟩ := by
    refine ⟨le_rfl, ?_, hxc.le⟩
    show (ctxG (F.Pr γ ω) (F.runAt γ ω L 0).2 (St F γ ω L 0) i).lo ≤ (x.val : ℤ) - 1
    rw [hxc]
    exact (ctxG (F.Pr γ ω) (F.runAt γ ω L 0).2 (St F γ ω L 0) i).le
  exact j0_contra hK _ x hxe hx1 hxL hhard hh
    (hw.win L ω 0 i t hf _ hc _ hrow).1 ((hr.two L ω 0 i t hf _ hc).iv 0 (Nat.zero_le _))

/-- **QULb's repaired `T2LocR` is false at the same shell** (the repair keeps `RowRest` and `iv`). -/
theorem not_t2LocR_j0 (hK : 2 ≤ PX.SB.K (F.P γ)) {L : ℕ} {ω : Disorder}
    {i : (St F γ ω L 0).ord.idx} {t : ShellIx (St F γ ω L 0).aIdx} (hf : CapFail F γ L ω 0 i t)
    (x : Fin L) (hxe : (x.val : ℤ) = CD.hi (key F γ ω L 0 i))
    (hxc : (x.val : ℤ) - 1 = (ctxG (F.Pr γ ω) (F.runAt γ ω L 0).2 (St F γ ω L 0) i).hi)
    (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L)
    (hhard : PX.SB.mask (F.n γ) ω (x.val : ℤ) = true) (hh : field ω ((x.val : ℤ) + 1) ≠ 0) :
    ¬ QULb.T2LocR T F γ := by
  rintro ⟨K, Km, hr, hw, -⟩
  set e := key F γ ω L 0 i with he
  have hc : LocData F γ L ω 0 e (actClass F γ L ω 0 e) := locData_actClass L ω 0 e
  have hrow : RowOK F γ L ω 0 i ⟨0, ⟨(x.val : ℤ) - 1, (x.val : ℤ) - 1, le_rfl⟩, ∅, ∅⟩ := by
    refine ⟨le_rfl, ?_, hxc.le⟩
    show (ctxG (F.Pr γ ω) (F.runAt γ ω L 0).2 (St F γ ω L 0) i).lo ≤ (x.val : ℤ) - 1
    rw [hxc]
    exact (ctxG (F.Pr γ ω) (F.runAt γ ω L 0).2 (St F γ ω L 0) i).le
  exact j0_contra hK _ x hxe hx1 hxL hhard hh
    (hw.win L ω 0 i t hf _ hc _ hrow).1 ((hr.two L ω 0 i t hf _ hc).iv 0 (Nat.zero_le _))

/-- **QULg's reduced residuals fall with it** (`T2LocLR → QULb.T2LocR`, `T2LocL → T2LocLR`). -/
theorem not_t2LocLR_j0 {C θ0 β' : ℝ} {Kc : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1)
    (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) (hK : 2 ≤ PX.SB.K (F.P γ)) {L : ℕ} {ω : Disorder}
    {i : (St F γ ω L 0).ord.idx} {t : ShellIx (St F γ ω L 0).aIdx} (hf : CapFail F γ L ω 0 i t)
    (x : Fin L) (hxe : (x.val : ℤ) = CD.hi (key F γ ω L 0 i))
    (hxc : (x.val : ℤ) - 1 = (ctxG (F.Pr γ ω) (F.runAt γ ω L 0).2 (St F γ ω L 0) i).hi)
    (hx1 : 1 ≤ x.val) (hxL : x.val + 1 < L)
    (hhard : PX.SB.mask (F.n γ) ω (x.val : ℤ) = true) (hh : field ω ((x.val : ℤ) + 1) ≠ 0) :
    ¬ T2LocLR T F γ ∧ ¬ T2LocL T F γ :=
  ⟨fun hL => not_t2LocR_j0 hK hf x hxe hxc hx1 hxL hhard hh (t2LocR_of_LR h hϑ hτ hfp hL),
    fun hL => not_t2LocR_j0 hK hf x hxe hxc hx1 hxL hhard hh
      (t2LocR_of_LR h hϑ hτ hfp (T2LocLR.of hL))⟩

end QULg
