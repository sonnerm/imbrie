import imbrie.QULdBox
import imbrie.QUGSepF3
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QURLNear

/-! # QULdT1 · the Type I box families: `margin`, `PrinRest`, `GateRest` (worker QULd)

Round of 2026-12-07 19:00, Item 3, row `QULd`. Log: `QU_LD_log.md`.

The families of `QUGSep.T1LocW` (hence `QPLR.T1Loc`), for a start depth `r0` and pass increments `p`:
`KT r0 p g L e j k = inner L (resBox e) (dK r0 p g k)`, `KmT … = inner L (resBox e) (dKm r0 p g k)`
(Λ-relative inner boxes of the row's box `Q = resBox e`, `QULdBox`), with `g = QUGSep.gk F.par`.

* `marginT1`: the field `margin` of `QUGSep.T1RunsW`/`T1RunsG` holds for these families, for every
  family `F` (no numeric condition).
* `T1RunsD`: `QUGSep.T1RunsW` at these families without `margin`; `T1RunsD.toT1RunsW`.
* `prinRest_of`: `QPLR.PrinRest` at `K · · j j` from `T1RunsD` (the anchor from `NearOK.book`, the
  near atoms from `ValSt.clos` and `ValSt.asup` of clock `j` on both runs), the numeric conditions
  `hP` (the booking inside `K j`), `hN` (the booking inside `Km j` for `j ≥ 1`), `hD0` (clock `0`), and
  `PrinRestD` (the diameter `D0` of the atoms of the two starts, and EXB's `selFin`, `ctx`).
* `gateRest_of`: `QPLR.GateRest` at `KmT` from the numeric condition `hB` (the guard of a birth whose
  box lies in `Q` lies in `Km` at its clock) and `GateRestD` (`B` meets the volume).
* `t1LocW_of`: `QUGSep.T1LocW` from the three structures and the numeric conditions. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULd

open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QPT1Price QPRLT1

/-! ## 1. The families and the `margin` field -/

/-- **The Type I family `K`** (it does not depend on the witness clock `j`). -/
def KT (r0 : ℕ) (p g : ℕ → ℕ) : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L) :=
  fun L e _ k => famK L (resBox e) r0 p g k

/-- **The Type I family `Km`.** -/
def KmT (r0 : ℕ) (p g : ℕ → ℕ) : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L) :=
  fun L e _ k => famKm L (resBox e) r0 p g k

/-- **The field `margin` of `QUGSep.T1RunsW` (and `T1RunsG`) holds for the families**, for every `F`. -/
theorem marginT1 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (r0 : ℕ) (p : ℕ → ℕ) :
    ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
      QUGSep.Margin (KT r0 p (QUGSep.gk F.par) L e j (k + 1)) (KmT r0 p (QUGSep.gk F.par) L e j k)
        (QUGSep.gk F.par k) :=
  fun _ e _ _ _ _ _ _ k _ => margin_fam (resBox e) r0 p (QUGSep.gk F.par) k

/-- `Km k` lies in `clip L (Qiv e)` (RLV's `hKQ` in `QPLR.formal_of_rlv`, `QPRLV2.runVal2`). -/
theorem KmT_sub_clip (r0 : ℕ) (p g : ℕ → ℕ) (L : ℕ) (e : CD.Key) (j k : ℕ) :
    KmT r0 p g L e j k ⊆ RS.clip L (Qiv e) :=
  inner_sub_clip (fun z hz => by
    simp only [resBox, Finset.mem_Icc] at hz
    simp only [Qiv]
    omega) _

/-- **`QUGSep.T1RunsW` at the families, without the box fields**: per clock `k ≤ j` the clock
hypotheses of both completed runs (`CClockF`, `CClockG`; the nesting `mK`, `Km1` of `CRunCF`/`CRunCG`
and the `margin` are proved for the families), and RLV's `iv`, `mid`. -/
structure T1RunsD (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (r0 : ℕ) (p : ℕ → ℕ) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    QUGSep.CClockF par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (KT r0 p (QUGSep.gk F.par) L e j) (KmT r0 p (QUGSep.gk F.par) L e j) k
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    QUGSep.CClockG par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (KT r0 p (QUGSep.gk F.par) L e j) (KmT r0 p (QUGSep.gk F.par) L e j) k
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
    QLRun.LocEq (KT r0 p (QUGSep.gk F.par) L e j k)
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    QLRun.LocEq (KmT r0 p (QUGSep.gk F.par) L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))

theorem T1RunsD.toT1RunsW {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {r0 : ℕ} {p : ℕ → ℕ}
    (h : T1RunsD F par' γ r0 p) :
    QUGSep.T1RunsW F par' γ (KT r0 p (QUGSep.gk F.par)) (KmT r0 p (QUGSep.gk F.par)) :=
  ⟨fun L e r ω H μ j hW => ⟨famKm_sub (resBox e) r0 p _, famK_succ_sub (resBox e) r0 p _,
      h.w L e r ω H μ j hW⟩,
    fun L e r ω H μ j hW => ⟨famKm_sub (resBox e) r0 p _, famK_succ_sub (resBox e) r0 p _,
      h.l L e r ω H μ j hW⟩,
    h.iv, h.mid, marginT1 F par' γ r0 p⟩

/-! ## 2. `PrinRest` -/

theorem reach_Pr (F : RuleFam) (γ : ℝ) (ω : Disorder) (k : ℕ) :
    reach F.bp (F.Pr γ ω) k = reach F.bp (F.P γ) k := rfl

theorem a_Pr (F : RuleFam) (γ : ℝ) (ω : Disorder) (k : ℕ) : (F.Pr γ ω).a k = (F.P γ).a k := rfl

/-- **The principal of a row witness sits deep in the row's box**: a site within `m` of the span of
its booking lies in the inner box of `resBox e` of depth `d` once
`d + m ≤ reach_{j+1} + 1 + 12 a_{j+1}` (PX clock `j + 1`). -/
theorem prin_inner {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {ω : Disorder} {μ : ℤ → Bool} {H : I1Hist.Hist} {j : ℕ}
    {i : (runT F par' γ L ω μ H j).Y.st.ord.idx}
    (hi : IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i)
    {d m : ℕ} (hd : d + m ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1)) {y : Fin L}
    (h1 : (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys
      ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book)).lo ≤ (y.val : ℤ) + m)
    (h2 : (y.val : ℤ) ≤ (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys
      ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book)).hi + m) :
    y ∈ inner L (resBox e) d := by
  have hk := QPRLBox.clock_runT F par' γ L ω μ H j
  refine book_inner (bp := F.bp) (P := F.Pr γ ω) (R := (runT F par' γ L ω μ H j).F)
    (X := (runT F par' γ L ω μ H j).Y.st) (i := i) ?_ ?_ h1 h2
  · rw [hi.2.2.1, hi.2.2.2]
    exact subset_rfl
  · rw [hk, reach_Pr, a_Pr]
    exact hd

/-- A site of the booking of the principal. -/
theorem prin_book_inner {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {ω : Disorder} {μ : ℤ → Bool} {H : I1Hist.Hist} {j : ℕ}
    {i : (runT F par' γ L ω μ H j).Y.st.ord.idx}
    (hi : IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i)
    {d : ℕ} (hd : d ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1)) {y : Fin L}
    (hy : y ∈ (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book) :
    y ∈ inner L (resBox e) d := by
  obtain ⟨h1, h2⟩ := QPKeys.ivOf_mem hy
  exact prin_inner (m := 0) hi (by simpa using hd) (by simpa using h1) (by simpa using h2)

/-- **The atoms whose booking meets a set inside `Km` lie in `K`** (`ValSt.clos`). -/
theorem supp_sub_of_clos {L : ℕ} {Y : GState L} {S K Km : Finset (Fin L)} (hS : S ⊆ Km)
    (hc : QLShell.AllClos Km K Y) {a : Y.st.aIdx}
    (ha : (Y.st.part.phys (Y.st.atom a).book ∩ S).Nonempty) : I1RLDefs.aSupp Y a ⊆ K := by
  obtain ⟨y, hy⟩ := ha
  rw [Finset.mem_inter] at hy
  exact hc a ⟨y, Finset.mem_inter.2 ⟨hy.1, hS hy.2⟩⟩

/-- **An atom of diameter `≤ D` whose booking meets a set `S` lies within `D` of `S`.** -/
theorem near_of_diam {L : ℕ} {Y : GState L} {D : ℕ} (hd : QLPass.AllDiam D Y) {a : Y.st.aIdx}
    {y : Fin L} (hy : y ∈ Y.st.part.phys (Y.st.atom a).book) {x : Fin L} (hx : x ∈ I1RLDefs.aSupp Y a) :
    x.val ≤ y.val + D ∧ y.val ≤ x.val + D := by
  have hy' : y ∈ I1RLDefs.aSupp Y a := Finset.mem_union_left _ hy
  exact ⟨hd a y hy' x hx, hd a x hx y hy'⟩

/-- **The non-box part of `QPLR.PrinRest`**, and the diameter of the atoms of the two runs at clock `0`
(`D0`; at clock `0` the reach is `0`, so the near atoms must fit in the `12 a_1` collar of the
context: the generic bound `s.c·a_1` is too large there). `selFin`, `ctx` verbatim from `PrinRest`. -/
structure PrinRestD (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (D0 : ℕ) : Prop where
  diam0 : ∀ L e r ω H μ, RowWit F par' γ L e r ω H μ 0 →
    QLPass.AllDiam D0 (runT F par' γ L ω μ H 0).Y ∧
      QLPass.AllDiam D0 (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) 0).Y
  selFin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    (Weak.selSet (F.Pr γ (QPLR.wL e ω))
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st).Finite
  ctx : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      PP.preimage (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k) =
        PP.preimage (runT F par' γ L ω μ H j).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k)

/-- **The pass of the witness clock `j` on both runs of a row witness** (`QPLR.PassC` at `K j`, `Km j`):
the only part of the clock hypotheses that `PrinRest` reads (`NearOK.book` for the anchor, `ValSt.clos`
and `ValSt.asup` for the near atoms). Both `T1RunsD` and QULb's repaired `T1RunsWR` give it. -/
def PassAtT1 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    QPLR.PassC par' (WT F par' γ ω) (K L e j j) (Km L e j j)
        (FC.wRunC par' (WT F par' γ ω) (F.D L) ω 0
          (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H j)
        (QPLR.fZ (WT F par' γ ω) (F.D L) (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
          I1Geom.reg0 H j) ∧
      QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K L e j j) (Km L e j j)
        (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1) j)
        (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1) j)

theorem T1RunsD.passAt {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {r0 : ℕ} {p : ℕ → ℕ}
    (h : T1RunsD F par' γ r0 p) :
    PassAtT1 F par' γ (KT r0 p (QUGSep.gk F.par)) (KmT r0 p (QUGSep.gk F.par)) :=
  fun L e r ω H μ j hW => ⟨(h.w L e r ω H μ j hW j (Nat.lt_succ_self j)).pass,
    (h.l L e r ω H μ j hW j (Nat.lt_succ_self j)).pass⟩

/-- **`QPLR.PrinRest` at the families**, from the pass of clock `j` (`PassAtT1`), `PrinRestD` and three
numeric conditions: `hP` (the depth of `K j` is at most the depth `reach_{j+1} + 1 + 12 a_{j+1}` of
the principal's booking), `hN` (for `j ≥ 1` the same for `Km j`: then the near atoms of both
principals lie in `K j` by `ValSt.clos`), `hD0` (clock `0`: depth of `K 0` plus the diameter `D0` of
the start atoms within `reach_1 + 1 + 12 a_1`). -/
theorem prinRest_of_pass {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {r0 : ℕ} {p : ℕ → ℕ} {D0 : ℕ}
    (hsch : ∀ m, (F.P γ).a m = F.par.a m)
    (hT : PassAtT1 F par' γ (KT r0 p (QUGSep.gk F.par)) (KmT r0 p (QUGSep.gk F.par)))
    (hP : ∀ j, dK r0 p (QUGSep.gk F.par) j ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hN : ∀ j, 1 ≤ j →
      dKm r0 p (QUGSep.gk F.par) j ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hD0 : r0 + D0 ≤ reach F.bp (F.P γ) 1 + 1 + 12 * (F.P γ).a 1)
    (R : PrinRestD F par' γ D0) :
    QPLR.PrinRest F par' γ (fun L e j => KT r0 p (QUGSep.gk F.par) L e j j) := by
  refine ⟨?_, ?_, ?_, R.selFin, R.ctx⟩
  · -- `sub`
    intro L e j x hx
    exact famK_mem (resBox e) r0 p _ hx
  · -- `prinW`
    intro L e n r ω H μ j hW i hi
    have hc := (hT L e r ω H μ j hW).1
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact prin_book_inner hi (hP j) (hc.nearC.book.anchor i)
      · exact prin_book_inner hi (hP j) hy
    · intro a ha
      rw [QURLNear.mem_near_iff] at ha
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · -- clock `0`: the diameter of the start atoms
        intro x hx
        obtain ⟨y, hy⟩ := ha
        rw [Finset.mem_inter] at hy
        obtain ⟨hx1, hx2⟩ := near_of_diam (R.diam0 L e r ω H μ hW).1 hy.1 hx
        obtain ⟨hy1, hy2⟩ := QPKeys.ivOf_mem hy.2
        exact prin_inner (m := D0) hi (by simpa [dK] using hD0) (by omega) (by omega)
      · -- clock `j ≥ 1`: `ValSt.clos`
        have hS : (runT F par' γ L ω μ H j).Y.st.part.phys
            ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book ⊆ KmT r0 p (QUGSep.gk F.par) L e j j :=
          fun y hy => prin_book_inner hi (hN j hj) hy
        exact supp_sub_of_clos hS hc.val.clos ha
    · intro a _
      exact QLPass.supp_mono (hc.val.asup a) Finset.subset_union_left
  · -- `nearL`
    intro L e n r ω H μ j hW i hi
    have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
    rw [hJ]
    intro i' hb a ha
    rw [QURLNear.mem_near_iff, hb] at ha
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · intro x hx
      obtain ⟨y, hy⟩ := ha
      rw [Finset.mem_inter] at hy
      obtain ⟨hx1, hx2⟩ := near_of_diam (R.diam0 L e r ω H μ hW).2 hy.1 hx
      obtain ⟨hy1, hy2⟩ := QPKeys.ivOf_mem hy.2
      exact prin_inner (m := D0) hi (by simpa [dK] using hD0) (by omega) (by omega)
    · have hc := (hT L e r ω H μ j hW).2
      have hS : (runT F par' γ L ω μ H j).Y.st.part.phys
          ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book ⊆ KmT r0 p (QUGSep.gk F.par) L e j j :=
        fun y hy => prin_book_inner hi (hN j hj) hy
      exact supp_sub_of_clos hS hc.val.clos ha

/-- **`QPLR.PrinRest` at the families from `T1RunsD`** (`prinRest_of_pass` with `T1RunsD.passAt`). -/
theorem prinRest_of {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {r0 : ℕ} {p : ℕ → ℕ} {D0 : ℕ}
    (hsch : ∀ m, (F.P γ).a m = F.par.a m) (hT : T1RunsD F par' γ r0 p)
    (hP : ∀ j, dK r0 p (QUGSep.gk F.par) j ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hN : ∀ j, 1 ≤ j →
      dKm r0 p (QUGSep.gk F.par) j ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hD0 : r0 + D0 ≤ reach F.bp (F.P γ) 1 + 1 + 12 * (F.P γ).a 1)
    (R : PrinRestD F par' γ D0) :
    QPLR.PrinRest F par' γ (fun L e j => KT r0 p (QUGSep.gk F.par) L e j j) :=
  prinRest_of_pass hsch hT.passAt hP hN hD0 R

/-! ## 3. `GateRest` -/

/-- **The non-box part of `QPLR.GateRest`**: a recorded birth whose box lies in `Q` has `B` meeting
the volume. -/
structure GateRestD (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  bvol : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
    (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e → (clip L β.B).Nonempty

/-- **`QPLR.GateRest` at the family `KmT`** from the numeric condition `hB` (the depth of `Km k` is at
most the padding `K_cmp a_{k+1} + reach_{k+1} + C_inv a_{k+1} + 3` of the box of a birth of clock `k`). -/
theorem gateRest_of {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {r0 : ℕ} {p : ℕ → ℕ}
    (hB : ∀ k, dKm r0 p (QUGSep.gk F.par) k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3))
    (G : GateRestD F par' γ) : QPLR.GateRest F par' γ (KmT r0 p (QUGSep.gk F.par)) := by
  refine ⟨fun L e r ω H μ j hW β hβ hbox => ⟨G.bvol L e r ω H μ j hW β hβ hbox, ?_⟩⟩
  exact (clip_inner_of_boxS hbox).trans (inner_anti (hB β.k))

/-! ## 4. `T1LocW` -/

/-- **`QUGSep.T1LocW` from the families**: `T1RunsD`, `PrinRestD`, `GateRestD` and the numeric
conditions `hP`, `hN`, `hD0`, `hB`. -/
theorem t1LocW_of {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {r0 : ℕ} {p : ℕ → ℕ} {D0 : ℕ}
    (hsch : ∀ m, (F.P γ).a m = F.par.a m)
    (hP : ∀ j, dK r0 p (QUGSep.gk F.par) j ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hN : ∀ j, 1 ≤ j →
      dKm r0 p (QUGSep.gk F.par) j ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hD0 : r0 + D0 ≤ reach F.bp (F.P γ) 1 + 1 + 12 * (F.P γ).a 1)
    (hB : ∀ k, dKm r0 p (QUGSep.gk F.par) k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3))
    (hT : T1RunsD F par' γ r0 p) (R : PrinRestD F par' γ D0) (G : GateRestD F par' γ) :
    QUGSep.T1LocW F par' γ :=
  ⟨KT r0 p (QUGSep.gk F.par), KmT r0 p (QUGSep.gk F.par), hT.toT1RunsW,
    prinRest_of hsch hT hP hN hD0 R, gateRest_of hB G⟩

end QULd
