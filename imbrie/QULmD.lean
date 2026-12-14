import imbrie.QULmRun
import imbrie.QULdR
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPConstExRule
import imbrie.QXFinal3

/-! # QULmD · QULd's family route on positive volume (worker QULm)

Round of 2026-12-07 20:00 (extra worker), item 3. Log: `QU_LM_log.md`.

QULd's `QULdR.Remaining3LDR` converts into `QULb.Remaining3LSR`, which QULc refuted at `L = 0`
(`QULcL0.remaining3LSR_false`), so it is unsatisfiable. Here its Type I fields on positive volume, at
the same explicit families `QULd.KT r0 p (QUGSep.gk F.par)`, `QULd.KmT …`:

* `T1RunsDRp` (`QULd.T1RunsDR` under `0 < L`; `iv` asked only at clocks `k ≥ 1`: clock `0` is QULc's
  start values, `iv0_DRp`), **`T1RunsDRp.toT1RunsWRp`**;
* `PrinRestDp` (`QULd.PrinRestD` under `0 < L`), `PrinRestDp.toPrinRestD`
  (`PrinRestD` is TRUE at `L = 0`), `PassAtT1p`, `T1RunsDRp.passAt`, **`prinRest_of_passp`**;
* `GateRestDp` (`QULd.GateRestD.bvol` under `0 < L`; at `L = 0` `bvol` can fail:
  `QULmL0.not_gateRestD_of_birth_L0`), `gateRest_ofp`;
* `t1LocWRp_of`, `t1LocWRp_F3`; **`Remaining3LDRp`** (= `QULd.Remaining3LDR` with `t1runs`, `prin`,
  `gate` the positive-volume fields), `Remaining3LDRp.toRemaining3LSRp`,
  **`qaStatement_of_remaining3LDRp`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS PX.RP QPRun

namespace QULm

open QLRun QPT1Def QPT1Price QPRLT1

/-! ## 1. The run fields at the families -/

/-- **`QULd.T1RunsDR` on positive volume**; `iv` at clocks `1 ≤ k ≤ j + 1` only (clock `0` is the
start values, proved: `iv0_DRp`). -/
structure T1RunsDRp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (r0 : ℕ) (p : ℕ → ℕ) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (QULd.KT r0 p (QUGSep.gk F.par) L e j) (QULd.KmT r0 p (QUGSep.gk F.par) L e j) k
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (QULd.KT r0 p (QUGSep.gk F.par) L e j) (QULd.KmT r0 p (QUGSep.gk F.par) L e j) k
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k ≤ j + 1, 0 < k →
    LocEq (QULd.KT r0 p (QUGSep.gk F.par) L e j k)
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    LocEq (QULd.KmT r0 p (QUGSep.gk F.par) L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {r0 : ℕ} {p : ℕ → ℕ}

/-- **The clock-0 clause of `iv` at the families is PROVED** for `L ≥ 1` (QULc's start values,
`QULcH0.iv0_T1`; `KT · · · 0` is the inner box of depth `r0` of `resBox e`). -/
theorem iv0_DRp {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) (hL : 0 < L) :
    LocEq (QULd.KT r0 p (QUGSep.gk F.par) L e j 0)
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H 0)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) 0) :=
  QULcH0.iv0_T1 hW hL (fun _ hx => QULd.famK_mem (resBox e) r0 p _ hx)

/-- **`T1RunsDRp` gives `T1RunsWRp` at the families** (nesting from `QULdBox`, `margin` from
`QULd.marginT1`, clock-0 `iv` from QULc). -/
theorem T1RunsDRp.toT1RunsWRp (h : T1RunsDRp F par' γ r0 p) :
    T1RunsWRp F par' γ (QULd.KT r0 p (QUGSep.gk F.par)) (QULd.KmT r0 p (QUGSep.gk F.par)) :=
  T1RunsWRp.ofStart
    (fun L e r ω H μ j hW hL => ⟨QULd.famKm_sub (resBox e) r0 p _, QULd.famK_succ_sub (resBox e) r0 p _,
      h.w L e r ω H μ j hW hL⟩)
    (fun L e r ω H μ j hW hL => ⟨QULd.famKm_sub (resBox e) r0 p _, QULd.famK_succ_sub (resBox e) r0 p _,
      h.l L e r ω H μ j hW hL⟩)
    (fun _ e _ _ hx => QULd.famK_mem (resBox e) r0 p _ hx)
    h.iv h.mid
    (fun L e r ω H μ j hW _ => QULd.marginT1 F par' γ r0 p L e r ω H μ j hW)

/-! ## 2. `PrinRest` at the families -/

/-- **`QULd.PrinRestD` on positive volume.** -/
structure PrinRestDp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (D0 : ℕ) : Prop where
  diam0 : ∀ L e r ω H μ, RowWit F par' γ L e r ω H μ 0 → 0 < L →
    QLPass.AllDiam D0 (runT F par' γ L ω μ H 0).Y ∧
      QLPass.AllDiam D0 (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) 0).Y
  selFin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    (Weak.selSet (F.Pr γ (QPLR.wL e ω))
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st).Finite
  ctx : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      PP.preimage (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k) =
        PP.preimage (runT F par' γ L ω μ H j).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k)

/-- **`QULd.PrinRestD` is TRUE at `L = 0`** (no atom has a site, no ordinary record): `PrinRestDp`
gives the full structure. -/
theorem PrinRestDp.toPrinRestD {D0 : ℕ} (h : PrinRestDp F par' γ D0) : QULd.PrinRestD F par' γ D0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro L e r ω H μ hW
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact ⟨fun _ x _ => x.elim0, fun _ x _ => x.elim0⟩
    · exact h.diam0 L e r ω H μ hW hL
  · intro L e r ω H μ j hW
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact Set.finite_empty.subset (fun i _ => (QULcL0.ord_empty_L0 _).elim i)
    · exact h.selFin L e r ω H μ j hW hL
  · intro L e n r ω H μ j hW i hi
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact (QULcL0.ord_empty_L0 _).elim i
    · exact h.ctx L e n r ω H μ j hW hL i hi

/-- **`QULd.PassAtT1` on positive volume.** -/
def PassAtT1p (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop :=
  ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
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

theorem T1RunsDRp.passAt (h : T1RunsDRp F par' γ r0 p) :
    PassAtT1p F par' γ (QULd.KT r0 p (QUGSep.gk F.par)) (QULd.KmT r0 p (QUGSep.gk F.par)) :=
  fun L e r ω H μ j hW hL => ⟨(h.w L e r ω H μ j hW hL j (Nat.lt_succ_self j)).pass,
    (h.l L e r ω H μ j hW hL j (Nat.lt_succ_self j)).pass⟩

/-- **`PrinRestp` at the families** from `PassAtT1p`, `PrinRestDp` and QULd's numeric conditions
(`QULd.prinRest_of_pass` on positive volume). -/
theorem prinRest_of_passp {D0 : ℕ} (hsch : ∀ m, (F.P γ).a m = F.par.a m)
    (hT : PassAtT1p F par' γ (QULd.KT r0 p (QUGSep.gk F.par)) (QULd.KmT r0 p (QUGSep.gk F.par)))
    (hP : ∀ j, QULd.dK r0 p (QUGSep.gk F.par) j ≤
      reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hN : ∀ j, 1 ≤ j → QULd.dKm r0 p (QUGSep.gk F.par) j ≤
      reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hD0 : r0 + D0 ≤ reach F.bp (F.P γ) 1 + 1 + 12 * (F.P γ).a 1)
    (R : PrinRestDp F par' γ D0) :
    PrinRestp F par' γ (fun L e j => QULd.KT r0 p (QUGSep.gk F.par) L e j j) := by
  refine ⟨?_, ?_, ?_, R.selFin, R.ctx⟩
  · intro L e j x hx
    exact QULd.famK_mem (resBox e) r0 p _ hx
  · intro L e n r ω H μ j hW hL i hi
    have hc := (hT L e r ω H μ j hW hL).1
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact QULd.prin_book_inner hi (hP j) (hc.nearC.book.anchor i)
      · exact QULd.prin_book_inner hi (hP j) hy
    · intro a ha
      rw [QURLNear.mem_near_iff] at ha
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · intro x hx
        obtain ⟨y, hy⟩ := ha
        rw [Finset.mem_inter] at hy
        obtain ⟨hx1, hx2⟩ := QULd.near_of_diam (R.diam0 L e r ω H μ hW hL).1 hy.1 hx
        obtain ⟨hy1, hy2⟩ := QPKeys.ivOf_mem hy.2
        exact QULd.prin_inner (m := D0) hi (by simpa [QULd.dK] using hD0) (by omega) (by omega)
      · have hS : (runT F par' γ L ω μ H j).Y.st.part.phys
            ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book ⊆
              QULd.KmT r0 p (QUGSep.gk F.par) L e j j :=
          fun y hy => QULd.prin_book_inner hi (hN j hj) hy
        exact QULd.supp_sub_of_clos hS hc.val.clos ha
    · intro a _
      exact QLPass.supp_mono (hc.val.asup a) Finset.subset_union_left
  · intro L e n r ω H μ j hW hL i hi
    have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
    rw [hJ]
    intro i' hb a ha
    rw [QURLNear.mem_near_iff, hb] at ha
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · intro x hx
      obtain ⟨y, hy⟩ := ha
      rw [Finset.mem_inter] at hy
      obtain ⟨hx1, hx2⟩ := QULd.near_of_diam (R.diam0 L e r ω H μ hW hL).2 hy.1 hx
      obtain ⟨hy1, hy2⟩ := QPKeys.ivOf_mem hy.2
      exact QULd.prin_inner (m := D0) hi (by simpa [QULd.dK] using hD0) (by omega) (by omega)
    · have hc := (hT L e r ω H μ j hW hL).2
      have hS : (runT F par' γ L ω μ H j).Y.st.part.phys
          ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book ⊆
            QULd.KmT r0 p (QUGSep.gk F.par) L e j j :=
        fun y hy => QULd.prin_book_inner hi (hN j hj) hy
      exact QULd.supp_sub_of_clos hS hc.val.clos ha

/-! ## 3. `GateRest` at the families -/

/-- **`QULd.GateRestD` on positive volume.** -/
structure GateRestDp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  bvol : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e → (clip L β.B).Nonempty

/-- **`GateRestp` at `KmT`** from QULd's numeric condition `hB` (`QULd.gateRest_of` on positive
volume). -/
theorem gateRest_ofp
    (hB : ∀ k, QULd.dKm r0 p (QUGSep.gk F.par) k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3))
    (G : GateRestDp F par' γ) : GateRestp F par' γ (QULd.KmT r0 p (QUGSep.gk F.par)) :=
  ⟨fun L e r ω H μ j hW hL β hβ hbox => ⟨G.bvol L e r ω H μ j hW hL β hβ hbox,
    (QULd.clip_inner_of_boxS hbox).trans (QULd.inner_anti (hB β.k))⟩⟩

/-! ## 4. `T1LocWRp` from the families, at `F3`, and the assembly -/

/-- **`T1LocWRp` from the families** (`QULd.t1LocWR_of` on positive volume). -/
theorem t1LocWRp_of {D0 : ℕ} (hsch : ∀ m, (F.P γ).a m = F.par.a m)
    (hP : ∀ j, QULd.dK r0 p (QUGSep.gk F.par) j ≤
      reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hN : ∀ j, 1 ≤ j → QULd.dKm r0 p (QUGSep.gk F.par) j ≤
      reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hD0 : r0 + D0 ≤ reach F.bp (F.P γ) 1 + 1 + 12 * (F.P γ).a 1)
    (hB : ∀ k, QULd.dKm r0 p (QUGSep.gk F.par) k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3))
    (hT : T1RunsDRp F par' γ r0 p) (R : PrinRestDp F par' γ D0) (G : GateRestDp F par' γ) :
    T1LocWRp F par' γ :=
  ⟨QULd.KT r0 p (QUGSep.gk F.par), QULd.KmT r0 p (QUGSep.gk F.par), hT.toT1RunsWRp,
    prinRest_of_passp hsch hT.passAt hP hN hD0 R, gateRest_ofp hB G⟩

section Fin
open QPConstEx QXFinal3

theorem t1LocWRp_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 D0 : ℕ} (hcp : cp ≤ 4000)
    (hr0 : r0 + D0 ≤ 481) (hT : T1RunsDRp (F3 P q) q.par1 γ r0 (QULd.pF cp))
    (R : PrinRestDp (F3 P q) q.par1 γ D0) (G : GateRestDp (F3 P q) q.par1 γ) :
    T1LocWRp (F3 P q) q.par1 γ :=
  t1LocWRp_of (fun _ => rfl) (QULd.hP_F3 P.densityBound (epsOf γ) hcp (by omega))
    (QULd.hN_F3 P.densityBound (epsOf γ) hcp (by omega)) (QULd.hD0_F3 P.densityBound (epsOf γ) hr0)
    (QULd.hB_F3 P.densityBound (epsOf γ) hcp (by omega)) hT R G

/-- **`QULd.Remaining3LDR` with the Type I fields on positive volume** (`t1runs : T1RunsDRp`,
`prin : PrinRestDp`, `gate : GateRestDp`; Type II unchanged). -/
structure Remaining3LDRp (P : DisorderLaw) (q : Par) (cp r0 D0 : ℕ) : Prop where
  hcp : cp ≤ 4000
  hr0 : r0 + D0 ≤ 481
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1
  t1runs : ∀ γ, (F3 P q).InRange γ → T1RunsDRp (F3 P q) q.par1 γ r0 (QULd.pF cp)
  prin : ∀ γ, (F3 P q).InRange γ → PrinRestDp (F3 P q) q.par1 γ D0
  gate : ∀ γ, (F3 P q).InRange γ → GateRestDp (F3 P q) q.par1 γ
  t2runs : ∀ γ, (F3 P q).InRange γ → QULd.T2RunsDR (T3 P q) (F3 P q) γ r0 (QULd.pF cp)
  row : ∀ γ, (F3 P q).InRange γ →
    QULd.RowRestD (T3 P q) (F3 P q) γ (QULd.pF cp) (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
  test : ∀ γ, (F3 P q).InRange γ → QULd.TestRestD (T3 P q) (F3 P q) γ

theorem Remaining3LDRp.toRemaining3LSRp {P : DisorderLaw} {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LDRp P q cp r0 D0) : Remaining3LSRp P q :=
  ⟨h.S_pos, h.bx,
    fun γ hγ => QULd.t2LocGR_F3 P q γ h.hcp (by have := h.hr0; omega) (h.t2runs γ hγ) (h.row γ hγ)
      (h.test γ hγ),
    h.iso,
    fun γ hγ => t1LocWRp_F3 P q γ h.hcp h.hr0 (h.t1runs γ hγ) (h.prin γ hγ) (h.gate γ hγ),
    h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LDRp`** (QULb's repaired route, QULd's families, positive
volume). -/
theorem qaStatement_of_remaining3LDRp (P : DisorderLaw) {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LDRp P q cp r0 D0) : ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3LSRp P h.toRemaining3LSRp

end Fin

end QULm
