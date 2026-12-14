import imbrie.QULmD
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3
import imbrie.QPConstExRule

/-! # QULmGhost · `gate` without `bvol`: ghost births handled in the consumer (worker QULm)

Round of 2026-12-07 20:00 (extra worker), item 3. Log: `QU_LM_log.md`.

`QPLR.GateRest` (and QULd's `GateRestD.bvol`, `QULm.GateRestp`, `GateRestDp`) asks, at every recorded
birth whose box lies in `resBox e`, that `B` meets the volume. That is false at `L = 0`
(`QULmL0.not_gateRest_of_birth_L0`) and, by QULj's witness (`QULjGate`, `L = 1`, key sticking out of
`Λ`), also on positive volume: `GF.AdmC` admits GHOST births (`clip L B = ∅`), because the clipped box
`Ival.clip` of a birth outside `Λ` still has a site. The consumer `gate` (`GateLocT1.lam`) does NOT
need `bvol`: at a ghost birth no atom is assigned (`QULmL0.not_asgAtom_ghost`), and no pending record
with a nonempty origin interval (`not_asgPend_ghost`), so under (P2)'s nonemptiness of origins the
birth matrix is `0` on both runs (`QULmL0.birthOp_ghost`) and the two spectra agree.

* `GateMarginp` (the guard margin of `GateRestp`, asked only at births meeting the volume);
  at QULd's families it is PROVED from the numeric condition `hB` alone (`gateMargin_KmT`, no `bvol`);
* `GhostP2` (at ghost births, nonempty origin intervals of the pending records of both post-pass
  states: `PW.P2.ival`), and **`ghostP2_of_runs`: it is PROVED from `T1RunsWRp`** (the field `interC`
  of every clock of `w` and `l` is `InterOK`, whose first half is (P2) of exactly these states);
* `gateLocT1_ofG` (`GateLocT1` from `T1RunsWRp`, `GateMarginp`, `GhostP2`), **`gateLocT1_ofM`**
  (`GateLocT1` from `T1RunsWRp` and `GateMarginp` alone);
* `T1LocWRg` (`T1LocWRp` with `GateMarginp`), `Remaining3LSRg` (`Remaining3LSRp` with `T1LocWRg`),
  **`qaStatement_of_remaining3LSRg`**; `Remaining3LDRg` (`Remaining3LDRp` WITHOUT the field `gate`: at
  QULd's families the margin is proved from `hB`), **`qaStatement_of_remaining3LDRg`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS PX.RP QPRun

namespace QULm

open QPT1Def QPT1Price QPRLT1

/-! ## 1. The two clauses that replace `GateRest` -/

/-- **The guard margin of `GateRest`, at births meeting the volume** (positive volume). -/
structure GateMarginp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  loc : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
        (clip L β.B).Nonempty → clip L β.S ⊆ Km L e j β.k

/-- **Ghost births (`clip L B = ∅`) on positive volume: the pending records of both post-pass states
have nonempty origin intervals** (the nonemptiness half of (P2), `PW.P2.ival`, which upstream carries
along `wRunC` in `GF.RunM.rosterZ`). Not vacuous: it is asked at every ghost birth of a row witness
(QULj's `rowWit_J` has one), and a pending record with an empty origin interval violates it. -/
def GhostP2 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e → ¬ (clip L β.B).Nonempty →
        (∀ q, ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k)).ori q).I.Nonempty) ∧
        (∀ q, ((FC.wPassC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω)))
          (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)).ori q).I.Nonempty)

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
  {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}

/-- **`GhostP2` is PROVED from `T1RunsWRp`**: a recorded birth of the restricted history has clock
`β.k < j + 1`, and the field `interC` of the clock `β.k` of `w` (witness) and of `l` (local) is
`I1RLRun.InterOK` of exactly the two post-pass states, whose first half is (P2). -/
theorem ghostP2_of_runs (h : T1RunsWRp F par' γ K Km) : GhostP2 F par' γ := by
  intro L e r ω H μ j hW hL β hβ _ _
  have hk : β.k < j + 1 := by simpa using (List.mem_filter.1 hβ).2
  exact ⟨fun q => (((h.w L e r ω H μ j hW hL).clock β.k hk).interC.1.ival q).2,
    fun q => (((h.l L e r ω H μ j hW hL).clock β.k hk).interC.1.ival q).2⟩

/-! ## 2. `gate` from the margin and `GhostP2` -/

/-- **`GateLocT1` without `bvol`**: at `L = 0` both birth matrices are `0` (`gateLam_L0`); at a ghost
birth both are `0` (`birthOp_ghost`, `GhostP2`, `C ⊆ B` from `AdmC`); at a birth meeting the volume,
GLOC's `BirthLoc` from the two runs (`QULb.TwoRunsR.birthLoc`) with the margin. -/
theorem gateLocT1_ofG {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (h : T1RunsWRp F par' γ K Km)
    (G : GateMarginp F par' γ Km) (hg : GhostP2 F par' γ) : QPRLVGate.GateLocT1 F par' γ := by
  refine ⟨fun L e r ω H μ j hW β hβ hbox => ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact gateLam_L0 F par' γ e r ω H μ β
  by_cases hB : (clip L β.B).Nonempty
  · have hS := G.loc L e r ω H μ j hW hL β hβ hbox hB
    have hk : β.k < j + 1 := by simpa using (List.mem_filter.1 hβ).2
    exact QPGLoc.lam_eq_of_birthLoc (by rfl)
      ((h.two hLg hW hL).birthLoc β.k hk (c := (β.C, β.B, β.S))
        (QPLR.trips_of_mem (QPRLVGate.mem_of_before_restrict hβ))
        (QPLR.trips_of_mem (QPLR.mem_decH_of_before hW.2.2.2.2.2.1 hβ)) hB hS) _ _
  · obtain ⟨hw, hl⟩ := hg L e r ω H μ j hW hL β hβ hbox hB
    have hCB : β.C.Sub β.B := (hW.2.1.recs β (QPRLVGate.mem_of_before_restrict hβ)).CB
    rw [birthOp_ghost _ _ hB hCB hl, birthOp_ghost _ _ hB hCB hw]

/-- **`GateLocT1` from `T1RunsWRp` and the margin `GateMarginp` alone** (no `bvol`, no `GhostP2`
hypothesis: `ghostP2_of_runs`). -/
theorem gateLocT1_ofM {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (h : T1RunsWRp F par' γ K Km)
    (G : GateMarginp F par' γ Km) : QPRLVGate.GateLocT1 F par' γ :=
  gateLocT1_ofG hLg h G (ghostP2_of_runs h)

/-! ## 3. QULb's route with `GateMarginp` and `GhostP2` -/

/-- **The positive-volume Type I residual without `bvol`.** -/
def T1LocWRg (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsWRp F par' γ K Km ∧ PrinRestp F par' γ (fun L e j => K L e j j) ∧ GateMarginp F par' γ Km

section Fin
open QXFinal3

theorem gate_F3g (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T1LocWRg (F3 P q) q.par1 γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLVGate.GateLocT1 (F3 P q) q.par1 γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, -, hm⟩ := h γ hγ
  exact gateLocT1_ofM (QXFinal.legal_X P.densityBound hγ) hr hm

theorem prin_F3g (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T1LocWRg (F3 P q) q.par1 γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLK.PrinLocT1'' (F3 P q) q.par1 γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, hp, -⟩ := h γ hγ
  exact prinLocT1''_of_locp (locTransfer_ofp (QXFinal.legal_X P.densityBound hγ) hr hp) (fun _ => rfl)

/-- **`Remaining3LSRp` with `GateMarginp` in place of `GateRestp` in `t1locW`** (no `bvol`). -/
structure Remaining3LSRg (P : DisorderLaw) (q : Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  t2locG : ∀ γ, (F3 P q).InRange γ → QULb.T2LocGR (T3 P q) (F3 P q) γ
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  t1locW : ∀ γ, (F3 P q).InRange γ → T1LocWRg (F3 P q) q.par1 γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LSRg.toRemaining3 {P : DisorderLaw} {q : Par} (h : Remaining3LSRg P q) :
    Remaining3 P q :=
  ⟨h.S_pos, h.bx,
    QULb.t2_rl_F3R P q (fun γ hγ => by
      obtain ⟨K, Km, hr, hw, ht⟩ := h.t2locG γ hγ
      exact ⟨K, Km, hr.toT2RunsR (QXFinal.legal_X P.densityBound hγ), hw, ht⟩),
    h.iso, prin_F3g P q h.t1locW, gate_F3g P q h.t1locW, h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LSRg`.** -/
theorem qaStatement_of_remaining3LSRg (P : DisorderLaw) {q : Par} (h : Remaining3LSRg P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3 P h.toRemaining3

end Fin

/-! ## 4. QULd's families: the margin is PROVED, only `GhostP2` is left of `GateRest` -/

section D
variable {r0 : ℕ} {p : ℕ → ℕ}

/-- **The margin at `KmT` from QULd's numeric condition `hB` alone** (no `bvol`). -/
theorem gateMargin_KmT
    (hB : ∀ k, QULd.dKm r0 p (QUGSep.gk F.par) k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3)) :
    GateMarginp F par' γ (QULd.KmT r0 p (QUGSep.gk F.par)) :=
  ⟨fun _ _ _ _ _ _ _ _ _ β _ hbox _ => (QULd.clip_inner_of_boxS hbox).trans (QULd.inner_anti (hB β.k))⟩

theorem t1LocWRg_of {D0 : ℕ} (hsch : ∀ m, (F.P γ).a m = F.par.a m)
    (hP : ∀ j, QULd.dK r0 p (QUGSep.gk F.par) j ≤
      reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hN : ∀ j, 1 ≤ j → QULd.dKm r0 p (QUGSep.gk F.par) j ≤
      reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hD0 : r0 + D0 ≤ reach F.bp (F.P γ) 1 + 1 + 12 * (F.P γ).a 1)
    (hB : ∀ k, QULd.dKm r0 p (QUGSep.gk F.par) k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3))
    (hT : T1RunsDRp F par' γ r0 p) (R : PrinRestDp F par' γ D0) : T1LocWRg F par' γ :=
  ⟨QULd.KT r0 p (QUGSep.gk F.par), QULd.KmT r0 p (QUGSep.gk F.par), hT.toT1RunsWRp,
    prinRest_of_passp hsch hT.passAt hP hN hD0 R, gateMargin_KmT hB⟩

end D

section FinD
open QPConstEx QXFinal3

theorem t1LocWRg_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 D0 : ℕ} (hcp : cp ≤ 4000)
    (hr0 : r0 + D0 ≤ 481) (hT : T1RunsDRp (F3 P q) q.par1 γ r0 (QULd.pF cp))
    (R : PrinRestDp (F3 P q) q.par1 γ D0) : T1LocWRg (F3 P q) q.par1 γ :=
  t1LocWRg_of (fun _ => rfl) (QULd.hP_F3 P.densityBound (epsOf γ) hcp (by omega))
    (QULd.hN_F3 P.densityBound (epsOf γ) hcp (by omega)) (QULd.hD0_F3 P.densityBound (epsOf γ) hr0)
    (QULd.hB_F3 P.densityBound (epsOf γ) hcp (by omega)) hT R

/-- **`Remaining3LDRp` without the field `gate`**: at QULd's families the margin is proved from `hB`
(`gateMargin_KmT`), ghost births are handled by `ghostP2_of_runs`, `bvol` is not asked. -/
structure Remaining3LDRg (P : DisorderLaw) (q : Par) (cp r0 D0 : ℕ) : Prop where
  hcp : cp ≤ 4000
  hr0 : r0 + D0 ≤ 481
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1
  t1runs : ∀ γ, (F3 P q).InRange γ → T1RunsDRp (F3 P q) q.par1 γ r0 (QULd.pF cp)
  prin : ∀ γ, (F3 P q).InRange γ → PrinRestDp (F3 P q) q.par1 γ D0
  t2runs : ∀ γ, (F3 P q).InRange γ → QULd.T2RunsDR (T3 P q) (F3 P q) γ r0 (QULd.pF cp)
  row : ∀ γ, (F3 P q).InRange γ →
    QULd.RowRestD (T3 P q) (F3 P q) γ (QULd.pF cp) (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
  test : ∀ γ, (F3 P q).InRange γ → QULd.TestRestD (T3 P q) (F3 P q) γ

theorem Remaining3LDRg.toRemaining3LSRg {P : DisorderLaw} {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LDRg P q cp r0 D0) : Remaining3LSRg P q :=
  ⟨h.S_pos, h.bx,
    fun γ hγ => QULd.t2LocGR_F3 P q γ h.hcp (by have := h.hr0; omega) (h.t2runs γ hγ) (h.row γ hγ)
      (h.test γ hγ),
    h.iso, fun γ hγ => t1LocWRg_F3 P q γ h.hcp h.hr0 (h.t1runs γ hγ) (h.prin γ hγ), h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LDRg`** (QULd's families, positive volume, no `gate` field). -/
theorem qaStatement_of_remaining3LDRg (P : DisorderLaw) {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LDRg P q cp r0 D0) : ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3LSRg P h.toRemaining3LSRg

end FinD

end QULm
