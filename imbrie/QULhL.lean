import imbrie.QULhAsg
import imbrie.QULhMeta
import imbrie.QULfVal
import imbrie.QULdT1
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3

/-! # QULhL · the clock of the LOCAL run, `QULb.CClockGR`, from the pass and the value agreement (worker QULh)

Round of 2026-12-07 20:00, item 3, row `QULh`; log `QU_LH_log.md`. Target: the field `l` of
`QULdR.T1RunsDR` (QULm's positive-volume twin `T1RunsDRp.l`, premise `0 < L` after the row witness).

`QULb.CClockGR` of the local run at clock `k` has four fields. Proved here at every row witness:
* `interF` (`QULhMeta.interF_loc`: LR's metadata invariant along the local formal run, with the
  coarsening of the local register in place of `FH.Adm`), `interC` (`interC_loc`, through the run-level
  roster identity `sameRoster_loc`);
* `rest.st'` and `rest.st` (the assignment clauses `asg`, `out` of `GuardSepR` at `Km k` on the local formal
  and completed states after the pass): from the witness's metadata assignment on its formal state (proved,
  QULe), through the value agreement on a box `A k` after the pass with the reach `Reach (Km k) (A k)` (finding
  LH1: `A k = Km k` does not work), and to the completed state by the roster identity;
* the supports (`aop`, `pop`, `osup`, `psup`) of every item inside the agreement boxes, from the witness's
  formal state (QULe's `SInv`/`TabSupp` along `opRunF`) through `A k`, and from the local formal state to the
  local completed one through the local run's own clause (iv) after the pass (`midL`, which QULb's `locCR` and
  the pass give from the local clocks below `k`: `midL_of`).

Left as explicit inputs, per clock (`LocIn`): `pass` (the field itself, QULf's shape), the value agreement
`agree` (the shape of `T1RunsDR.mid` on the box `A k`), `reach`, `midL`, and the supports of the items
OUTSIDE the agreement boxes (`SuppOut`, finding LH2). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULh

open ImbrieModel PX PX.PW PX.FH PX.RS QPRun QLRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. Facts of one run and of the witness's formal state -/

/-- The clock of the formal run. -/
theorem fZ_clock (W : I1WRun.WPar) (D : Diag L) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) :
    ∀ k, (QPLR.fZ W D Y0 F0 H k).st.k = Y0.st.k + k
  | 0 => rfl
  | k + 1 => by
    show (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k)).st.k + 1 = Y0.st.k + (k + 1)
    rw [I1JPass.gpassF_k, fZ_clock W D Y0 F0 H k]
    omega

section Wit
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The witness's formal state after the pass: the metadata assignment at every birth of the clock**
(QULe's `asgM_runT` carried by the roster identity `sameRoster_wit`; the pending clause of `interC` by
QULf's `interC_runT`). -/
theorem asgM_formal_runT (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    ∀ c ∈ H.trips k, (clip L c.2.1).Nonempty →
      QULe.AsgInM (F.Pr γ ω) (clip L c.2.2)
        (I1JPass.gpassF (WT F par' γ ω).P (QPLR.fZ (WT F par' γ ω) (F.D L)
          (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)) c.1 c.2.1 := by
  obtain ⟨e'⟩ := (QULe.sameRoster_wit hL hW k).2
  intro c hc hB
  exact QULe.asgInM_rIso e' (QULe.asgM_runT hL hW k (QULfVal.interC_runT hL hW k).2 c hc hB)

/-- **The witness's formal state after the pass satisfies T7's `SInv`** (QULe's `suppF_run`, `suppF_gpassF`). -/
theorem sinv_formal_runT (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    I1MPass.SInv (I1JPass.gpassF (WT F par' γ ω).P (QPLR.fZ (WT F par' γ ω) (F.D L)
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)).st := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, hS, hP, -⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  exact (QULe.suppF_gpassF _ (QULe.suppF_run hA hS hP (GF.startM_fstartY hY 0 L (F.plus L))
    (GF.startS_fstartY hY 0 L (F.plus L)) k).1).s

end Wit

/-! ## 2. The local run of a row witness -/

section Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- The births of the local history at a clock are births of the witness's history at that clock. -/
theorem trips_loc (hW : RowWit F par' γ L e r ω H μ j) {k : ℕ} {c : PP.Iv × PP.Iv × PP.Iv}
    (hc : c ∈ (decH r.1).trips k) : c ∈ H.trips k := by
  obtain ⟨β, hβ, hk, rfl⟩ := QUGSep.mem_trips hc
  have hβH : β ∈ H := ((QUGSep.mem_loc hW).1 hβ).1
  unfold Hist.trips Hist.clock
  exact List.mem_map.2 ⟨β, List.mem_filter.2 ⟨hβH, by simp [hk]⟩, rfl⟩

/-- `C ⊆ B ⊆ S` at the births of the local history (from the witness's admissibility). -/
theorem a0_loc (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    ∀ c ∈ (decH r.1).trips k, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2 := by
  intro c hc
  obtain ⟨β, hβ, -, rfl⟩ := QUGSep.mem_trips hc
  have hA := QUGSep.admG_wit hW
  have hβH : β ∈ H := ((QUGSep.mem_loc hW).1 hβ).1
  exact ⟨(hA.2.2 β hβH).CB, (hA.2.2 β hβH).BS⟩

/-- **The local run's clause (iv) after the pass of clock `k`** (completed against formal, on `Km k`), from
the local clocks below `k` (`QULb.CClockGR`), the pass of clock `k`, the nesting of the families and the
guard margin (QULb's `CRunCGR.toCRunCR`, `locCR`, then `QPLR.passLoc`). -/
theorem midL_of (hW : RowWit F par' γ L e r ω H μ j) {K Km : ℕ → Finset (Fin L)}
    (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k)) {k : ℕ} (hk : k < j + 1)
    (hbelow : ∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k')
    (hpass : QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K k) (Km k)
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)
      (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)) :
    LocEq (Km k)
      (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
        (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
          (decH r.1) k))
      (I1JPass.gpassF (WT F par' γ (QPLR.wL e ω)).P (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)) := by
  have hA := QUGSep.admG_wit hW
  have hl := QUGSep.sep_loc hW
  have hs := decH_sorted r.1
  have hBS : ∀ β ∈ decH r.1, β.B.Sub β.S := fun β hβ => (hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).BS
  have hAB : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S := fun β hβ =>
    ⟨(hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).CB, (hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).BS⟩
  have hG : QULb.CRunCGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k := ⟨hmK, hKm1, hbelow⟩
  have hC := hG.toCRunCR hl hs hBS (fun k' hk' => cells_loc hW (by omega))
    (fun β hβ _ => QUGSep.glen_wit hW ((QUGSep.mem_loc hW).1 hβ).1) (fun k' hk' => hm k' (by omega))
  have hR := QULb.CRunR.ofC rfl hs hAB hC
  exact QPLR.passLoc (hmK k) hpass (QULb.locCR _ _ _ _ _ _ _ _ hR k le_rfl)

/-- **The per-clock inputs of the local clock `k`** at boxes `K k ⊇ Km k` and an agreement box `A k`:
* `pass`: the field `pass` of `QULb.CClockGR` (QULf's shape; the ONE pass hypothesis);
* `agree`: the value agreement of the two formal runs after the pass of clock `k`, on `A k` (the shape of
  `T1RunsDR.mid`, on the box `A k`);
* `reach`: the items of the local formal state after the pass meeting `Km k` lie in `A k` (LH1: with
  `A k = Km k` this says that no item straddles `∂(Km k)`);
* `midL`: the local run's own clause (iv) after the pass (`midL_of` gives it from the local clocks below `k`);
* `outF`, `outC`: the supports of the items of the local formal (resp. completed) state after the pass that
  are NOT inside `A k` (resp. `Km k`) (LH2). -/
structure LocIn (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (K Km A : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pass : QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K k) (Km k)
    (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k)
    (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k)
  agree : LocEq (A k)
    (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  reach : Reach (Km k) (A k)
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  midL : LocEq (Km k)
    (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k))
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  outF : SuppOut (A k)
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  outC : SuppOut (Km k)
    (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k))

/-- **The clock `k ≤ j` of the local run, `QULb.CClockGR`, from `LocIn`** (no other clock, no admissibility of
the local history, no family condition: `interF`, `interC`, the assignment clauses and the supports inside
the agreement boxes are proved). -/
theorem cClockGR_loc {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Km A : ℕ → Finset (Fin L)} {k : ℕ} (hk : k < j + 1) (h : LocIn F par' γ L e r ω H μ K Km A k) :
    QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k := by
  have iF := interF_loc (par' := par') hL hW hk
  have iC := interC_loc (par' := par') hL hW hk
  obtain ⟨e'⟩ := (sameRoster_loc (par' := par') (e := e) (r := r) (ω := ω) hL k).2
  -- the clocks of the two formal states
  have hkw : (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)).st.k =
      1 + k := fZ_clock (WT F par' γ ω) (F.D L) _ I1Geom.reg0 H k
  have hkl : (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)).st.k = 1 + k :=
    fZ_clock (WT F par' γ (QPLR.wL e ω)) (F.D L) _ I1Geom.reg0 (decH r.1) k
  have hb : (F.Pr γ (QPLR.wL e ω)).b (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω))
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)).st.k =
      (F.Pr γ ω).b (I1JPass.gpassF (F.Pr γ ω)
        (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)).st.k := by
    rw [hkw, hkl]
    rfl
  -- the assignment clauses on the local formal state, then on the completed one
  have hMF : AsgMR (F.Pr γ (QPLR.wL e ω))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)) ((decH r.1).trips k) (Km k) :=
    asgMR_of_agree h.agree hb iF.1 h.reach (a0_loc hW k)
      (fun c hc hB => asgM_formal_runT hL hW k c (trips_loc hW hc) hB)
  have hMC := hMF.rIso e'.symm
  -- the supports: witness's formal state → local formal state (on `A k`) → local completed state (on `Km k`)
  have hsw := sinv_formal_runT (par' := par') (e := e) (r := r) (μ := μ) hL hW k
  have hapw := QULe.aop_pop_runT (par' := par') (e := e) (r := r) hL hW k
  have aopF := aop_of_locEq h.agree hapw.1 h.outF.atom
  have psupF := psup_of_locEq h.agree iF.1 (fun q => (hsw.pend q).1) h.outF.base
  have osupF := osup_of_locEq h.agree (fun i => (hsw.ord i).1) h.outF.ord
  have hm' := LocEq.symm h.midL
  have aopC := aop_of_locEq hm' aopF h.outC.atom
  have psupC := psup_of_locEq hm' iC.1 psupF h.outC.base
  have osupC := osup_of_locEq hm' osupF h.outC.ord
  exact ⟨h.pass, iC, iF, ⟨osupC, psupC, hMC.toAsgStR aopC (pop_of_psup psupC),
    hMF.toAsgStR aopF (pop_of_psup psupF)⟩⟩

end Loc

/-! ## 3. The field `l` -/

section Field

/-- **The field `l` of `QULdR.T1RunsDR` (QULm's `T1RunsDRp.l`, premise `0 < L`) at any box families and any
`F` with `LegalRunHyp`, from `LocIn` at every clock of every row witness.** -/
theorem l_of {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {K Km A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}
    (hin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      LocIn F par' γ L e r ω H μ (K L e j) (Km L e j) (A L e j) k) :
    ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
        (K L e j) (Km L e j) k :=
  fun L e r ω H μ j hW hL0 k hk => cClockGR_loc hL hW hk (hin L e r ω H μ j hW hL0 k hk)

open QXFinal3 QULd in
/-- **The field `l` of `QULdR.T1RunsDR` at `F3 P q` (any `q`), at QULd's families `KT`, `KmT`**, every
coupling of the range, under `0 < L` (QULm's `T1RunsDRp.l`), from `LocIn` at an agreement family `A`. -/
theorem l_of_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) (hγ : (F3 P q).InRange γ) {r0 : ℕ} {p : ℕ → ℕ}
    {A : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}
    (hin : ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      LocIn (F3 P q) q.par1 γ L e r ω H μ (KT r0 p (QUGSep.gk (F3 P q).par) L e j)
        (KmT r0 p (QUGSep.gk (F3 P q).par) L e j) (A L e j) k) :
    ∀ L e r ω H μ j, RowWit (F3 P q) q.par1 γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QULb.CClockGR q.par1 (WT (F3 P q) q.par1 γ (QPLR.wL e ω)) ((F3 P q).D L) (QPLR.wL e ω) 0
        (FC.fstartY ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 L
          ((F3 P q).plus L)) (decH r.1)
        (KT r0 p (QUGSep.gk (F3 P q).par) L e j) (KmT r0 p (QUGSep.gk (F3 P q).par) L e j) k :=
  l_of (QXFinal.legal_X P.densityBound hγ) hin

end Field

end QULh
