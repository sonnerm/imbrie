import imbrie.QULmGhost
import imbrie.QPRun
import imbrie.I1RLDefs
import imbrie.QPEXBMeta
import imbrie.QPEXBVal
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3
import imbrie.QPConstExRule

/-! # QULmCtx · `prin` with the context clause in clipped-box form (worker QULm)

Round of 2026-12-07 20:00 (extra worker), item 3. Log: `QU_LM_log.md`.

`QPLR.PrinRest.ctx` (and `QULd.PrinRestD.ctx`, `QULm.PrinRestp.ctx`, `PrinRestDp.ctx`) asks that the
full preimages `PP.preimage R'.cells I (12 a_k)` and `PP.preimage R.cells I (12 a_k)` of the principal's
booking under the two runs' registers be EQUAL. QULj (`QU_LJ_log.md`) reports it false as typed at keys
clipped at an end of `Λ` (a register cell outside `Λ` in the collar sweep), and true in the clipped-box
form. The consumer `QPEXB.prin_core` only needs the two BOXES `boxOf 0 L (preimage …) (reach + 1)` to
agree (its proof rewrites the preimage inside `boxG`). Here:

* `prin_coreC`: `QPEXB.prin_core` with the clipped-box hypothesis;
* `PrinRestpC` (`PrinRestp` with `ctxC` in clipped-box form); `LocTransferpC`,
  **`prinLocT1''_of_locpC`**, `locTransfer_ofpC`;
* `T1LocWRc` (`T1RunsWRp ∧ PrinRestpC ∧ GateMarginp`), `prin_F3c`, `gate_F3c`, **`Remaining3LSRc`**,
  **`qaStatement_of_remaining3LSRc`**;
* QULd's families: `PrinRestDpC`, `prinRest_of_passpC`, `t1LocWRc_F3`,
  **`Remaining3LDRc`** (Type I fields `t1runs : T1RunsDRp`, `prin : PrinRestDpC`),
  **`qaStatement_of_remaining3LDRc`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QULm

open I1RLDefs QPEXB QLRun
open QPT1Def QPT1Price QPRLT1

/-! ## 1. `prin_core` with the clipped-box context clause -/

/-- **`QPEXB.prin_core` with the context hypothesis in clipped-box form**: the two boxes
`boxOf o L (preimage …) (reach + 1)` agree (the unclipped preimages need not). -/
theorem prin_coreC {L : ℕ} {K : Finset (Fin L)} {Y Y' : GState L} (e : LocIso K Y Y') {X X' : State L}
    (hX : Y.st = X) (hX' : Y'.st = X') (P P' : PX.Params) (bp : BoxPar) (o : ℤ) (R R' : PP.Reg)
    (ha : P'.a = P.a) (hb : P'.b = P.b) (hreach : ∀ k, reach bp P' k = reach bp P k)
    (i : X.ord.idx) (hiK : insert (X.ord.entry i).anchor (X.part.phys (X.ord.entry i).book) ⊆ K)
    (hsel : i ∈ Weak.sel P X) (hfin : (Weak.selSet P' X').Finite)
    (hctx : boxOf o L (PP.preimage R'.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k))
        (reach bp P X.k + 1) =
      boxOf o L (PP.preimage R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k))
        (reach bp P X.k + 1)) :
    ∃ i' : X'.ord.idx, i' ∈ Weak.sel P' X' ∧ (X'.ord.entry i').grade = (X.ord.entry i).grade ∧
      boxG bp P' o R' X' i' = boxG bp P o R X i ∧
      X'.part.phys (X'.ord.entry i').book = X.part.phys (X.ord.entry i).book := by
  subst hX hX'
  set io : OSub K Y := ⟨i, hiK⟩ with hio
  have hk : Y'.st.k = Y.st.k := e.k_eq
  have hbk : Y'.st.part.phys (Y'.st.ord.entry (e.eo io).1).book =
      Y.st.part.phys (Y.st.ord.entry i).book := e.eo_book io
  have hg : (Y'.st.ord.entry (e.eo io).1).grade = (Y.st.ord.entry i).grade := e.eo_grade io
  have hselS : i ∈ Weak.selSet P Y.st := by
    unfold Weak.sel at hsel
    split_ifs at hsel with hf
    · exact (Set.Finite.mem_toFinset hf).1 hsel
    · simp at hsel
  refine ⟨(e.eo io).1, ?_, hg, ?_, hbk⟩
  · unfold Weak.sel
    simp only [hfin, ↓reduceDIte, Set.Finite.mem_toFinset]
    show P'.a Y'.st.k ≤ _ ∧ _ < P'.b Y'.st.k
    rw [ha, hb, hk, hg]
    exact hselS
  · unfold boxG ctxG
    rw [hbk, hk, ha, hreach]
    exact hctx

/-! ## 2. `PrinRest` with the clipped-box context clause -/

/-- **`PrinRestp` with `ctx` in clipped-box form** (`ctxC`). -/
structure PrinRestpC (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (Kb : (L : ℕ) → CD.Key → ℕ → Finset (Fin L)) : Prop where
  sub : ∀ L e j, ∀ x ∈ Kb L e j, ((x : ℕ) : ℤ) ∈ resBox e
  prinW : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      insert ((runT F par' γ L ω μ H j).Y.st.ord.entry i).anchor
          ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book)
          ⊆ Kb L e j ∧
        (∀ a ∈ PN.near (runT F par' γ L ω μ H j).Y.st i,
          (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.atom a).book ∪
            kindSupp ((runT F par' γ L ω μ H j).Y.st.atom a).kind ⊆ Kb L e j) ∧
        (∀ a ∈ PN.near (runT F par' γ L ω μ H j).Y.st i,
          MFI.SupportedOn
            ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.atom a).book ∪
              kindSupp ((runT F par' γ L ω μ H j).Y.st.atom a).kind)
            ((runT F par' γ L ω μ H j).Y.st.atom a).op)
  nearL : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∀ i', (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
          ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.ord.entry
            i').book =
        (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book →
      ∀ a ∈ PN.near (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st i',
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
            ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.atom a).book ∪
          kindSupp ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.atom
            a).kind ⊆ Kb L e j
  selFin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    (Weak.selSet (F.Pr γ (QPLR.wL e ω))
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st).Finite
  ctxC : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      boxOf 0 L (PP.preimage (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k))
          (reach F.bp (F.Pr γ ω) (runT F par' γ L ω μ H j).Y.st.k + 1) =
        boxOf 0 L (PP.preimage (runT F par' γ L ω μ H j).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k))
          (reach F.bp (F.Pr γ ω) (runT F par' γ L ω μ H j).Y.st.k + 1)

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
  {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} {Kb : (L : ℕ) → CD.Key → ℕ → Finset (Fin L)}

/-- **`LocTransferp` with the clipped-box context clause**, every field under `0 < L`. -/
structure LocTransferpC (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (Kb : (L : ℕ) → CD.Key → ℕ → Finset (Fin L)) : Prop extends PrinRestpC F par' γ Kb where
  locW : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    LocEq (Kb L e j) (runT F par' γ L ω μ H j).Y
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H j)
  locL : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    LocEq (Kb L e j) (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) j)
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    LocEq (Kb L e j) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H j)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) j)

/-- **`PrinLocT1''` from `LocTransferpC`** (at `L = 0` no principal; for `L > 0` QPLR's proofs with
`prin_coreC`). -/
theorem prinLocT1''_of_locpC (T : LocTransferpC F par' γ Kb) (hsch : ∀ m, (F.P γ).a m = F.par.a m) :
    QPRLK.PrinLocT1'' F par' γ := by
  have hrun : ∀ {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool}
      {j : ℕ}, RowWit F par' γ L e r ω H μ j → 0 < L →
      LocEq (Kb L e j) (runT F par' γ L ω μ H j).Y
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y :=
    fun {L e r ω H μ j} hW hL => QPLR.locEq_trans (T.locW L e r ω H μ j hW hL)
      (QPLR.locEq_trans (T.iv L e r ω H μ j hW hL) (T.locL L e r ω H μ j hW hL).symm)
  refine ⟨?_, ?_⟩
  · intro L e n r ω H μ j hW i hi
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact (QULcL0.ord_empty_L0 _).elim i
    have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
    have eL' : (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y.st =
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st := by rw [hJ]
    obtain ⟨E, -⟩ := hrun hW hL
    obtain ⟨i', hs', hg', hbox, hbk⟩ := prin_coreC E rfl eL' (F.Pr γ ω)
      (F.Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))) F.bp 0 (runT F par' γ L ω μ H j).F
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F rfl
      (Pr_b F γ ω _) (Pr_reach F γ ω _) i (T.prinW L e n r ω H μ j hW hL i hi).1 hi.1
      (T.selFin L e r ω H μ j hW hL) (T.ctxC L e n r ω H μ j hW hL i hi)
    exact ⟨i', ⟨hs', hg'.trans hi.2.1,
      (congrArg Birth.Geometry.Ival.lo hbox).trans hi.2.2.1,
      (congrArg Birth.Geometry.Ival.hi hbox).trans hi.2.2.2⟩, hbk⟩
  · intro L e n r ω H μ j hW i hi u v _ hu hv i' _ hbk
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact (QULcL0.ord_empty_L0 _).elim i
    have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
    have eL' : (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y.st =
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st := by rw [hJ]
    obtain ⟨E, hE⟩ := hrun hW hL
    obtain ⟨hiK, hcl, hsup⟩ := T.prinW L e n r ω H μ j hW hL i hi
    have hcl' := T.nearL L e n r ω H μ j hW hL i hi i' hbk
    have key : ∀ (w : Config L) (Z : Finset ℤ), labSet e w = Z →
        PN.enear (runT F par' γ L ω μ H j).Y.st i w =
          PN.enear (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st i'
            (labL Z) := by
      intro w Z hZ
      subst hZ
      exact enear_core E hE rfl eL' i i' hiK hbk hcl hcl' hsup w _ (lab_agree w (T.sub L e j))
    unfold dL
    rw [key u _ hu, key v _ hv]

/-- **`LocTransferpC` from `T1RunsWRp` and `PrinRestpC`** at the box `K L e j j`. -/
theorem locTransfer_ofpC {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (h : T1RunsWRp F par' γ K Km)
    (R : PrinRestpC F par' γ (fun L e j => K L e j j)) :
    LocTransferpC F par' γ (fun L e j => K L e j j) :=
  { R with
    locW := fun _ _ _ _ _ _ j hW hL =>
      QULb.locCR _ _ _ _ _ _ _ _ (h.two hLg hW hL).c j (Nat.le_succ j)
    locL := fun _ _ _ _ _ _ j hW hL =>
      QULb.locCR _ _ _ _ _ _ _ _ (h.two hLg hW hL).c' j (Nat.le_succ j)
    iv := fun L e r ω H μ j hW hL => h.iv L e r ω H μ j hW hL j (Nat.le_succ j) }

/-! ## 3. QULb's route: `T1LocWRc`, `Remaining3LSRc` -/

/-- **The positive-volume Type I residual without `bvol` and with the clipped-box context.** -/
def T1LocWRc (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsWRp F par' γ K Km ∧ PrinRestpC F par' γ (fun L e j => K L e j j) ∧ GateMarginp F par' γ Km

section Fin
open QXFinal3

theorem prin_F3c (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T1LocWRc (F3 P q) q.par1 γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLK.PrinLocT1'' (F3 P q) q.par1 γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, hp, -⟩ := h γ hγ
  exact prinLocT1''_of_locpC (locTransfer_ofpC (QXFinal.legal_X P.densityBound hγ) hr hp) (fun _ => rfl)

theorem gate_F3c (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T1LocWRc (F3 P q) q.par1 γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLVGate.GateLocT1 (F3 P q) q.par1 γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, -, hm⟩ := h γ hγ
  exact gateLocT1_ofM (QXFinal.legal_X P.densityBound hγ) hr hm

/-- **`Remaining3LSRg` with `t1locW : T1LocWRc`** (no `bvol`, clipped-box context). -/
structure Remaining3LSRc (P : DisorderLaw) (q : Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  t2locG : ∀ γ, (F3 P q).InRange γ → QULb.T2LocGR (T3 P q) (F3 P q) γ
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  t1locW : ∀ γ, (F3 P q).InRange γ → T1LocWRc (F3 P q) q.par1 γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LSRc.toRemaining3 {P : DisorderLaw} {q : Par} (h : Remaining3LSRc P q) :
    Remaining3 P q :=
  ⟨h.S_pos, h.bx,
    QULb.t2_rl_F3R P q (fun γ hγ => by
      obtain ⟨K, Km, hr, hw, ht⟩ := h.t2locG γ hγ
      exact ⟨K, Km, hr.toT2RunsR (QXFinal.legal_X P.densityBound hγ), hw, ht⟩),
    h.iso, prin_F3c P q h.t1locW, gate_F3c P q h.t1locW, h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LSRc`.** -/
theorem qaStatement_of_remaining3LSRc (P : DisorderLaw) {q : Par} (h : Remaining3LSRc P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3 P h.toRemaining3

end Fin

/-! ## 4. QULd's families -/

/-- **`PrinRestDp` with `ctx` in clipped-box form.** -/
structure PrinRestDpC (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (D0 : ℕ) : Prop where
  diam0 : ∀ L e r ω H μ, RowWit F par' γ L e r ω H μ 0 → 0 < L →
    QLPass.AllDiam D0 (runT F par' γ L ω μ H 0).Y ∧
      QLPass.AllDiam D0 (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) 0).Y
  selFin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    (Weak.selSet (F.Pr γ (QPLR.wL e ω))
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st).Finite
  ctxC : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      boxOf 0 L (PP.preimage (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k))
          (reach F.bp (F.Pr γ ω) (runT F par' γ L ω μ H j).Y.st.k + 1) =
        boxOf 0 L (PP.preimage (runT F par' γ L ω μ H j).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k))
          (reach F.bp (F.Pr γ ω) (runT F par' γ L ω μ H j).Y.st.k + 1)

section D
variable {r0 : ℕ} {p : ℕ → ℕ}

/-- **`PrinRestpC` at the families** (`prinRest_of_passp` with the clipped-box context). -/
theorem prinRest_of_passpC {D0 : ℕ} (hsch : ∀ m, (F.P γ).a m = F.par.a m)
    (hT : PassAtT1p F par' γ (QULd.KT r0 p (QUGSep.gk F.par)) (QULd.KmT r0 p (QUGSep.gk F.par)))
    (hP : ∀ j, QULd.dK r0 p (QUGSep.gk F.par) j ≤
      reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hN : ∀ j, 1 ≤ j → QULd.dKm r0 p (QUGSep.gk F.par) j ≤
      reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hD0 : r0 + D0 ≤ reach F.bp (F.P γ) 1 + 1 + 12 * (F.P γ).a 1)
    (R : PrinRestDpC F par' γ D0) :
    PrinRestpC F par' γ (fun L e j => QULd.KT r0 p (QUGSep.gk F.par) L e j j) := by
  refine ⟨?_, ?_, ?_, R.selFin, R.ctxC⟩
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

end D

section FinD
open QPConstEx QXFinal3

theorem t1LocWRc_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 D0 : ℕ} (hcp : cp ≤ 4000)
    (hr0 : r0 + D0 ≤ 481) (hT : T1RunsDRp (F3 P q) q.par1 γ r0 (QULd.pF cp))
    (R : PrinRestDpC (F3 P q) q.par1 γ D0) : T1LocWRc (F3 P q) q.par1 γ :=
  ⟨QULd.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par), QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par),
    hT.toT1RunsWRp,
    prinRest_of_passpC (fun _ => rfl) hT.passAt (QULd.hP_F3 P.densityBound (epsOf γ) hcp (by omega))
      (QULd.hN_F3 P.densityBound (epsOf γ) hcp (by omega)) (QULd.hD0_F3 P.densityBound (epsOf γ) hr0) R,
    gateMargin_KmT (QULd.hB_F3 P.densityBound (epsOf γ) hcp (by omega))⟩

/-- **`Remaining3LDRg` with `prin : PrinRestDpC`** (Type I fields: `t1runs`, `prin`; no `bvol`, no
`gate` field, clipped-box context). -/
structure Remaining3LDRc (P : DisorderLaw) (q : Par) (cp r0 D0 : ℕ) : Prop where
  hcp : cp ≤ 4000
  hr0 : r0 + D0 ≤ 481
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1
  t1runs : ∀ γ, (F3 P q).InRange γ → T1RunsDRp (F3 P q) q.par1 γ r0 (QULd.pF cp)
  prin : ∀ γ, (F3 P q).InRange γ → PrinRestDpC (F3 P q) q.par1 γ D0
  t2runs : ∀ γ, (F3 P q).InRange γ → QULd.T2RunsDR (T3 P q) (F3 P q) γ r0 (QULd.pF cp)
  row : ∀ γ, (F3 P q).InRange γ →
    QULd.RowRestD (T3 P q) (F3 P q) γ (QULd.pF cp) (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
  test : ∀ γ, (F3 P q).InRange γ → QULd.TestRestD (T3 P q) (F3 P q) γ

theorem Remaining3LDRc.toRemaining3LSRc {P : DisorderLaw} {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LDRc P q cp r0 D0) : Remaining3LSRc P q :=
  ⟨h.S_pos, h.bx,
    fun γ hγ => QULd.t2LocGR_F3 P q γ h.hcp (by have := h.hr0; omega) (h.t2runs γ hγ) (h.row γ hγ)
      (h.test γ hγ),
    h.iso, fun γ hγ => t1LocWRc_F3 P q γ h.hcp h.hr0 (h.t1runs γ hγ) (h.prin γ hγ), h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LDRc`** (QULd's families, positive volume, no `bvol`, clipped-box
context). -/
theorem qaStatement_of_remaining3LDRc (P : DisorderLaw) {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LDRc P q cp r0 D0) : ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3LSRc P h.toRemaining3LSRc

end FinD

end QULm

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QULm
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QXFinal3

theorem prin_F3cg (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3g Crec P q).InRange γ → T1LocWRc (F3g Crec P q) q.par1 γ) :
    ∀ γ, (F3g Crec P q).InRange γ → QPRLK.PrinLocT1'' (F3g Crec P q) q.par1 γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, hp, -⟩ := h γ hγ
  exact prinLocT1''_of_locpC (locTransfer_ofpC (QXFinal.legal_X P.densityBound hγ) hr hp) (fun _ => rfl)

theorem gate_F3cg (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3g Crec P q).InRange γ → T1LocWRc (F3g Crec P q) q.par1 γ) :
    ∀ γ, (F3g Crec P q).InRange γ → QPRLVGate.GateLocT1 (F3g Crec P q) q.par1 γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, -, hm⟩ := h γ hγ
  exact gateLocT1_ofM (QXFinal.legal_X P.densityBound hγ) hr hm

end QULm
