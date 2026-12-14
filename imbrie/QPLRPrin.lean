import imbrie.QPLRTwo
import imbrie.QPGLocRun
import imbrie.QPEXBMeta
import imbrie.QPEXBVal
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.LRDefs

/-! # QPLRPrin · `Remaining3.prin` from clause (iv) on the completed runs (package LOCRUN)

Log: `QP_LOCRUN_log.md` §2.

Chain chosen for `prin`: **EXB'/RLV** (`QPRLV2Exb`), with both `PrimAlong` fields and `sortL`
replaced by the one-side transfers of `QPLRRun` (`locC`), and without separate `rel`/`prinIn`
fields (they follow from `iv` and `prinW`). Why this chain and not QURL's `RelLocT1`: QURL's
`rel` is the two-completed-runs relation itself (the conclusion of this package), while EXB' already
consumes it in the factorised form `locW ∘ iv ∘ locL⁻¹`, and `iv` is RLV's `rl_values2` verbatim.

* `LocTransfer F par' γ Kb`: `locW`, `locL` (completed run ~ its formal run `LR.fRun` inside `Kb`, one
  side each), `iv` (RLV), and the margin/collar fields `sub`, `prinW`, `nearL`, `selFin`, `ctx`.
* `prinLocT1''_of_loc : LocTransfer → PrinLocT1''`.
* `CRunT1 F par' γ Kb`: the clock hypotheses of `QPLRRun.CRun` for the witness run and for the local
  run; `locW_of`, `locL_of` derive `locW`, `locL` from it (`hk`, `hs`, `hA` discharged on the witness
  side from `AdmC`; `hs` on the local side from `decH_sorted`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RS QPRun

namespace QPLR

open QPEXB QLRun
open QPT1Def QPT1Price QPRLT1

/-- The local sample of a witness. -/
abbrev wL (e : CD.Key) (ω : Disorder) : Disorder := ofBox e (QPT2Moment.sample (coords e) ω)

/-- **The margin and collar part of `prin`'s residual** (per row witness, box `Kb L e j`): the box
lies in `Q` (`sub`); the witness principal, its near atoms (supported on their sites), and the near
atoms of a local record with the same booking lie in the box (`prinW`, `nearL`); EXB's `selFin`, `ctx`.
Non-vacuity: `prinW` fails for `Kb = ∅` at a witness with a principal; `ctx` compares two different
registers. None mentions a value. -/
structure PrinRest (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (Kb : (L : ℕ) → CD.Key → ℕ → Finset (Fin L)) : Prop where
  sub : ∀ L e j, ∀ x ∈ Kb L e j, ((x : ℕ) : ℤ) ∈ resBox e
  prinW : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      insert ((runT F par' γ L ω μ H j).Y.st.ord.entry i).anchor
          ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book)
          ⊆ Kb L e j ∧
        (∀ a ∈ PN.near (runT F par' γ L ω μ H j).Y.st i,
          (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.atom a).book ∪
            I1RLDefs.kindSupp ((runT F par' γ L ω μ H j).Y.st.atom a).kind ⊆ Kb L e j) ∧
        (∀ a ∈ PN.near (runT F par' γ L ω μ H j).Y.st i,
          MFI.SupportedOn
            ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.atom a).book ∪
              I1RLDefs.kindSupp ((runT F par' γ L ω μ H j).Y.st.atom a).kind)
            ((runT F par' γ L ω μ H j).Y.st.atom a).op)
  nearL : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∀ i', (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
          ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.ord.entry
            i').book =
        (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book →
      ∀ a ∈ PN.near (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st i',
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
            ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.atom a).book ∪
          I1RLDefs.kindSupp ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.atom
            a).kind ⊆ Kb L e j
  selFin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    (Weak.selSet (F.Pr γ (wL e ω))
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st).Finite
  ctx : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      PP.preimage (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k) =
        PP.preimage (runT F par' γ L ω μ H j).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k)


/-- **The residual of `prin`**: `PrinRest` and clause (iv) factorised as `locW ∘ iv ∘ locL⁻¹`.
`locW`, `locL`, `iv` are locality statements between different runs (they fail when a `χ < 1` core or
a far birth changes a value inside `Kb`). -/
structure LocTransfer (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (Kb : (L : ℕ) → CD.Key → ℕ → Finset (Fin L)) : Prop extends PrinRest F par' γ Kb where
  locW : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    LocEq (Kb L e j) (runT F par' γ L ω μ H j).Y
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H j)
  locL : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    LocEq (Kb L e j) (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y
      (LR.fRun (F.Pr γ (wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (wL e ω) 0 (F.plus L)
        (decH r.1) j)
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    LocEq (Kb L e j) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H j)
      (LR.fRun (F.Pr γ (wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (wL e ω) 0 (F.plus L)
        (decH r.1) j)

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Kb : (L : ℕ) → CD.Key → ℕ → Finset (Fin L)}

/-- **Clause (iv) between the two completed runs** at a witness: `locW ∘ iv ∘ locL⁻¹`. -/
theorem loc_runs (T : LocTransfer F par' γ Kb) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) :
    LocEq (Kb L e j) (runT F par' γ L ω μ H j).Y
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y :=
  locEq_trans (T.locW L e r ω H μ j hW)
    (locEq_trans (T.iv L e r ω H μ j hW) (T.locL L e r ω H μ j hW).symm)

/-- `PrinLocT1''.val` from `LocTransfer`. -/
theorem val_of_loc (T : LocTransfer F par' γ Kb) (hsch : ∀ m, (F.P γ).a m = F.par.a m) :
    ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist)
    (μ : ℤ → Bool) (j : ℕ), RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∀ u v : Config L,
      (∀ c ∉ ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book,
        ∀ x ∈ (runT F par' γ L ω μ H j).Y.st.part.cell c, u x = v x) →
      labSet e u = r.2.2.1 → labSet e v = r.2.2.2 →
      ∀ i', IsPrin F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F i' →
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
          ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.ord.entry
            i').book =
        (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book →
      dL F par' γ L e r (QPT2Moment.sample (coords e) ω) i' =
        PN.enear (runT F par' γ L ω μ H j).Y.st i u - PN.enear (runT F par' γ L ω μ H j).Y.st i v := by
  intro L e n r ω H μ j hW i hi u v _ hu hv i' _ hbk
  have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
  have eL' : (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y.st =
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st := by rw [hJ]
  obtain ⟨E, hE⟩ := loc_runs T hW
  obtain ⟨hiK, hcl, hsup⟩ := T.prinW L e n r ω H μ j hW i hi
  have hcl' := T.nearL L e n r ω H μ j hW i hi i' hbk
  have key : ∀ (w : Config L) (Z : Finset ℤ), labSet e w = Z →
      PN.enear (runT F par' γ L ω μ H j).Y.st i w =
        PN.enear (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st i'
          (labL Z) := by
    intro w Z hZ
    subst hZ
    exact enear_core E hE rfl eL' i i' hiK hbk hcl hcl' hsup w _ (lab_agree w (T.sub L e j))
  unfold dL
  rw [key u _ hu, key v _ hv]

/-- `PrinLocT1''.ex` from `LocTransfer`. -/
theorem ex_of_loc (T : LocTransfer F par' γ Kb) (hsch : ∀ m, (F.P γ).a m = F.par.a m) :
    ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist)
    (μ : ℤ → Bool) (j : ℕ), RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∃ i', IsPrin F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F i' ∧
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
          ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.ord.entry
            i').book =
        (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book := by
  intro L e n r ω H μ j hW i hi
  have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
  have eL' : (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y.st =
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st := by rw [hJ]
  obtain ⟨E, -⟩ := loc_runs T hW
  obtain ⟨i', hs', hg', hbox, hbk⟩ := prin_core E rfl eL' (F.Pr γ ω)
    (F.Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))) F.bp 0 (runT F par' γ L ω μ H j).F
    (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F rfl
    (Pr_b F γ ω _) (Pr_reach F γ ω _) i (T.prinW L e n r ω H μ j hW i hi).1 hi.1
    (T.selFin L e r ω H μ j hW) (T.ctx L e n r ω H μ j hW i hi)
  refine ⟨i', ⟨hs', hg'.trans hi.2.1, ?_, ?_⟩, hbk⟩
  · rw [hbox]; exact hi.2.2.1
  · rw [hbox]; exact hi.2.2.2

/-- **`PrinLocT1''` from `LocTransfer`** (no `PrimAlong`, no `sortL`, no separate `rel`/`prinIn`). -/
theorem prinLocT1''_of_loc (T : LocTransfer F par' γ Kb) (hsch : ∀ m, (F.P γ).a m = F.par.a m) :
    QPRLK.PrinLocT1'' F par' γ :=
  ⟨ex_of_loc T hsch, val_of_loc T hsch⟩

/-! ## `locW`, `locL` from the clock hypotheses of `QPLRRun` -/

/-- The witness run's history is sorted and (A0)-admissible (from `AdmC`). -/
theorem wit_hist {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool}
    {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) :
    H.Pairwise (fun β β' => β.k ≤ β'.k) ∧ ∀ x ∈ H, x.C.Sub x.B ∧ x.B.Sub x.S :=
  ⟨(GF.adm_of_admC hW.2.1).1.1,
    fun x hx => ⟨((GF.adm_of_admC hW.2.1).1.2.2 x hx).CB, ((GF.adm_of_admC hW.2.1).1.2.2 x hx).BS⟩⟩


/-- **The two completed runs of a Type I witness, against their formal runs and RLV's comparison**
(box families `K L e j k ⊇ Km L e j k ⊇ K L e j (k+1)` per witness clock `j`, up to clock `j + 1`):
`w`, `l`: `CRunC` of the witness run and of the local run (the local history (A0)-admissible); `iv`,
`mid`: RLV's two conclusions between `LR.fRun` at the witness data and at the local data.
Non-vacuity: per row witness; each `CClock` field and `iv`/`mid` can fail. -/
structure T1Runs (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunC par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H (K L e j) (Km L e j) (j + 1)
  hAL : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    ∀ x ∈ decH r.1, x.C.Sub x.B ∧ x.B.Sub x.S
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    CRunC par' (WT F par' γ (wL e ω)) (F.D L) (wL e ω) 0
      (FC.fstartY (F.Pr γ (wL e ω)) (F.n γ) (maskL e r) (wL e ω) 0 L (F.plus L))
      I1Geom.reg0 (decH r.1) (K L e j) (Km L e j) (j + 1)
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
    LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (wL e ω)) (LR.fRun (F.Pr γ (wL e ω)) (F.D L) F.par (F.n γ) (maskL e r)
        (wL e ω) 0 (F.plus L) (decH r.1) k))

variable {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)}

/-- `T1Runs` at a witness is `TwoRuns`. -/
theorem T1Runs.two (h : T1Runs F par' γ K Km) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) :
    TwoRuns par' (WT F par' γ ω) (WT F par' γ (wL e ω)) (F.D L) ω (wL e ω) 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      (FC.fstartY (F.Pr γ (wL e ω)) (F.n γ) (maskL e r) (wL e ω) 0 L (F.plus L)) H (decH r.1)
      (K L e j) (Km L e j) (j + 1) :=
  ⟨CRun.of _ _ _ _ _ _ _ _ rfl (wit_hist hW).1 (wit_hist hW).2 (h.w L e r ω H μ j hW),
    CRun.of _ _ _ _ _ _ _ _ rfl (decH_sorted r.1) (h.hAL L e r ω H μ j hW) (h.l L e r ω H μ j hW),
    h.iv L e r ω H μ j hW, h.mid L e r ω H μ j hW⟩

/-- **`LocTransfer` from `T1Runs` and `PrinRest`** at the box `Kb L e j = K L e j j`. -/
theorem locTransfer_of (h : T1Runs F par' γ K Km) (R : PrinRest F par' γ (fun L e j => K L e j j)) :
    LocTransfer F par' γ (fun L e j => K L e j j) :=
  { R with
    locW := fun _ _ _ _ _ _ j hW => locC _ _ _ _ _ _ _ _ (h.two hW).c j (Nat.le_succ j)
    locL := fun _ _ _ _ _ _ j hW => locC _ _ _ _ _ _ _ _ (h.two hW).c' j (Nat.le_succ j)
    iv := fun L e r ω H μ j hW => h.iv L e r ω H μ j hW j (Nat.le_succ j) }

/-- **`PrinLocT1''` from `T1Runs` and `PrinRest`.** -/
theorem prin_of_runs (h : T1Runs F par' γ K Km) (R : PrinRest F par' γ (fun L e j => K L e j j))
    (hsch : ∀ m, (F.P γ).a m = F.par.a m) : QPRLK.PrinLocT1'' F par' γ :=
  prinLocT1''_of_loc (locTransfer_of h R) hsch

/-! ## `gate`: GLOC's `BirthLocT1` from `T1Runs` -/

/-- **The margin of `gate`**: at a witness, every recorded birth of the restricted history (clock
`≤ j`) whose box lies in `Q` has `B` meeting the volume and its guard inside `Km` at its clock.
Non-vacuity: fails for `Km = ∅`; it is RL3 log §4 item 3's margin (`r + hb ≤ reach + 1`,
`QPConstChk.rl3_margin`) read at the birth's clock. -/
structure GateRest (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  loc : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
    (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
      (clip L β.B).Nonempty ∧ clip L β.S ⊆ Km L e j β.k

theorem mem_decH_of_before {e : CD.Key} {j : ℕ} {H : I1Hist.Hist} {r : RowKey}
    (hk : QPT1PriceCount.locKey (Qiv e) (j + 1) H = r.1) {β : PX.FH.BirthRec}
    (hβ : β ∈ (H.restrict (Qiv e)).before (j + 1)) : β ∈ decH r.1 := by
  rw [mem_decH_iff]
  refine List.mem_map.2 ⟨QPT1PriceCount.code β, ?_, decode_code β⟩
  rw [Finset.mem_toList, ← hk]
  unfold QPT1PriceCount.locKey
  exact Finset.mem_image.2 ⟨β, List.mem_toFinset.2 hβ, rfl⟩

theorem trips_of_mem {H : I1Hist.Hist} {β : PX.FH.BirthRec} (h : β ∈ H) :
    (β.C, β.B, β.S) ∈ H.trips β.k :=
  I1TAdm.mem_birthsAt.2 ⟨β, h, rfl, rfl⟩

/-- **GLOC's `BirthLocT1`** from `T1Runs` and the margin `GateRest`. -/
theorem birthLocT1_of (h : T1Runs F par' γ K Km) (G : GateRest F par' γ Km) :
    QPGLoc.BirthLocT1 F par' γ := by
  refine ⟨fun L e r ω H μ j hW β hβ hbox => ?_⟩
  obtain ⟨hB, hS⟩ := G.loc L e r ω H μ j hW β hβ hbox
  have hk : β.k < j + 1 := by simpa using (List.mem_filter.1 hβ).2
  exact (h.two hW).birthLoc β.k hk (c := (β.C, β.B, β.S))
    (trips_of_mem (QPRLVGate.mem_of_before_restrict hβ))
    (trips_of_mem (mem_decH_of_before hW.2.2.2.2.2.1 hβ)) hB hS

end QPLR
