import imbrie.QULpGate
import imbrie.QULpDiam
import imbrie.QULjSel
import imbrie.QUZf
import imbrie.QUZcRun
import imbrie.QUZp2Pass
import imbrie.QULiRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QLRun
import imbrie.I1RPPass
import imbrie.I1JPass
import imbrie.I1QNat

/-! # QUZiPass · E2 step 3: the local pass in zone form `PassCZ` at witness samples (block `QUZi` of D2)

Plan `imbrie/QU_PLAN_COLLAR.md` §4 E2 (items 2–4), §5 (a); log `imbrie/QU_ZI_log.md`.

QULp's `passL` assembled QULi's local pass `QPLR.PassC` from QULf's global state invariants `StInv` (DT's
global frame resolution, (F-a), global record supports: QUGCd's `LocRunHyp`). Here the same pass in ZONE form
(`QUZ.C.PassCZ`, `val : ValStZ`), from the zone bundle `ZC (K k)` of the local completed state (E1), QUZf's
`RegF`, the zone invariant of the local FORMAL state (`hzF`, named), and the premises of the joint induction
below `k` (QULp's `miss_loc`). No `LocRunHyp`, no `LocSupp`, no `opIn`:

* `lg`: `QULfLG.lg_recClosS` with `LocSplit` from QUZf's F4 (`QUZ.splitT_localZ`) — `locSplitZ`;
* `nearC`, `nearF`: as in `passL` (metadata, diameters);
* `val`: `ValStZ` with the zones `K k` (completed) and `Zn'` (formal).

**`passZ_loc`** is the result. `midStepZ`/`mid_passZ`: QULi's `mid_pass` with the local pass in zone form
(E2 step 4). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUZi

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1WRun PX.FC QPRun QPT1Def QPT1Price QPRLT1
  QLRun QUZ

variable {L : ℕ}

/-- **`LocSplit` from the zone bundle** (F4 at each record booked inside `Km ⊆ Z`): every record booked
inside `Km` splits to its pinch, given gate one at the cores meeting its booking. -/
theorem locSplitZ (par : I1FRun.Params) {x : WSt L} {Z Km : Finset (Fin L)} (h : ZC Z x) (hr : RegF x)
    (hKm : Km ⊆ Z) (h1 : GateOne Km x) : QULfLG.LocSplit par x Km := fun i hi =>
  splitT_localZ par h hr (x.Y.st.ord.entry i).book (hi.trans hKm) (h.s.ordIn i (hi.trans hKm)) (h1 i hi)

section Pass
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **E2 step 3: the local pass at clock `k ≤ j` in zone form** (`QUZ.C.PassCZ` with zones `K k` for the
completed state and `Zn'` for the formal state), at a witness sample. Inputs: QULp's `passL` without
`LocSupp`, plus the zone bundle `ZC (K k)` and `RegF` of the local completed state and the zone invariant
`ZInv Zn'` of the local formal state with `Km k ⊆ Zn'`. -/
theorem passZ_loc {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Kg Km : ℕ → Finset (Fin L)} (hmg : ∀ k, Km k ⊆ Kg k) (hgK : ∀ k, Kg k ⊆ K k)
    (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hgm : QULfGate.GateMarginF F γ L e Kg)
    (hSm : ∀ k' (S : PP.Iv), (boxS F.bp (F.Pr γ (QPLR.wL e ω)) 0 L (k' + 1) S).sites ⊆ resBox e →
      clip L S ⊆ Km k')
    {k : ℕ} (hk : k < j + 1) {D : ℕ}
    (hdF : QLPass.AllDiam D (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r)
      (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
    (hdC : QLPass.AllDiam D (QULfLoc.runLoc F par' γ L e r ω k).Y)
    (hreach : ∀ x ∈ Km k, ∀ y : Fin L, y.val ≤ x.val + D → x.val ≤ y.val + D → y ∈ Kg k)
    (hw : ∀ k' < k, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H K Km k')
    (hl : ∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k')
    (hmid : ∀ k' < k, LocEq (Km k')
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k')))
    (hzc : ZC (K k) (QULfLoc.runLoc F par' γ L e r ω k)) (hreg : RegF (QULfLoc.runLoc F par' γ L e r ω k))
    {Zn' : Finset (Fin L)}
    (hzF : QUSv.ZInv Zn' (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k).st)
    (hKmF : Km k ⊆ Zn') :
    QUZ.C.PassCZ par' (WT F par' γ (QPLR.wL e ω)) (K k) (Km k) (K k) Zn'
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)
      (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k) := by
  have hmK : Km k ⊆ K k := (hmg k).trans (hgK k)
  -- the cores of gate below one miss `Kg k`
  have hmiss := QULp.miss_loc hL hW (fun k => (hmg k).trans (hgK k)) hKm1 hm hg1 hgm hSm hk hw hl hmid
  -- the reach of the completed state
  have hcl : QLShell.AllClos (Km k) (Kg k) (QULfLoc.runLoc F par' γ L e r ω k).Y :=
    QLPass.allClos_of_diam hdC hreach
  have hclK := QULfAsm.allClos_mono hcl (hgK k)
  have hreachK : ∀ x ∈ Km k, ∀ y : Fin L, y.val ≤ x.val + D → x.val ≤ y.val + D → y ∈ K k :=
    fun x hx y h1 h2 => hgK k (hreach x hx y h1 h2)
  -- the metadata of both local states
  obtain ⟨e'⟩ := (QULh.sameRoster_loc (L := L) (par' := par') (e := e) (r := r) (ω := ω) hL k).1
  have hM := (QULh.minv_runL hL hW k (by omega)).1
  have h0 := QULh.minv_start hL (QPLR.wL e ω) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
  have hgf := QULj.gf_wRunC (par := par') (W := WT F par' γ (QPLR.wL e ω)) (D := F.D L)
    (ω := QPLR.wL e ω) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1) rfl (decH_sorted r.1)
    (PX.SJ.withRq_valid F.bp (F.P γ) (QPLR.wL e ω) 0 hL.valid) h0.pendGF h0.gf k
  have hb := QULp.book_of_rIso e' hM.book
  have hA := QUGSep.admG_wit hW
  have hd := QUGSep.coreUnits_disjoint (cpar := par') (W := WT F par' γ (QPLR.wL e ω)) (D := F.D L)
    (ω := QPLR.wL e ω) (o := 0)
    (Y0 := FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
    rfl hA (decH_sorted r.1) (QUGSep.sep_loc hW)
    (fun β hβ => (hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).BS) (fun β hβ => ((QUGSep.mem_loc hW).1 hβ).1) k
  -- gate one in the zone (C6)
  have h1 : GateOne (Km k) (QULfLoc.runLoc F par' γ L e r ω k) := gateOne_of_miss hmiss (hmg k)
  have hsup : ∀ i, (QULfLoc.runLoc F par' γ L e r ω k).Y.st.part.phys
      ((QULfLoc.runLoc F par' γ L e r ω k).Y.st.ord.entry i).book ⊆ Km k →
      MFI.SupportedOn ((QULfLoc.runLoc F par' γ L e r ω k).Y.st.part.phys
        ((QULfLoc.runLoc F par' γ L e r ω k).Y.st.ord.entry i).book)
        ((QULfLoc.runLoc F par' γ L e r ω k).Y.st.ord.entry i).op :=
    fun i hi => hzc.s.ordIn i (hi.trans hmK)
  refine ⟨QULfLG.lg_recClosS par' (WT F par' γ (QPLR.wL e ω)) _ (Km k)
      (locSplitZ par' hzc hreg hmK h1) hd hb hsup (QULfGate.hg_of_miss hmiss hcl hb (hmg k)),
    QULfVal.nearOK_of hgf hb (QULp.bb_of_rIso e' hM.bb) hclK,
    I1RPRun.NearOK.of hM.nearInv
      (I1RPRun.posClos_of_diam (QULk.posDiam_of_allDiam hdF) hreachK),
    ⟨QLShell.SameVal.refl _, hzc.s, hzF, hmK, hKmF, hclK, QLPass.allClos_of_diam hdF hreachK,
      QULfVal.rq_of_part _ (QULfVal.part_eq par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0 _
        I1Geom.reg0 (decH r.1) rfl (decH_sorted r.1) k)⟩⟩

end Pass

/-! ## E2 step 4: `mid k` with the local pass in zone form -/

open I1RPPass I1JPass I1QNat in
/-- **QULi's `midStep` with `ValStZ`**: `LocEq K` between two states gives `LocEq Km` between their formal
passes, from `NearOK` on both sides and the zone-form value clause. -/
theorem midStepZ {P P' : Params} {K Km Zn Zn' : Finset (Fin L)} {Z Z' : GState L} (hm : SameMeta P P')
    (hmK : Km ⊆ K) (hn : NearOK P Km K Z) (hn' : NearOK P' Km K Z')
    (hval : QUZ.C.ValStZ P P' Km K Zn Zn' Z Z') (h : LocEq K Z Z') : LocEq Km (gpassF P Z) (gpassF P' Z') := by
  obtain ⟨e, hv⟩ := h
  exact ⟨_, QUZ.C.passVal_nearZ hm hmK hn hn' e (hval.valIn e hv)⟩

section Mid
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The witness's formal state at clock `k` carries the zone invariant at every zone** (it is exact:
QULe's `suppF_run`). -/
theorem zinv_fW {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ)
    (Z : Finset (Fin L)) : QUSv.ZInv Z (QULi.fW F γ L ω μ H k).st := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, hS, hP, -⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  have h1 := (QULe.suppF_run hA hS hP (GF.startM_fstartY hY 0 L (F.plus L))
    (GF.startS_fstartY hY 0 L (F.plus L)) k).1
  exact QUSv.ZInv.of_exact h1.s h1.ts Z

/-- **E2 step 4: `mid k` from the witness's pass and the local pass in zone form** (QULi's `mid_pass`
with `PassCZ` in place of `QPLR.PassC` on the local side; the local formal state is read only through
`ZInv Zn'`). -/
theorem mid_passZ {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {K Km : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) {k : ℕ} {Zn Zn' : Finset (Fin L)}
    (hwp : QPLR.PassC par' (WT F par' γ ω) (K k) (Km k)
      (FC.wRunC par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
        I1Geom.reg0 H k)
      (QPLR.fZ (WT F par' γ ω) (F.D L) (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k))
    (hlp : QUZ.C.PassCZ par' (WT F par' γ (QPLR.wL e ω)) (K k) (Km k) Zn Zn'
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)
      (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k))
    (hrq : QULi.RqAt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (Km k) (K k) (QULi.fW F γ L ω μ H k)
      (QULi.fL F γ L e r ω k))
    (hiv : LocEq (K k) (QULi.fW F γ L ω μ H k) (QULi.fL F γ L e r ω k)) :
    LocEq (Km k) (I1JPass.gpassF (F.Pr γ ω) (QULi.fW F γ L ω μ H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (QULi.fL F γ L e r ω k)) :=
  midStepZ (QULi.sameMeta_Pr F γ ω (QPLR.wL e ω)) (hmK k) hwp.nearF hlp.nearF
    ⟨QULi.sameVal_Pr F γ ω (QPLR.wL e ω), zinv_fW hL hW k Finset.univ, hlp.val.z',
      Finset.subset_univ _, hlp.val.hK', hwp.val.clos', hlp.val.clos', hrq⟩ hiv

end Mid

end QUZi
