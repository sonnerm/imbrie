import imbrie.QUGCdReg
import imbrie.QULfLoc
import imbrie.QULkA
import imbrie.QULhMeta
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QLRun
import imbrie.QXFinal3

/-! # QULpGate · `GateInQ` inside the joint induction: births in `Q` have gate one on the local run

Round of 2026-12-07 21:00, item 3, row `QULp`; log `QU_LP_log.md` §3.

QULf's F3: on the local run the gates of the births whose box lies in `Q` are computed on the LOCAL state;
they are not a one-side invariant. Here they are derived from the comparison of the two runs at the
birth's clock, i.e. from exactly the premises the joint induction has below the clock `k` of the pass
(`QULi.LocPassR`): the witness's clocks, the local clocks below `k`, `mid` below `k`.

* **`gate_one_loc`**: a birth of the local history of clock `k' < j + 1` with `B` meeting the volume,
  box inside `Q` and guard inside `Km k'` has gate exactly one on the local run, from the witness's clocks
  `≤ k'`, the local clocks `≤ k'` and `mid k'`. Route: the two completed states after the pass of clock
  `k'` have the same birth matrix at the birth (`QPLR.birthLoc_chain`: the witness's own clause (iv) after
  the pass, `mid k'`, the local run's own clause (iv); the assigned items inside `Km k'` on both sides
  from `GuardSepR.asg` of the two clocks), hence the same block spectra (`QPGLoc.lam_eq_of_birthLoc`); the
  half-threshold `g_B` is the same (the box lies in `Q`: `QPRLVGate.rad_ofBox`); the witness's birth test
  (`BirthTestsIn` of the row witness) transfers (`QPRLVGate.gapOK_transfer`) and gives gate one.
* **`miss_loc`**: at clock `k`, every core of the local run of gate below one misses `Kg k`, from
  `gate_one_loc` at the clocks `< k`, the gate margin `GateMarginF` of a decreasing family `Kg`, and
  "guards of births with box in `Q` lie in `Km`" (`hSm`). Cores with empty clip miss everything.
* `hSm_QULk`: that geometric input at QULk's families (`clip S ⊆ inner (boxRad) ⊆ KmT`, QULk's `hB`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULp

open ImbrieModel PX PX.RS PX.RP I1OpRun I1WRun PX.FC QPRun QPT1Def QPT1Price QPRLT1 QLRun

variable {L : ℕ}

section Gate
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- The witness's run as `QULb.CRunR` up to `N ≤ j + 1`, from its clocks below `N` (QULb's
`cRunCGR_wit`, `toCRunCR`; the history facts from the witness's admissibility). -/
theorem witRunR {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Km : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k)) {N : ℕ} (hN : N ≤ j + 1)
    (hw : ∀ k < N, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H K Km k) :
    QULb.CRunR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H K Km N := by
  have hA := QUGSep.admG_wit hW
  have hG := QULb.cRunCGR_wit hL hW (N := N) ⟨hmK, hKm1, hw⟩
  have hC := hG.toCRunCR (QUGSep.sepList_of_adm hA) hA.1 (fun β hβ => (hA.2.2 β hβ).BS)
    (fun k _ => QUGSep.cells_disjoint_adm hA (k + 1)) (fun β hβ _ => QUGSep.glen_wit hW hβ)
    (fun k hk => hm k (by omega))
  exact QULb.CRunR.ofC rfl hA.1 (fun β hβ => ⟨(hA.2.2 β hβ).CB, (hA.2.2 β hβ).BS⟩) hC

/-- The local run as `QULb.CRunR` up to `N ≤ j + 1`, from its clocks below `N` (as QULh's `midL_of`). -/
theorem locRunR (hW : RowWit F par' γ L e r ω H μ j) {K Km : ℕ → Finset (Fin L)}
    (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k)) {N : ℕ} (hN : N ≤ j + 1)
    (hl : ∀ k < N, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k) :
    QULb.CRunR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) K Km N := by
  have hA := QUGSep.admG_wit hW
  have hs := decH_sorted r.1
  have hAB : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S := fun β hβ =>
    ⟨(hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).CB, (hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).BS⟩
  have hG : QULb.CRunCGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km N := ⟨hmK, hKm1, hl⟩
  have hC := hG.toCRunCR (QUGSep.sep_loc hW) hs (fun β hβ => (hAB β hβ).2)
    (fun k hk => QULh.cells_loc hW (by omega))
    (fun β hβ _ => QUGSep.glen_wit hW ((QUGSep.mem_loc hW).1 hβ).1) (fun k hk => hm k (by omega))
  exact QULb.CRunR.ofC rfl hs hAB hC

/-- **A birth of the local history whose box lies in `Q` has gate exactly one on the local run** (QULf's
F3), at a clock `k' < j + 1`, when `B` meets the volume and the guard lies in `Km k'`: from the witness's
clocks `≤ k'`, the local clocks `≤ k'` and `mid` at `k'`. -/
theorem gate_one_loc {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Km : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k)) {k' : ℕ}
    (hk' : k' < j + 1)
    (hw : ∀ k < k' + 1, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H K Km k)
    (hl : ∀ k < k' + 1, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k)
    (hmid : LocEq (Km k')
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k')))
    {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ birthsAt (decH r.1) k') (hB : (clip L q.2.1).Nonempty)
    (hbox : (boxS F.bp (F.Pr γ (QPLR.wL e ω)) 0 L
      (wPassC par' (WT F par' γ (QPLR.wL e ω)) (QULfLoc.runLoc F par' γ L e r ω k')).st.k q.2.2).sites ⊆
        resBox e)
    (hS : clip L q.2.2 ⊆ Km k') :
    (birthGate (WT F par' γ (QPLR.wL e ω)) (QPLR.wL e ω) 0
      (wPassC par' (WT F par' γ (QPLR.wL e ω)) (QULfLoc.runLoc F par' γ L e r ω k')) q).1 = 1 := by
  have hWR := witRunR hL hW hmK hKm1 hm (N := k' + 1) (by omega) hw
  have hLR := locRunR hW hmK hKm1 hm (N := k' + 1) (by omega) hl
  have hqH : q ∈ birthsAt H k' := QUGCdReg.births_decH hW hq
  -- the two completed states after the pass of clock `k'` have the same birth matrix at `q`
  have hBL := QPLR.birthLoc_chain
    (QULb.midCR par' (WT F par' γ ω) (F.D L) ω 0 _ I1Geom.reg0 H hWR k' (Nat.lt_succ_self k')) hmid
    (QULb.midCR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0 _ I1Geom.reg0 (decH r.1) hLR k'
      (Nat.lt_succ_self k'))
    (QULb.asgIn_of_clockR (hWR.clock k' (Nat.lt_succ_self k')) hqH hB hS)
    (QULb.asgIn_of_clockR (hLR.clock k' (Nat.lt_succ_self k')) hq hB hS)
  have hlam := QPGLoc.lam_eq_of_birthLoc (P := (F.Pr γ ω)) (P' := F.Pr γ (QPLR.wL e ω)) rfl hBL
    (clip L q.2.1) (clip L q.2.2)
  -- the clocks and the boxes
  have hk1 : (wPassC par' (WT F par' γ (QPLR.wL e ω)) (QULfLoc.runLoc F par' γ L e r ω k')).st.k =
      k' + 1 := QPRLBox.clock_runT F par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) k'
  have hk2 : (wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k')).st.k = k' + 1 :=
    QPRLBox.clock_runT F par' γ L ω μ H k'
  have hboxEq : ∀ ω', boxS F.bp (F.Pr γ ω') 0 L (k' + 1) q.2.2 =
      boxOf 0 L q.2.2 (QULfGate.boxRad F γ k') := fun _ => rfl
  have hbox0 : (boxOf 0 L q.2.2 (QULfGate.boxRad F γ k')).sites ⊆ resBox e := by
    rw [hk1, hboxEq] at hbox
    exact hbox
  -- the witness's birth test
  have hgap : I1WAgree.GapOK (WT F par' γ ω) ω 0
      (wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k')) q := by
    refine hW.2.2.2.1 k' q hqH ?_
    rw [hk2, hboxEq]
    exact hbox0
  -- the same half-threshold
  have hgEq : ∀ ω', gB (WT F par' γ ω') ω' 0 L (k' + 1) q.2.2 =
      rad ω' (boxOf 0 L q.2.2 (QULfGate.boxRad F γ k')) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k' + 1)) / 2 := fun _ => rfl
  have hg : gB (WT F par' γ (QPLR.wL e ω)) (QPLR.wL e ω) 0 L
        (wPassC par' (WT F par' γ (QPLR.wL e ω)) (QULfLoc.runLoc F par' γ L e r ω k')).st.k q.2.2 =
      gB (WT F par' γ ω) ω 0 L (wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k')).st.k q.2.2 := by
    rw [hk1, hk2, hgEq, hgEq, QPRLVGate.rad_ofBox ω hbox0]
  have hg0 : 0 < gB (WT F par' γ (QPLR.wL e ω)) (QPLR.wL e ω) 0 L
      (wPassC par' (WT F par' γ (QPLR.wL e ω)) (QULfLoc.runLoc F par' γ L e r ω k')).st.k q.2.2 := by
    rw [hg]
    exact hgap.1
  exact I1WAgree.birthGate_one par'.ϑ_one (QPRLVGate.gapOK_transfer hgap hg0 hg.le hlam)

/-- **At clock `k`, every core of the local run of gate below one misses `Kg k`**, from `gate_one_loc` at
the clocks `< k` (the premises of the joint induction below `k`), the gate margin of a decreasing family
`Kg`, and the guards of the births with box in `Q` inside `Km` (`hSm`). -/
theorem miss_loc {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Kg Km : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hgm : QULfGate.GateMarginF F γ L e Kg)
    (hSm : ∀ k' (S : PP.Iv), (boxS F.bp (F.Pr γ (QPLR.wL e ω)) 0 L (k' + 1) S).sites ⊆ resBox e →
      clip L S ⊆ Km k')
    {k : ℕ} (hk : k < j + 1)
    (hw : ∀ k' < k, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H K Km k')
    (hl : ∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k')
    (hmid : ∀ k' < k, LocEq (Km k')
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k'))) :
    ∀ c ∈ I1WPrim.coreUnits (L := L) (QULfLoc.runLoc F par' γ L e r ω k).F
        (QULfLoc.runLoc F par' γ L e r ω k).gt, c.2 ≠ 1 → Disjoint c.1 (Kg k) := by
  intro c hc hne
  obtain ⟨Pc, -, rfl⟩ := List.mem_map.mp hc
  rcases QULfGate.gt_cases par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k Pc.iv with h1 | ⟨k', hk', q, hq, hqB, hgt⟩
  · exact absurd h1 hne
  · by_cases hBne : (clip L q.2.1).Nonempty
    · by_cases hbox : (boxS F.bp (F.Pr γ (QPLR.wL e ω)) 0 L
          (wPassC par' (WT F par' γ (QPLR.wL e ω)) (QULfLoc.runLoc F par' γ L e r ω k')).st.k
          q.2.2).sites ⊆ resBox e
      · exfalso
        apply hne
        show ((QULfLoc.runLoc F par' γ L e r ω k).gt Pc.iv).1 = 1
        refine (congrArg Prod.fst hgt).trans ?_
        have hk1 : (wPassC par' (WT F par' γ (QPLR.wL e ω)) (QULfLoc.runLoc F par' γ L e r ω k')).st.k =
            k' + 1 := QPRLBox.clock_runT F par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) k'
        have hbox1 : (boxS F.bp (F.Pr γ (QPLR.wL e ω)) 0 L (k' + 1) q.2.2).sites ⊆ resBox e := by
          rw [hk1] at hbox
          exact hbox
        exact gate_one_loc hL hW hmK hKm1 hm (by omega) (fun k'' hk'' => hw k'' (by omega))
          (fun k'' hk'' => hl k'' (by omega)) (hmid k' hk') hq hBne hbox (hSm k' q.2.2 hbox1)
      · -- the box leaves `Q`: the core misses `Kg k` by the gate margin (as `QULfLoc.gated_miss_loc`)
        obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hq
        have hβH : β ∈ H := ((QUGSep.mem_loc hW).1 hβ).1
        have hBS : β.B.Sub β.S := (hW.2.1.recs β hβH).BS
        have hlen : β.S.len ≤ QUGSep.gk F.par β.k := QUGSep.glen_wit hW hβH
        have hanti : Kg k ⊆ Kg (k' + 1) := by
          have : ∀ n, Kg (k' + 1 + n) ⊆ Kg (k' + 1) := by
            intro n
            induction n with
            | zero => exact Finset.Subset.refl _
            | succ n ih => exact (hg1 _).trans ih
          have e := this (k - (k' + 1))
          rwa [show k' + 1 + (k - (k' + 1)) = k by omega] at e
        rw [Finset.disjoint_left]
        intro x hxB hxK
        apply hbox
        rw [QULfLoc.boxS_runLoc]
        have hxB' : x ∈ RS.clip L β.B := by
          show x ∈ RS.clip L β.B
          simpa [← hqB] using hxB
        have hxS : x ∈ RS.clip L β.S := RS.clip_mono hBS hxB'
        show (boxOf 0 L β.S (QULfGate.boxRad F γ k')).sites ⊆ resBox e
        refine QULfGate.box_sub hxS fun y hy0 hy1 hyx => ?_
        refine hgm k' x (hanti hxK) y hy0 hy1 (le_trans hyx ?_)
        have h1 : β.S.hi - β.S.lo + 1 ≤ (QUGSep.gk F.par β.k : ℤ) := QUGSep.len_le hlen
        rw [hβk] at h1
        omega
    · -- `B` misses the volume: the core is empty
      rw [Finset.not_nonempty_iff_eq_empty] at hBne
      have hiv : clip L Pc.iv = ∅ := by rw [← hqB]; exact hBne
      show Disjoint (clip L Pc.iv) (Kg k)
      rw [hiv]
      exact Finset.disjoint_empty_left _

end Gate

/-! ## The geometric input at QULk's families -/

section QULk
open QXFinal3

/-- **Guards of births with box in `Q` lie in `KmT`** at QULk's families at `F3` (QULk's `hB`). -/
theorem hSm_QULk (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (L : ℕ) (e : CD.Key) (j : ℕ) (ω' : Disorder) :
    ∀ k' (S : PP.Iv), (boxS (F3 P q).bp ((F3 P q).Pr γ ω') 0 L (k' + 1) S).sites ⊆ resBox e →
      clip L S ⊆ QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA L e j k' := by
  intro k' S hbox
  refine (QULd.clip_inner_of_boxS hbox).trans (QULd.inner_anti ?_)
  exact QULk.hB_F3A P.densityBound (QPConstEx.epsOf γ) hcp hr0 k'

end QULk

end QULp
