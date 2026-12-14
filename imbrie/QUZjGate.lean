import imbrie.QUZjRecD
import imbrie.QULfLoc
import imbrie.QULpGate
import imbrie.QUZcTwo
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QLRun
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QUZiBox

/-! # QUZjGate · C6 with the LOCAL clocks in zone form; `gate` and `diam` of `ClockOpen` wired (block `QUZj`)

Log `imbrie/QU_ZJ_log.md` §2. QUZp2's `QUZ.gateOne_loc` (QULp's `miss_loc`) reads the local clocks below `k`
in QULi's GLOBAL form (`QULb.CClockGR`, whose `pass` is `QPLR.PassC` with global supports), which the zone
route does not produce. What `QULp.gate_one_loc` reads of them is only the local run as `CRunR` (for
`midCR`, the agreement of the local completed and formal states after the pass) and `asgIn_of_clockR`;
both have zone twins (`QUZ.C.midCZ`, `asgIn_of_clockZ`). So:

* `locRunZ`: the local run as `QUZ.C.CRunZ` up to `N ≤ j + 1` from its zone clocks `QUZ.C.CClockGZ` below
  `N` (any zone families);
* **`gate_one_locZ`**, **`miss_locZ`**, **`gateOne_locZ`**: QULp's `gate_one_loc`, `miss_loc` and QUZp2's
  `gateOne_loc` with the local clocks in zone form (same proofs);
* **`clockOpen_F3`** (item 2): at a witness sample, `F3`, QULk's final families (`gdA`, `833 ≤ c_p ≤ 4000`,
  `r0 ≤ 481`): the fields `gate`, `diam`, `recD` of `QUZi.ClockOpen` discharged (`gate` from the joint-
  induction premises below `k`: the local zone clocks and `mid`; the witness's clocks are `QULk.w_F3A`;
  `diam` = `QULp.allDiam_complL`; `recD` = `recD_loc_F3_348`); only `gs` is asked;
* **`zc_run_F3`**: E1 on the local run at a witness sample with `ClockOpen` replaced by `gs` and the
  premises of the gate. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpRun I1WRun PX.FC QPRun QPT1Def QPT1Price QPRLT1
  QLRun QUZ

variable {L : ℕ}

section Gate
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The local zone clocks** (QULi's `LClock` in zone form, `QUZ.C.CClockGZ`) at zone families `Zy`, `Zf`
(completed / formal state before the pass) and `Zq`, `Zq'` (after it). -/
abbrev LClockZ (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (K Km Zy Zf Zq Zq' : ℕ → Finset (Fin L)) (k : ℕ) : Prop :=
  QUZ.C.CClockGZ par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
    (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
    K Km k (Zy k) (Zf k) (Zq k) (Zq' k)

/-- The local run as `QUZ.C.CRunZ` up to `N ≤ j + 1`, from its zone clocks below `N` (QULp's `locRunR`). -/
theorem locRunZ (hW : RowWit F par' γ L e r ω H μ j) {K Km Zy Zf Zq Zq' : ℕ → Finset (Fin L)}
    (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k)) {N : ℕ} (hN : N ≤ j + 1)
    (hl : ∀ k < N, LClockZ F par' γ L e r ω K Km Zy Zf Zq Zq' k) :
    QUZ.C.CRunZ par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) K Km Zy Zf Zq Zq' N := by
  have hA := QUGSep.admG_wit hW
  have hs := decH_sorted r.1
  have hAB : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S := fun β hβ =>
    ⟨(hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).CB, (hA.2.2 β ((QUGSep.mem_loc hW).1 hβ).1).BS⟩
  have hG : QUZ.C.CRunCGZ par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km Zy Zf Zq Zq' N := ⟨hmK, hKm1, hl⟩
  have hC := hG.toCRunCZ (QUGSep.sep_loc hW) hs (fun β hβ => (hAB β hβ).2)
    (fun k hk => QULh.cells_loc hW (by omega))
    (fun β hβ _ => QUGSep.glen_wit hW ((QUGSep.mem_loc hW).1 hβ).1) (fun k hk => hm k (by omega))
  exact QUZ.C.CRunZ.ofC rfl hs hAB hC

/-- **QULp's `gate_one_loc` with the local clocks in zone form.** -/
theorem gate_one_locZ {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Km Zy Zf Zq Zq' : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k)) {k' : ℕ}
    (hk' : k' < j + 1)
    (hw : ∀ k < k' + 1, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H K Km k)
    (hl : ∀ k < k' + 1, LClockZ F par' γ L e r ω K Km Zy Zf Zq Zq' k)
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
  have hWR := QULp.witRunR hL hW hmK hKm1 hm (N := k' + 1) (by omega) hw
  have hLR := locRunZ hW hmK hKm1 hm (N := k' + 1) (by omega) hl
  have hqH : q ∈ birthsAt H k' := QUGCdReg.births_decH hW hq
  have hBL := QPLR.birthLoc_chain
    (QULb.midCR par' (WT F par' γ ω) (F.D L) ω 0 _ I1Geom.reg0 H hWR k' (Nat.lt_succ_self k')) hmid
    (QUZ.C.midCZ par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0 _ I1Geom.reg0 (decH r.1) hLR k'
      (Nat.lt_succ_self k'))
    (QULb.asgIn_of_clockR (hWR.clock k' (Nat.lt_succ_self k')) hqH hB hS)
    (QUZ.C.asgIn_of_clockZ (hLR.clock k' (Nat.lt_succ_self k')) hq hB hS)
  have hlam := QPGLoc.lam_eq_of_birthLoc (P := (F.Pr γ ω)) (P' := F.Pr γ (QPLR.wL e ω)) rfl hBL
    (clip L q.2.1) (clip L q.2.2)
  have hk1 : (wPassC par' (WT F par' γ (QPLR.wL e ω)) (QULfLoc.runLoc F par' γ L e r ω k')).st.k =
      k' + 1 := QPRLBox.clock_runT F par' γ L (QPLR.wL e ω) (maskL e r) (decH r.1) k'
  have hk2 : (wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k')).st.k = k' + 1 :=
    QPRLBox.clock_runT F par' γ L ω μ H k'
  have hbox' : (boxS F.bp (F.Pr γ ω) 0 L (k' + 1) q.2.2).sites ⊆ resBox e := by
    rw [hk1] at hbox
    exact hbox
  have hgap : I1WAgree.GapOK (WT F par' γ ω) ω 0
      (wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k')) q := by
    refine hW.2.2.2.1 k' q hqH ?_
    rw [hk2]
    exact hbox'
  have hg : gB (WT F par' γ (QPLR.wL e ω)) (QPLR.wL e ω) 0 L
        (wPassC par' (WT F par' γ (QPLR.wL e ω)) (QULfLoc.runLoc F par' γ L e r ω k')).st.k q.2.2 =
      gB (WT F par' γ ω) ω 0 L (wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k')).st.k q.2.2 := by
    rw [hk1, hk2]
    show rad (QPLR.wL e ω) (boxS F.bp (F.Pr γ ω) 0 L (k' + 1) q.2.2) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k' + 1)) / 2 =
      rad ω (boxS F.bp (F.Pr γ ω) 0 L (k' + 1) q.2.2) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k' + 1)) / 2
    rw [QPRLVGate.rad_ofBox ω hbox']
  have hg0 : 0 < gB (WT F par' γ (QPLR.wL e ω)) (QPLR.wL e ω) 0 L
      (wPassC par' (WT F par' γ (QPLR.wL e ω)) (QULfLoc.runLoc F par' γ L e r ω k')).st.k q.2.2 := by
    rw [hg]
    exact hgap.1
  exact I1WAgree.birthGate_one par'.ϑ_one (QPRLVGate.gapOK_transfer hgap hg0 hg.le hlam)

/-- **QULp's `miss_loc` with the local clocks in zone form**: at clock `k`, every core of the local run of
gate below one misses `Kg k`. -/
theorem miss_locZ {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Kg Km Zy Zf Zq Zq' : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hgm : QULfGate.GateMarginF F γ L e Kg)
    (hSm : ∀ k' (S : PP.Iv), (boxS F.bp (F.Pr γ (QPLR.wL e ω)) 0 L (k' + 1) S).sites ⊆ resBox e →
      clip L S ⊆ Km k')
    {k : ℕ} (hk : k < j + 1)
    (hw : ∀ k' < k, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H K Km k')
    (hl : ∀ k' < k, LClockZ F par' γ L e r ω K Km Zy Zf Zq Zq' k')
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
        exact gate_one_locZ hL hW hmK hKm1 hm (by omega) (fun k'' hk'' => hw k'' (by omega))
          (fun k'' hk'' => hl k'' (by omega)) (hmid k' hk') hq hBne hbox (hSm k' q.2.2 hbox1)
      · obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hq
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
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      have hiv : clip L Pc.iv = ∅ := by rw [← hqB]; exact hBne
      show Disjoint (clip L Pc.iv) (Kg k)
      rw [hiv]
      exact Finset.disjoint_empty_left _

/-- **C6 at witness samples with the local clocks in zone form** (`QUZ.gateOne_loc` with `miss_locZ`). -/
theorem gateOne_locZ {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Kg Km Zy Zf Zq Zq' : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k))
    (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hgm : QULfGate.GateMarginF F γ L e Kg)
    (hSm : ∀ k' (S : PP.Iv), (boxS F.bp (F.Pr γ (QPLR.wL e ω)) 0 L (k' + 1) S).sites ⊆ resBox e →
      clip L S ⊆ Km k')
    {k : ℕ} (hk : k < j + 1)
    (hw : ∀ k' < k, QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H K Km k')
    (hl : ∀ k' < k, LClockZ F par' γ L e r ω K Km Zy Zf Zq Zq' k')
    (hmid : ∀ k' < k, LocEq (Km k')
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k')))
    {V : Finset (Fin L)} (hV : V ⊆ Kg k) :
    GateOne V (QULfLoc.runLoc F par' γ L e r ω k) :=
  gateOne_of_miss (miss_locZ hL hW hmK hKm1 hm hg1 hgm hSm hk hw hl hmid) hV

end Gate

/-! ## Item 2: `gate`, `diam`, `recD` of `ClockOpen` at `F3`, QULk's final families -/

section F3
open QPConstEx QXFinal3

variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
  {μ : ℤ → Bool} {j : ℕ}

/-- QULk's final families at `F3` (`gdA`), pass increment `pF cp`: `K`, `Km`, `Kg`. -/
abbrev KA (cp r0 : ℕ) (L : ℕ) (e : CD.Key) (j : ℕ) : ℕ → Finset (Fin L) :=
  QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA L e j

abbrev KmA (cp r0 : ℕ) (L : ℕ) (e : CD.Key) (j : ℕ) : ℕ → Finset (Fin L) :=
  QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA L e j

abbrev KgA (cp r0 : ℕ) (L : ℕ) (e : CD.Key) (j : ℕ) : ℕ → Finset (Fin L) :=
  QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULk.gdA L e j

/-- **Item 2: `ClockOpen` at a witness sample from `gs` and the joint-induction premises below `k`**
(`F3`, families `KA`/`KmA`, `617 ≤ c_p ≤ 4000`, `r0 ≤ 481`): `gate` by `gateOne_locZ` at `V = Km k ⊆ Kg k`
(`km_sub_kg`), the witness's clocks by `QULk.w_F3A`; `diam = 617 aT(k+1)` by `QULp.allDiam_complL`;
`recD = 348 aT(k+1)` by `recD_loc_F3_348`. -/
theorem clockOpen_F3 (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) {Zy Zf Zq Zq' : ℕ → Finset (Fin L)} {k : ℕ} (hk : k < j + 1)
    (hl : ∀ k' < k, LClockZ (F3 P q) par' γ L e r ω (KA P q cp r0 L e j) (KmA P q cp r0 L e j)
      Zy Zf Zq Zq' k')
    (hmid : ∀ k' < k, LocEq (KmA P q cp r0 L e j k')
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
        ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k'))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L)
        (F3 P q).par ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k')))
    (gs : QUSv.GuardSepZ ((F3 P q).Pr γ (QPLR.wL e ω))
      (QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k)
      (birthsAt (decH r.1) k) (KmA P q cp r0 L e j k)) :
    ClockOpen (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (KmA P q cp r0 L e j)
      (fun k => 617 * aT (k + 1)) (fun k => 348 * aT (k + 1)) k where
  gs := gs
  gate := gateOne_locZ hL hW (QULk.KmT_sub_KT r0 _ _ _ L e j) (QULk.KT_succ_sub_KmT r0 _ _ _ L e j)
    (fun k' _ => QULk.margin r0 _ _ _ L e j k') (QULk.KgT_succ_sub r0 _ _ _ L e j)
    (QULk.gateMargin_F3A P q γ r0 _ _ L e j) (QULp.hSm_QULk P q γ hcp' hr0 L e j (QPLR.wL e ω)) hk
    (fun k' hk' => QULk.w_F3A P q hcp hL r0 L e r ω H μ j hW k' (by omega)) hl hmid
    (km_sub_kg r0 _ _ _ L e j k)
  diam := QULp.allDiam_complL P q hL hW (by omega)
  recD := recD_loc_F3_348 P q hL hW ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) (by omega)

/-- **E1 on the local run at a witness sample, `F3`, QULk's final families, `833 ≤ c_p ≤ 4000`**: `ZC (K k)`
at every clock `k ≤ N` and `ZC (Km k)` after every pass `k < N` (`N ≤ j + 1`, `0 < L`), from `gs` at each
clock `< N` and the joint-induction premises (local zone clocks, `mid`) at the clocks `< N − 1` (gate one at
clock `k` reads them below `k` only). No `recD`, `diam`, `gate` hypothesis is left. -/
theorem zc_run_F3 (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hL0 : 0 < L) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {Zy Zf Zq Zq' : ℕ → Finset (Fin L)} {N : ℕ} (hN : N ≤ j + 1)
    (hl : ∀ k', k' + 1 < N → LClockZ (F3 P q) par' γ L e r ω (KA P q cp r0 L e j) (KmA P q cp r0 L e j)
      Zy Zf Zq Zq' k')
    (hmid : ∀ k', k' + 1 < N → LocEq (KmA P q cp r0 L e j k')
      (I1JPass.gpassF ((F3 P q).Pr γ ω) (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
        ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k'))
      (I1JPass.gpassF ((F3 P q).Pr γ (QPLR.wL e ω)) (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L)
        (F3 P q).par ((F3 P q).n γ) (maskL e r) (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) k')))
    (gs : ∀ k < N, QUSv.GuardSepZ ((F3 P q).Pr γ (QPLR.wL e ω))
      (QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k)
      (birthsAt (decH r.1) k) (KmA P q cp r0 L e j k)) :
    (∀ k ≤ N, ZC (KA P q cp r0 L e j k)
      (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k)) ∧
      (∀ k < N, ZC (KmA P q cp r0 L e j k)
        ⟨QUGCdStmt.passD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k,
          (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k).F,
          (QUGCbStmt.runLD (F3 P q) par' γ L e r ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) k).gt⟩) :=
  zc_run_loc hL hW (I1HistAdm.ofReg_mono _) hL0 ((F3 P q).D L) (QPT2Moment.sample (coords e) ω) _ _ _ _ _
    (famZ_F3 P q QULk.gdA hcp L e j (fun _ => le_rfl)) hN
    (fun k hk => clockOpen_F3 P q hL hW (by omega) hcp' hr0 (by omega)
      (fun k' hk' => hl k' (by omega)) (fun k' hk' => hmid k' (by omega)) (gs k hk))

end F3

end QUZi
