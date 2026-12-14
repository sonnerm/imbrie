import imbrie.QPCIRegGeo
import imbrie.QPRaise

/-! # QPCIIsoLen (package ISO, §1 of the log): the site length of an extent, CP2 (19)

Round QA (2026-12-07), package **ISO**. Log: `QP_ISO_log.md`.

At the test state `Z = passZ F γ ω L j` of stage `j + 1`, with `R = (runAt j).2` (`WFReg F.par j R`),
a pending record `q` of grade `p < b = a(j+2)`:

* the integer hull `I := snap R.cells (ivOf (phys ext_q))` is a union of stored cells
  (`PP.unionOfCells_snap`), contains `phys ext_q`, and meets at most `|ext_q|` cells of `R`
  (`RS.rsI_qcount_le`: the bridge from the state set to a `PP.Iv`);
* `|ext_q| ≤ s(p − n_o) + 10 s n_o ≤ 10 s p` ((P3) + `RegBound`);
* by the current-clock unfolding `PP.A3_U` (`|I| ≤ (4/3)(qcount + G a/q₋)`, proved from the
  dyadic packing (K1)), `|I| ≤ (4/3)(10 s p + G a/q₋) ≤ C_org a` with `C_org = (4/3)(10s + G/q₋)q₊`
  (`RegParams.Corg`): **CP2 (19)**, linear in `a`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS QPRaise

namespace QPCI.Iso

open QPCI.Reg

theorem one_le_qp (par : PP.RegParams) : 1 ≤ par.qp := by
  have h1 := par.lo_ratio 0
  have h2 := par.hi_ratio 0
  have ha : (0 : ℝ) < par.a 0 := by exact_mod_cast par.a_pos 0
  have hlt : 1 * (par.a 0 : ℝ) < par.qp * par.a 0 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right par.qm_gt ha) (h1.trans h2)
  exact (lt_of_mul_lt_mul_right hlt ha.le).le

variable {F : QPRun.RuleFam} {γ C0 θ0 β' : ℝ} {K : Count.Consts}

/-- The cell count of an extent: `|ext_q| ≤ 10 s p_q` ((P3) reach + `RegBound`). -/
theorem base_card_le (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (q : (passZ F γ ω L j).st.pend.idx) :
    ((passZ F γ ω L j).st.pend.entry q).base.card ≤
      10 * 3 * ((passZ F γ ω L j).st.pend.entry q).grade := by
  have hp := QPCI.passZ_pendInter h hω L j
  have hs3 : (F.Pr γ ω).s = 3 := h.sched.s
  have hreach := hp.p3.reach q
  have hreg := hp.reg ((passZ F γ ω L j).orig q)
  have hno := hp.p3.grade q
  change _ + (F.Pr γ ω).s * _ ≤ (F.Pr γ ω).s * _ at hreach
  change _ ≤ 10 * (F.Pr γ ω).s * _ at hreg
  rw [hs3] at hreach hreg
  have e := Finset.card_sdiff_add_card_inter ((passZ F γ ω L j).st.pend.entry q).base
    ((passZ F γ ω L j).st.part.meeting ((passZ F γ ω L j).ori q).I)
  have hmeet : (((passZ F γ ω L j).st.pend.entry q).base ∩
      (passZ F γ ω L j).st.part.meeting ((passZ F γ ω L j).ori q).I).card ≤
      ((passZ F γ ω L j).st.part.meeting ((passZ F γ ω L j).ori q).I).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hreg' : ((passZ F γ ω L j).st.part.meeting ((passZ F γ ω L j).ori q).I).card ≤
      10 * 3 * ((passZ F γ ω L j).ori q).n := hreg
  have hno' : ((passZ F γ ω L j).ori q).n ≤ ((passZ F γ ω L j).st.pend.entry q).grade := hno
  omega

/-- **CP2 (19)**: the extent of a pending record of grade `< b` at the test state of stage `j + 1`
lies in a union of stored cells `I` of length `≤ C_org a(j+1)`. -/
theorem extent_len (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) (q : (passZ F γ ω L j).st.pend.idx)
    (hgr : ((passZ F γ ω L j).st.pend.entry q).grade < (F.P γ).a (j + 2)) :
    ∃ I : PP.Iv, PP.UnionOfCells (F.runAt γ ω L j).2.cells I ∧
      (passZ F γ ω L j).st.part.phys ((passZ F γ ω L j).st.pend.entry q).base ⊆ clip L I ∧
      (I.len : ℝ) ≤ F.par.Corg * F.par.a (j + 1) := by
  set R := (F.runAt γ ω L j).2 with hRdef
  have hWF : PP.WFReg F.par j R := (QPFacts.run_inv h hω L j).2.2
  have hd := hWF.cells_disjoint
  have hI := QPCI.passZ_interWF h hω L j
  have hbk : (passZ F γ ω L j).st.part.IsBooking ((passZ F γ ω L j).st.pend.entry q).base := (hI.j2.pend q).2.2.2
  set S := (passZ F γ ω L j).st.part.phys ((passZ F γ ω L j).st.pend.entry q).base with hS
  set I := PP.snap R.cells (ivOf S) with hIdef
  have hU := PP.unionOfCells_snap R.cells hd (ivOf S)
  refine ⟨I, hU.1, (rsI_sub_clip_ivOf S).trans (clip_mono hU.2), ?_⟩
  have hq : PP.qcount R.cells I ≤ ((passZ F γ ω L j).st.pend.entry q).base.card :=
    rsI_qcount_le (pcoh_passZ h hω L j) hd hbk
  have hb := base_card_le h hω L j q
  have hA3 := PP.A3_U F.par j R hWF I hU.1
  -- `p < a(j+2) ≤ q₊ a(j+1)`
  set g := ((passZ F γ ω L j).st.pend.entry q).grade with hg
  have hgr' : (g : ℝ) ≤ F.par.qp * F.par.a (j + 1) := by
    have e : (F.P γ).a (j + 2) = F.par.a (j + 2) := h.sched.a (j + 2)
    have h1 : g ≤ F.par.a (j + 2) := by rw [← e]; exact hgr.le
    have h1' : (g : ℝ) ≤ F.par.a (j + 2) := by exact_mod_cast h1
    exact h1'.trans (F.par.hi_ratio (j + 1))
  have hqc : (PP.qcount R.cells I : ℝ) ≤ 30 * g := by
    have : PP.qcount R.cells I ≤ 30 * g := hq.trans (by simpa using hb)
    exact_mod_cast this
  have hqp := one_le_qp F.par
  have hG := PP.A5Constants.G_pos F.par
  have hqm := PP.A5Constants.qm_pos F.par
  have ha : (0 : ℝ) ≤ F.par.a (j + 1) := Nat.cast_nonneg _
  have hGq : F.par.G * F.par.a (j + 1) / F.par.qm ≤
      F.par.G / F.par.qm * F.par.qp * F.par.a (j + 1) := by
    have h0 : 0 ≤ F.par.G / F.par.qm := by positivity
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h0 hqp) ha
  have hC : F.par.Corg = 4 / 3 * (10 * 3 + F.par.G / F.par.qm) * F.par.qp := by
    unfold PP.RegParams.Corg; norm_num [PP.sCells]
  rw [hC]
  calc (I.len : ℝ) ≤ 4 / 3 * ((PP.qcount R.cells I : ℝ) + F.par.G * F.par.a (j + 1) / F.par.qm) :=
        hA3
    _ ≤ 4 / 3 * (30 * (F.par.qp * F.par.a (j + 1)) +
          F.par.G / F.par.qm * F.par.qp * F.par.a (j + 1)) := by linarith
    _ = 4 / 3 * (10 * 3 + F.par.G / F.par.qm) * F.par.qp * F.par.a (j + 1) := by ring

end QPCI.Iso
